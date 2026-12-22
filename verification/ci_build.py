"""Run independent Lake builds sequentially. Keep their live output and exit status."""
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import time


def snapshot(target, start):
    fields = [target, f"elapsed={time.monotonic() - start:.0f}s"]
    try:
        fields.append(f"disk_free_MiB={shutil.disk_usage('.').free // (1 << 20)}")
        for line in Path('/proc/meminfo').read_text().splitlines():
            if line.startswith('MemAvailable:'):
                fields.append(f"host_available_MiB={int(line.split()[1]) // 1024}")
                break
    except (OSError, ValueError, IndexError):
        pass  # Linux counters may be unavailable on a local machine.
    for name in ('memory.current', 'memory.max', 'memory.peak', 'memory.events'):
        try:
            values = (Path('/sys/fs/cgroup') / name).read_text().splitlines()
        except OSError:
            continue
        fields.append(f"{name}=[{', '.join(values)}]")
    print('[resources]', ' '.join(fields), flush=True)


def run(command, **options):
    label = command[-1]
    start = time.monotonic()
    print('Running', *command, flush=True)
    snapshot(label, start)
    with subprocess.Popen(command, **options) as proc:
        while True:
            try:
                status = proc.wait(timeout=15)
                break
            except subprocess.TimeoutExpired:
                snapshot(label, start)
    snapshot(label, start)
    # Cumulative across completed children of this driver, never a sum of peaks.
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    scale = 1024 ** 2 if sys.platform == 'darwin' else 1024
    print(f'[resources] largest_child_RSS_so_far_MiB={peak / scale:.1f}', flush=True)
    if status:
        print(f'{label} returned {status}', file=sys.stderr, flush=True)
        raise SystemExit(128 - status if status < 0 else status)


def direct():
    """Keep the original six statements and check the new proof dependencies."""
    import review

    original = review.read('tools/Direct.lean')
    source = 'verification/DirectFiltered.lean'
    filtered = review.read(source)
    pattern = r'^theorem (\w+) : (.+?) := by'
    expected = re.findall(pattern, original, re.M)
    review.need(len(expected) == 6 and re.findall(pattern, filtered, re.M) == expected,
                'Direct-check statements changed')
    review.need(not review.forbidden.search(filtered), 'Unexpected source form in ' + source)
    with tempfile.TemporaryFile(mode='w+', encoding='utf-8') as log:
        try:
            run(['lake', 'env', 'lean', '-j1', '-DwarningAsError=true', source],
                stdout=log, stderr=subprocess.STDOUT)
        finally:
            log.seek(0)
            output = log.read()
            print(output, end='', flush=True)
    checked = review.validate(filtered, output, 6)
    review.need(sorted(checked) == sorted('MAAT.' + n for n, _ in expected),
                'Direct-check declaration names changed')


def main(args):
    if not args:
        raise SystemExit('Usage: python3 verification/ci_build.py TARGET [TARGET ...] | --direct')
    if args == ['--direct']:
        direct()
    else:
        for target in args:
            run(['lake', 'build', target])


if __name__ == '__main__':
    main(sys.argv[1:])
