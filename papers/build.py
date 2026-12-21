"""Rebuild or compare Papers I–III and the addendum using pdfLaTeX, with no shell escape."""
from pathlib import Path
import argparse
import shutil
import subprocess
import sys
import tempfile
import re

here = Path(__file__).resolve().parent
output = here.parent / "output" / "pdf"
manuscripts = {
    "01_Affine_Purity": (here / "01_Affine_Purity.tex", 15),
    "02_Pair_Maximum": (here / "02_Pair_Maximum.tex", 7),
    "03_Local_Crossing": (here / "03_Local_Crossing.tex", 7),
    "04_Nine_and_Ten": (here / "addendum" / "source" / "Addendum.tex", 7),
}


def check_repository_link(pdf):
    """The first page of the addendum must point to the public project."""
    if not shutil.which("pdfinfo"):
        print("Skipping link extraction (pdfinfo unavailable).")
        return
    listing = subprocess.check_output(["pdfinfo", "-url", pdf], encoding="utf-8")
    target = "https://github.com/Chris4081/MAAT-SO10-Lean"
    if not any(row.split() == ["1", "Annotation", target] for row in listing.splitlines()):
        raise SystemExit("Missing GitHub link on page 1 of the addendum.")
    print("Addendum: repository link found on page 1.")


def check_commands(pdf):
    """Catch TeX ligatures that break pasted commands in Paper II."""
    if not shutil.which("pdftotext"):
        print("Skipping command extraction (pdftotext unavailable).")
        return
    page = subprocess.check_output(
        ["pdftotext", "-layout", "-f", "5", "-l", "5", pdf, "-"], encoding="utf-8"
    )
    lines = [line.strip() for line in page.splitlines() if "python3" in line]
    if lines != ["python3 Fermion/FreeL/reproduce.py", "python3 tools/check_purity.py --live"]:
        raise SystemExit(f"Paper II commands did not copy correctly: {lines!r}")
    print("Paper II: both commands extract as plain ASCII.")


def build(compare):
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    subprocess.run([sys.executable, "-B", "quartics.py", "--check"], cwd=here, check=True)
    with tempfile.TemporaryDirectory() as work:
        for name, (source, count) in manuscripts.items():
            for _ in range(2):
                run = subprocess.run(
                    ["pdflatex", "-halt-on-error", "-interaction=nonstopmode",
                     "-no-shell-escape", "-output-directory=" + work, source.name],
                    cwd=source.parent, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                    encoding="utf-8", errors="replace"
                )
                if run.returncode:
                    raise SystemExit(run.stdout[-2500:])
            log = (Path(work) / (source.stem + ".log")).read_text(errors="replace")
            if re.search(r"Overfull|Missing character|undefined references|LaTeX Warning", log):
                raise SystemExit("Layout or reference warning in " + name)
            if f"({count} pages," not in log:
                raise SystemExit("Check pagination for " + name)
            if name == "02_Pair_Maximum":
                check_commands(Path(work) / (source.stem + ".pdf"))
            if name == "04_Nine_and_Ten":
                check_repository_link(Path(work) / (source.stem + ".pdf"))
            print(name, count, "pages")
        for name, (source, _) in manuscripts.items():
            dest = output / (name + ".pdf")
            pdf = (Path(work) / (source.stem + ".pdf")).read_bytes()
            if compare:
                if pdf != dest.read_bytes():
                    raise SystemExit("PDF differs. Check TeX distribution and fonts for " + name)
            else:
                output.mkdir(exist_ok=True, parents=True)
                dest.write_bytes(pdf)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare rebuilt PDFs, leave repository files alone")
    build(parser.parse_args().check)
