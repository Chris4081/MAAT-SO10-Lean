"""Generate the typeset certificate from the checked rational table."""
from fractions import Fraction
from pathlib import Path
import math
import re
import sys

here = Path(__file__).resolve().parent
src = (here.parent / 'Fermion/FreeL/squares.txt').read_text()
mu = list(map(Fraction, src.splitlines()[2:6]))
terms = re.findall(r"^weight\[(\d+)\] = (.+)\nR\[\1\] = (.+)$", src, re.M)
assert [int(i) for i, _, _ in terms] == list(range(28))
q = math.lcm(*(t.denominator for t in mu + [Fraction(w) for _, w, _ in terms]))
assert terms[0][2] == "(18*x_0^2 - N)*(2*x_0^2 - N)"
header = r"""\sect{A.1}{The multiplier and the first 14 squares}
Index edges $0,\ldots,9$ in the order $01,02,03,04,12,13,14,23,24,34$. Write $m_{abcd}=x_a x_b x_c x_d$ using these edge indices. Each heading gives $qw_j$ for $q=DENOM$. Divide the heading integers by $q$ to obtain the weights in (4).

Write $T_4=\sum_{\ell=1}^4(c_\ell/q)U_\ell$. Each $U_\ell$ sums distinct monomials once.
\begin{center}\small
\begin{tabular*}{.95\linewidth}{@{\extracolsep{\fill}}lr@{}}\toprule
Monomial type in $U_\ell$ & $c_\ell$\\\midrule
"""
out = [header.replace('DENOM', str(q))]
for label, coeff in zip([r'Fourth power $x_e^4$', r'Adjacent $x_e^2 x_f^2$',
                          r'Disjoint $x_e^2 x_f^2$', r'Four distinct edges of a four-cycle'], mu):
    out.append(label + ' & $' + str(q*coeff) + r'$\\')
out.append(r'\bottomrule\end{tabular*}\end{center}')
for i, weight, expr in terms:
    if i == '14':
        out.append(r"""\sect{A.2}{The remaining 14 squares}
The edge indexing and denominator continue from A.1. The weight belongs to the entire square of the polynomial immediately below it.""")
    if i == '0':
        poly = r'(18x_0^2-N)(2x_0^2-N)'
    else:
        assert re.fullmatch(r'[-+*m 0-9]+',expr)
        poly = re.sub(r'm(\d{4})',r'm_{\1}',expr.replace('*','').replace(' ',''))
    out.append(r'\par\begingroup\small\color{sea}\textbf{'+i+
               r'}\quad $qw_{'+i+r'}='+str(q*Fraction(weight))+
               r'$\par\nobreak\vspace{-3pt}\color{ink}$R_{'+i+r'}='+poly+r'$\par\endgroup')
out.append(r"""\sub{Reconstruction}
The \code{Fermion/FreeL/squares.txt}{plain-text table} uses \texttt{m0123} for $m_{0123}$ and gives each fraction in lowest terms. In the printed convention $qw_0=q$. The $1/120$ in (4) is applied once, after relabeling the squared polynomials. To check a permutation, permute the two endpoints of each edge, sort those endpoints and look up the new index. The index digits themselves are edge labels.
""")
target = here / 'quartics.tex'
text = '\n'.join(out)
if '--check' in sys.argv:
    if target.read_text() != text:
        raise SystemExit('Certificate appendix differs from the rational source')
    print(f'Checked {len(terms)} quartics, denominator {q}')
else:
    target.write_text(text)
