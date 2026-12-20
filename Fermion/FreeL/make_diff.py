from pathlib import Path
from itertools import combinations as C

edges = list(C(range(5), 2))


def idx(i, j):
    return edges.index(tuple(sorted((i, j))))


def plus(xs):
    s = xs[0]
    for x in xs[1:]:
        s = f"({s}.fun_add {x})"
    return s


def term(i):
    return f"(d {i})"


def degree(k):
    return plus([f"({term(i)}.fun_pow 2)" for i, v in enumerate(edges) if k in v])


def haf(k):
    a, b, c, d = sorted(set(range(5)) - {k})
    return plus(
        [
            f"({term(idx(a, j))}.fun_mul {term(idx(other, m))})"
            for j, other, m in [(b, c, d), (c, b, d), (d, b, c)]
        ]
    )


def sums(vec):
    s = "(hasDerivAt_const (0:ℝ) (0:ℝ))"
    for v in reversed(vec):
        s = f"({v}.fun_add\n      {s})"
    return s


s = """import FreeL.Regular
import FreeL.Path
import FreeL.Rigid
noncomputable section
namespace PairBox.Free
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
def lineAt (x z : PairAmp) (t : ℝ) : PairAmp := fun i => x i + t * z i
def lag (a b : ℝ) (x : PairAmp) := W x - 4*a*N x - b*(2*D x)
def dot (u z : PairAmp) := ∑ i, u i * z i

theorem coordD (x z : PairAmp) (i : Fin 10) :
    HasDerivAt (fun t => lineAt x z t i) (z i) 0 :=
  ((hasDerivAt_id' (0:ℝ)).mul_const (z i) |>.const_add (x i)).congr_deriv (one_mul _)
"""
for name, fn, expr, pr, tac in [
    (
        "N",
        "N (lineAt x z t)",
        "dot (gradN x) z",
        sums([f"({term(i)}.fun_pow 2)" for i in range(10)]),
        "N,gradN",
    ),
    (
        "S",
        "2 * D (lineAt x z t)",
        "dot (gradS x) z",
        f"({sums([f'({degree(k)}.fun_pow 2)' for k in range(5)])}.const_mul 2)",
        "D,degree,gradS,degSum",
    ),
    (
        "W",
        "W (lineAt x z t)",
        "8 * dot (normal x 0 0 0) z",
        f"({sums([f'({haf(k)}.fun_pow 2)' for k in range(5)])}.const_mul 4)",
        "W,haf,normal",
    ),
]:
    s += f"""
theorem derivative{name} (x z : PairAmp) :
    HasDerivAt (fun t => {fn}) ({expr}) 0 := by
  have d := coordD x z
  have v := {pr}
  apply v.congr_deriv
  simp [lineAt,dot,{tac.split(",", 1)[1]},Fin.sum_univ_succ]
{"  ring" if name != "N" else ""}
"""
s += """
theorem lag_derivative (x z : PairAmp) (a b : ℝ) :
    HasDerivAt (fun t => lag a b (lineAt x z t)) (8 * dot (normal x a b 0) z) 0 := by
  apply (((derivativeW x z).fun_sub ((derivativeN x z).const_mul (4*a))).fun_sub
    ((derivativeS x z).const_mul b)).congr_deriv
  simp [dot,gradN,gradS,degSum,normal,Fin.sum_univ_succ]
  ring

theorem regular_derivatives (x : PairAmp) (h : Feasible x) (a b : ℝ)
    (test : ∀ z, a * deriv (fun t => N (lineAt x z t)) 0 +
      b * deriv (fun t => 2 * D (lineAt x z t)) 0 = 0) : a = 0 ∧ b = 0 := by
  apply regular x h a b
  intro i
  specialize test (fun j => if i = j then 1 else 0)
  rw [(derivativeN ..).deriv,(derivativeS ..).deriv] at test
  simpa [dot,Finset.sum_ite_eq] using test

theorem stationarity (x : PairAmp) (a b : ℝ) :
    (∀ z, deriv (fun t => lag a b (lineAt x z t)) 0 = 0) ↔ normal x a b 0 = 0 := by
  constructor
  · intro test
    funext i
    specialize test (fun j => if i = j then 1 else 0)
    rw [(lag_derivative ..).deriv] at test
    simpa [dot,Finset.sum_ite_eq] using test
  · intro eq z
    rw [(lag_derivative ..).deriv,eq]
    simp [dot]

theorem candidate (t : ℝ) (s : t^2 = 1/18) : normal (witness t) (29/18) (-1) 0 = 0 := by
  have u : t^3=t/18 := by linear_combination t*s
  funext i
  fin_cases i <;> simp [normal,witness,degree,haf] <;> linarith only [u]

theorem top_stationary (x : PairAmp) (h : Feasible x) (w : 31/27 ≤ W x)
    (nn : ∀ i, 0 ≤ x i) :
    ∃ p : G, rel x p = witness (Real.sqrt (1/18)) ∧
        ∀ z, deriv (fun t => lag (29/18) (-1) (lineAt (rel x p) z t)) 0 = 0 := by
  obtain ⟨p,hp⟩ := positive_shape x h w nn
  refine ⟨p,hp,(stationarity ..).mpr ?_⟩
  rw [hp]
  exact candidate _ (Real.sq_sqrt (by norm_num))
end PairBox.Free
"""
Path("Differential.lean").write_text(s)
