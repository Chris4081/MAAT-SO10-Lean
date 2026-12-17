import MAATSO10.Orbit
noncomputable section
namespace MAAT

abbrev Poly := MvPolynomial Blade ℝ
def DegreeLE (n : ℕ) (f : Four → ℝ) : Prop :=
  ∃ p : Poly, p.totalDegree ≤ n ∧ ∀ x, MvPolynomial.eval x p = f x

namespace DegreeLE
variable {n m : ℕ} {f g : Four → ℝ}

theorem mono (hf : DegreeLE n f) (hn : n ≤ m) : DegreeLE m f := by
  obtain ⟨p,h,hp⟩ := hf; exact ⟨p,h.trans hn,hp⟩
theorem const (a : ℝ) (n : ℕ) : DegreeLE n (fun _ => a) :=
  ⟨MvPolynomial.C a,by simp,fun _ => MvPolynomial.eval_C _⟩
theorem add (hf : DegreeLE n f) (hg : DegreeLE n g) :
    DegreeLE n (fun x => f x + g x) := by
  obtain ⟨p,hp,pv⟩ := hf
  obtain ⟨q,hq,qv⟩ := hg
  exact ⟨p+q,(MvPolynomial.totalDegree_add _ _).trans (max_le hp hq),fun x => by
    rw [map_add,pv,qv]⟩
theorem mul (hf : DegreeLE n f) (hg : DegreeLE m g) :
    DegreeLE (n+m) (fun x => f x * g x) := by
  obtain ⟨p,hp,pv⟩ := hf
  obtain ⟨q,hq,qv⟩ := hg
  exact ⟨p*q,(MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hp hq),fun x => by
    rw [map_mul,pv,qv]⟩
theorem scale (a : ℝ) (hf : DegreeLE n f) : DegreeLE n (fun x => a * f x) := by
  simpa only [zero_add] using (const a 0).mul hf
theorem div (hf : DegreeLE n f) (a : ℝ) : DegreeLE n (fun x => f x / a) := by
  simpa only [div_eq_mul_inv] using hf.mul (const a⁻¹ 0)
theorem sub (hf : DegreeLE n f) (hg : DegreeLE n g) :
    DegreeLE n (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (scale (-1) hg)
theorem sq (hf : DegreeLE n f) : DegreeLE (n+n) (fun x => f x ^ 2) := by
  simpa only [pow_two] using hf.mul hf
theorem sum {ι : Type} [Fintype ι] {F : ι → Four → ℝ} (hF : ∀ i, DegreeLE n (F i)) :
    DegreeLE n (fun x => ∑ i, F i x) := by
  unfold DegreeLE at hF
  choose p hp he using hF
  refine ⟨∑ i, p i,MvPolynomial.totalDegree_finsetSum_le (fun i _ => hp i),?_⟩
  intro x
  simp only [map_sum,he]

theorem entry (i j : PairIx) : DegreeLE 1 (fun x => Q x i j) := by
  unfold Q e pick
  apply scale
  split
  · exact ⟨MvPolynomial.X _,(MvPolynomial.totalDegree_X _).le,fun _ => MvPolynomial.eval_X _⟩
  · exact const 0 1

theorem gramQ (i j : PairIx) : DegreeLE 2 (fun x => gram (Q x) i j) :=
  sum fun k => (entry i k).mul (entry j k)

theorem norm : DegreeLE 2 N := (sum fun i => sum fun j => (entry i j).sq).div _
theorem cube : DegreeLE 3 C :=
  (sum fun i => sum fun j => (gramQ i j).mul (entry i j)).div _
theorem quartic : DegreeLE 4 P :=
  (scale 6 norm.sq).sub ((sum fun i => sum fun j => (gramQ i j).sq).div _)
theorem potential (v a b l : ℝ) : DegreeLE 4 (V v a b l) :=
  ((scale l (norm.sub (const (v^2) 2)).sq).add (scale a quartic)).add
    (scale (b*v) (cube.mono (by decide)))
theorem stabilizer (v a b l K : ℝ) : DegreeLE 6 (Vhat v a b l K) :=
  ((potential v a b l).mono (by decide)).add (scale (K/v^2) cube.sq)
end DegreeLE

open Polynomial

def ray (p : Poly) (x : Four) : Polynomial ℝ :=
  ∑ d ∈ p.support, Polynomial.C (MvPolynomial.coeff d p * ∏ i ∈ d.support, x i ^ d i) *
    Polynomial.X ^ (d.sum fun _ e => e)

theorem ray_eval (p : Poly) (x : Four) (t : ℝ) :
    (ray p x).eval t = MvPolynomial.eval (t • x) p := by
  rw [ray,Polynomial.eval_finset_sum,MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [eval_mul,eval_C,eval_pow,eval_X,Pi.smul_apply,smul_eq_mul,
    mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finsupp.sum]
  ring

theorem ray_degree (p : Poly) (x : Four) : (ray p x).natDegree ≤ p.totalDegree := by
  apply natDegree_sum_le_of_forall_le
  intro d hd
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact MvPolynomial.le_totalDegree hd

theorem sextic_exact {v a b l K : ℝ} (hv : 0 < v) (hk : 0 < K) :
    DegreeLE 6 (Vhat v a b l K) ∧ ¬ DegreeLE 5 (Vhat v a b l K) := by
  refine ⟨DegreeLE.stabilizer _ _ _ _ _,?_⟩
  rintro ⟨p,hp,ep⟩
  obtain ⟨q,hq,eq⟩ := DegreeLE.potential v a b l
  let c := K/v^2 * (C phi)^2
  have hc : 0 < c := by unfold c; rw [phi_data.2.1]; positivity
  have he : ray p phi = ray q phi + Polynomial.C c * Polynomial.X^6 := by
    apply Polynomial.funext
    intro t
    rw [eval_add,ray_eval,ray_eval,ep,eq,Vhat,C_scale,eval_mul,eval_C,eval_pow,eval_X]
    unfold c; ring
  have hz := natDegree_le_iff_coeff_eq_zero.mp ((ray_degree p phi).trans hp) 6 (by decide)
  rw [he,coeff_add,natDegree_le_iff_coeff_eq_zero.mp ((ray_degree q phi).trans hq) 6
      (by decide),coeff_C_mul,coeff_X_pow] at hz
  simp only [if_true,mul_one,zero_add] at hz
  exact hc.ne' hz
end MAAT
