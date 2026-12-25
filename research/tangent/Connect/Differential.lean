import Connect.Quartic
noncomputable section
namespace Connect
open FieldHessian Paper16 Purity16 Orbit89 Fock16 DeletionFock16
open FourCut (occupation spent)
open scoped Topology
set_option maxHeartbeats 5900000

theorem poly_at {f : ℝ → ℝ} {a l q c e : ℝ}
    (p : ∀ t : ℝ, f t = a+t*l+t^2*q+t^3*c+t^4*e) (r : ℝ) :
    HasDerivAt f (l+2*r*q+3*r^2*c+4*r^3*e) r := by
  rw [funext p]
  have h := hasDerivAt_id' r
  convert (((((h.mul_const l).const_add a).add ((h.pow 2).mul_const q)).add
    ((h.pow 3).mul_const c)).add ((h.pow 4).mul_const e)) using 1
  norm_num [Pi.pow_def]

theorem poly_deriv {f : ℝ → ℝ} {a l q c e : ℝ}
    (p : ∀ t : ℝ, f t = a+t*l+t^2*q+t^3*c+t^4*e) :
    HasDerivAt f l 0 ∧ HasDerivAt (deriv f) (2*q) 0 := by
  refine ⟨by simpa using poly_at p 0,?_⟩
  have eq := funext (fun t => (poly_at p t).deriv)
  rw [eq]
  have h := hasDerivAt_id' (0:ℝ)
  convert ((((h.const_mul 2).mul_const q).const_add l).add
    (((h.pow 2).const_mul 3).mul_const c)).add (((h.pow 3).const_mul 4).mul_const e) using 1
  norm_num [Pi.pow_def]

theorem q_diff {f : ℝ → ℝ} {a e : ℝ} (p : Quart f a e) : DifferentiableAt ℝ f 0 := by
  obtain ⟨_,_,_,q⟩ := p
  exact (poly_at q 0).differentiableAt

theorem min_deriv {f : ℝ → ℝ} {l : ℝ} (w : ∀ r, 0 ≤ f r) (v : f 0 = 0)
    (df : HasDerivAt f l 0) : l = 0 := by
  have m : IsLocalMin f 0 := Filter.Eventually.of_forall fun r => v.trans_le (w r)
  exact m.hasDerivAt_eq_zero df

theorem n_diff (x h : Input) : DifferentiableAt ℝ (fun t => N (line x h t)) 0 := by
  rw [funext (n_line x h)]
  fun_prop

theorem mass_diff (x h : Input) (k : ℕ) :
    DifferentiableAt ℝ (fun t => DeletionFock16.mass first (load (line x h t)) k) 0 := by
  unfold DeletionFock16.mass
  apply DifferentiableAt.fun_sum
  intro s _
  by_cases e : miss first s = k
  · simp only [e,if_true,load,PiLp.toLp_apply]
    by_cases u : s.card = 4
    · simp only [u,dif_pos]
      simpa only [line, mul_zero,add_zero] using
        (q_diff (q_norm (x (numbering.symm ⟨s,u⟩)) (h (numbering.symm ⟨s,u⟩)) 0))
    · simp [u]
  · simp [e]

def occ4 (x : Input) := occupation (load x)
def sector (k : ℕ) (x : Input) := DeletionFock16.mass first (load x) k

theorem occ_id (x : Input) :
    occ4 x = 4*N x - (sector 1 x + 2*sector 2 x + 3*sector 3 x + 4*sector 4 x) := by
  have u := spent (load x)
  rw [load_norm] at u
  unfold occ4 sector N
  linarith only [u]

theorem occ_diff (x h : Input) : DifferentiableAt ℝ (fun t => occ4 (line x h t)) 0 := by
  simp_rw [occ_id]
  have dn := n_diff x h
  have dm (k : ℕ) : DifferentiableAt ℝ (fun t => sector k (line x h t)) 0 := mass_diff x h k
  exact (dn.const_mul 4).sub ((((dm 1).add ((dm 2).const_mul 2)).add
    ((dm 3).const_mul 3)).add ((dm 4).const_mul 4))

theorem origin (x h : Input) : line x h 0 = x := by ext i; simp [line]

theorem vanishing (h : Input) (k : ℕ) (z : sector k starState = 0) :
    HasDerivAt (fun t => sector k (line starState h t)) 0 0 := by
  have e : DifferentiableAt ℝ (fun t => sector k (line starState h t)) 0 := mass_diff _ _ _
  have f := e.hasDerivAt
  have m := min_deriv (fun t => FourCut.nonneg (load (line starState h t)) k)
     (by rw [origin];exact z) f
  change deriv (fun t => sector k (line starState h t)) 0 = 0 at m
  rw [m] at f
  exact f
end Connect
#check Connect.poly_at
#print axioms Connect.poly_at
#check Connect.poly_deriv
#print axioms Connect.poly_deriv
#check Connect.q_diff
#print axioms Connect.q_diff
#check Connect.min_deriv
#print axioms Connect.min_deriv
#check Connect.n_diff
#print axioms Connect.n_diff
#check Connect.mass_diff
#print axioms Connect.mass_diff
#check Connect.occ_id
#print axioms Connect.occ_id
#check Connect.occ_diff
#print axioms Connect.occ_diff
#check Connect.origin
#print axioms Connect.origin
#check Connect.vanishing
#print axioms Connect.vanishing
