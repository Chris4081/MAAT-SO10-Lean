import Envelope
noncomputable section
namespace Columns
set_option maxHeartbeats 4200000
def g (L s : ℝ) := L+(s+Real.sqrt (s*(s+4*L)))/2
theorem root (L s : ℝ) (hl : 0 ≤ L) (hs : 0 ≤ s) :
    L+s ≤ g L s ∧ (g L s-L)^2=s*g L s := by
  have a := Real.sq_sqrt (show 0 ≤ s*(s+4*L) by positivity)
  have b := Real.sqrt_nonneg (s*(s+4*L))
  unfold g
  constructor
  · nlinarith
  · linarith only [a]

theorem triple (L s x y u v : ℝ) (hl : 0 ≤ L) (hs : 0 ≤ s)
    (hu : u^2=s) (hv : v^2=L) :
    L*x^2+(u*x+v*y)^2 ≤ g L s*(x^2+y^2) := by
  obtain ⟨le,eq⟩ := root L s hl hs
  have hh : (u*v)^2 ≤ (g L s-L-s)*(g L s-L) := by
    rw [mul_pow,hu,hv]; linarith only [eq]
  have z := VB.quad _ _ _ x y (by linarith) (by linarith) hh
  linarith only [z,congrArg (fun t => t*x^2) hu,congrArg (fun t => t*y^2) hv]

-- Eliminate s,t without sampling the spectrum.
theorem det (L s t M l : ℝ) (hl : 0 < L) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (sum : L+s+t=1) (hcap : l^2+(3*M/4+1/3)^2 ≤ M^2) :
    l^2 ≤ (M-g L s)*(M-g L t) := by
  obtain ⟨ha,eq⟩ := root L s hl.le hs
  obtain ⟨hb,fq⟩ := root L t hl.le ht
  set A := g L s
  set B := g L t
  have ap : 0 < A := by linarith
  have bp : 0 < B := by linarith
  have key : (A+B)*(A*B+L^2)=(1+3*L)*(A*B) := by
    linarith only [congrArg (fun x => x*B) eq,congrArg (fun x => x*A) fq,
      congrArg (fun x => x*A*B) sum]
  -- D=M^2-l^2. The residual is (AB-L*T)^2+AB*((T+L)^2-M*(1+3L)).
  let T := 3*M/4+1/3
  have aux : M*(1+3*L) ≤ (T+L)^2 := by
    unfold T
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<1 by norm_num)
    linarith only [sq_nonneg (L-(3*M/4-1/3))]
  have slack : l^2+T^2 ≤ M^2 := hcap
  have den : 0 < A*B+L^2 := by positivity
  apply le_of_mul_le_mul_right _ den
  linarith only [congrArg (fun x => M*x) key,mul_le_mul_of_nonneg_right slack den.le,
    mul_le_mul_of_nonneg_left aux (mul_pos ap bp).le,sq_nonneg (A*B-L*T)]

theorem mid (L s t M l P Q i f : ℝ) (hl : 0 < L) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (sum : L+s+t=1) (hm : 4/3 ≤ M) (gl : 0 ≤ l)
    (hcap : l^2+(3*M/4+1/3)^2 ≤ M^2) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (prod : i ≤ g L s*P+g L t*Q) (pair : f ≤ P+Q)
    (str : Q ≤ P → f^2 ≤ 4*P*Q) (ord : t ≤ s) :
    i+l*f ≤ M*(P+Q) := by
  have ma : g L s ≤ M := by
    have e := (root L s hl.le hs).2
    have z := (root L s hl.le hs).1
    have b : s ≤ 1-L := by linarith
    have w := mul_le_mul_of_nonneg_right b (show 0 ≤ g L s by linarith)
    by_contra! h
    linarith only [e,w,hm,h,sq_nonneg (g L s-(1+L)/2),sq_nonneg (L-1/3),
      mul_nonneg (show 0 ≤ g L s-4/3 by linarith) (show 0 ≤ 1-L by linarith),
      sq_nonneg (g L s-4/3),sq_nonneg (L-2/3)]
  have ba : g L t ≤ g L s := by
    have z := Real.sqrt_le_sqrt (mul_le_mul ord (show t+4*L ≤ s+4*L by linarith)
      (by linarith) hs)
    unfold g
    linarith
  have mb := ba.trans ma
  have h := det L s t M l hl hs ht sum hcap
  rcases le_total Q P with q|p
  · have nn := add_nonneg (mul_nonneg (sub_nonneg.mpr ma) hp) (mul_nonneg (sub_nonneg.mpr mb) hq)
    have hh : l*f ≤ (M-g L s)*P+(M-g L t)*Q := by
      apply le_of_sq_le_sq _ nn
      linarith only [sq_nonneg ((M-g L s)*P-(M-g L t)*Q),
        mul_le_mul_of_nonneg_left (str q) (sq_nonneg l),
        mul_le_mul_of_nonneg_right h (mul_nonneg hp hq)]
    linarith only [hh,prod]
  · have u := VB.quad _ _ l 1 1 (sub_nonneg.mpr ma) (sub_nonneg.mpr mb) h
    linarith only [prod,mul_le_mul_of_nonneg_left pair gl,
      mul_nonneg (sub_nonneg.mpr ba) (sub_nonneg.mpr p),
      mul_le_mul_of_nonneg_right u (add_nonneg hp hq)]
#print axioms root
#print axioms triple
#print axioms det
#print axioms mid
end Columns
