import Mathlib.Tactic
/- Scalar part only. The geometric inputs (including the principal-angle inequality)
   are established analytically in Bericht.md. -/
namespace MAAT.Orbit
set_option maxHeartbeats 1000000

def oddF (x y : ℝ) : ℝ := 6*(x+y)-8*x*y

lemma box (x y : ℝ) (hx : 0 ≤ x) (ix : x ≤ 1) (hy : 0 ≤ y) (iy : y ≤ 1) :
    oddF x y ≤ 6 := by
  unfold oddF
  linarith only [mul_nonneg (sub_nonneg.mpr ix) (sub_nonneg.mpr iy),mul_nonneg hx hy]

lemma small {u v s : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : u+v ≤ s) (hs : s ≤ 1) :
    oddF (u*(2-u)) (v*(2-v)) ≤ 12*s-6*s^2 := by
  have p := mul_nonneg hu hv
  have r : 0 ≤ (2-u)*(2-v)-2 := by linarith only [ht,hs,p]
  have k := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 2-s-(u+v) by linarith only [ht,hs])
  unfold oddF
  linarith only [mul_nonneg p r,p,k]

structure Data (s u v h c o δ : ℝ) : Prop where
  slo : 0 ≤ s
  shi : s ≤ 4
  ulo : 0 ≤ u
  uhi : u ≤ 1
  vlo : 0 ≤ v
  vhi : v ≤ 1
  angles : u+v ≤ s
  hnear : h ≤ s
  hfar : h ≤ 4-s
  hmax : h ≤ 1
  cnear : c ≤ 2*s
  cfar : c ≤ 2*(4-s)
  cmax : c ≤ 1
  mass : 18*o = oddF (u*(2-u)) (v*(2-v)) + 4*h+4*c
  defeq : δ = 4*s/9

theorem sharp {s u v h c o δ : ℝ} (a : Data s u v h c o δ) :
    o ≤ 7/9 ∧ o/3 + 135/256*δ^2 ≤ δ ∧ (s ≤ 1 → o/3+9/16*δ^2 ≤ δ) := by
  have land {x : ℝ} (p : 0 ≤ x) (q : x ≤ 1) : 0 ≤ x*(2-x) ∧ x*(2-x) ≤ 1 :=
    ⟨mul_nonneg p (by linarith only [q]),by linarith only [sq_nonneg (1-x)]⟩
  have b := box _ _ (land a.ulo a.uhi).1 (land a.ulo a.uhi).2
    (land a.vlo a.vhi).1 (land a.vlo a.vhi).2
  have mx : o ≤ 7/9 := by linarith only [b,a.hmax,a.cmax,a.mass]
  have near (p : s ≤ 1) : o/3 + 9/16*δ^2 ≤ δ := by
    rw [a.defeq]
    linarith only [small a.ulo a.vlo a.angles p, a.mass,a.hnear,a.cnear]
  refine ⟨mx,?_,near⟩
  by_cases k : s ≤ 1
  · linarith only [near k,sq_nonneg δ]
  rw [a.defeq]
  by_cases l : s ≤ 3
  · linarith only [mx,le_of_not_ge k,l,mul_nonneg (sub_nonneg.mpr (le_of_not_ge k))
       (sub_nonneg.mpr l)]
  · linarith only [b,a.hfar,a.cfar,a.mass,a.shi,
       mul_nonneg (sub_nonneg.mpr (le_of_not_ge l)) (sub_nonneg.mpr a.shi)]

theorem cloud {s u v h c o δ : ℝ} (a : Data s u v h c o δ) :
    o/3+15/64*δ^2 ≤ δ := by
  linarith only [(sharp a).2.1,sq_nonneg δ]

/-- At the coordinate cut {5,6,7,9}, with one-based blade labels. -/
theorem corner : Data 4 0 1 0 0 (1/3) (16/9) ∧
    (1:ℝ)/3/3+135/256*(16/9)^2=16/9 := by
  constructor
  · constructor <;> norm_num [oddF]
  · norm_num

theorem obstruction (k : ℝ) (h : (1:ℝ)/3/3+k*(16/9)^2 ≤ 16/9) : k ≤ 135/256 := by
  linarith only [h]

/-- Along opposite rotations use x = sin²(theta). -/
theorem slope (a : ℝ) (p : 1/3 < a) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ 8*x/9 < a*(8*x*(1-x)/3) := by
  have ha : 0 < a := by linarith
  let x := (3*a-1)/(6*a)
  have hx : 0 < x := div_pos (by linarith) (by linarith)
  have tx : x < 1 := (div_lt_iff₀ (by linarith : 0 < 6*a)).mpr (by linarith)
  have ex : x*(6*a)=3*a-1 := div_mul_cancel₀ _ (by linarith)
  have diff : 0 < 3*a*(1-x)-1 := by linarith only [ex,p]
  exact ⟨x,hx,tx,by linarith only [mul_pos hx diff]⟩
end MAAT.Orbit
#print axioms MAAT.Orbit.sharp
#print axioms MAAT.Orbit.cloud
#print axioms MAAT.Orbit.corner
#print axioms MAAT.Orbit.obstruction
#print axioms MAAT.Orbit.slope
