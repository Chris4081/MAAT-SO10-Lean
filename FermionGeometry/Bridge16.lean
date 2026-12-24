import FermionGeometry.BF16
import FermionGeometry.VDrop16
import FermionGeometry.Load16
import FermionGeometry.Box15
noncomputable section
namespace Geom16
open Fields16 Fock16 DeletionFock16 VDrop16 Purity16
set_option maxHeartbeats 6200000

abbrev blocks (X : X10) (k : ℕ) := mass first X k
abbrev K (X : X10) := BF16.projected X
abbrev M (X : X10) := ‖TopMap16.top X‖
abbrev W (X : X10) := mn X+vn X+yn X

theorem K_nonneg (X : X10) : 0 ≤ K X := div_nonneg (norm_nonneg _) (norm_nonneg _)

-- No mass, purity, projection or spectral assumption. All auxiliary variables
-- are obtained from the same degree-four vector and the same norming test.
theorem transfer (X : X10) (hx : grade 4 X) :
    ∃ (J : Probe) (D : CF16.Basis4 Inn),
      CF16.mass basis J = 1 ∧
      High15.Data (blocks X 0) (blocks X 1) (blocks X 2) (blocks X 3) (blocks X 4)
        (K X) (CF16.top D J) (M X) (r X J) (z X J) (y X) (eta X) ∧
      W X = (M X)^2+(r X J+z X J)^2+(y X)^2 := by
  obtain ⟨J,hJ,hv,hy,yn'⟩ := packet X
  obtain ⟨D,lo,hi,spec⟩ := Holes16.frame basis J hJ
  have b := BF16.estimate hx J D hJ (by linarith only [lo]) spec
  rw [← BE16.physical hx J] at b
  refine ⟨J,D,hJ,?_,?_⟩
  · exact ⟨(sq_nonneg _).trans_eq (block_mass X 0), (sq_nonneg _).trans_eq (block_mass X 3),
      norm_nonneg _,yn',lo,hi,b,mixed X J hJ D,del X J hJ⟩
  · rw [W,← TopMap16.top_norm,hv,hy]

theorem envelope (X : X10) (hx : grade 4 X) :
    ∃ L : ℝ, 0.5 ≤ L ∧ L ≤ 1 ∧
      W X ≤ High15.bound (blocks X 0) (blocks X 1) (blocks X 2)
        (blocks X 3) (blocks X 4) (K X) L := by
  obtain ⟨J,D,_,data,eq⟩ := transfer X hx
  exact ⟨CF16.top D J, data.lo, data.hi, eq.le.trans (High15.master data)⟩

theorem score_eq (X : X10) (hx : grade 4 X) (unit : ‖X‖^2 = 1)
    (p : p₁ (tensor X) = 7/54) :
    972*p₂ (tensor X) = 58+27*W X := by
  rw [fock_score X hx unit p,split_total]

theorem at_center (X : X10) (hx : grade 4 X) (unit : ‖X‖^2 = 1)
    (p : p₁ (tensor X) = 7/54)
    (a : blocks X 0 = 0.33465) (b : blocks X 1 = 0.1694)
    (c : blocks X 2 = 0.27145) (d : blocks X 3 = 0.1263) (e : blocks X 4 = 0.0982) :
    (K X ≤ blocks X 2 → 972*p₂ (tensor X) ≤ 90.982606) ∧
    (91 ≤ 972*p₂ (tensor X) → 1.00132*blocks X 2 < K X) := by
  obtain ⟨J,D,_,data,eq⟩ := transfer X hx
  have s := score_eq X hx unit p
  rw [eq] at s
  rw [a,b,c,d,e] at data
  rw [c]
  exact ⟨High15.fixed data s (K_nonneg X),High15.forced data s (K_nonneg X)⟩

theorem neighborhood (X : X10) (hx : grade 4 X) (unit : ‖X‖^2 = 1)
    (p : p₁ (tensor X) = 7/54)
    (a : blocks X 0 ≤ 0.33469) (b : blocks X 1 ≤ 0.16944)
    (c : blocks X 2 ≤ 0.27149) (d : blocks X 3 ≤ 0.12634) (e : blocks X 4 ≤ 0.09824)
    (proj : K X ≤ blocks X 2) : 972*p₂ (tensor X) ≤ 90.99914 := by
  obtain ⟨J,D,_,data,eq⟩ := transfer X hx
  have s := score_eq X hx unit p
  rw [eq] at s
  exact High15.box data s (mass_total unit) a b c d e (K_nonneg X) proj

end Geom16
