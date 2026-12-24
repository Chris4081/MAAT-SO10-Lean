import FermionGeometry.KyFan16
import FermionGeometry.Uniform16

/-! The transfer and the new constraints hold with one common test on
    one common 210-coordinate input. Any CE-adapted frame may be used. -/
noncomputable section
namespace Cases16
open Slices16 VDrop16 Purity16 KyFan16 SplitGeom16
set_option maxHeartbeats 5600000

theorem combined (x : Paper16.Input) (unit : ∑ i, ‖x i‖^2 = 1) :
    let X := load x
    ∃ (J : Probe) (D : D4), Norming X J ∧ Adapt16.adapted D (Blocks16.C X) (row X ∅) ∧
      High15.Data (Paper16.mass x 0) (Paper16.mass x 1) (Paper16.mass x 2)
        (Paper16.mass x 3) (Paper16.mass x 4) (Paper16.K x) (Lambda J) (Geom16.M X)
        (r X J) (z X J) (y X) (eta X) ∧
      2-32*Paper16.P₁ x+36*Paper16.P₂ x = (Geom16.M X)^2+(r X J+z X J)^2+(y X)^2 ∧
      High15.SplitTest (Paper16.mass x 1) (Paper16.mass x 3) (Paper16.mass x 4)
        (r X J) (z X J) (y X) (CF16.pp D (Blocks16.C X)) (CF16.mm D (Blocks16.C X)) (u X J D) ∧
      (u X J D)^2 ≤ 4 * CF16.mm D (CF16.jf Fock16.C J (Blocks16.F X)) * CF16.mm D (Blocks16.C X) := by
  let X := load x
  obtain ⟨J,hJ⟩ := exists_test X
  obtain ⟨D,hD⟩ := Adapt16.frame _ (row X ∅) (Blocks16.C_skew X)
  obtain ⟨data,eq⟩ := transfer X (load_grade x) J hJ
  exact ⟨J,D,hJ,hD,data,(Paper16.identity x unit).symm.trans eq,physical X J hJ.1 D hD,
         Adapt16.bound D _ (Blocks16.C_skew X) J (Blocks16.F X)⟩

theorem score15B (x : Paper16.Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : Paper16.P₁ x = 7/54)
    (J : Probe) (hJ : Norming (load x) J) (D : D4)
    (hD : Adapt16.adapted D (Blocks16.C (load x)) (row (load x) ∅))
    (b : Paper16.mass x 1 = 0.1694) (d : Paper16.mass x 3 = 0.1263)
    (e : Paper16.mass x 4 = 0.0982) (hm : Geom16.M (load x) = 0.896)
    (hr : r (load x) J = 0.1507) (hz : z (load x) J = 0.4079)
    (f : CF16.pp D (Blocks16.C (load x)) = 0.2) (g : CF16.mm D (Blocks16.C (load x)) = 0.07145)
    (k : CF16.mm D (CF16.jf Fock16.C J (Blocks16.F (load x))) ≤ 0.559*0.1263) :
    972 * Paper16.P₂ x < 90.947562 := by
  have yb := no15B _ J hJ.1 D hD b d e hr hz f g k
  have s := (Paper16.identity x unit).symm.trans (transfer _ (load_grade x) J hJ).2
  rw [hm,hr,hz,p] at s
  linarith only [s,yb]

end Cases16
