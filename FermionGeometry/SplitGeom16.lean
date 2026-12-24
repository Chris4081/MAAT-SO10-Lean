import FermionGeometry.VDrop16
import FermionGeometry.BE16
import FermionGeometry.Repack16
import FermionGeometry.Adapt16
import FermionGeometry.Split15
noncomputable section
namespace SplitGeom16
open Fock16 Slices16 DeletionFock16 Factor16 VDrop16
set_option maxHeartbeats 5700000
abbrev D4 := CF16.Basis4 Blocks16.U

theorem be_mul (X Z : Slices16.Field) (b e : ℝ)
    (he : row Z ∅ = (e:ℂ) • row X ∅) (hb : ∀ i : Fin 4, row Z {i}ᶜ = (b:ℂ) • row X {i}ᶜ)
    (i : Fin 4) (j : Fin 6) :
    both Z 1 4 (first i) (last j) = (↑(b*e:ℝ):ℂ)*both X 1 4 (first i) (last j) := by
  have eq : (Finset.univ : Face4).erase i = {i}ᶜ := by ext t; simp
  have n : 4-({i}ᶜ:Face4).card=1 := by simp [Finset.card_compl]
  simp only [both_eq,term,BE16.withE,row_put_in,Finset.mem_univ,ite_true,eq,row_block,n,
    hb,Fields16.outer,he,map_smul,LinearMap.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  ring

theorem r_mul (X Z : Slices16.Field) (b e : ℝ)
    (he : row Z ∅ = (e:ℂ) • row X ∅) (hb : ∀ i : Fin 4, row Z {i}ᶜ = (b:ℂ) • row X {i}ᶜ)
    (J : Probe) : r Z J = b*e*r X J := by
  let T (A : Slices16.Field) := ∑ i, ∑ j, J (Blocks16.B i) j * both A 1 4 (first i) (last j)
  have eq : T Z = (↑(b*e:ℝ):ℂ)*T X := by
    unfold T
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [be_mul X Z b e he hb]
    ring
  change (T Z).re = b*e*(T X).re
  rw [eq,Complex.re_ofReal_mul]

def u (X : Slices16.Field) (J : Probe) (D : D4) :=
  CFFock16.z Blocks16.B J (Blocks16.F X) (Adapt16.Cm D (Blocks16.C X))

theorem physical (X : Slices16.Field) (J : Probe) (hJ : CF16.mass Blocks16.B J = 1)
    (D : D4) (hD : Adapt16.adapted D (Blocks16.C X) (row X ∅)) :
    High15.SplitTest (mass first X 1) (mass first X 3) (mass first X 4)
      (r X J) (z X J) (y X) (CF16.pp D (Blocks16.C X)) (CF16.mm D (Blocks16.C X)) (u X J D) := by
  intro b P M e pe
  have hc := Blocks16.C_skew X
  obtain ⟨Z,hC,hF,hE,hB,mb,me,del⟩ :=
    Repack16.repack X _ b e (Adapt16.skew_scaled D _ hc P M)
  have t := VTest16.cap J hJ (fun i j => coeff Z (first i) (last j))
  rw [ZRows16.projection,ZRows16.physical] at t
  change (r Z J + z Z J)^2 ≤ vn Z at t
  have zz : z Z J = P*z X J-(P-M)*u X J D := by
    unfold z
    rw [hC,hF,Adapt16.z_scaled]
    rfl
  have yy : yn Z = (y X)^2 := by
    rw [YRows16.physical,hC,hF,hE,CFFock16.y,Adapt16.ce_scaled D _ _ hc hD P M e pe]
    rfl
  rw [r_mul X Z b e hE hB,zz,← add_sub_assoc] at t
  rw [yy,mb,me,Blocks16.mass_C Z,hC,Adapt16.mass D _ hc P M,Blocks16.mass_F Z,hF,
      ← Blocks16.mass_F X] at del
  refine (add_le_add t le_rfl).trans (del.trans_eq ?_)
  ring

theorem no15B (X : Slices16.Field) (J : Probe) (hJ : CF16.mass Blocks16.B J = 1)
    (D : D4) (hD : Adapt16.adapted D (Blocks16.C X) (row X ∅))
    (b : mass first X 1 = 0.1694) (d : mass first X 3 = 0.1263)
    (e : mass first X 4 = 0.0982) (hr : r X J = 0.1507) (hz : z X J = 0.4079)
    (f : CF16.pp D (Blocks16.C X) = 0.2) (g : CF16.mm D (Blocks16.C X) = 0.07145)
    (k : CF16.mm D (CF16.jf Fock16.C J (Blocks16.F X)) ≤ 0.559*0.1263) :
    (y X)^2 < 0.3247^2 := by
  have s := physical X J hJ D hD
  rw [b,d,e,hr,hz,f,g] at s
  apply High15.split_y s
  have a := Adapt16.bound D _ (Blocks16.C_skew X) J (Blocks16.F X)
  rw [g] at a
  unfold u
  linarith only [a,k]

end SplitGeom16
