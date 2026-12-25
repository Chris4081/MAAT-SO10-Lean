import Attack90.Boxes
import Attack90.Strict
import Proj90.High
import Spec90.Window

/-! The exact open target. Preserve the same sorted natural frame, including
the middle output. All restrictions are proved from the original input. -/
noncomputable section
namespace Attack90
open Fock16 FourCut Purity16 Paper16 Attack91
open CPair (occ wt coeff Diagonal)
set_option maxHeartbeats 6800000

def survives (L S v : ℝ) : Prop :=
  (2.59 ≤ L → S ≤ 0.175 → 0.08 < v) ∧
  (2.6 ≤ L → S ≤ 0.19 → 0.11 < v) ∧
  (2.605 ≤ L → S ≤ 0.2 → 0.12 < v) ∧
  (2.61 ≤ L → S ≤ 0.21 → 0.128 < v) ∧
  (2.615 ≤ L → S ≤ 0.22 → 0.13 < v) ∧
  (2.62 ≤ L → S ≤ 0.2281 → 0.148 < v) ∧
  (2.624 ≤ L → S ≤ 0.245 → 0.14 < v) ∧
  (2.6 ≤ L → S ≤ 0.195 → 0.09 < v) ∧
  (2.62 ≤ L → S ≤ 0.24 → 0.122 < v)
theorem gate (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (hw : 32/27 ≤ wt (coeff x)) : survives (occupation x) (tail x) (Vout x) := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · intro lo bot
    exact lt_of_not_ge fun mid => (not_lt.mpr hw)
      (box x hx unit 2.59 0.175 0.08 0.7254 0.8517 1.3505 1.56198 0.23044
        (by norm_num [valid,Proj91.top,Proj91.tangent]) lo bot mid)
  · intro lo bot
    exact lt_of_not_ge fun mid => (not_lt.mpr hw)
      (box x hx unit 2.6 0.19 0.11 0.6885 0.8298 1.3909 1.59282 0.24125
        (by norm_num [valid,Proj91.top,Proj91.tangent]) lo bot mid)
  · intro lo bot
    exact lt_of_not_ge fun mid => (not_lt.mpr hw)
      (box x hx unit 2.605 0.2 0.12 0.6642 0.815 1.4168 1.61113 0.24761
        (by norm_num [valid,Proj91.top,Proj91.tangent]) lo bot mid)
  · intro lo bot
    exact lt_of_not_ge fun mid => (not_lt.mpr hw)
      (box x hx unit 2.61 0.21 0.128 0.6402 0.8001 1.442 1.62781 0.25337
        (by norm_num [valid,Proj91.top,Proj91.tangent]) lo bot mid)
  · intro lo bot
    exact lt_of_not_ge fun mid => (not_lt.mpr hw)
      (box x hx unit 2.615 0.22 0.13 0.6172 0.7856 1.4657 1.64257 0.25844
        (by norm_num [valid,Proj91.top,Proj91.tangent]) lo bot mid)
  · intro lo bot
    exact lt_of_not_ge fun mid => (not_lt.mpr hw)
      (box x hx unit 2.62 0.2281 0.148 0.5965 0.7723 1.4868 1.65482 0.26263
        (by norm_num [valid,Proj91.top,Proj91.tangent]) lo bot mid)
  · intro lo bot
    exact lt_of_not_ge fun mid => (not_lt.mpr hw)
      (box x hx unit 2.624 0.245 0.14 0.5584 0.7473 1.5247 1.67496 0.26948
        (by norm_num [valid,Proj91.top,Proj91.tangent]) lo bot mid)
  · intro lo bot
    exact lt_of_not_ge fun mid => (not_lt.mpr hw)
      (box x hx unit 2.6 0.195 0.09 0.678 0.8234 1.4021 1.6009 0.24406
        (by norm_num [valid,Proj91.top,Proj91.tangent]) lo bot mid)
  · intro lo bot
    exact lt_of_not_ge fun mid => (not_lt.mpr hw)
      (box x hx unit 2.62 0.24 0.122 0.5715 0.756 1.5118 1.66839 0.26725
        (by norm_num [valid,Proj91.top,Proj91.tangent]) lo bot mid)

def zone (y : Space) : Prop :=
  2.481 ≤ occupation y ∧ occupation y < 2.626 ∧
  3.1 ≤ occupation y + 0.44*(occ y 0+occ y 1) ∧
  1.15*occ y 0 - 0.61 < tail y ∧
  (∀ i, 0.08098 ≤ occ y i ∧ occ y i ≤ 0.74163) ∧
  survives (occupation y) (tail y) (Vout y)

theorem reduce90 (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (h : 90 ≤ 972*P₂ x) :
    ∃ U : Orbit16.Matrix10, Unitary16.Unitary U ∧
    let y := load (Cut16.move U x)
    grade 4 y ∧ ‖y‖^2=1 ∧ occ y = spectrum x ∧ Antitone (occ y) ∧
      (∑ i, occ y i) = 4 ∧ (∑ i, occ y i^2) = 56/27 ∧ Diagonal y ∧
      wt (coeff y) = Geom16.W (load x) ∧
      32/27 ≤ wt (coeff y) ∧ wt (coeff y) < 109/90 ∧ zone y := by
  obtain ⟨U,hu,hx,n,e,o,tr,s,w,diag,_⟩ := frame x unit
  let y := load (Cut16.move U x)
  have st : ∑ i, occ y i^2 = 56/27 := by rw [s,p];norm_num
  have hw : 32/27 ≤ wt (coeff y) := by rw [w];linarith only [h,score x unit p]
  obtain ⟨lo,mix⟩ := Spec90.window y hx n o tr st diag hw
  have hi : occupation y < 2.626 :=
    lt_of_not_ge fun b => (not_lt.mpr hw) (Proj90.high90 y hx n b)
  have up := fun i => Spec90.ceiling y hx n tr st i hw
  have bot := fun i => Spec90.A.floor y hx n tr st i hw
  have tt := New90.oblique90 y hx n (by linarith only [hw]) (by linarith only [up 0])
    (by linarith only [bot 8,bot 9])
  exact ⟨U,hu,hx,n,e,o,tr,st,diag,w,hw,natural907 y hx n o tr st diag,
    lo,hi,mix,tt,fun i => ⟨bot i,up i⟩,gate y hx n hw⟩

end Attack90
#print axioms Attack90.gate
#print axioms Attack90.reduce90
