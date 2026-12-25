import Connect.Margin

/- Distance and ledger use representatives of the SAME input. These
   representatives need not coincide. The mismatch is kept explicit. -/
noncomputable section
namespace Connect
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89
set_option maxHeartbeats 6100000

def gapSq (x : Input) (U : Matrix10) := ∑ i, ‖Cut16.move U x i - starState i‖^2
def Nearest (x : Input) (U : Matrix10) : Prop :=
  Unitary16.Unitary U ∧ ∀ V, Unitary16.Unitary V → gapSq x U ≤ gapSq x V

theorem nearest_exists (x : Input) : ∃ U, Nearest x U := closest x

theorem nearest_zero (x : Input) (U : Matrix10) (hu : Nearest x U) :
    gapSq x U = 0 ↔ Hits x := by
  constructor
  · intro z
    refine ⟨U,hu.1,funext fun i => ?_⟩
    have le := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun i => ‖Cut16.move U x i - starState i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    change _ ≤ gapSq x U at le
    simpa [sub_eq_zero] using le.trans_eq z
  · rintro ⟨V,hv,e⟩
    have f := hu.2 V hv
    unfold gapSq at *
    rw [e] at f
    exact le_antisymm (by simpa using f) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem chord_frame (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (U : Matrix10) (hu : Nearest x U) (off : ¬ Hits x) :
    ∃ (d : ℝ) (u : Input), 0 < d ∧ d^2 = gapSq x U ∧ N u = 1 ∧ Normal u ∧
      (∑ i, inner ℝ (starState i) (u i)) = -d/2 ∧
      Cut16.move U x = line starState u d ∧ N (line starState u d) = 1 ∧
      level (line starState u d) = 0 ∧ energy (line starState u d) = (972*P₂ x-89)/3 := by
  have m : N (Cut16.move U x) = 1 := (Cut16.norm_preserved U hu.1 x).trans n
  obtain ⟨d,u,hd,b,t,e,r,g⟩ := normalizedChord _ (Cut16.move U x) star_values.1 m
    (fun h => off ⟨U,hu.1,h⟩)
  obtain ⟨p1,p2⟩ := Cut16.unchanged U hu.1 x
  obtain ⟨f,s⟩ := fixed_energy _ m (p1.trans p)
  rw [p2] at f
  refine ⟨d,u,hd,b,t,fun A ha => g _ (stationary x U hu.1 hu.2 A ha),r,e,?_⟩
  rw [← e]
  exact ⟨m,s,f⟩

theorem joined (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (U : Matrix10) (hu : Nearest x U) :
    gapSq x U ≤ 150*budget x ∧
    ∃ V : Matrix10, Unitary16.Unitary V ∧
      let y := load (Cut16.move V x)
      CPair.Diagonal y ∧ CPair.occ y = Attack91.spectrum x ∧
      972*P₂ x-89 = 27*(required y-totalCost y) ∧
      gapSq x U ≤ 4200*distanceSq x + 4050*(totalCost y-required y) := by
  obtain ⟨A,ha,s⟩ := Better.global150 x n p
  have h : gapSq x U ≤ 150*budget x := (hu.2 A ha).trans s
  obtain ⟨V,hv,e,g,_,_,_,l⟩ := ledger_frame x n p
  refine ⟨h,V,hv,e,g,l,?_⟩
  unfold budget at h
  linarith only [h,l]

theorem signed_ledger (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (U : Matrix10) (hu : Nearest x U) (off : ¬ Hits x) (near : gapSq x U ≤ 0.009604) :
    ∃ (V : Matrix10) (u : Input), Unitary16.Unitary V ∧ N u = 1 ∧ Normal u ∧
      Cut16.move U x = line starState u (Real.sqrt (gapSq x U)) ∧
      let y := load (Cut16.move V x)
      CPair.Diagonal y ∧ CPair.occ y = Attack91.spectrum x ∧
      972*P₂ x-89 = 27*(required y-totalCost y) ∧
      gapSq x U ≤ 4200*distanceSq x + 4050*(totalCost y-required y) ∧
      gapSq x U*(0.1+margin u) ≤ 9*(totalCost y-required y) := by
  obtain ⟨d,u,dp,b,t,o,r,e,m,eq,g⟩ := chord_frame x n p U hu off
  have dc : d ≤ 0.098 := le_of_sq_le_sq (by linarith only [b,near]) (by norm_num)
  have f := signed_chord u t dp dc m eq r
  obtain ⟨_,V,hv,k,j,l,z⟩ := joined x n p U hu
  refine ⟨V,u,hv,t,o,by rw [← b,Real.sqrt_sq dp.le,e],k,j,l,z,?_⟩
  rw [g,b] at f
  linarith only [f,l]

theorem curvature_obstruction (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (q : 89 ≤ 972*P₂ x) (off : ¬ Hits x) (U : Matrix10)
    (hu : Nearest x U) (near : gapSq x U ≤ 0.009604) :
    ∃ u : Input, N u = 1 ∧ Normal u ∧ margin u ≤ -0.1 ∧ residual u ≤ -0.1 := by
  obtain ⟨_,u,_,t,o,_,_,_,l,_,s⟩ := signed_ledger x n p U hu off near
  have pos : 0 < gapSq x U := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Ne.symm (mt (nearest_zero x U hu).mp off))
  have b : margin u ≤ -0.1 := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [s,q,l]
  have z : 0 ≤ project u := projected_nonneg _
  refine ⟨u,t,o,b,?_⟩
  rw [residual,fee_zero u o];linarith only [b,z]

theorem conditional_distance (h : FiniteCheck)
    (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (U : Matrix10)
    (hu : Nearest x U) (near : gapSq x U ≤ 0.009604) :
    972*P₂ x + 0.3*gapSq x U ≤ 89 := by
  by_cases onOrbit : Hits x
  · rw [(nearest_zero x U hu).mpr onOrbit,((orbit_iff _).mp onOrbit).2.2.2];norm_num
  obtain ⟨_,u,_,_,o,_,_,_,l,_,s⟩ := signed_ledger x n p U hu onOrbit near
  have z : 0 ≤ gapSq x U := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [l,s,mul_nonneg z (margin_nonneg h u o)]
end Connect
#check Connect.nearest_exists
#print axioms Connect.nearest_exists
#check Connect.nearest_zero
#print axioms Connect.nearest_zero
#check Connect.chord_frame
#print axioms Connect.chord_frame
#check Connect.joined
#print axioms Connect.joined
#check Connect.signed_ledger
#print axioms Connect.signed_ledger
#check Connect.curvature_obstruction
#print axioms Connect.curvature_obstruction
#check Connect.conditional_distance
#print axioms Connect.conditional_distance
