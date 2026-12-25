import Connect.RadiusGeometry
import Connect.NearShort
import Connect.Critical
import Dual89.Summary
import Dual89.Control

/- Global reduction. No numerical file or matrix identity is used as
   a premise of the unconditional result. Both optional local certificates are propositions. -/
noncomputable section
namespace Connect
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89
set_option maxHeartbeats 5600000

theorem short_spectrum (h : Triangle) (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (sm : distanceSq x ≤ 1/70000) :
    972*P₂ x ≤ 89 ∧ (972*P₂ x = 89 ↔ Hits x) := by
  rcases lt_or_ge (972*P₂ x) 89 with a|a
  · exact ⟨a.le,fun b => False.elim (a.ne b),fun b => ((orbit_iff _).mp b).2.2.2⟩
  obtain ⟨U,hu,b⟩ := shortChallenge x n p a sm
  apply conditional_small h x n p
  exact ⟨U,hu,by unfold gapSq;linarith only [sm,b]⟩

theorem alternative (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (q : 89 ≤ 972*P₂ x) (off : ¬ Hits x) :
    1/70000 < distanceSq x ∨
    ∃ i j : Fin 210, i ≤ j ∧ ∃ c : Bool, residual (axis (i,c)+axis (j,c)) ≠ 0 := by
  rcases lt_or_ge (1/70000) (distanceSq x) with a|a
  · exact Or.inl a
  obtain ⟨U,hu⟩ := nearest_exists x
  obtain ⟨V,hv,b⟩ := shortChallenge x n p q a
  rcases separation x n p q off U hu with d|d
  · have f := (hu.2 V hv).trans b
    linarith only [f,d,a]
  exact Or.inr d.2

def Optimum : Prop := IsGreatest {q : ℝ | ∃ x : Input, N x = 1 ∧
   P₁ x = 7/54 ∧ P₂ x = q} (89/972)

/-- A test on stationary states. V selects a natural frame, U selects
    the nearest orbit frame. The support conditions are necessary only. -/
def CostTest (d g b : ℝ) : Prop :=
  ∀ x : Input, N x = 1 → P₁ x = 7/54 → Critical x → remaining89 x →
  d < distanceSq x → b < budget x → ∀ U, Nearest x U →
  g < gapSq x U → gapSq x U ≤ 150*budget x →
  ∀ V, Unitary16.Unitary V →
    let y := load (Cut16.move V x)
    CPair.Diagonal y → CPair.occ y = Attack91.spectrum x →
    972*P₂ x-89 = 27*(required y-totalCost y) → required y ≤ totalCost y

theorem criterion (d g b : ℝ)
    (localization : ∀ x : Input, N x = 1 → P₁ x = 7/54 → 89 < 972*P₂ x →
      ¬ Hits x → ∀ U, Nearest x U → d < distanceSq x ∧ g < gapSq x U ∧ b < budget x) :
    Optimum ↔ CostTest d g b := by
  constructor
  · intro mx x n p _ _ _ _ _ _ _ _ _ _ _ _ _ eq
    have le : P₂ x ≤ 89/972 := mx.2 ⟨x,n,p,rfl⟩
    linarith only [le,eq]
  intro check
  obtain ⟨m,⟨⟨x,n,p,rfl⟩,mx⟩,_,_⟩ := global_result.1
  have crit := critical x n p (fun y ny py => mx ⟨y,ny,py,rfl⟩)
  have ub : 972*P₂ x ≤ 89 := by
    by_contra! a
    have off : ¬ Hits x := fun hit => a.ne' ((orbit_iff _).mp hit).2.2.2
    have rem := (global_result.2.2 x n p).2.2 a
    obtain ⟨U,hu⟩ := nearest_exists x
    obtain ⟨hd,hg,hb⟩ := localization x n p a off U hu
    obtain ⟨bound,V,hv,diag,spec,eq,_⟩ := joined x n p U hu
    have f := check x n p crit rem hd hb U hu hg bound V hv diag spec eq
    linarith only [eq,f,a]
  refine ⟨⟨starState,star_data.1.1,star_data.1.2.1,by linarith only [star_data.2]⟩,?_⟩
  exact fun q h => (mx h).trans (by linarith only [ub])

theorem target_iff : Optimum ↔ CostTest 0 0 0 := by
  apply criterion
  intro x n p q off U hu
  have pos : 0 < gapSq x U := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Ne.symm (mt (nearest_zero x U hu).mp off))
  have b : 0 < budget x := by linarith only [pos,(joined x n p U hu).1]
  refine ⟨?_,pos,b⟩
  unfold budget at b
  linarith only [q,b]

theorem local_iff (h : Triangle) : Optimum ↔ CostTest (1/70000) 0.009604 (0.009604/150) := by
  apply criterion
  intro x n p q off U hu
  have d : 1/70000 < distanceSq x := lt_of_not_ge fun sm =>
    (not_lt_of_ge (short_spectrum h x n p sm).1) q
  have g : 0.009604 < gapSq x U := lt_of_not_ge fun sm =>
    (not_lt_of_ge (conditional_small h x n p ⟨U,hu.1,sm⟩).1) q
  exact ⟨d,g,by linarith only [g,(joined x n p U hu).1]⟩

theorem wide_iff (h : WideTube) : Optimum ↔ CostTest (1/8500) 0.11438 (1/800) := by
  apply criterion
  intro x n p q off U hu
  obtain ⟨a,b⟩ := wide_spectrum h x n p q.le off
  exact ⟨a,wide_distance h x n p q.le off U hu,b⟩

theorem geometry_iff (h : RadiusGeometry) : Optimum ↔ CostTest (1/8500) 0.11438 (1/800) :=
  wide_iff (wide_of_geometry h)

open Dual89.Control in
theorem scalar_counter :
    moments 2.62 ∧ Attack91.separate (candidate 2.62) 2.62 ∧
    let D : ℝ := (8/9)*(8/3-2.62)
    let score : ℝ := 58+27*candidate 2.62
    let cost : ℝ := 1/100
    let req : ℝ := cost+(score-89)/27
    let d₂ : ℝ := 0.12
    90 < score ∧ score < 90.7 ∧ score = 90.0661 ∧
    1/8500 < D ∧ 0.11438 < d₂ ∧ 1/800 < 89+28*D-score ∧
    d₂ ≤ 150*(89+28*D-score) ∧ score ≤ 89+27*D+3645/512*D^2 ∧
    score-89 = 27*(req-cost) ∧ 0 < cost ∧ cost < req := by
  exact ⟨obstruction90.1,obstruction90.2.1,by norm_num [candidate]⟩

end Connect
#check Connect.short_spectrum
#print axioms Connect.short_spectrum
#check Connect.alternative
#print axioms Connect.alternative
#check Connect.criterion
#print axioms Connect.criterion
#check Connect.target_iff
#print axioms Connect.target_iff
#check Connect.local_iff
#print axioms Connect.local_iff
#check Connect.wide_iff
#print axioms Connect.wide_iff
#check Connect.geometry_iff
#print axioms Connect.geometry_iff
#check Connect.scalar_counter
#print axioms Connect.scalar_counter
