import Dual89.Maximum
import Dual89.Even
import Dual89.Tails
import Dual89.Ninety
import Dual89.EightyNine
import Attack90.Reduction
noncomputable section
namespace Dual89
open BFProj FourCut Purity16 Fock16
set_option maxHeartbeats 4800000

open Paper16 Attack91 CPair

def top2 (x : Input) := Attack91.spectrum x 0 + Attack91.spectrum x 1
def bottom2 (x : Input) := Attack91.spectrum x 8 + Attack91.spectrum x 9

theorem strict (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (lt : L₄ x < 8/3) : Geom16.W (load x) < cap (L₄ x) := by
  rcases le_or_gt 2.584 (L₄ x) with lo|lo
  · obtain ⟨_,_,hx,n,_,_,_,_,w,_,l⟩ := frame x unit
    have e := strict_cap _ hx n (l.symm ▸ lo) (l.symm ▸ lt)
    rwa [l,w] at e
  · exact lt_of_lt_of_le (wedge x unit p) ((show (11:ℝ)/9 ≤ cap 2.584 by norm_num [cap]).trans
      (mono lo.le (by norm_num)))

theorem sharp_iff (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    972*P₂ x = 89+27*distanceSq x+(3645/512)*distanceSq x^2 ↔
      Attack91.spectrum x = reference ∧ 972*P₂ x = 89 := by
  rw [←endpoint_iff x unit p,(variance x unit p).1]
  constructor
  · intro eq
    have l : L₄ x = 8/3 := by
      by_contra v
      have g := strict x unit p (lt_of_le_of_ne (variance x unit p).2 v)
      unfold cap at g
      linarith only [eq,g,Attack91.score x unit p]
    exact ⟨l,by rw [l] at eq;linarith only [eq]⟩
  · rintro ⟨e,q⟩
    rw [q,e]
    norm_num

theorem mixed89 (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (lo : 2.6 ≤ L₄ x) (t : 10.825 ≤ 3*L₄ x + 2*top2 x) :
    972*P₂ x < 89 := by
  obtain ⟨_,_,hx,n,o,_,_,_,w,_,l⟩ := frame x unit
  have g := EightyNine.exclude _ hx n (l.symm ▸ lo) (l.symm ▸ (variance x unit p).2)
    (by rw [l,o];exact t)
  rw [w] at g
  linarith only [g,Attack91.score x unit p]

theorem mixed90 (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (lo : 2.58 ≤ L₄ x) (t : 10.67 ≤ 3*L₄ x + 2*top2 x) :
    972*P₂ x < 90 := by
  obtain ⟨_,_,hx,n,o,_,_,_,w,_,l⟩ := frame x unit
  have g := Ninety.exclude _ hx n (l.symm ▸ lo) (l.symm ▸ (variance x unit p).2)
    (by rw [l,o];exact t)
  rw [w] at g
  linarith only [g,Attack91.score x unit p]

def remaining90 (x : Input) : Prop :=
  2.481 ≤ L₄ x ∧ L₄ x < 2.6254 ∧ 3.1 ≤ L₄ x + 0.44*top2 x ∧
  (2.58 ≤ L₄ x → 3*L₄ x + 2*top2 x < 10.67) ∧ tailCuts (L₄ x) (bottom2 x) ∧
  (∀ i, 0.08098 ≤ Attack91.spectrum x i ∧ Attack91.spectrum x i ≤ 0.74163) ∧
  1.15*Attack91.spectrum x 0-0.61 < bottom2 x

theorem necessary90 (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (h : 90 ≤ 972*P₂ x) : remaining90 x := by
  obtain ⟨U,_,hy,ny,eq,_,_,_,_,_,hy90,_,zone⟩ := Attack90.reduce90 x unit p h
  let y := load (Cut16.move U x)
  have link : occupation y = L₄ x := by unfold occupation;rw [eq];rfl
  have b : Attack90.tail y = bottom2 x := by unfold Attack90.tail;rw [eq];rfl
  have tr := tailCuts_of y hy ny (link.symm ▸ (variance x unit p).2) hy90
  change Attack90.zone y at zone
  unfold Attack90.zone at zone
  rw [link,b,eq] at zone
  rw [link,b] at tr
  exact ⟨zone.1,lt_of_not_ge (fun e => (not_lt.mpr h) (cutoff90 x unit p e)),zone.2.2.1,
    fun lo => lt_of_not_ge fun t => (not_lt.mpr h) (mixed90 x unit p lo t),tr,
    zone.2.2.2.2.1,zone.2.2.2.1⟩

def remaining89 (x : Input) : Prop :=
  L₄ x < 8/3 ∧ (2.6 ≤ L₄ x → 3*L₄ x + 2*top2 x < 10.825)

theorem target89_iff :
    IsGreatest {q : ℝ | ∃ x : Input, (∑ i, ‖x i‖^2) = 1 ∧ P₁ x = 7/54 ∧ P₂ x = q} (89/972) ↔
    (∀ x : Input, (∑ i, ‖x i‖^2) = 1 → P₁ x = 7/54 → remaining89 x → 972*P₂ x ≤ 89) := by
  constructor
  · intro h x n p _
    have a : P₂ x ≤ 89/972 := h.2 ⟨x,n,p,rfl⟩
    linarith only [a]
  · intro h
    obtain ⟨x,n,p,_,q⟩ := attained
    refine ⟨⟨x,n,p,q⟩,?_⟩
    rintro _ ⟨y,u,v,rfl⟩
    by_contra! e
    have l : L₄ y < 8/3 := ((variance y u v).2).lt_of_ne fun t => by
      linarith only [e,endpoint89 y u v t]
    have r : remaining89 y := ⟨l,fun lo => lt_of_not_ge fun t => by
      linarith only [e,mixed89 y u v lo t]⟩
    linarith only [e,h y u v r]

theorem target90_iff :
    (∀ x : Input, (∑ i, ‖x i‖^2) = 1 → P₁ x = 7/54 → 972*P₂ x < 90) ↔
    (∀ x : Input, (∑ i, ‖x i‖^2) = 1 → P₁ x = 7/54 → remaining90 x → 972*P₂ x < 90) := by
  constructor
  · exact fun h x n p _ => h x n p
  intro h x n p
  by_contra! v
  exact (not_lt.mpr v) (h x n p (necessary90 x n p v))

end Dual89
#print axioms Dual89.strict
#print axioms Dual89.sharp_iff
#print axioms Dual89.mixed89
#print axioms Dual89.mixed90
#print axioms Dual89.necessary90
#print axioms Dual89.target89_iff
#print axioms Dual89.target90_iff
