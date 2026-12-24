import Joint.Chart

/- Signed complementary products, including the forty unpaired entries. -/
noncomputable section
namespace PairLift
open Fock16 Purity16 DeletionFock16 Finset PairBox Paper16
open YangOrbit (signI)
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def mate : Fin 5 → Fin 10 → Option (Fin 10) :=
 ![![none, none, none, none, some 9, some 8, some 7, some 6, some 5, some 4],
   ![none, some 9, some 8, some 7, none, none, none, some 3, some 2, some 1],
   ![some 9, none, some 6, some 5, none, some 3, some 2, none, none, some 0],
   ![some 8, some 6, none, some 4, some 3, none, some 1, none, some 0, none],
   ![some 7, some 5, some 4, none, some 2, some 1, none, some 0, none, none]]

def edge : Fin 5 → Orb × Orb := ![(0,1),(2,3),(4,5),(6,7),(8,9)]
def code (i j k : Orb) := if (i,j) = edge (block i) then mate (block i) k else none

theorem absent : ∀ i j k : Orb, i < j → code i j k = none →
    i ∈ (blade k)ᶜ → j ∈ (blade k)ᶜ.erase i →
      ∀ l, blade l ≠ ((blade k)ᶜ.erase i).erase j := by decide +kernel

theorem present : ∀ i j k l : Orb, i < j → code i j k = some l →
    i ∈ (blade k)ᶜ ∧ j ∈ (blade k)ᶜ.erase i ∧
    ((blade k)ᶜ.erase i).erase j = blade l ∧
    (∏ h ∈ blade k, signI h univ) * signI i (blade k)ᶜ * signI j ((blade k)ᶜ.erase i) = 1 := by
  decide +kernel

def get (x : PairAmp) : Option (Fin 10) → ℝ
  | none => 0
  | some l => x l

theorem each (x : PairAmp) (i j k : Orb) (lt : i < j) :
    phase (blade k) * state x (blade k) * put i (put j (state x)) (blade k)ᶜ =
      ((x k * get x (code i j k) : ℝ) : ℂ) := by
  rw [at_blade,put_at,put_at]
  cases h : code i j k with
  | none =>
    by_cases a : i ∈ (blade k)ᶜ
    · by_cases b : j ∈ (blade k)ᶜ.erase i
      · simp [outside x _ (absent i j k lt h a b),get]
      · simp [b,get]
    · simp [a,get]
  | some l =>
    obtain ⟨a,b,c,d⟩ := present i j k l lt h
    have sgI (u : Orb) (s : Finset Orb) : sg u s = (signI u s : ℂ) := by simp [sg,signI]
    have e := congrArg (Int.cast : ℤ → ℂ) d
    push_cast at e
    rw [if_pos a,if_pos b,c,at_blade]
    simp only [phase,sgI,get,Complex.ofReal_mul]
    linear_combination (x k : ℂ) * (x l : ℂ) * e

theorem expanded (x : PairAmp) (i j : Orb) (lt : i < j) :
    pair (put i (state x)) (put j (state x)) = ((∑ k, x k * get x (code i j k) : ℝ) : ℂ) := by
  rw [pair_put,pair_formula,sum_on x _ (by intro s hs; simp [hs]),Complex.ofReal_sum]
  exact sum_congr rfl fun k _ => each x i j k lt

theorem active (x : PairAmp) (a : Fin 5) :
    pair (put (edge a).1 (state x)) (put (edge a).2 (state x)) = ((2*haf x a : ℝ) : ℂ) := by
  have prop : ∀ h, (edge h).1 < (edge h).2 ∧ block (edge h).1 = h := by decide +kernel
  rw [expanded _ _ _ (prop a).1]
  congr 1
  simp only [code,(prop a).2,Prod.mk.eta, ↓reduceIte]
  fin_cases a <;> simp [Fin.sum_univ_succ,mate,get,haf] <;> ring

theorem exterior (x : PairAmp) :
    (∑ i : Orb, ∑ j : Orb with i < j, ‖pair (put i (state x)) (put j (state x))‖^2) = W x := by
  let f (p : Orb × Orb) :=
    if p.1 < p.2 then ‖pair (put p.1 (state x)) (put p.2 (state x))‖^2 else 0
  have t : ∀ a b, edge a = edge b → a = b := by decide +kernel
  have inj' : Function.Injective edge := fun _ _ h => t _ _ h
  have off' (p : Orb × Orb) (_ : p ∈ univ) (hp : p ∉ univ.image edge) : f p = 0 := by
    have ne : (p.1,p.2) ≠ edge (block p.1) :=
      fun h => hp (mem_image.mpr ⟨_,mem_univ _,h.symm⟩)
    unfold f
    split
    next h => simp [expanded x _ _ h,code,ne,get]
    next => rfl
  have sum : (∑ p, f p) = W x := by
    rw [← sum_subset (subset_univ (univ.image edge)) off',sum_image inj'.injOn,W,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have lt : ∀ h, (edge h).1 < (edge h).2 := by decide +kernel
    simp only [f,if_pos (lt a),active,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    ring
  rw [Fintype.sum_prod_type] at sum
  simpa only [sum_filter,f] using sum

end PairLift
#print axioms PairLift.exterior
