import Affine.Bound

/-! Exact complex amplitudes for the normalized five-pair representative.
    The sign check involves ten coordinate sets and five complementary entries. -/
noncomputable section
namespace YangOrbit
open Finset Fock16 Purity16 DeletionFock16 CPair Paper16
set_option maxHeartbeats 4200000

def blades : Finset (Finset Orb) :=
  {{0,1,2,3}, {0,1,4,5}, {0,1,6,7}, {0,1,8,9},
   {2,3,4,5}, {2,3,6,7}, {2,3,8,9}, {4,5,6,7}, {4,5,8,9}, {6,7,8,9}}

def edges : Finset (Orb × Orb) := {(0,1), (2,3), (4,5), (6,7), (8,9)}

def representative (z : ℂ) : Space :=
  WithLp.toLp 2 fun s => if s ∈ blades then z else 0

def signI (i : Orb) (s : Finset Orb) : ℤ := ∏ j ∈ s, if j < i then (-1:ℤ) else 1

def term (i j : Orb) (s : Finset Orb) : ℤ :=
  if i ∈ sᶜ then
    if j ∈ sᶜ.erase i then
      if (sᶜ.erase i).erase j ∈ blades then
        (∏ k ∈ s, signI k univ) * signI i sᶜ * signI j (sᶜ.erase i)
      else 0
    else 0
  else 0

theorem signs : ∀ a ∈ edges, ∑ s ∈ blades, term a.1 a.2 s = 6 := by
  decide +kernel

theorem term_eq (i j : Orb) (s : Finset Orb) (z : ℂ) (hs : s ∈ blades) :
    phase s * representative z s * (put i (put j (representative z))) sᶜ =
      (term i j s : ℂ) * z^2 := by
  have sgI (k : Orb) (t : Finset Orb) : sg k t = (signI k t : ℂ) := by
    simp [sg, signI]
  have re (t : Finset Orb) : representative z t = if t ∈ blades then z else 0 := rfl
  simp only [re,if_pos hs,put_at,phase,sgI,term]
  split_ifs <;> push_cast <;> ring

theorem active (a : Orb × Orb) (ha : a ∈ edges) (z : ℂ) :
    pair (put a.1 (representative z)) (put a.2 (representative z)) = 6 * z^2 := by
  rw [pair_put,pair_formula]
  rw [← sum_subset (subset_univ blades) (by
    intro s _ hs
    have e : representative z s = 0 := if_neg hs
    rw [e,mul_zero,zero_mul])]
  rw [sum_congr rfl (fun s hs => term_eq a.1 a.2 s z hs), ← sum_mul,
      ← Int.cast_sum, signs a ha]
  norm_num

theorem lower (z : ℂ) (hz : ‖z‖^2 = 1/10) :
    9/5 ≤ wt (CPair.coeff (representative z)) := by
  let y := representative z
  let f (a : Orb × Orb) := if a.1 < a.2 then ‖pair (put a.1 y) (put a.2 y)‖^2 else 0
  have act (a : Orb × Orb) (ha : a ∈ edges) : f a = 9/25 := by
    have lt : ∀ a ∈ edges, a.1 < a.2 := by decide
    rw [show f a = _ from if_pos (lt a ha)]
    unfold y
    rw [active a ha,norm_mul,norm_pow,hz]
    norm_num
  have total : wt (CPair.coeff y) = ∑ a, f a := by
    rw [weight,Fintype.sum_prod_type]
    simp only [f,sum_filter]
  change 9/5 ≤ wt (CPair.coeff y)
  rw [total]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ edges)
    (fun a _ _ => show 0 ≤ f a from by unfold f; split <;> positivity))
  rw [sum_congr rfl act,sum_const,show edges.card = 5 by decide]
  norm_num

def Yang (x : Input) : Prop :=
  ∃ (U : Orbit16.Matrix10) (z : ℂ), Unitary16.Unitary U ∧ ‖z‖^2 = 1/10 ∧
    load (Cut16.move U x) = representative z

theorem one_min (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) : 1/10 ≤ P₁ x := by
  obtain ⟨U,_,_,_,_,_,tr,tr2,_⟩ := data x unit
  let y := load (Cut16.move U x)
  have f (i : Orb) : 0 ≤ occ y i ^ 2 - 4/5 * occ y i + 4/25 := by
    nlinarith only [sq_nonneg (occ y i - 2/5)]
  have s := sum_nonneg (s:=univ) (fun i _ => f i)
  unfold y at s
  rw [sum_add_distrib, sum_sub_distrib,← Finset.mul_sum,tr,tr2,sum_const,card_univ,
    show Fintype.card Orb = 10 from rfl,nsmul_eq_mul] at s
  norm_num at s
  linarith only [s]

theorem endpoint (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (yang : Yang x) :
    P₁ x = 1/10 ∧ P₂ x = 1/12 := by
  obtain ⟨U,z,hu,hz,e⟩ := yang
  let a := Cut16.move U x
  have n : ‖load a‖^2 = 1 := (load_norm a).trans ((Cut16.norm_preserved U hu x).trans unit)
  have b := lower z hz
  rw [← e,weight,fock_purity (load a) (load_grade a) n] at b
  change 9/5 ≤ 2-32*P₁ a+36*P₂ a at b
  unfold a at b
  rw [(Cut16.unchanged U hu x).1,(Cut16.unchanged U hu x).2] at b
  constructor <;> linarith only [b,affine x unit,one_min x unit]

#print axioms signs
#print axioms endpoint
end YangOrbit
