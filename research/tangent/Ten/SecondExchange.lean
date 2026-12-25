import Ten.SecondBlade
import Ten.CAR

/- When one amplitude varies, off-diagonal entries connecting the
   occupied four orbitals to the other six carry a definite cost. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open NaturalOrbitals (slot)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 7600000

def exchangeEntry (x : Input) (j : Fin 210) (i l : Orb) :=
  if i ∈ (numbering j).val ∧ l ∉ (numbering j).val then
    ‖load x (insert l ((numbering j).val.erase i))‖^2 else 0

def exchangeMass (x : Input) (j : Fin 210) :=
  ∑ i, ∑ l, exchangeEntry x j i l

theorem exchange_entry (x : Input) (j : Fin 210) (i l : Orb)
    (hi : i ∈ (numbering j).val) (hl : l ∉ (numbering j).val) :
    ‖⟪take l (load x),take i (load (bladeUnit j))⟫_ℂ‖^2 =
      exchangeEntry x j i l := by
  let A := (numbering j).val
  have sg1 (k : Orb) (B : Finset Orb) : ‖sg k B‖ = 1 := by
    have e := congrArg (fun z : ℂ => ‖z‖) (sg_sq k B)
    dsimp only at e
    rw [norm_mul,norm_one] at e
    nlinarith only [norm_nonneg (sg k B),e]
  rw [PiLp.inner_apply,Finset.sum_eq_single_of_mem (A.erase i) (Finset.mem_univ _)]
  · have lne : l ∉ A.erase i := fun h => hl (Finset.mem_of_mem_erase h)
    have eq : insert i (A.erase i) = (numbering j).val := Finset.insert_erase hi
    rw [RCLike.inner_apply,take_at,take_at,if_neg lne,
      if_neg (Finset.notMem_erase i A),bladeLoad,eq,if_pos rfl,
      mul_one,norm_mul,Complex.norm_conj,norm_mul,sg1,sg1,one_mul,one_mul,exchangeEntry,
      if_pos ⟨hi,hl⟩]
  intro B _ ne
  by_cases h : i ∈ B
  · simp [take_at,h]
  have e : insert i B ≠ (numbering j).val := by
    intro w
    apply ne
    unfold A
    rw [← w,Finset.erase_insert h]
  simp [take_at,h,bladeLoad,e]

theorem exchange_off (x : Input) (p : P₁ x = 7/54) (dg : Diag x)
    (j : Fin 210) (c : ℂ) (r : ℝ) (i l : Orb)
    (hi : i ∈ (numbering j).val) (hl : l ∉ (numbering j).val) :
    let y := line x (bladeDir j c) r
    ‖⟪take l (load y),take i (load y)⟫_ℂ‖^2 =
      (r^2*‖c‖^2)*exchangeEntry x j i l := by
  have e : take l (load (bladeUnit j)) = 0 := by
    ext B : 1
    have ne : insert l B ≠ (numbering j).val :=
      fun z => hl (z ▸ Finset.mem_insert_self l B)
    simp [take_at,bladeLoad,ne]
  have z : ⟪take l (load x),take i (load x)⟫_ℂ = 0 := by
    rw [← CPair.contraction_entry (load x) (load_grade _) i l,
      diagGamma x (by rw [S_purity,p]; unfold Diag at dg;rw [dg];norm_num) i l
        (fun a => hl (a ▸ hi)),mul_zero]
  dsimp only
  rw [bladeLine,map_add,map_add,map_smul,map_smul,e,smul_zero,add_zero,
    inner_add_right,z,zero_add,inner_smul_right,norm_mul,mul_pow,exchange_entry x j i l hi hl,
    norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem exchange_diag (y : Input) (i : Orb) :
    ‖⟪take i (load y),take i (load y)⟫_ℂ‖^2 = (t y i)^2 := by
  rw [inner_self_eq_norm_sq_to_K]
  change ‖(‖take i (load y)‖:ℂ)^2‖^2 = (‖take i (load y)‖^2)^2
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]

theorem exchange_trace (y : Input) :
    S y = ∑ i, ∑ l, ‖⟪take l (load y),take i (load y)⟫_ℂ‖^2 := by
  rw [s_trace,← slot.sum_comp (fun i => ∑ j, ‖T y i j‖^2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← slot.sum_comp (fun j => ‖T y (slot i) j‖^2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ‖4 * gamma (tensor (load y)) 1 (fun _ => i) (fun _ => j)‖^2 = _
  rw [CPair.contraction_entry (load y) (load_grade _) i j]


theorem exchange_cost (x : Input) (p : P₁ x = 7/54) (dg : Diag x)
    (j : Fin 210) (c : ℂ) (r : ℝ) :
    let y := line x (bladeDir j c) r
    (∑ i, t y i ^ 2) + 2*(r^2*‖c‖^2)*exchangeMass x j ≤ S y := by
  let y := line x (bladeDir j c) r
  let z := r^2*‖c‖^2
  have term (i l : Orb) :
      (if l=i then t y i ^ 2 else 0) +
      z*(exchangeEntry x j i l + exchangeEntry x j l i) ≤
      ‖⟪take l (load y),take i (load y)⟫_ℂ‖^2 := by
    by_cases ne : l=i
    · subst l
      simp [exchangeEntry,exchange_diag]
    rw [if_neg ne,zero_add]
    by_cases a : i ∈ (numbering j).val ∧ l ∉ (numbering j).val
    · have h : exchangeEntry x j l i = 0 := by simp [exchangeEntry,a.2]
      rw [h,add_zero]
      exact (exchange_off x p dg j c r i l a.1 a.2).ge
    have h : exchangeEntry x j i l = 0 := if_neg a
    rw [h,zero_add]
    by_cases b : l ∈ (numbering j).val ∧ i ∉ (numbering j).val
    · rw [norm_inner_symm]
      exact (exchange_off x p dg j c r l i b.1 b.2).ge
    rw [exchangeEntry,if_neg b,mul_zero]
    exact sq_nonneg _
  have bound := Finset.sum_le_sum (s:=Finset.univ)
    fun i _ => Finset.sum_le_sum (s:=Finset.univ) fun l _ => term i l
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] at bound
  rw [Finset.sum_comm (f:=fun i l => exchangeEntry x j l i),←exchange_trace] at bound
  change _ + 2*z*exchangeMass x j ≤ S y
  unfold exchangeMass
  linarith only [bound]

end Ten
#check Ten.exchange_entry
#print axioms Ten.exchange_entry
#check Ten.exchange_off
#print axioms Ten.exchange_off
#check Ten.exchange_diag
#print axioms Ten.exchange_diag
#check Ten.exchange_trace
#print axioms Ten.exchange_trace
#check Ten.exchange_cost
#print axioms Ten.exchange_cost
