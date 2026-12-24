import Global.Cap

/-! Marginal entries on the same natural frame as the Fock contractions.
The phase of the last three slots cancels in each product. -/
noncomputable section
namespace CPair
open Fock16 Purity16 Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4800000

private abbrev Tail := {a : I // ¬ a.val < 1}
private def u : Tail := ⟨1,by decide⟩
private def v : Tail := ⟨2,by decide⟩
private def w : Tail := ⟨3,by decide⟩

private theorem card_tail : Fintype.card Tail = 3 := by decide
private theorem tail_support (k : Last 1) : supp k = {k u,k v,k w} := by
  rw [supp,show (univ : Finset Tail) = {u,v,w} by decide]
  simp only [image_insert,image_singleton]

private def phase3 (k : Last 1) :=
  sg (k u) {k v,k w} * (sg (k v) {k w} * sg (k w) ∅)

private theorem phase3_unit (k : Last 1) : phase3 k * conj (phase3 k) = 1 := by
  have mul {a b : ℂ} (ha : a*a=1) (hb : b*b=1) : a*b*(a*b)=1 := by
    rw [mul_mul_mul_comm,ha,hb,one_mul]
  simp only [phase3,map_mul,sg_conj]
  exact mul (sg_sq _ _) (mul (sg_sq _ _) (sg_sq _ _))

private theorem first_tail (i : Orb) (k : Last 1) :
    let a := (cut 1).symm ((fun _ => i),k)
    a 0 = i ∧ a 1 = k u ∧ a 2 = k v ∧ a 3 = k w ∧ supp a = insert i (supp k) := by
  let a := (cut 1).symm ((fun _ => i),k)
  have f : a 0 = i :=
    congrFun (congrArg Prod.fst ((cut 1).apply_symm_apply ((fun _ => i),k))) ⟨0,by decide⟩
  have t (j : Tail) : a j.val = k j :=
    congrFun (congrArg Prod.snd ((cut 1).apply_symm_apply ((fun _ => i),k))) j
  have b : a 1 = k u := t u
  have c : a 2 = k v := t v
  have d : a 3 = k w := t w
  refine ⟨f,b,c,d,?_⟩
  change supp a = _
  rw [tail_support,supp,show (univ : Finset I) = {0,1,2,3} by decide]
  simp only [image_insert,image_singleton,f,b,c,d]

private theorem left_slot (x : Space) (hx : grade 4 x) (i : Orb) (k : Last 1) :
    amp (tensor x) 1 (fun _ => i) k =
      phase3 k * take i x (supp k) / (Real.sqrt 24 : ℂ) := by
  obtain ⟨a,b,c,d,h⟩ := first_tail i k
  rw [amp,tensor,h,take_at]
  have z : (supp k).card ≤ 3 := card_image_le.trans (card_univ.trans card_tail).le
  by_cases e : i ∈ supp k
  · rw [if_pos e,insert_eq_of_mem e,hx _ (by omega),mul_zero,mul_zero]
  rw [if_neg e]
  by_cases eq : (supp k).card = 3
  · have inj := (supp_card k).mp (eq.trans card_tail.symm)
    have nu : k u ∉ ({k v,k w} : Finset Orb) := by
      simp only [mem_insert,mem_singleton,inj.eq_iff];decide
    have nv : k v ∉ ({k w} : Finset Orb) := by simp only [mem_singleton,inj.eq_iff];decide
    rw [orient,word,h,a,b,c,d,vac,mono_put (notMem_empty (k w)),mul_one,
      show insert (k w) (∅ : Finset Orb) = {k w} by simp,mono_put nv,mono_put nu,
      ← tail_support,mono_put e,mono_at,if_pos rfl]
    unfold phase3
    ring
  rw [hx _ (by rw [card_insert_of_notMem e];omega),mul_zero,mul_zero,mul_zero]

theorem contraction_entry (x : Space) (hx : grade 4 x) (i j : Orb) :
    4 * gamma (tensor x) 1 (fun _ => i) (fun _ => j) = ⟪take j x,take i x⟫_ℂ := by
  let f (s : Finset Orb) := take i x s * conj (take j x s)
  have pair_eq (k : Last 1) :
      amp (tensor x) 1 (fun _ => i) k * conj (amp (tensor x) 1 (fun _ => j) k) =
        f (supp k) / 24 := by
    rw [left_slot x hx,left_slot x hx,map_div₀,map_mul,Complex.conj_ofReal,div_mul_div_comm,
      mul_mul_mul_comm,phase3_unit,one_mul,← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 24),Complex.ofReal_ofNat]
  rw [gamma,PiLp.inner_apply]
  simp_rw [pair_eq]
  rw [← sum_fiberwise univ supp,Finset.mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have e : ∑ k : Last 1 with supp k=s, f (supp k) / 24 =
      ∑ _k : Last 1 with supp _k=s, f s / 24 :=
    sum_congr rfl fun k hk => by rw [(mem_filter.mp hk).2]
  rw [e,sum_const,nsmul_eq_mul,RCLike.inner_apply]
  by_cases h : s.card = 3
  · rw [fiber_card (h.trans card_tail.symm),card_tail]
    norm_num [Nat.factorial,f]
    ring
  simp [f,down hx i s h]

theorem natural_inner (x : Space) (hx : grade 4 x) (i j : Orb)
    (diag : gamma (tensor x) 1 (fun _ => i) (fun _ => j) = 0) :
    ⟪take i x,take j x⟫_ℂ = 0 := by
  rw [← inner_conj_symm,← contraction_entry x hx i j,diag,mul_zero,map_zero]

#print axioms contraction_entry
#print axioms natural_inner
end CPair
