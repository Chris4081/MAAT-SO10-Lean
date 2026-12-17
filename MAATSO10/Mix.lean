import MAATSO10.BladeAction
noncomputable section
namespace MAAT
open Matrix
open scoped Matrix

lemma planeBlade {j k : Axis} {s : Blade} (hj : j ∈ s.val) (hk : k ∉ s.val) :
    ∃ (u : Blade) (r : ℝ), u.val = insert k (s.val.erase j) ∧
    ∀ t, changeAxes (plane j k t)ᵀ (bladeVec s) =
      Real.cos t • bladeVec s + Real.sin t • (r • bladeVec u) := by
  have hjk : j ≠ k := by rintro rfl; contradiction
  have h₃ : (s.val.erase j).card = 3 := by rw [Finset.card_erase_of_mem hj,s.property]
  obtain ⟨a,b,c,_,_,_,ha⟩ := Finset.card_eq_three.mp h₃
  have hs : s.val = {a,b,c,j} := by
    have h := Finset.insert_erase hj
    rw [ha] at h
    rw [← h]
    ext; simp; tauto
  have hu : (insert k (s.val.erase j)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hk]),h₃]
  let u : Blade := ⟨_,hu⟩
  have ht : u.val = {a,b,c,k} := by
    change insert k (s.val.erase j) = _
    rw [ha]
    ext; simp; tauto
  have hn := Finset.notMem_erase j s.val
  rw [ha] at hn
  rw [hs] at hk
  simp at hn hk
  have hsig : (sgn4 a b c j : ℝ)^2 = 1 := by
    exact_mod_cast sign_unit a b c j (hs ▸ s.property)
  let r := (sgn4 a b c j : ℝ) * sgn4 a b c k
  refine ⟨u,r,rfl,fun t => ?_⟩
  have he (y : Four) : changeAxes (plane j k t) y s =
      Real.cos t * y s + Real.sin t * (r * y u) := by
    have w := plane_apply (Ne.symm hn.1) (Ne.symm hk.1) (Ne.symm hn.2.1) (Ne.symm hk.2.1)
      (Ne.symm hn.2.2) (Ne.symm hk.2.2.1) y t
    simp only [e,← hs,← ht,pick,s.property,u.property,dif_pos] at w
    unfold r
    linear_combination (sgn4 a b c j : ℝ) * w +
      (Real.cos t * y s - changeAxes (plane j k t) y s) * hsig
  funext i
  simpa [bladeVec,Pi.single_apply,eq_comm] using
    (dual_coord _ (plane_orth j k hjk t) s (bladeVec i)).trans (he _)

def used {n} (s : Fin n → Blade) := Finset.univ.biUnion fun i => (s i).val

@[simp] lemma mem_used {n} (s : Fin n → Blade) (a : Axis) :
    a ∈ used s ↔ ∃ i, a ∈ (s i).val := by simp [used]

lemma incidence {n} (s : Fin n → Blade) :
    ∑ i : Axis, (profile s i).card = n * 4 := by
  simp only [profile,Finset.card_filter]
  rw [Finset.sum_comm]
  simp [(s _).property]

lemma fresh_axis {n} (s : Fin n → Blade) (hn : n ≤ 4) (he : ∀ i, Even (profile s i).card) :
    ∃ k, ∀ i, k ∉ (s i).val := by
  by_contra! h
  have h₂ (a : Axis) : 2 ≤ (profile s a).card := by
    obtain ⟨i,hi⟩ := h a
    have hpos := Finset.card_pos.mpr ⟨i,(mem_profile ..).mpr hi⟩
    obtain ⟨r,hr⟩ := he a
    omega
  have hh := Finset.sum_le_sum (s := Finset.univ) fun a _ => h₂ a
  rw [incidence] at hh
  norm_num [Axis] at hh
  omega

lemma maximal_no_common (M : TensorD 4) (ho : OrthTensor M) (s : Fin 4 → Blade)
    (hn : M (bladeVec ∘ s) ≠ 0)
    (hmax : ∀ t : Fin 4 → Blade, M (bladeVec ∘ t) ≠ 0 → (used t).card ≤ (used s).card)
    (j : Axis) : ¬ ∀ i, j ∈ (s i).val := by
  intro hj
  obtain ⟨k,hk⟩ := fresh_axis s le_rfl (parity ho s hn)
  have hjk : j ≠ k := fun he => hk 0 (he ▸ hj 0)
  choose u r hu hr using fun i => planeBlade (hj i) (hk i)
  let x := bladeVec ∘ s
  let y (i : Fin 4) := r i • bladeVec (u i)
  have rot (t : ℝ) : M (Real.cos t • x + Real.sin t • y) = M x := by
    have hg : (plane j k t)ᵀ * ((plane j k t)ᵀ)ᵀ = 1 := by
      rw [Matrix.transpose_transpose]; exact Matrix.mul_eq_one_comm.mp (plane_orth j k hjk t)
    have h : changeAxes (plane j k t)ᵀ ∘ x = Real.cos t • x + Real.sin t • y :=
      funext fun i => hr i t
    rw [← h,ho _ hg]
  have hy : M y = M x := by simpa using rot (Real.pi/2)
  have zero (p : Finset (Fin 4)) (h₁ : p ≠ ∅) (h₂ : p ≠ Finset.univ) :
      M (p.piecewise x y) = 0 := by
    let t := p.piecewise s u
    have sub : used s ⊂ used t := by
      obtain ⟨b,hb⟩ := Finset.nonempty_iff_ne_empty.mpr h₁
      obtain ⟨a,ha⟩ := not_forall.mp (mt Finset.eq_univ_of_forall h₂)
      constructor
      · intro l hl
        rw [mem_used] at hl ⊢
        by_cases he : l = j
        · exact ⟨b,by simp [t,hb,he,hj b]⟩
        obtain ⟨i,hi⟩ := hl
        refine ⟨i,?_⟩
        by_cases hm : i ∈ p <;> simp [t,hm,hu,hi,he]
      · intro hh
        have hkt : k ∈ used t := (mem_used ..).mpr ⟨a,by simp [t,ha,hu]⟩
        obtain ⟨i,hi⟩ := (mem_used ..).mp (hh hkt)
        exact hk i hi
    have ht : M (bladeVec ∘ t) = 0 := by
      by_contra h
      exact (not_le_of_gt (Finset.card_lt_card sub)) (hmax _ h)
    have he : p.piecewise x y = fun i => (if i ∈ p then (1:ℝ) else r i) • (bladeVec ∘ t) i := by
      funext i
      by_cases hh : i ∈ p <;> simp [hh,t,x,y]
    rw [he,M.map_smul_univ,ht,smul_zero]
  have hadd : M (x+y) = M x + M y := by
    rw [M.map_add_univ]
    let f (p : Finset (Fin 4)) := M (p.piecewise x y)
    have he (p : Finset (Fin 4)) : f p =
        (if p = Finset.univ then M x else 0) + (if p = ∅ then M y else 0) := by
      by_cases h : p = ∅
      · simp [f,h,show (∅ : Finset (Fin 4)) ≠ Finset.univ by decide]
      by_cases h' : p = Finset.univ
      · simp [f,h',show (Finset.univ : Finset (Fin 4)) ≠ ∅ by decide]
      simp [f,zero p h h',h,h']
    change ∑ p, f p = _
    simp [he,Finset.sum_add_distrib]
  have h := rot (Real.pi/4)
  rw [Real.cos_pi_div_four,Real.sin_pi_div_four,← smul_add] at h
  have scale (a : ℝ) : M (a • (x+y)) = a^4 * M (x+y) := by
    simpa using M.map_smul_univ (fun _ => a) (x+y)
  rw [scale,hadd,hy] at h
  have hs : (Real.sqrt 2 / 2)^4 = 1/4 := by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,div_pow,Real.sq_sqrt (by norm_num)]; norm_num
  rw [hs] at h
  apply hn
  change M x = 0
  linarith
end MAAT
