import MAATSO10.Shapes
noncomputable section
namespace MAAT

theorem seven_equations (A : Fin 8 → Fin 7 → ℝ) :
    ∃ c : Fin 8 → ℝ, (∃ i, c i ≠ 0) ∧ ∀ j, (∑ i, c i * A i j) = 0 := by
  let L : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) :=
    { toFun := fun x j => ∑ i, x i * A i j
      map_add' := by intros; ext; simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum,mul_assoc] }
  have hn : ¬ Function.Injective L := by
    intro hi
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    norm_num [Module.finrank_pi] at hh
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨x,y,hxy,hne⟩ := hn
  refine ⟨x-y,?_,?_⟩
  · by_contra! h
    exact hne (sub_eq_zero.mp (funext h))
  · have hh : L (x-y) = 0 := by rw [map_sub,hxy,sub_self]
    exact fun j => congrFun hh j

def sevenValues (f : Four → ℝ) : Fin 7 → ℝ :=
  ![radialTensor 0 f (sample 0),radialTensor 2 f (sample 2),radialTensor 3 f (sample 3),
    radialTensor 4 f (sample4 0),radialTensor 4 f (sample4 1),
    radialTensor 4 f (sample4 2),radialTensor 4 f (sample4 3)]

def combineT (F : Fin 8 → Four → ℝ) (c : Fin 8 → ℝ) (n : ℕ) : TensorD n :=
  ∑ i, c i • radialTensor n (F i)

lemma combineT_eval (F : Fin 8 → Four → ℝ) (c : Fin 8 → ℝ) (n : ℕ) (u : Fin n → Four) :
    combineT F c n u = ∑ i, c i * radialTensor n (F i) u := by
  simp only [combineT,ContinuousMultilinearMap.sum_apply,ContinuousMultilinearMap.smul_apply,
    smul_eq_mul]

theorem seven_detect (F : Fin 8 → Four → ℝ) (hf : ∀ i, DegreeLE 4 (F i) ∧ OInvariant (F i))
    (c : Fin 8 → ℝ) (hz : ∀ j, (∑ i, c i * sevenValues (F i) j) = 0) (n : ℕ) (hn : n ≤ 4)
    (u : Fin n → Four) : combineT F c n u = 0 := by
  have ho (m : ℕ) : OrthTensor (combineT F c m) := by
    intro g hg x
    rw [combineT_eval,combineT_eval]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (c i * ·) (radial_orth (hf i).1 (hf i).2 m g hg x)
  have hs : SymTensor (combineT F c 4) := by
    intro σ x
    rw [combineT_eval,combineT_eval]
    exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (radial_sym 4 (F i) σ x)
  interval_cases n
  · apply thin_tensor (by decide) _ (ho 0) _ u
    rw [combineT_eval]; exact hz 0
  · apply tensor_basis
    by_contra! h
    obtain ⟨s,hp,_⟩ := paired_entry (ho 1) (by decide) h
    have he := edge_sum hp 0
    simp at he
  · apply thin_tensor (by decide) _ (ho 2) _ u
    rw [combineT_eval]; exact hz 1
  · apply thin_tensor (by decide) _ (ho 3) _ u
    rw [combineT_eval]; exact hz 2
  · refine fourth_tensor _ (ho 4) hs ?_ u
    intro i
    rw [combineT_eval]
    fin_cases i
    · exact hz 3
    · exact hz 4
    · exact hz 5
    · exact hz 6

theorem rank_upper : RankUpper := by
  intro F hf
  obtain ⟨c,hc,hz⟩ := seven_equations (fun i => sevenValues (F i))
  refine ⟨c,hc,fun x => ?_⟩
  have hp : ∀ i, DegreeLE 4 (F i) := fun i => (hf i).1
  unfold DegreeLE at hp
  choose p hd he using hp
  have hh (n : ℕ) (hn : n ≤ 4) : (∑ i, c i * (ray (p i) x).coeff n) = 0 := by
    have h := seven_detect F hf c hz n hn (fun _ => x)
    rw [combineT_eval] at h
    apply mul_left_cancel₀ (show (n.factorial:ℝ)^2 ≠ 0 by positivity)
    rw [mul_zero,Finset.mul_sum,← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [radial_coeff _ _ (he i)]
    ring
  have hv (i : Fin 8) : F i x = ∑ n ∈ Finset.range 5, (ray (p i) x).coeff n := by
    have hdeg := (ray_degree (p i) x).trans (hd i)
    simpa [ray_eval,he] using
      Polynomial.eval_eq_sum_range' (p := ray (p i) x) (show (ray (p i) x).natDegree < 5 by omega) 1
  simp_rw [hv,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun n hn => hh n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))

theorem invariant_span : ReflectionSpan := span_of_count rank_upper
end MAAT
