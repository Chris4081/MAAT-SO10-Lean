import ProjectRest

noncomputable section
namespace Rest
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

/-- Only the 0-hit and 1-hit coordinates will be used to form the plane. -/
def lowPart (x : Input) (j : Fin 210) : Input :=
  fun l => if hits j l ≤ 1 then x l else 0

theorem blade_column (x : Input) (j l : Fin 210) : cut j (bladeForm x l) =
    ∑ h, x h • cut j (bladeForm (bladeUnit h) l) := by
  ext ⟨a,b⟩ : 1
  by_cases ok : (a,b) ∈ allowedPairs j
  · simp only [eval_pair,PiLp.smul_apply,smul_eq_mul,Seven.cut,PiLp.toLp_apply,
      if_pos ok,bladeForm,bladeMixed]
    conv => lhs; rw [load_expand x]
    simp only [map_sum,map_smul,smul_eq_mul]
  simp [eval_pair,Seven.cut,ok]

theorem low_column (x : Input) (j l : Fin 210) (hl : 3 ≤ hits j l) :
    cut j (bladeForm (lowPart x j) l) = cut j (bladeForm x l) := by
  rw [blade_column,blade_column]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hh : hits j h ≤ 1
  · simp [lowPart,hh]
  have z := entry_support (fun _ => 1) j l h (by omega)
  simp only [entry,one_mul,one_smul] at z
  rw [z,smul_zero,smul_zero]

theorem columns (x : Input) (j : Fin 210) (A : Finset Orb) (ha : A ∈ through j)
    (c : Fin 210 → ℂ) :
    testColumn (lowPart x j) j A c 0 = testColumn x j A c 0 := by
  let f : PairSpace →ₗ[ℂ] PairSpace :=
    { toFun := Seven.cut j, map_add' := cut_add j, map_smul' := cut_mul j }
  have eq : f (pooled (lowPart x j) ((row A).erase j) c) =
      f (pooled x ((row A).erase j) c) := by
    rw [pooled,pooled,map_sum,map_sum]
    refine Finset.sum_congr rfl fun l h => ?_
    have s := Finset.mem_filter.mp ha
    have sub : A ⊆ (numbering j).val ∩ (numbering l).val :=
      Finset.subset_inter (Finset.mem_filter.mp s.2).2
        (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2
    have hl : 3 ≤ hits j l :=
      ((in_triples A).mp s.1).ge.trans (Finset.card_le_card sub)
    rw [map_smul,map_smul]
    exact congrArg (fun u : PairSpace => c l • u) (low_column x j l hl)
  simp only [testColumn,zero_smul,sub_zero]
  exact eq

theorem low_plane (x : Input) (j : Fin 210) :
    plane (lowPart x j) j = plane x j := by
  have hh : 3 ≤ hits j j := by simp [hits,(numbering j).property]
  have hb := low_column x j j hh
  rw [cut_self,cut_self] at hb
  have e : SevenAudit.join (lowPart x j) j = SevenAudit.join x j := by
    apply LinearMap.ext
    rintro ⟨c,z⟩
    change combined _ _ c z = combined _ _ c z
    rw [combined,combined,hb]
    exact congrArg (fun u : PairSpace => u - z • bladeForm x j)
      (Finset.sum_congr rfl (fun A ha => columns x j A ha (c A)))
  rw [plane,plane,e]

theorem dual (x : Input) (j : Fin 210) :
    square x j ∈ plane x j ↔
      ∀ y ∈ (plane (lowPart x j) j)ᗮ, ⟪y,square x j⟫_ℂ = 0 := by
  rw [low_plane]
  rw [←Submodule.mem_orthogonal, Submodule.orthogonal_orthogonal]

end Rest
#check Rest.blade_column
#print axioms Rest.blade_column
#check Rest.low_column
#print axioms Rest.low_column
#check Rest.columns
#print axioms Rest.columns
#check Rest.low_plane
#print axioms Rest.low_plane
#check Rest.dual
#print axioms Rest.dual
