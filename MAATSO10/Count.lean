import MAATSO10.Reflection
import MAATSO10.Rows

noncomputable section
namespace MAAT

/-- Finite rank criterion for the upper bound proved in Upper.lean from orthogonal invariant theory. -/
def RankUpper : Prop :=
  ∀ F : Fin 8 → Four → ℝ, (∀ i, DegreeLE 4 (F i) ∧ OInvariant (F i)) →
    ∃ c : Fin 8 → ℝ, (∃ i, c i ≠ 0) ∧ ∀ x, (∑ i, c i * F i x) = 0

def basic7 : Fin 7 → Four → ℝ := ![fun _ => 1,N,fun x => N x^2,D,P,Z4,C]

theorem basic_invariant (i : Fin 7) : DegreeLE 4 (basic7 i) ∧ OInvariant (basic7 i) := by
  fin_cases i
  · exact ⟨DegreeLE.const _ _,fun _ _ _ => rfl⟩
  · exact ⟨DegreeLE.norm.mono (by decide),oN⟩
  · refine ⟨DegreeLE.norm.sq,?_⟩
    intro g hg x
    exact congrArg (fun r : ℝ => r^2) (oN g hg x)
  · exact ⟨degreeD,oD⟩
  · exact ⟨DegreeLE.quartic,oP⟩
  · exact ⟨degreeZ,oZ⟩
  · exact ⟨DegreeLE.cube.mono (by decide),oC⟩

theorem independent7 {c r q d p z w : ℝ} (h : ∀ x, expansion c r q d p z w x = 0) :
    c = 0 ∧ r = 0 ∧ q = 0 ∧ d = 0 ∧ p = 0 ∧ z = 0 ∧ w = 0 := by
  have hh (t : ℝ) : c+r*t^2+q*(t^2)^2 = 0 := by
    simpa only [expansion,angular_zero,(reference_data t).1,add_zero] using h (X₀ t)
  have hc : c = 0 := by simpa using hh 0
  have hr : r = 0 := by linarith only [hh 1,hh 2,hc]
  have hq : q = 0 := by linarith only [hh 1,hr,hc]
  have he : angular d p z w = fun _ => 0 := funext fun x => by
    simpa only [expansion,hc,hr,hq,zero_mul,zero_add] using h x
  exact ⟨hc,hr,hq,probe_injective (by norm_num : (0:ℝ) < 1) (probe_table 1) d p z w
    (fun y _ => by rw [he]; simp [row,iteratedDeriv_succ])⟩

theorem basic_expansion (u : Fin 7 → ℝ) (x : Four) :
    (∑ i, u i * basic7 i x) = expansion (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) x := by
  simp [Fin.sum_univ_succ,basic7,expansion,angular]; ring

theorem rank_lower (u : Fin 7 → ℝ) (h : ∀ x, (∑ i, u i * basic7 i x) = 0) :
    ∀ i, u i = 0 := by
  simp_rw [basic_expansion] at h
  obtain ⟨a,b,c,d,e,f,g⟩ := independent7 h
  intro i
  fin_cases i <;> assumption

theorem span_of_count (hu : RankUpper) : ReflectionSpan := by
  intro f hf hi
  let F : Fin 8 → Four → ℝ := Fin.cons (average f) basic7
  have hg (i : Fin 8) : DegreeLE 4 (F i) ∧ OInvariant (F i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨average_degree hf,average_invariant hi⟩
    · simpa only [F,Fin.cons_succ] using basic_invariant j
  obtain ⟨u,⟨j,hj⟩,he⟩ := hu F hg
  have eq (x : Four) : u 0 * average f x + (∑ i : Fin 7, u i.succ * basic7 i x) = 0 := by
    simpa only [Fin.sum_univ_succ (n := 7),F,Fin.cons_zero,Fin.cons_succ] using he x
  have h0 : u 0 ≠ 0 := by
    intro hz
    have hh := rank_lower (fun i => u i.succ) (by intro x; simpa [hz] using eq x)
    exact hj (Fin.cases hz hh j)
  let a (i : Fin 7) := -(u i.succ) / u 0
  refine ⟨a 0,a 1,a 2,a 3,a 4,a 5,a 6,?_⟩
  intro x
  rw [← basic_expansion]
  apply mul_left_cancel₀ h0
  rw [Finset.mul_sum]
  have hterm (i : Fin 7) : u 0 * (a i * basic7 i x) = -(u i.succ * basic7 i x) := by
    unfold a; field_simp
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_left (eq x)
end MAAT
