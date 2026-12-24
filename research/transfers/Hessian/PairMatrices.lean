import Hessian.Crossing
import Proof28.Purity
import FreeL.Regular

/-! Marginals at the crossing in pair coordinates. A one-orbital deletion
leaves a single occupied orbital and a full pair. The columns below are
tagged by the deleted orbital (equivalently its surviving partner) and
the intact pair. The sign of deletion is positive on the first orbital
and negative on the second, since any preceding full pair has even size. -/
noncomputable section
namespace BranchTransfer
open PairBox PairBox.Free Matrix
open scoped Matrix
set_option maxHeartbeats 4600000

abbrev One := Fin 5 × Fin 2

def del (x : PairAmp) : Matrix One (One × Fin 5) ℝ :=
  Matrix.of fun i p => if p.1 = i then
    (if i.2 = 0 then 1 else -1)*edge x i.1 p.2 else 0

def occupation (x : PairAmp) := del x * (del x)ᵀ

theorem occ_entry (x : PairAmp) :
    occupation x = diagonal (fun i : One => degree x i.1) := by
  ext i j
  by_cases e : i = j
  · subst j
    rw [occupation,mul_apply,diagonal_apply_eq,Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp [del,← sq]
      rcases i with ⟨i,k⟩
      fin_cases i <;> simp [degree,edge,Fin.sum_univ_succ,add_assoc]
    · intro k _ hne
      simp [del,hne]
    · simp
  · rw [occupation,mul_apply,diagonal_apply_ne _ e]
    apply Finset.sum_eq_zero
    rintro ⟨k,v⟩ _
    by_cases h : k = i
    · subst k
      simp [del,e]
    · simp [del,h]

def gammaOne (x : PairAmp) := (1/4:ℝ) • occupation x
def gammaTwo (x : PairAmp) := (1/6:ℂ) • gram (fockQ (fun i => (x i:ℂ)))
def physical (x : PairAmp) := ((gammaTwo x)^2).trace.re

def top (i : One) : ℝ := if i.1.val < 2 then 1 else 0
def feasibleDiag (p : One → ℝ) :=
  (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ ∑ i, p i = 4

theorem selector (x : PairAmp) (ℓ : ℝ) (a : admissible x ℓ) (g : gap x) :
    IsGreatest {r : ℝ | ∃ p, feasibleDiag p ∧
      ∑ i, p i * occupation x i i = r} ℓ := by
  rw [occ_entry]
  simp only [diagonal_apply_eq]
  have unit : feasibleDiag top := by
    constructor
    · intro i
      unfold top
      split <;> norm_num
    · rw [Fintype.sum_prod_type]
      norm_num [top, Fin.sum_univ_succ]
  have weight : (∑ i, top i * degree x i.1) = ℓ := by
    simp [Fintype.sum_prod_type,Fin.sum_univ_succ,top]
    linarith only [a.2.2]
  refine ⟨⟨top,unit,weight⟩,?_⟩
  rintro r ⟨p,hp,rfl⟩
  have cell (i : One) : p i * degree x i.1 - p i / 2 ≤
      top i * degree x i.1 - top i / 2 := by
    obtain ⟨l,u⟩ := hp.1 i
    obtain ⟨a0,a1,a2,a3,a4⟩ := g
    by_cases hi : i.1.val < 2
    · have h : (1:ℝ)/2 ≤ degree x i.1 := by
        have d : i.1 = 0 ∨ i.1 = 1 := by omega
        rcases d with d|d <;> rw [d] <;> linarith
      rw [top, if_pos hi]
      linarith only [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr h)]
    · have h : degree x i.1 ≤ (1:ℝ)/2 := by
        have d : i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 := by omega
        rcases d with d|d|d <;> rw [d] <;> linarith
      rw [top, if_neg hi]
      linarith only [mul_nonneg l (sub_nonneg.mpr h)]
  have d := Finset.sum_le_sum (s := Finset.univ) (fun i _ => cell i)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.sum_div,
      weight,hp.2,unit.2] at d
  linarith only [d]

theorem marginals (x : PairAmp) (ℓ : ℝ) (a : admissible x ℓ) :
    (gammaOne x).trace = 1 ∧ ((gammaOne x)^2).trace = 7/54 ∧
    (gammaTwo x).trace = 1 ∧ physical x = value x := by
  have f : Feasible (mag (fun i => (x i : ℂ))) := by
    rw [realMag]
    have d : degree (fun i => |x i|) = degree x := by simp [degree]
    unfold Feasible N D
    simp only [sq_abs,d]
    exact ⟨a.1,a.2.1⟩
  have g : gammaTwo x = gamma2 (fun i => (x i:ℂ)) := fock_gamma _
  refine ⟨?_,?_,g ▸ ?_,?_⟩
  · rw [gammaOne,occ_entry,trace_smul,trace_diagonal,Fintype.sum_prod_type]
    simp [Fin.sum_univ_succ]
    have e := degrees_total x
    rw [show N x = 1 from a.1] at e
    simp [Fin.sum_univ_succ] at e
    linarith only [e]
  · rw [gammaOne,occ_entry,smul_pow,trace_smul,sq (diagonal _),
      diagonal_mul_diagonal,trace_diagonal,Fintype.sum_prod_type]
    have d := a.2.1
    simp [Fin.sum_univ_succ] at d ⊢
    linarith only [d]
  · exact normalized_trace _ f
  · rw [physical,g,purity_trace _ f,Complex.ofReal_re,embed]

def Measured (x : PairAmp) (ℓ : ℝ) :=
  (gammaOne x).trace = 1 ∧ ((gammaOne x)^2).trace = 7/54 ∧
  (gammaTwo x).trace = 1 ∧ physical x = value x ∧
  IsGreatest {r : ℝ | ∃ p, feasibleDiag p ∧ ∑ i, p i * occupation x i i = r} ℓ

theorem measured (x : PairAmp) (ℓ : ℝ) (a : admissible x ℓ) (g : gap x) : Measured x ℓ := by
  obtain ⟨n,d,m,e⟩ := marginals x ℓ a
  exact ⟨n,d,m,e,selector x ℓ a g⟩

theorem distinct (z : X) (h : Chart z) :
    (∃ i : One, 0.7 < occupation (minus z) i i) ∧
    ∀ i : One, occupation (plus z) i i < 0.65 := by
  rw [occ_entry,occ_entry]
  simp only [diagonal_apply_eq]
  obtain ⟨_,⟨_,_,a2,a3,a4⟩,_,_,_,_,_,_,sm,sp,_⟩ := h
  refine ⟨⟨(0,0),sm⟩,?_⟩
  intro i
  have e : degree (plus z) 0 = degree (plus z) 1 := by simp [degree,plus]
  have d : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 := by omega
  rcases d with d|d|d|d|d <;> rw [d] <;> linarith

theorem physical_crossing :
    ∃ (l a b : ℝ) (z : ℝ → X),
      2.56204556485920824162892578 < l ∧ l < 2.56204556485920824162892580 ∧
      a < l ∧ l < b ∧
      ∀ r ∈ Set.Ioo a b, Data z r ∧
        Measured (minus (z r)) r ∧ Measured (plus (z r)) r ∧
        (∃ i : One, 0.7 < occupation (minus (z r)) i i) ∧
        (∀ i : One, occupation (plus (z r)) i i < 0.65) ∧
        (physical (minus (z r)) = physical (plus (z r)) ↔ r = l) ∧
        (r < l → physical (plus (z r)) < physical (minus (z r))) ∧
        (l < r → physical (minus (z r)) < physical (plus (z r))) := by
  obtain ⟨l,a,b,z,lo,hi,al,lb,hd,cmp⟩ := crossing
  refine ⟨l,a,b,z,lo,hi,al,lb,?_⟩
  intro r hr

  obtain ⟨_,s,c,r0,_⟩ := hd r hr
  have u := measured _ _ s.1 c.1
  have v := measured _ _ s.2.1 c.2.1
  rw [r0] at u v
  refine ⟨hd r hr,u,v,(distinct _ c).1,(distinct _ c).2,?_⟩
  rw [u.2.2.2.1,v.2.2.2.1]
  exact cmp r hr

end BranchTransfer

#print axioms BranchTransfer.selector
#print axioms BranchTransfer.marginals
#print axioms BranchTransfer.physical_crossing
