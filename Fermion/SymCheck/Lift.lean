import SymCheck.Polynomial
import SymCheck.Inverse
noncomputable section
namespace PairBox
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000
lemma back0 (u : X) : den*u 0 - evalR r0 u = combo0 (shifted u) := by
  simp only [r0,den,evalR,combo0,shifted,rhs0, rhs1, rhs2, rhs3, rhs4, rhs5, rhs6, rhs7, rhs8, rhs9, rhs10, rhs11, rhs12, rhs13, rhs14, rhs15, rhs16, rhs17, rhs18,Matrix.cons_val_zero,Matrix.cons_val_one]
  simp only [evalP,mon]
  push_cast
  ring
lemma back1 (u : X) : den*u 1 - evalR r1 u = combo1 (shifted u) := by
  simp only [r1,den,evalR,combo1,shifted,rhs0, rhs1, rhs2, rhs3, rhs4, rhs5, rhs6, rhs7, rhs8, rhs9, rhs10, rhs11, rhs12, rhs13, rhs14, rhs15, rhs16, rhs17, rhs18,Matrix.cons_val_zero,Matrix.cons_val_one]
  simp only [evalP,mon]
  push_cast
  ring
lemma back2 (u : X) : den*u 2 - evalR r2 u = combo2 (shifted u) := by
  simp only [r2,den,evalR,combo2,shifted,rhs0, rhs1, rhs2, rhs3, rhs4, rhs5, rhs6, rhs7, rhs8, rhs9, rhs10, rhs11, rhs12, rhs13, rhs14, rhs15, rhs16, rhs17, rhs18,Matrix.cons_val_zero,Matrix.cons_val_one]
  simp only [evalP,mon]
  push_cast
  ring
lemma back3 (u : X) : den*u 3 - evalR r3 u = combo3 (shifted u) := by
  simp only [r3,den,evalR,combo3,shifted,rhs0, rhs1, rhs2, rhs3, rhs4, rhs5, rhs6, rhs7, rhs8, rhs9, rhs10, rhs11, rhs12, rhs13, rhs14, rhs15, rhs16, rhs17, rhs18,Matrix.cons_val_zero,Matrix.cons_val_one]
  simp only [evalP,mon]
  push_cast
  ring
lemma back4 (u : X) : den*u 4 - evalR r4 u = combo4 (shifted u) := by
  simp only [r4,den,evalR,combo4,shifted,rhs0, rhs1, rhs2, rhs3, rhs4, rhs5, rhs6, rhs7, rhs8, rhs9, rhs10, rhs11, rhs12, rhs13, rhs14, rhs15, rhs16, rhs17, rhs18,Matrix.cons_val_zero,Matrix.cons_val_one]
  simp only [evalP,mon]
  push_cast
  ring
lemma back5 (u : X) : den*u 5 - evalR r5 u = combo5 (shifted u) := by
  simp only [r5,den,evalR,combo5,shifted,rhs0, rhs1, rhs2, rhs3, rhs4, rhs5, rhs6, rhs7, rhs8, rhs9, rhs10, rhs11, rhs12, rhs13, rhs14, rhs15, rhs16, rhs17, rhs18,Matrix.cons_val_zero,Matrix.cons_val_one]
  simp only [evalP,mon]
  push_cast
  ring
lemma back6 (u : X) : den*u 6 - evalR r6 u = combo6 (shifted u) := by
  simp only [r6,den,evalR,combo6,shifted,rhs0, rhs1, rhs2, rhs3, rhs4, rhs5, rhs6, rhs7, rhs8, rhs9, rhs10, rhs11, rhs12, rhs13, rhs14, rhs15, rhs16, rhs17, rhs18,Matrix.cons_val_zero,Matrix.cons_val_one]
  simp only [evalP,mon]
  push_cast
  ring
lemma back7 (u : X) : den*u 7 - evalR r7 u = combo7 (shifted u) := by
  simp only [r7,den,evalR,combo7,shifted,rhs0, rhs1, rhs2, rhs3, rhs4, rhs5, rhs6, rhs7, rhs8, rhs9, rhs10, rhs11, rhs12, rhs13, rhs14, rhs15, rhs16, rhs17, rhs18,Matrix.cons_val_zero,Matrix.cons_val_one]
  simp only [evalP,mon]
  push_cast
  ring
lemma back8 (u : X) : den*u 8 - evalR r8 u = combo8 (shifted u) := by
  simp only [r8,den,evalR,combo8,shifted,rhs0, rhs1, rhs2, rhs3, rhs4, rhs5, rhs6, rhs7, rhs8, rhs9, rhs10, rhs11, rhs12, rhs13, rhs14, rhs15, rhs16, rhs17, rhs18,Matrix.cons_val_zero,Matrix.cons_val_one]
  simp only [evalP,mon]
  push_cast
  ring
lemma back9 (u : X) : den*u 9 - evalR r9 u = combo9 (shifted u) := by
  simp only [r9,den,evalR,combo9,shifted,rhs0, rhs1, rhs2, rhs3, rhs4, rhs5, rhs6, rhs7, rhs8, rhs9, rhs10, rhs11, rhs12, rhs13, rhs14, rhs15, rhs16, rhs17, rhs18,Matrix.cons_val_zero,Matrix.cons_val_one]
  simp only [evalP,mon]
  push_cast
  ring
lemma back10 (u : X) : den*u 10 - evalR r10 u = combo10 (shifted u) := by
  simp only [r10,den,evalR,combo10,shifted,rhs0, rhs1, rhs2, rhs3, rhs4, rhs5, rhs6, rhs7, rhs8, rhs9, rhs10, rhs11, rhs12, rhs13, rhs14, rhs15, rhs16, rhs17, rhs18]
  simp only [evalP,mon]
  push_cast
  ring
lemma back11 (u : X) : den*u 11 - evalR r11 u = combo11 (shifted u) := by
  simp only [r11,den,evalR,combo11,shifted,rhs0, rhs1, rhs2, rhs3, rhs4, rhs5, rhs6, rhs7, rhs8, rhs9, rhs10, rhs11, rhs12, rhs13, rhs14, rhs15, rhs16, rhs17, rhs18]
  simp only [evalP,mon]
  push_cast
  ring
lemma back12 (u : X) : den*u 12 - evalR r12 u = combo12 (shifted u) := by
  simp only [r12,den,evalR,combo12,shifted,rhs0, rhs1, rhs2, rhs3, rhs4, rhs5, rhs6, rhs7, rhs8, rhs9, rhs10, rhs11, rhs12, rhs13, rhs14, rhs15, rhs16, rhs17, rhs18]
  simp only [evalP,mon]
  push_cast
  ring
lemma back13 (u : X) : den*u 13 - evalR r13 u = combo13 (shifted u) := by
  simp only [r13,den,evalR,combo13,shifted,rhs0, rhs1, rhs2, rhs3, rhs4, rhs5, rhs6, rhs7, rhs8, rhs9, rhs10, rhs11, rhs12, rhs13, rhs14, rhs15, rhs16, rhs17, rhs18]
  simp only [evalP,mon]
  push_cast
  ring
lemma back14 (u : X) : den*u 14 - evalR r14 u = combo14 (shifted u) := by
  simp only [r14,den,evalR,combo14,shifted,rhs0, rhs1, rhs2, rhs3, rhs4, rhs5, rhs6, rhs7, rhs8, rhs9, rhs10, rhs11, rhs12, rhs13, rhs14, rhs15, rhs16, rhs17, rhs18]
  simp only [evalP,mon]
  push_cast
  ring
lemma back15 (u : X) : den*u 15 - evalR r15 u = combo15 (shifted u) := by
  simp only [r15,den,evalR,combo15,shifted,rhs0, rhs1, rhs2, rhs3, rhs4, rhs5, rhs6, rhs7, rhs8, rhs9, rhs10, rhs11, rhs12, rhs13, rhs14, rhs15, rhs16, rhs17, rhs18]
  simp only [evalP,mon]
  push_cast
  ring
lemma back16 (u : X) : den*u 16 - evalR r16 u = combo16 (shifted u) := by
  simp only [r16,den,evalR,combo16,shifted,rhs0, rhs1, rhs2, rhs3, rhs4, rhs5, rhs6, rhs7, rhs8, rhs9, rhs10, rhs11, rhs12, rhs13, rhs14, rhs15, rhs16, rhs17, rhs18]
  simp only [evalP,mon]
  push_cast
  ring
lemma back17 (u : X) : den*u 17 - evalR r17 u = combo17 (shifted u) := by
  simp only [r17,den,evalR,combo17,shifted,rhs0, rhs1, rhs2, rhs3, rhs4, rhs5, rhs6, rhs7, rhs8, rhs9, rhs10, rhs11, rhs12, rhs13, rhs14, rhs15, rhs16, rhs17, rhs18]
  simp only [evalP,mon]
  push_cast
  ring
lemma back18 (u : X) : den*u 18 - evalR r18 u = combo18 (shifted u) := by
  simp only [r18,den,evalR,combo18,shifted,rhs0, rhs1, rhs2, rhs3, rhs4, rhs5, rhs6, rhs7, rhs8, rhs9, rhs10, rhs11, rhs12, rhs13, rhs14, rhs15, rhs16, rhs17, rhs18]
  simp only [evalP,mon]
  push_cast
  ring
lemma trivialKer (z : X) (h : combo z=0) : z=0 := by
  funext i
  fin_cases i
  · exact invert0 z h
  · exact invert1 z h
  · exact invert2 z h
  · exact invert3 z h
  · exact invert4 z h
  · exact invert5 z h
  · exact invert6 z h
  · exact invert7 z h
  · exact invert8 z h
  · exact invert9 z h
  · exact invert10 z h
  · exact invert11 z h
  · exact invert12 z h
  · exact invert13 z h
  · exact invert14 z h
  · exact invert15 z h
  · exact invert16 z h
  · exact invert17 z h
  · exact invert18 z h
lemma vanishing (u : X) (h : ∀ i, den*u i=evalR (matrix i) u) : shifted u=0 := by
  apply trivialKer
  funext i
  fin_cases i
  · change combo0 (shifted u)=0
    rw [← back0]
    exact sub_eq_zero.mpr (h 0)
  · change combo1 (shifted u)=0
    rw [← back1]
    exact sub_eq_zero.mpr (h 1)
  · change combo2 (shifted u)=0
    rw [← back2]
    exact sub_eq_zero.mpr (h 2)
  · change combo3 (shifted u)=0
    rw [← back3]
    exact sub_eq_zero.mpr (h 3)
  · change combo4 (shifted u)=0
    rw [← back4]
    exact sub_eq_zero.mpr (h 4)
  · change combo5 (shifted u)=0
    rw [← back5]
    exact sub_eq_zero.mpr (h 5)
  · change combo6 (shifted u)=0
    rw [← back6]
    exact sub_eq_zero.mpr (h 6)
  · change combo7 (shifted u)=0
    rw [← back7]
    exact sub_eq_zero.mpr (h 7)
  · change combo8 (shifted u)=0
    rw [← back8]
    exact sub_eq_zero.mpr (h 8)
  · change combo9 (shifted u)=0
    rw [← back9]
    exact sub_eq_zero.mpr (h 9)
  · change combo10 (shifted u)=0
    rw [← back10]
    exact sub_eq_zero.mpr (h 10)
  · change combo11 (shifted u)=0
    rw [← back11]
    exact sub_eq_zero.mpr (h 11)
  · change combo12 (shifted u)=0
    rw [← back12]
    exact sub_eq_zero.mpr (h 12)
  · change combo13 (shifted u)=0
    rw [← back13]
    exact sub_eq_zero.mpr (h 13)
  · change combo14 (shifted u)=0
    rw [← back14]
    exact sub_eq_zero.mpr (h 14)
  · change combo15 (shifted u)=0
    rw [← back15]
    exact sub_eq_zero.mpr (h 15)
  · change combo16 (shifted u)=0
    rw [← back16]
    exact sub_eq_zero.mpr (h 16)
  · change combo17 (shifted u)=0
    rw [← back17]
    exact sub_eq_zero.mpr (h 17)
  · change combo18 (shifted u)=0
    rw [← back18]
    exact sub_eq_zero.mpr (h 18)
theorem rawRoot : ∃ u : X, ‖u‖ ≤ 1 ∧ equations (actual u)=0 := by
  obtain ⟨u,⟨a,b⟩,_⟩ := crossingBox
  have v := vanishing u b
  refine ⟨u,a,?_⟩
  funext i
  fin_cases i
  · have zz : rhs0 u=0 := congrFun v 0
    rw [← expand0] at zz
    exact (mul_eq_zero.mp zz).resolve_left (by norm_num)
  · have zz : rhs1 u=0 := congrFun v 1
    rw [← expand1] at zz
    exact (mul_eq_zero.mp zz).resolve_left (by norm_num)
  · have zz : rhs2 u=0 := congrFun v 2
    rw [← expand2] at zz
    exact (mul_eq_zero.mp zz).resolve_left (by norm_num)
  · have zz : rhs3 u=0 := congrFun v 3
    rw [← expand3] at zz
    exact (mul_eq_zero.mp zz).resolve_left (by norm_num)
  · have zz : rhs4 u=0 := congrFun v 4
    rw [← expand4] at zz
    exact (mul_eq_zero.mp zz).resolve_left (by norm_num)
  · have zz : rhs5 u=0 := congrFun v 5
    rw [← expand5] at zz
    exact (mul_eq_zero.mp zz).resolve_left (by norm_num)
  · have zz : rhs6 u=0 := congrFun v 6
    rw [← expand6] at zz
    exact (mul_eq_zero.mp zz).resolve_left (by norm_num)
  · have zz : rhs7 u=0 := congrFun v 7
    rw [← expand7] at zz
    exact (mul_eq_zero.mp zz).resolve_left (by norm_num)
  · have zz : rhs8 u=0 := congrFun v 8
    rw [← expand8] at zz
    exact (mul_eq_zero.mp zz).resolve_left (by norm_num)
  · have zz : rhs9 u=0 := congrFun v 9
    rw [← expand9] at zz
    exact (mul_eq_zero.mp zz).resolve_left (by norm_num)
  · have zz : rhs10 u=0 := congrFun v 10
    rw [← expand10] at zz
    exact (mul_eq_zero.mp zz).resolve_left (by norm_num)
  · have zz : rhs11 u=0 := congrFun v 11
    rw [← expand11] at zz
    exact (mul_eq_zero.mp zz).resolve_left (by norm_num)
  · have zz : rhs12 u=0 := congrFun v 12
    rw [← expand12] at zz
    exact (mul_eq_zero.mp zz).resolve_left (by norm_num)
  · have zz : rhs13 u=0 := congrFun v 13
    rw [← expand13] at zz
    exact (mul_eq_zero.mp zz).resolve_left (by norm_num)
  · have zz : rhs14 u=0 := congrFun v 14
    rw [← expand14] at zz
    exact (mul_eq_zero.mp zz).resolve_left (by norm_num)
  · have zz : rhs15 u=0 := congrFun v 15
    rw [← expand15] at zz
    exact (mul_eq_zero.mp zz).resolve_left (by norm_num)
  · have zz : rhs16 u=0 := congrFun v 16
    rw [← expand16] at zz
    exact (mul_eq_zero.mp zz).resolve_left (by norm_num)
  · have zz : rhs17 u=0 := congrFun v 17
    rw [← expand17] at zz
    exact (mul_eq_zero.mp zz).resolve_left (by norm_num)
  · have zz : rhs18 u=0 := congrFun v 18
    rw [← expand18] at zz
    exact (mul_eq_zero.mp zz).resolve_left (by norm_num)
#print axioms PairBox.rawRoot
end PairBox
