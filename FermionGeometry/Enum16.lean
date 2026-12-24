import FermionGeometry.Factor16
noncomputable section
namespace Enum16
open Slices16 Fock16 DeletionFock16
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 7000
theorem sum (f : Face4 → ℂ) : ∑ s, f s =
  f ∅ + f {0} + f {1} + f {2} + f {3} + f {0,1} + f {0,2} + f {0,3} + f {1,2} + f {1,3} + f {2,3} + f {0,1,2} + f {0,1,3} + f {0,2,3} + f {1,2,3} + f {0,1,2,3} := by
  rw [show (Finset.univ : Finset Face4) = {∅,{0},{1},{2},{3},{0,1},{0,2},{0,3},{1,2},{1,3},{2,3},{0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1,2,3}} by decide]
  simp only [Finset.sum_insert (by decide : (∅ : Face4) ∉ ({{0},{1},{2},{3},{0,1},{0,2},{0,3},{1,2},{1,3},{2,3},{0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1,2,3}} : Finset Face4))]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
  ring
@[simp]
theorem con0 : (∅ : Face4)ᶜ = {0,1,2,3} := by decide
@[simp]
theorem cnt0 : (∅ : Face4).card = 0 := by decide
@[simp]
theorem ph0 : phase (∅ : Face4) = 1 := by simp (disch := decide) only [phase,sg,show (Finset.univ : Face4) = {0,1,2,3} by decide,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem con1 : ({0} : Face4)ᶜ = {1,2,3} := by decide
@[simp]
theorem cnt1 : ({0} : Face4).card = 1 := by decide
@[simp]
theorem ph1 : phase ({0} : Face4) = 1 := by simp (disch := decide) only [phase,sg,show (Finset.univ : Face4) = {0,1,2,3} by decide,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er1_0 : ({0} : Face4).erase 0 = ∅ := by decide
@[simp]
theorem sg1_0 : sg (0:Fin 4) {0} = 1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem con2 : ({1} : Face4)ᶜ = {0,2,3} := by decide
@[simp]
theorem cnt2 : ({1} : Face4).card = 1 := by decide
@[simp]
theorem ph2 : phase ({1} : Face4) = -1 := by simp (disch := decide) only [phase,sg,show (Finset.univ : Face4) = {0,1,2,3} by decide,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er2_1 : ({1} : Face4).erase 1 = ∅ := by decide
@[simp]
theorem sg2_1 : sg (1:Fin 4) {1} = 1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem con3 : ({2} : Face4)ᶜ = {0,1,3} := by decide
@[simp]
theorem cnt3 : ({2} : Face4).card = 1 := by decide
@[simp]
theorem ph3 : phase ({2} : Face4) = 1 := by simp (disch := decide) only [phase,sg,show (Finset.univ : Face4) = {0,1,2,3} by decide,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er3_2 : ({2} : Face4).erase 2 = ∅ := by decide
@[simp]
theorem sg3_2 : sg (2:Fin 4) {2} = 1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem con4 : ({3} : Face4)ᶜ = {0,1,2} := by decide
@[simp]
theorem cnt4 : ({3} : Face4).card = 1 := by decide
@[simp]
theorem ph4 : phase ({3} : Face4) = -1 := by simp (disch := decide) only [phase,sg,show (Finset.univ : Face4) = {0,1,2,3} by decide,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er4_3 : ({3} : Face4).erase 3 = ∅ := by decide
@[simp]
theorem sg4_3 : sg (3:Fin 4) {3} = 1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem con5 : ({0,1} : Face4)ᶜ = {2,3} := by decide
@[simp]
theorem cnt5 : ({0,1} : Face4).card = 2 := by decide
@[simp]
theorem ph5 : phase ({0,1} : Face4) = -1 := by simp (disch := decide) only [phase,sg,show (Finset.univ : Face4) = {0,1,2,3} by decide,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er5_0 : ({0,1} : Face4).erase 0 = {1} := by decide
@[simp]
theorem sg5_0 : sg (0:Fin 4) {0,1} = 1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er5_1 : ({0,1} : Face4).erase 1 = {0} := by decide
@[simp]
theorem sg5_1 : sg (1:Fin 4) {0,1} = -1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem con6 : ({0,2} : Face4)ᶜ = {1,3} := by decide
@[simp]
theorem cnt6 : ({0,2} : Face4).card = 2 := by decide
@[simp]
theorem ph6 : phase ({0,2} : Face4) = 1 := by simp (disch := decide) only [phase,sg,show (Finset.univ : Face4) = {0,1,2,3} by decide,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er6_0 : ({0,2} : Face4).erase 0 = {2} := by decide
@[simp]
theorem sg6_0 : sg (0:Fin 4) {0,2} = 1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er6_2 : ({0,2} : Face4).erase 2 = {0} := by decide
@[simp]
theorem sg6_2 : sg (2:Fin 4) {0,2} = -1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem con7 : ({0,3} : Face4)ᶜ = {1,2} := by decide
@[simp]
theorem cnt7 : ({0,3} : Face4).card = 2 := by decide
@[simp]
theorem ph7 : phase ({0,3} : Face4) = -1 := by simp (disch := decide) only [phase,sg,show (Finset.univ : Face4) = {0,1,2,3} by decide,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er7_0 : ({0,3} : Face4).erase 0 = {3} := by decide
@[simp]
theorem sg7_0 : sg (0:Fin 4) {0,3} = 1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er7_3 : ({0,3} : Face4).erase 3 = {0} := by decide
@[simp]
theorem sg7_3 : sg (3:Fin 4) {0,3} = -1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem con8 : ({1,2} : Face4)ᶜ = {0,3} := by decide
@[simp]
theorem cnt8 : ({1,2} : Face4).card = 2 := by decide
@[simp]
theorem ph8 : phase ({1,2} : Face4) = -1 := by simp (disch := decide) only [phase,sg,show (Finset.univ : Face4) = {0,1,2,3} by decide,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er8_1 : ({1,2} : Face4).erase 1 = {2} := by decide
@[simp]
theorem sg8_1 : sg (1:Fin 4) {1,2} = 1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er8_2 : ({1,2} : Face4).erase 2 = {1} := by decide
@[simp]
theorem sg8_2 : sg (2:Fin 4) {1,2} = -1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem con9 : ({1,3} : Face4)ᶜ = {0,2} := by decide
@[simp]
theorem cnt9 : ({1,3} : Face4).card = 2 := by decide
@[simp]
theorem ph9 : phase ({1,3} : Face4) = 1 := by simp (disch := decide) only [phase,sg,show (Finset.univ : Face4) = {0,1,2,3} by decide,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er9_1 : ({1,3} : Face4).erase 1 = {3} := by decide
@[simp]
theorem sg9_1 : sg (1:Fin 4) {1,3} = 1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er9_3 : ({1,3} : Face4).erase 3 = {1} := by decide
@[simp]
theorem sg9_3 : sg (3:Fin 4) {1,3} = -1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem con10 : ({2,3} : Face4)ᶜ = {0,1} := by decide
@[simp]
theorem cnt10 : ({2,3} : Face4).card = 2 := by decide
@[simp]
theorem ph10 : phase ({2,3} : Face4) = -1 := by simp (disch := decide) only [phase,sg,show (Finset.univ : Face4) = {0,1,2,3} by decide,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er10_2 : ({2,3} : Face4).erase 2 = {3} := by decide
@[simp]
theorem sg10_2 : sg (2:Fin 4) {2,3} = 1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er10_3 : ({2,3} : Face4).erase 3 = {2} := by decide
@[simp]
theorem sg10_3 : sg (3:Fin 4) {2,3} = -1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem con11 : ({0,1,2} : Face4)ᶜ = {3} := by decide
@[simp]
theorem cnt11 : ({0,1,2} : Face4).card = 3 := by decide
@[simp]
theorem ph11 : phase ({0,1,2} : Face4) = -1 := by simp (disch := decide) only [phase,sg,show (Finset.univ : Face4) = {0,1,2,3} by decide,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er11_0 : ({0,1,2} : Face4).erase 0 = {1,2} := by decide
@[simp]
theorem sg11_0 : sg (0:Fin 4) {0,1,2} = 1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er11_1 : ({0,1,2} : Face4).erase 1 = {0,2} := by decide
@[simp]
theorem sg11_1 : sg (1:Fin 4) {0,1,2} = -1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er11_2 : ({0,1,2} : Face4).erase 2 = {0,1} := by decide
@[simp]
theorem sg11_2 : sg (2:Fin 4) {0,1,2} = 1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem con12 : ({0,1,3} : Face4)ᶜ = {2} := by decide
@[simp]
theorem cnt12 : ({0,1,3} : Face4).card = 3 := by decide
@[simp]
theorem ph12 : phase ({0,1,3} : Face4) = 1 := by simp (disch := decide) only [phase,sg,show (Finset.univ : Face4) = {0,1,2,3} by decide,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er12_0 : ({0,1,3} : Face4).erase 0 = {1,3} := by decide
@[simp]
theorem sg12_0 : sg (0:Fin 4) {0,1,3} = 1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er12_1 : ({0,1,3} : Face4).erase 1 = {0,3} := by decide
@[simp]
theorem sg12_1 : sg (1:Fin 4) {0,1,3} = -1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er12_3 : ({0,1,3} : Face4).erase 3 = {0,1} := by decide
@[simp]
theorem sg12_3 : sg (3:Fin 4) {0,1,3} = 1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem con13 : ({0,2,3} : Face4)ᶜ = {1} := by decide
@[simp]
theorem cnt13 : ({0,2,3} : Face4).card = 3 := by decide
@[simp]
theorem ph13 : phase ({0,2,3} : Face4) = -1 := by simp (disch := decide) only [phase,sg,show (Finset.univ : Face4) = {0,1,2,3} by decide,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er13_0 : ({0,2,3} : Face4).erase 0 = {2,3} := by decide
@[simp]
theorem sg13_0 : sg (0:Fin 4) {0,2,3} = 1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er13_2 : ({0,2,3} : Face4).erase 2 = {0,3} := by decide
@[simp]
theorem sg13_2 : sg (2:Fin 4) {0,2,3} = -1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er13_3 : ({0,2,3} : Face4).erase 3 = {0,2} := by decide
@[simp]
theorem sg13_3 : sg (3:Fin 4) {0,2,3} = 1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem con14 : ({1,2,3} : Face4)ᶜ = {0} := by decide
@[simp]
theorem cnt14 : ({1,2,3} : Face4).card = 3 := by decide
@[simp]
theorem ph14 : phase ({1,2,3} : Face4) = 1 := by simp (disch := decide) only [phase,sg,show (Finset.univ : Face4) = {0,1,2,3} by decide,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er14_1 : ({1,2,3} : Face4).erase 1 = {2,3} := by decide
@[simp]
theorem sg14_1 : sg (1:Fin 4) {1,2,3} = 1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er14_2 : ({1,2,3} : Face4).erase 2 = {1,3} := by decide
@[simp]
theorem sg14_2 : sg (2:Fin 4) {1,2,3} = -1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er14_3 : ({1,2,3} : Face4).erase 3 = {1,2} := by decide
@[simp]
theorem sg14_3 : sg (3:Fin 4) {1,2,3} = 1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem con15 : ({0,1,2,3} : Face4)ᶜ = ∅ := by decide
@[simp]
theorem cnt15 : ({0,1,2,3} : Face4).card = 4 := by decide
@[simp]
theorem ph15 : phase ({0,1,2,3} : Face4) = 1 := by simp (disch := decide) only [phase,sg,show (Finset.univ : Face4) = {0,1,2,3} by decide,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er15_0 : ({0,1,2,3} : Face4).erase 0 = {1,2,3} := by decide
@[simp]
theorem sg15_0 : sg (0:Fin 4) {0,1,2,3} = 1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er15_1 : ({0,1,2,3} : Face4).erase 1 = {0,2,3} := by decide
@[simp]
theorem sg15_1 : sg (1:Fin 4) {0,1,2,3} = -1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er15_2 : ({0,1,2,3} : Face4).erase 2 = {0,1,3} := by decide
@[simp]
theorem sg15_2 : sg (2:Fin 4) {0,1,2,3} = 1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
@[simp]
theorem er15_3 : ({0,1,2,3} : Face4).erase 3 = {0,1,2} := by decide
@[simp]
theorem sg15_3 : sg (3:Fin 4) {0,1,2,3} = -1 := by simp (disch := decide) only [sg,Finset.prod_insert,Finset.prod_singleton,Finset.prod_empty,if_pos,if_neg,neg_mul,mul_neg,neg_neg,one_mul,mul_one]
end Enum16
