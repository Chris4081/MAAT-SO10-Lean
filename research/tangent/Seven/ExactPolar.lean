import Seven.Dual
noncomputable section
namespace Seven
open Ten FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

open Finset
open PairLift (blade block edge)
open DeletionFock16 (pair_neg10)
set_option maxHeartbeats 15000000
set_option maxRecDepth 11500

def pairWeight88 (a : ℂ) (b : ℝ) (i : Fin 5) : ℂ :=
  if i < 2 then 6*(b:ℂ)^2 else 2*(a+2)*(b:ℂ)^2

theorem singleEdge88 (a : ℂ) (b : ℝ) (i j : Orb) :
    CPair.coeff (phSpace a b) i j =
      if j = phMate i then
        if i < j then -pairWeight88 a b (block i) else pairWeight88 a b (block i)
      else 0 := by
  have inv : ∀ l, phMate (phMate l) = l := by decide +kernel
  have orient : ∀ l, (l,phMate l) = edge (block l) ∧ l < phMate l ∨
      (phMate l,l) = edge (block l) ∧ phMate l < l := by decide +kernel
  by_cases e : j = phMate i
  · subst j
    rw [if_pos rfl]
    have eq := phActive a b (block i)
    rcases orient i with ⟨h,lt⟩|⟨h,gt⟩
    · rw [← h] at eq
      rw [if_pos lt,CPair.coeff,pair_neg10]
      exact congrArg Neg.neg eq
    rw [← h] at eq
    rw [if_neg (not_lt.mpr gt.le),CPair.coeff]
    exact eq
  rw [if_neg e]
  have z : missing (phState a b) i j = 0 := by
    rcases lt_trichotomy i j with l|rfl|l
    · exact phZero a b i j l e
    · exact missing_diag _ _
    rw [missing_sym]
    exact phZero a b j i l (fun s => e (by rw [s,inv]))
  rw [missing,phLoaded] at z
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp z)

def pairedTake88 (m : Fin 5) (X : Space) :=
  take (edge m).2 (take (edge m).1 X)

theorem sparseKill (a : ℂ) (b : ℝ) :
    CPair.kill (CPair.polar (phSpace a b)) (phSpace a b) =
      ∑ m, (-pairWeight88 a b m) • pairedTake88 m (phSpace a b) := by
  simp only [CPair.kill,CPair.dns,CPair.polar,starRingEnd_self_apply,singleEdge88,ite_smul,
    zero_smul,sum_ite_eq',mem_univ,if_true]
  simp (config := {decide := true}) [Fin.sum_univ_succ,phMate,PairLift.block,pairedTake88,edge]
  rw [Fock16.take_take 0 1,Fock16.take_take 2 3,Fock16.take_take 4 5,
      Fock16.take_take 6 7,Fock16.take_take 8 9]
  module

open Finset
open PairLift (blade block edge)
open YangOrbit (signI)
set_option maxHeartbeats 15000000
set_option maxRecDepth 11500

def smallArm (l : Fin 5) : Finset Orb := {(edge l).1,(edge l).2}

def joinedPair (i j : Fin 5) : Orb :=
  (![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]] :
    Fin 5 → Fin 5 → Orb) i j

theorem takeArm (a : ℂ) (b : ℝ) (i j : Fin 5) :
    pairedTake88 i (phSpace a b) (smallArm j) =
      if i=j then 0 else phVec a b (joinedPair i j) := by
  have prop : ∀ i j, i ≠ j →
      (edge i).2 ∉ smallArm j ∧ (edge i).1 ∉ insert (edge i).2 (smallArm j) ∧
      insert (edge i).1 (insert (edge i).2 (smallArm j)) = blade (joinedPair i j) ∧
      signI (edge i).2 (smallArm j) = 1 ∧ signI (edge i).1 (insert (edge i).2 (smallArm j)) = 1 :=
    by decide +kernel
  rw [pairedTake88,take_at,take_at]
  by_cases h : i=j
  · subst j
    simp [smallArm]
  obtain ⟨r,s,t,u,v⟩ := prop i j h
  have sgI (k : Orb) (S : Finset Orb) : sg k S = (signI k S : ℂ) := by simp [sg,signI]
  rw [if_neg r,if_neg s,if_neg h,t,phAt,sgI,sgI,u,v]
  simp

theorem takeOther (a : ℂ) (b : ℝ) (i : Fin 5) (S : Finset Orb)
    (out : ∀ j, smallArm j ≠ S) : pairedTake88 i (phSpace a b) S = 0 := by
  have prop : ∀ i k, (edge i).1 ∈ blade k → (edge i).2 ∈ blade k →
      ∃ j, smallArm j = ((blade k).erase (edge i).1).erase (edge i).2 := by decide +kernel
  rw [pairedTake88,take_at,take_at]
  by_cases h : (edge i).2 ∈ S
  · rw [if_pos h]
  by_cases e : (edge i).1 ∈ insert (edge i).2 S
  · rw [if_pos e,if_neg h,mul_zero]
  have z : ∀ k, blade k ≠ insert (edge i).1 (insert (edge i).2 S) := by
    intro k q
    obtain ⟨j,r⟩ := prop i k (by simp [q]) (by simp [q])
    rw [q,erase_insert e,erase_insert h] at r
    exact out j r
  rw [phOutside a b _ z]
  simp

theorem killAt (a : ℂ) (b : ℝ) (j : Fin 5) :
    CPair.kill (CPair.polar (phSpace a b)) (phSpace a b) (smallArm j) =
    if j<2 then -12*(a+1)*b^3 else -4*(a+5)*b^3 := by
  rw [sparseKill,eval_sum]
  simp only [PiLp.smul_apply,smul_eq_mul,takeArm]
  fin_cases j <;> simp (config := {decide := true}) [Fin.sum_univ_succ,joinedPair,
    phVec,pairWeight88] <;> ring

end Seven
#check Seven.singleEdge88
#print axioms Seven.singleEdge88
#check Seven.sparseKill
#print axioms Seven.sparseKill
#check Seven.takeArm
#print axioms Seven.takeArm
#check Seven.takeOther
#print axioms Seven.takeOther
#check Seven.killAt
#print axioms Seven.killAt
