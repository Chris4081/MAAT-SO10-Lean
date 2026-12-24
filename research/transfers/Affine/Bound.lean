import Affine.Occupation
import Global.Natural

/- Natural occupations and the unrestricted complex affine bound. -/
noncomputable section
namespace CPair
open Fock16 Purity16 Paper16
set_option maxHeartbeats 3200000

theorem data (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) :
    ∃ U : Orbit16.Matrix10, Unitary16.Unitary U ∧
    let y := load (Cut16.move U x)
    grade 4 y ∧ ‖y‖^2 = 1 ∧ Antitone (occ y) ∧ (∀ i, occ y i ∈ Set.Icc (0:ℝ) 1) ∧
      (∑ i, occ y i) = 4 ∧ (∑ i, occ y i ^ 2) = 16 * P₁ x ∧
      wt (coeff y) = 2-32*P₁ x+36*P₂ x ∧
      (∀ i j : Orb, i ≠ j → gamma (tensor y) 1 (fun _ => i) (fun _ => j) = 0) := by
  obtain ⟨U,hu,anti,nn,tr,tr2,diag⟩ := NaturalOrbitals.exists_rotation x unit
  let a := Cut16.move U x
  let y := load a
  have n : ‖y‖^2 = 1 := (load_norm a).trans ((Cut16.norm_preserved U hu x).trans unit)
  have e : NaturalOrbitals.t a = occ y := by
    funext i
    rw [NaturalOrbitals.t_eq,occ_diagonal _ (load_grade a)]
  rw [e] at tr tr2 anti nn
  refine ⟨U,hu,load_grade _,n,anti,?_,tr,tr2,?_,diag⟩
  · intro i
    have q := putnorm y i
    rw [n] at q
    exact ⟨nn i,by linarith only [q,sq_nonneg ‖Fock16.put i y‖]⟩
  · rw [weight,fock_purity y (load_grade a) n]
    obtain ⟨u,v⟩ := Cut16.unchanged U hu x
    change 2-32*P₁ (Cut16.move U x)+36*P₂ (Cut16.move U x) = _
    rw [u,v]

def loss (x : Space) (i : Orb) := 6*occ x i*(1-occ x i)-inc x i
theorem loss_nonneg {x : Space} (hx : grade 4 x) (n : ‖x‖^2=1) (i : Orb) :
    0 ≤ loss x i := sub_nonneg.mpr (by simpa only [n] using incident x hx i)

theorem loss_sum (x : Space) (p q : ℝ) (tr : ∑ i, occ x i = 4)
    (tr2 : ∑ i, occ x i ^ 2 = 16*p) (w : wt (coeff x) = 2-32*p+36*q) :
    (∑ i, loss x i) = 8*(1+20*p-36*q) := by
  have e (i : Orb) : loss x i = 6*(occ x i - occ x i^2)-inc x i := by
    unfold loss;ring
  simp only [e,Finset.sum_sub_distrib,← Finset.mul_sum,count_inc,tr,tr2,w]
  ring

/-- All 210 complex amplitudes. The only hypothesis is normalization. -/
theorem affine (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) :
    36 * P₂ x ≤ 1 + 20 * P₁ x := by
  obtain ⟨U,_,hx,n,_,_,tr,tr2,w,_⟩ := data x unit
  have q := Finset.sum_nonneg (s:=Finset.univ) fun i _ => loss_nonneg hx n i
  rw [loss_sum _ _ _ tr tr2 w] at q
  linarith only [q]

theorem saturated {x : Space} (hx : grade 4 x) (n : ‖x‖^2=1)
    {p q : ℝ} (tr : ∑ i, occ x i = 4) (tr2 : ∑ i, occ x i ^ 2 = 16*p)
    (w : wt (coeff x) = 2-32*p+36*q) (h : 36*q = 1+20*p) (i : Orb) :
    inc x i = 6*occ x i*(1-occ x i) := by
  have b := Finset.single_le_sum (f:=loss x) (fun j _ => loss_nonneg hx n j) (Finset.mem_univ i)
  rw [loss_sum _ _ _ tr tr2 w,h] at b
  have c := loss_nonneg hx n i
  unfold loss at b c
  linarith only [b,c]

#print axioms data
#print axioms affine
end CPair
