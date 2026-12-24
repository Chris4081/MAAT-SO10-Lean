import FermionGeometry.BE16
import FermionGeometry.TopMap16
noncomputable section
namespace BF16
open Fields16 Fock16 Slices16 DeletionFock16 Factor16 Holes16
open TopMap16 (L top)
set_option maxHeartbeats 4400000
def Frow (X : X10) (k : Fin 4) := row X {k}
def projected (X : X10) := TopMap16.K (top X) (top (block X 2))

theorem piece {X : X10} (hx : grade 4 X) (i j : Fin 6) (k : Fin 4) :
    phase {k}ᶜ * pair (row (put (last i) (block X 1)) {k}ᶜ)
        (row (put (last j) (block X 3)) ({k}ᶜ : Face4)ᶜ) =
      Phi16.vol (put i (put j (create (bvec X k) (Frow X k)))) := by
  have ph : phase ({k}ᶜ : Face4) = (-1:ℂ)^k.val := by
    have kn : phase (Finset.univ : Face4) = 1 := by
      simp only [phase,sg,show (Finset.univ : Face4)={0,1,2,3} by decide]
      simp (config := {decide := true})
    have eq : insert k ({k}ᶜ : Face4) = Finset.univ := by ext; simp
    have p := phase_step ({k}ᶜ : Face4) k (by simp)
    rw [eq,kn] at p
    have sg0 : sg k Finset.univ = (-1:ℂ)^k.val := by
      fin_cases k <;> simp only [sg,show (Finset.univ : Face4) = {0,1,2,3} by decide] <;>
        simp (config := {decide := true})
    rw [← eq,sg_self] at sg0
    rw [sg0,compl_compl,show sg k {k}=1 by simp [sg],mul_one,one_mul] at p
    exact p.symm
  have c : ({k}ᶜ : Face4).card = 3 := by simp [Finset.card_compl]
  rw [ph,compl_compl,row_put_out,row_put_out,c,Finset.card_singleton,row_block,row_block,c,
    Finset.card_singleton,if_pos (by decide),if_pos (by decide),vector hx k]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,pair_put,pair_create,pvac]
  rw [BE16.swap,map_neg,BE16.swap,map_neg,map_neg,neg_neg]
  unfold Frow
  have w : (-1:ℂ)^k.val * (-1:ℂ)^k.val = 1 := by
    rw [← mul_pow,neg_one_mul,neg_neg,one_pow]
  linear_combination Phi16.vol (put i (put j (create (bvec X k) (row X {k})))) * w

theorem bf {X : X10} (hx : grade 4 X) (i j : Fin 6) :
    both X 1 3 (last i) (last j) =
      2 * Phi16.vol (put i (put j (Cost16.BF (bvec X) (Frow X)))) := by
  rw [both_eq,term,factor,Cost16.BF,map_sum,map_sum,map_sum]
  congr 1
  let f : Fin 4 → Face4 := fun k => {k}ᶜ
  have inj : Function.Injective f := by intro k l; simp [f]
  simp_rw [← piece hx i j]
  have sub : Finset.univ.image f ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset sub,Finset.sum_image inj.injOn]
  · intro s _ h
    have ne : 4-s.card ≠ 1 := by
      intro c
      have n : (sᶜ : Face4).card = 1 := by rw [Finset.card_compl];simpa using c
      obtain ⟨k,hk⟩ := Finset.card_eq_one.mp n
      apply h
      exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,by simp [f,← hk]⟩
    rw [row_put_out,row_block,if_neg ne]
    simp

theorem top_eq {X : X10} (hx : grade 4 X) :
    top X = (2*amp X) • L (outer X) + (2:ℂ) • L (Cost16.BF (bvec X) (Frow X)) +
      top (block X 2) := by
  ext ⟨i,j⟩ : 1
  have get (W : X10) : top W (i,j) = if i<j then coeff W (last i) (last j) else 0 := rfl
  simp only [get,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,TopMap16.L_apply]
  split
  · rw [out_m,BE16.ae hx,bf hx]
    rfl
  · ring

theorem estimate {X : X10} (hx : grade 4 X) (J : Inn →ₗ[ℂ] Out) (D : CF16.Basis4 Inn)
    (hj : CF16.mass basis J = 1) (ln : 0 ≤ CF16.top D J)
    (spec : ∀ Z : Ext, grade 4 Z →
      ∑ i, ‖create (J (basis i)) Z‖^2 ≤ CF16.top D J * ‖Z‖^2) :
    Cost16.Cost (mass first X 0) (mass first X 1) (mass first X 3) (mass first X 4)
      (projected X) (CF16.top D J) ‖top X‖ (Cost16.r (fun i => J (basis i)) (bvec X) (outer X)) := by
  obtain ⟨h,hh,t⟩ := TopMap16.joint _ _ _ _ _ (top_eq hx)
  rw [massA hx,massB hx,Blocks16.mass_F,Blocks16.mass_E]
  unfold CF16.mass
  simp_rw [Blocks16.F_apply]
  exact Cost16.cost _ _ (Frow X) h _ _ hh hj ln spec t

end BF16
