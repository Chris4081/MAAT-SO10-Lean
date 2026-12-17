import MAATSO10.Interpolation
import MAATSO10.TableA
import MAATSO10.TableB
import MAATSO10.TableC
import MAATSO10.TableD
noncomputable section
namespace MAAT

set_option linter.unusedSimpArgs false in
theorem probe_table (v : ℝ) : ProbeTable v := by
  intro d p z w
  let F : Four → ℝ := fun x => d*D x+p*P x+z*Z4 x
  have hf : QuartF F := ((QuartF.scale d quart_D).add (QuartF.scale p quart_P)).add
    (QuartF.scale z quart_Z)
  have he : angular d p z w = fun x => F x + w*C x := rfl
  have hu : data4 unitBlade = (1,0,0,0,0) := rRefdata
  simp only [data4,Prod.mk.injEq] at hu
  refine ⟨?_,?_,?_,?_⟩
  · rw [he,interpolation hf]
    have ev : y₀ = integerForm vAf := rfl
    have hv := vAdata
    rw [← ev] at hv
    simp only [data4,Prod.mk.injEq] at hv
    have ep : unitBlade + y₀ = integerForm pAf := by
      funext i
      simp only [y₀,y₁,ypm,line,unitBlade,single,simpleCoeff,integerForm,
        Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,pAf]
      split_ifs <;> first | (exfalso; omega) | norm_num
    have hp := pAdata
    rw [← ep] at hp
    simp only [data4,Prod.mk.injEq] at hp
    have em : unitBlade - y₀ = integerForm mAf := by
      funext i
      simp only [y₀,y₁,ypm,line,unitBlade,single,simpleCoeff,integerForm,
        Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mAf]
      split_ifs <;> first | (exfalso; omega) | norm_num
    have hm := mAdata
    rw [← em] at hm
    simp only [data4,Prod.mk.injEq] at hm
    simp only [F,hv,hp,hm,hu]; ring
  · rw [he,interpolation hf]
    have ev : y₁ = integerForm vBf := rfl
    have hv := vBdata
    rw [← ev] at hv
    simp only [data4,Prod.mk.injEq] at hv
    have ep : unitBlade + y₁ = integerForm pBf := by
      funext i
      simp only [y₀,y₁,ypm,line,unitBlade,single,simpleCoeff,integerForm,
        Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,pBf]
      split_ifs <;> first | (exfalso; omega) | norm_num
    have hp := pBdata
    rw [← ep] at hp
    simp only [data4,Prod.mk.injEq] at hp
    have em : unitBlade - y₁ = integerForm mBf := by
      funext i
      simp only [y₀,y₁,ypm,line,unitBlade,single,simpleCoeff,integerForm,
        Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mBf]
      split_ifs <;> first | (exfalso; omega) | norm_num
    have hm := mBdata
    rw [← em] at hm
    simp only [data4,Prod.mk.injEq] at hm
    simp only [F,hv,hp,hm,hu]; ring
  · rw [he,interpolation hf]
    have ev : (ypm 1) = integerForm vCf := by
      funext i
      simp only [y₀,y₁,ypm,line,unitBlade,single,simpleCoeff,integerForm,
        Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,vCf]
      split_ifs <;> first | (exfalso; omega) | norm_num
    have hv := vCdata
    rw [← ev] at hv
    simp only [data4,Prod.mk.injEq] at hv
    have ep : unitBlade + (ypm 1) = integerForm pCf := by
      funext i
      simp only [y₀,y₁,ypm,line,unitBlade,single,simpleCoeff,integerForm,
        Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,pCf]
      split_ifs <;> first | (exfalso; omega) | norm_num
    have hp := pCdata
    rw [← ep] at hp
    simp only [data4,Prod.mk.injEq] at hp
    have em : unitBlade - (ypm 1) = integerForm mCf := by
      funext i
      simp only [y₀,y₁,ypm,line,unitBlade,single,simpleCoeff,integerForm,
        Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mCf]
      split_ifs <;> first | (exfalso; omega) | norm_num
    have hm := mCdata
    rw [← em] at hm
    simp only [data4,Prod.mk.injEq] at hm
    simp only [F,hv,hp,hm,hu]; ring
  · rw [he,interpolation hf]
    have ev : (ypm (-1)) = integerForm vDf := by
      funext i
      simp only [y₀,y₁,ypm,line,unitBlade,single,simpleCoeff,integerForm,
        Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,vDf]
      split_ifs <;> first | (exfalso; omega) | norm_num
    have hv := vDdata
    rw [← ev] at hv
    simp only [data4,Prod.mk.injEq] at hv
    have ep : unitBlade + (ypm (-1)) = integerForm pDf := by
      funext i
      simp only [y₀,y₁,ypm,line,unitBlade,single,simpleCoeff,integerForm,
        Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,pDf]
      split_ifs <;> first | (exfalso; omega) | norm_num
    have hp := pDdata
    rw [← ep] at hp
    simp only [data4,Prod.mk.injEq] at hp
    have em : unitBlade - (ypm (-1)) = integerForm mDf := by
      funext i
      simp only [y₀,y₁,ypm,line,unitBlade,single,simpleCoeff,integerForm,
        Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mDf]
      split_ifs <;> first | (exfalso; omega) | norm_num
    have hm := mDdata
    rw [← em] at hm
    simp only [data4,Prod.mk.injEq] at hm
    simp only [F,hv,hp,hm,hu]; ring
theorem quartic_independence (q d p z : ℝ)
    (h : ∀ x, q*N x^2 + angular d p z 0 x = 0) :
    q = 0 ∧ d = 0 ∧ p = 0 ∧ z = 0 :=
  quartic_independence_of_table (probe_table 1) q d p z h

end MAAT
