import TightCut

noncomputable section
namespace LinearF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4500000

/-- Only the loss after returning to the ORIGINAL field enters the score. -/
theorem penalty (x z : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (f : Equiv.Perm Orb) (hz : ToPair.paired z f) (nz : N z ≤ 1)
    (s : |S x-S z| ≤ 16*(1-N z)) (w : |W x-W z| ≤ 16*(1-N z)) :
    972*P₂ x - 89 ≤ 6200*(1-N z) := by
  let r := 1-N z
  have rp : 0 ≤ r := sub_nonneg.mpr nz
  by_cases rl : r ≤ 1/3600
  · obtain ⟨y,ny,same,wy,sy,ys⟩ := scaled z (by unfold r at rl;linarith only [rl]) nz
    have hp : ToPair.paired y f := fun A a => hz A ((same A).mp a)
    have ee := trace_pair y f hp
    have sx : S x = 56/27 := by rw [S_purity,p];norm_num
    have u := BasisF.Cloud.robust_paired y f hp ny r rp rl
      (by unfold r;linarith only [sx,(abs_le.mp s).2,sy,ee])
      (by unfold r;linarith only [sx,(abs_le.mp s).1,ys,ee])
    have e : 972*P₂ x = 58+27*W x := Attack91.score x n p
    unfold r at u rp
    linarith only [e,u,wy,(abs_le.mp w).2,rp]
  unfold r at rl
  linarith only [rl,unrestrictedTight x n p]

/-- Every lost coordinate can be charged to a retained incident blade. -/
theorem return_original (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (b : 89 < 972*P₂ x) (g : Mask) (d : N (gone x g) ≤ 1/729)
    (clean : ¬ Meet (stay x g) 1) :
    ∃ z : Input, 972*P₂ x-89 ≤ 6200*(1-N z) ∧
      ∀ k, z k ≠ x k → load (stay x g) (numbering k).val = 0 ∧
        ∃ B, load (stay x g) B ≠ 0 ∧ ((numbering k).val ∩ B).card = 1 := by
  let v := stay x g
  have eq : N v + N (gone x g) = 1 := (conserve x g).trans n
  have nn : 0 ≤ N (gone x g) := sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨y,ny,same,w,_⟩ := scaled v (by linarith only [eq,d]) (by linarith only [eq,nn])
  have nc : ¬ Meet y 1 := by
    rintro ⟨A,B,a,c,e⟩
    exact clean ⟨A,B,(same A).mp a,(same B).mp c,e⟩
  have yy : 1 < W y := by
    have sc : 972*P₂ x = 58+27*W x := Attack91.score x n p
    have k : W x ≤ W v + 4/27 := mask_w x n g d
    linarith only [sc,b,k,w]
  obtain ⟨f,hp⟩ := paired_large y ny yy nc
  obtain ⟨z,nz,hz,hk,sz,wz⟩ := filter_chart x n f univ
  have paired : ToPair.paired z f :=
    (pair_coords z f).mpr fun k a i => hz k a i (mem_univ _)
  refine ⟨z,penalty x z n p f paired nz sz wz,?_⟩
  intro k ne
  have bad : ¬ ∀ i, member f i k := fun h => ne (hk k fun i _ => h i)
  obtain ⟨B,hB,e⟩ := LinearF.witness y ny yy nc f hp k bad
  refine ⟨?_,B,(same B).mp hB,e⟩
  by_contra h
  exact bad (hp _ ((same _).mpr h))

end LinearF
#check LinearF.penalty
#print axioms LinearF.penalty
#check LinearF.return_original
#print axioms LinearF.return_original
