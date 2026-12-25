import Orbit89.Price

/- Exact identity for the remaining global question. The geometric costs on
   the left are individually nonnegative. They contain no purity objective
   as an assumption, and the balance reduces to 0 = 0 on the witness. -/
noncomputable section
namespace Orbit89
open Purity16 Fock16 DeletionFock16 FourCut
set_option maxHeartbeats 4800000

theorem outer_isometry (x : TopMap16.Ext) (hx : grade 4 x) :
    ‖TopMap16.L x‖^2 = ‖x‖^2 := by
  let keys := Finset.univ.filter fun p : Fin 6 × Fin 6 => p.1 < p.2
  let omitPair := fun p : Fin 6 × Fin 6 => ({p.1,p.2} : Finset (Fin 6))ᶜ
  have inj : Set.InjOn omitPair (↑keys) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd eq
    have hu : a<b := (Finset.mem_filter.mp hab).2
    have hv : c<d := (Finset.mem_filter.mp hcd).2
    have e : ({a,b} : Finset (Fin 6)) = {c,d} := by
      simpa [omitPair] using congrArg (fun s => sᶜ) eq
    have ha : a ∈ ({c,d} : Finset (Fin 6)) := by rw [← e]; simp
    have hb : b ∈ ({c,d} : Finset (Fin 6)) := by rw [← e]; simp
    simp at ha hb
    exact Prod.ext (by dsimp;omega) (by dsimp;omega)
  have covers (s : Finset (Fin 6)) (h : s.card = 4) : s ∈ keys.image omitPair := by
    have c : sᶜ.card = 2 := by rw [Finset.card_compl,h];rfl
    obtain ⟨i,j,ne,e⟩ := Finset.card_eq_two.mp c
    rcases ne.lt_or_gt with a|a
    · exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩,
        by change ({i,j} : Finset (Fin 6))ᶜ = s; rw [← e,compl_compl]⟩
    · exact Finset.mem_image.mpr ⟨(j,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩,
        by change ({j,i} : Finset (Fin 6))ᶜ = s; rw [Finset.pair_comm,← e,compl_compl]⟩
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,
    ← Finset.sum_subset (Finset.subset_univ (keys.image omitPair)) (by
      intro s _ h
      rw [hx s (fun a => h (covers s a)),norm_zero,zero_pow (by decide : 2 ≠ 0)]),
    Finset.sum_image inj,Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  rintro ⟨a,b⟩ _
  by_cases h : a<b
  · rw [TopMap16.coord_norm x a b h,if_pos h]
  · simp [TopMap16.L_apply,h]

theorem exact_loss (x : Space) (hx : grade 4 x) :
    ‖TopMap16.top x - TopMap16.top (shrink x)‖^2 =
      (16/9)*mass first x 0*mass first x 4 := by
  have g : grade 4 (Fields16.outer x) := Slices16.grade_row hx ∅
  rw [shrink_top x hx,add_sub_cancel_left,norm_smul,norm_mul,mul_pow,mul_pow,
    Fields16.massA hx,Blocks16.mass_E,outer_isometry _ g]
  norm_num [Fields16.outer]

def incidentCost (x : Space) :=
  (∑ i, (6*CPair.occ x i*(‖x‖^2-CPair.occ x i) - CPair.inc x i))/8

theorem incident_eq (x : Space) (hx : grade 4 x) :
    incidentCost x = excess x := by
  have tr : ∑ i, CPair.occ x i = 4*‖x‖^2 := by
    simpa only [CPair.occ,Nat.cast_ofNat] using trace_take x hx
  rw [excess,yangDeficit,spread_sum x hx,incidentCost]
  simp only [CPair.count_inc,mul_sub,Finset.sum_sub_distrib,mul_assoc,
    ← Finset.mul_sum,← Finset.sum_mul,tr,← pow_two]
  ring

def topCost (x : Space) := ((6-occupation x)^2 - 12*M x^2)/30
def totalCost (x : Space) := incidentCost (shrink x) + vectorError x/10 + topCost x
def required (x : Space) :=
  (8/3-occupation x)^2/30 + 2*(8/3-occupation x)/9 +
  8*(mass first x 0-1/2)^2/3 + 4*mass first x 0*(mass first x 1 - mass first x 3)/3

theorem costs_nonneg (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1) :
    0 ≤ incidentCost (shrink x) ∧ 0 ≤ vectorError x ∧ 0 ≤ topCost x ∧ 0 ≤ totalCost x := by
  have i : 0 ≤ incidentCost (shrink x) := by
    rw [incident_eq _ (shrink_grade hx)]
    exact excess_nonneg _ (shrink_grade hx)
  have v : 0 ≤ vectorError x := sq_nonneg _
  have t : 0 ≤ topCost x := by
    have m := m_bound x hx
    rw [unit,mul_one] at m
    exact div_nonneg (sub_nonneg.mpr m) (by norm_num)
  exact ⟨i,v,t,add_nonneg (add_nonneg i (div_nonneg v (by norm_num))) t⟩

theorem ledger (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (tr2 : (∑ i, CPair.occ x i ^ 2) = 56/27) :
    CPair.wt (CPair.coeff x) + totalCost x = 31/27 + required x := by
  have t := total_mass first x
  rw [unit] at t
  have e : mass first x 4 = mass first x 0 + (2-occupation x+mass first x 1-mass first x 3)/2 := by
    linarith only [t,(four x hx unit).2.2.1]
  have pay := weighted_error (TopMap16.top x) (TopMap16.top (shrink x))
  rw [exact_loss x hx,e] at pay
  have y : Yout (shrink x) = Yout x := by simp only [Yout,yn,shrink_coeff]
  have v : Vout (shrink x) = Vout x := by simp only [Vout,vn,shrink_coeff]
  rw [totalCost,incident_eq _ (shrink_grade hx),excess,spread_exact x hx unit tr2,
    yangDeficit,shrink_norm,unit,FourCut.split,FourCut.split,v,y,topCost,
    vectorError,required,M,M]
  linarith only [pay]

theorem ledger_frame (x : Paper16.Input) (unit : ∑ i, ‖x i‖^2 = 1)
    (p : Paper16.P₁ x = 7/54) :
    ∃ U : Orbit16.Matrix10, Unitary16.Unitary U ∧
      let y := load (Cut16.move U x)
      CPair.Diagonal y ∧ CPair.occ y = Attack91.spectrum x ∧
      0 ≤ incidentCost (shrink y) ∧ 0 ≤ vectorError y ∧ 0 ≤ topCost y ∧
      972*Paper16.P₂ x - 89 = 27*(required y - totalCost y) := by
  obtain ⟨U,hu,hx,n,e,_,_,tr2,w,g,_⟩ := Attack91.frame x unit
  obtain ⟨i,v,t,_⟩ := costs_nonneg _ hx n
  refine ⟨U,hu,g,e,i,v,t,?_⟩
  have r := ledger _ hx n (by rw [tr2,p]; norm_num)
  rw [w] at r
  linarith only [r,Attack91.score x unit p]

/-- Open target as an exact equivalent over sorted natural frames. -/
theorem target_iff :
    IsGreatest {q : ℝ | ∃ x : Paper16.Input, (∑ i, ‖x i‖^2) = 1 ∧
       Paper16.P₁ x = 7/54 ∧ Paper16.P₂ x = q} (89/972) ↔
    ∀ x : Space, grade 4 x → ‖x‖^2 = 1 → CPair.Diagonal x → Antitone (CPair.occ x) →
      (∑ i, CPair.occ x i ^ 2) = 56/27 → required x ≤ totalCost x := by
  constructor
  · intro h x hx n d _ tr
    obtain ⟨z,rfl⟩ := load_surj _ hx
    have u := (load_norm z).symm.trans n
    have p : Paper16.P₁ z = 7/54 := by
      have diag : NaturalOrbitals.rho (tensor (load z)) =
          Matrix.diagonal (fun i => ((NaturalOrbitals.rho (tensor (load z)) i i).re : ℂ)) := by
        ext i j
        by_cases ij : i = j
        · subst j
          rw [Matrix.diagonal_apply_eq]
          simp only [NaturalOrbitals.rho,Matrix.submatrix_apply,gamma,Complex.mul_conj,
            Complex.re_sum,Complex.ofReal_re,Complex.ofReal_sum]
        rw [Matrix.diagonal_apply_ne _ ij]
        exact d i j ij
      have q := NaturalOrbitals.t_sq z _ diag
      have f : NaturalOrbitals.t z = CPair.occ (load z) := by
        funext i
        rw [NaturalOrbitals.t_eq,CPair.occ_diagonal _ hx]
      rw [f,tr] at q
      linarith only [q]
    have b : Paper16.P₂ z ≤ 89/972 := h.2 ⟨z,u,p,rfl⟩
    have r := ledger _ hx n tr
    rw [CPair.weight,split_total] at r
    change Geom16.W (load z) + _ = _ at r
    linarith only [r,b,Attack91.score z u p]
  · intro h
    obtain ⟨x,n,p,_,q⟩ := Dual89.attained
    refine ⟨⟨x,n,p,q⟩,?_⟩
    rintro _ ⟨y,u,v,rfl⟩
    obtain ⟨U,_,hx,ny,_,o,_,tr2,w,g,_⟩ := Attack91.frame y u
    have tr : (∑ i, CPair.occ (load (Cut16.move U y)) i ^ 2) = 56/27 := by
      rw [tr2,v];norm_num
    have r := ledger _ hx ny tr
    rw [w] at r
    linarith only [r,h _ hx ny g o tr,Attack91.score y u v]

end Orbit89
#check Orbit89.outer_isometry
#print axioms Orbit89.outer_isometry
#check Orbit89.exact_loss
#print axioms Orbit89.exact_loss
#check Orbit89.incident_eq
#print axioms Orbit89.incident_eq
#check Orbit89.costs_nonneg
#print axioms Orbit89.costs_nonneg
#check Orbit89.ledger
#print axioms Orbit89.ledger
#check Orbit89.ledger_frame
#print axioms Orbit89.ledger_frame
#check Orbit89.target_iff
#print axioms Orbit89.target_iff
