import Orbit89.Action

/- Compactness of states at fixed one-body purity gives a qualitative
   modulus for the spectral envelope. Use the occupation in a fixed
   four-dimensional block on the compact set. A sorted natural frame is
   needed only afterwards, not as a continuous function of the input. -/
noncomputable section
namespace Orbit89
open Paper16 Purity16 Orbit16 Attack91
set_option maxHeartbeats 4200000

def displayed (x : Input) := FourCut.occupation (load x)

theorem load_continuous (s : Finset Orb) : Continuous (fun x : Input => load x s) := by
  change Continuous (fun x : Input =>
    if hs : s.card = 4 then x (numbering.symm ⟨s,hs⟩) else 0)
  by_cases h : s.card = 4
  · simp only [dif_pos h]
    exact continuous_apply _
  · simp only [dif_neg h]
    exact continuous_const

theorem displayed_continuous : Continuous displayed := by
  unfold displayed FourCut.occupation
  apply continuous_finset_sum
  intro i _
  simp only [CPair.occ_sum]
  apply continuous_finset_sum
  intro s _
  by_cases a : DeletionFock16.first i ∈ s
  · simp only [if_pos a]
    exact (load_continuous _).norm.pow 2
  · simp only [if_neg a]
    exact continuous_const

theorem rotated_continuous (U : Matrix10) (i : Fin 210) :
    Continuous (fun x : Input => Cut16.move U x i) := by
  unfold Cut16.move compress
  apply continuous_const.mul
  unfold Unitary16.act
  apply continuous_finset_sum
  intro a _
  apply continuous_const.mul
  unfold tensor
  apply Continuous.div_const
  exact continuous_const.mul (load_continuous _)

def excluded (y : Input) (ε : ℝ) : Set Input :=
  (PairLift.fields ∩ {x : Input | displayed x ≤ 8/3}) ∩
    ⋂ U : Matrix10, ⋂ _ : Unitary16.Unitary U,
      {x : Input | ε ≤ ∑ i, ‖Cut16.move U x i - y i‖^2}

theorem excluded_compact (y : Input) (ε : ℝ) : IsCompact (excluded y ε) := by
  apply (PairLift.compact.inter_right (isClosed_le displayed_continuous continuous_const)).inter_right
  apply isClosed_iInter
  intro U
  apply isClosed_iInter
  intro _
  apply isClosed_le continuous_const
  apply continuous_finset_sum
  intro i _
  exact ((rotated_continuous U i).sub continuous_const).norm.pow 2

def deficit (x : Input) := 58 + 27 * Dual89.cap (displayed x) - 972 * P₂ x

theorem deficit_continuous : Continuous deficit := by
  have p : Continuous P₂ := PairLift.continuous_purity 2
  have t := displayed_continuous
  unfold deficit Dual89.cap
  fun_prop

def AtReference (y : Input) : Prop :=
  ∀ x : Input, (∑ i, ‖x i‖^2) = 1 → P₁ x = 7/54 →
    FourCut.occupation (load x) = 8/3 → 972*P₂ x = 89 →
    ∃ U : Matrix10, Unitary16.Unitary U ∧ Cut16.move U x = y

theorem strict_deficit (y : Input) (classify : AtReference y)
    (ε : ℝ) (eps : 0 < ε) (x : Input) (hx : x ∈ excluded y ε) : 0 < deficit x := by
  obtain ⟨⟨⟨n,p⟩,hi⟩,no⟩ := hx
  change FourCut.occupation (load x) ≤ 8/3 at hi
  have a := Attack91.score x n p
  have t := (load_norm x).trans n
  have eq : CPair.wt (CPair.coeff (load x)) = Geom16.W (load x) := by
    rw [CPair.weight,DeletionFock16.split_total]
  unfold deficit displayed
  rcases le_or_gt 2.584 (FourCut.occupation (load x)) with lo|lo
  · rcases hi.eq_or_lt with he|hl
    · have g := Dual89.geometric _ (load_grade x) t lo hi
      rw [he,Dual89.cap] at g ⊢
      by_contra! h
      have s : 972*P₂ x = 89 := by linarith only [g,eq,a,h,sq_nonneg (FourCut.Vout (load x))]
      obtain ⟨U,hu,hxy⟩ := classify x n p he s
      have b : ε ≤ ∑ i, ‖Cut16.move U x i - y i‖^2 :=
        Set.mem_iInter.mp (Set.mem_iInter.mp no U) hu
      simp [hxy] at b
      exact eps.not_ge b
    · have g := Dual89.strict_cap _ (load_grade x) t lo hl
      linarith only [g,eq,a]
  · have g := lt_of_lt_of_le (Attack91.wedge x n p)
      ((show (11:ℝ)/9 ≤ Dual89.cap 2.584 by norm_num [Dual89.cap]).trans
        (Dual89.mono lo.le (by norm_num)))
    linarith only [a,g]

theorem uniform_deficit (y : Input) (classify : AtReference y)
    (ε : ℝ) (eps : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ excluded y ε, η ≤ deficit x := by
  by_cases b : (excluded y ε).Nonempty
  · obtain ⟨u,hu,hm⟩ :=
      (excluded_compact y ε).exists_isMinOn b deficit_continuous.continuousOn
    exact ⟨deficit u,strict_deficit y classify ε eps u hu,fun _ h => hm h⟩
  · exact ⟨1,by norm_num,fun x h => (b ⟨x,h⟩).elim⟩

theorem away (y : Input) (classify : AtReference y) (ε : ℝ) (eps : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : Input, (∑ i, ‖x i‖^2) = 1 → P₁ x = 7/54 →
      (∀ U : Matrix10, Unitary16.Unitary U → ε ≤ ∑ i, ‖Cut16.move U x i - y i‖^2) →
      972*P₂ x + η ≤ 89 + 27*Dual89.distanceSq x + (3645/512)*Dual89.distanceSq x^2 := by
  obtain ⟨η,pos,d⟩ := uniform_deficit y classify ε eps
  refine ⟨η,pos,?_⟩
  intro x n p far
  obtain ⟨U,hu,_,_,_,_,_,_,_,_,l⟩ := frame x n
  obtain ⟨pu,qu⟩ := Cut16.unchanged U hu x
  have hx : Cut16.move U x ∈ excluded y ε := by
    refine ⟨⟨⟨(Cut16.norm_preserved U hu x).trans n,pu.trans p⟩,?_⟩,?_⟩
    · exact l.trans_le (Dual89.variance x n p).2
    · refine Set.mem_iInter.mpr fun V => Set.mem_iInter.mpr fun hv => ?_
      have e := far (comp V U) (comp_unitary V U hv hu)
      rw [move_comp] at e
      exact e
  have e := d _ hx
  rw [deficit,displayed,l,qu,Dual89.cap] at e
  rw [(Dual89.variance x n p).1]
  linarith only [e]

theorem nearby (y : Input) (classify : AtReference y) (ε : ℝ) (eps : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Input, (∑ i, ‖x i‖^2) = 1 → P₁ x = 7/54 →
      8/3-δ ≤ L₄ x → 89-δ ≤ 972*P₂ x →
      ∃ U : Matrix10, Unitary16.Unitary U ∧ ∑ i, ‖Cut16.move U x i - y i‖^2 < ε := by
  obtain ⟨η,pos,d⟩ := away y classify ε eps
  let δ : ℝ := min (1/8) (η/27)
  have pd : 0 < δ := lt_min (by norm_num) (by positivity)
  have md : δ ≤ 1/8 := min_le_left _ _
  have gap : δ ≤ η/27 := min_le_right _ _
  refine ⟨δ,pd,?_⟩
  intro x n p l s
  by_contra! far
  have e := d x n p far
  obtain ⟨v,u⟩ := Dual89.variance x n p
  rw [v] at e
  have q := pow_le_pow_left₀ (sub_nonneg.mpr u) (show 8/3-L₄ x ≤ δ by linarith only [l]) 2
  linarith only [e,s,l,q,gap,pd,mul_le_mul_of_nonneg_left md pd.le]

#print axioms load_continuous
#print axioms displayed_continuous
#print axioms rotated_continuous
#print axioms excluded_compact
#print axioms deficit_continuous
#print axioms strict_deficit
#print axioms uniform_deficit
#print axioms away
#print axioms nearby
end Orbit89
