import Dual89.Summary
import Dual89.Example

/- Tests and consequences of the supplied theorems. No edits to the source files. -/
noncomputable section
namespace EndpointAudit
open Paper16 Purity16 PairBox PairLift Attack91 Dual89 DeletionFock16
set_option maxHeartbeats 6500000
set_option maxRecDepth 10000

def vec (a t : ℝ) : PairAmp := ![a*t,t,t,t,t,t,t,t,t,t]

def blocks (x : Input) : Prop :=
  mass first (load x) 0 = 1/2 ∧ mass first (load x) 1 = 0 ∧
  mass first (load x) 2 = 1/3 ∧ mass first (load x) 3 = 0 ∧ mass first (load x) 4 = 1/6

def fixed (x : Input) : Prop :=
  (∑ i, ‖x i‖^2) = 1 ∧ P₁ x = 7/54 ∧ L₄ x = 8/3 ∧
  Attack91.spectrum x = reference ∧ distanceSq x = 0 ∧ blocks x

lemma masses (a t : ℝ) (ta : (a*t)^2 = 1/2) (s : t^2 = 1/18) :
    blocks (lift (vec a t)) := by
  let v := vec a t
  have formula (k : ℕ) : mass first (load (lift v)) k =
      ∑ i, if miss first (blade i) = k then v i^2 else 0 := by
    rw [loaded,DeletionFock16.mass,sum_on v _ (by intro i h; simp [h])]
    simp only [at_blade,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have code : (fun i => miss first (blade i)) = ![0,2,2,2,2,2,2,4,4,4] := by
    funext i
    fin_cases i <;> decide +kernel
  have key (i : Fin 10) : miss first (blade i) = (![0,2,2,2,2,2,2,4,4,4] : Fin 10 → ℕ) i :=
    congrFun code i
  change blocks (lift v)
  unfold blocks
  rw [formula,formula,formula,formula,formula]
  simp [key, Fin.sum_univ_succ,v,vec,ta,s]
  all_goals norm_num

lemma signed (a t : ℝ) (ha : a^2 = 9) (s : t^2 = 1/18) :
    fixed (lift (vec a t)) ∧ 972*P₂ (lift (vec a t)) = 77+4*a := by
  have ta : (a*t)^2 = 1/2 := by rw [mul_pow,ha,s]; norm_num
  have de : degree (vec a t) = ![2/3,2/3,2/9,2/9,2/9] := by
    funext j
    fin_cases j <;> simp [degree,vec,ta,s] <;> norm_num
  have adm : admissible (vec a t) (8/3) := by
    unfold admissible
    rw [de]
    norm_num [Fin.sum_univ_succ,vec,ta,s,ha]
  have g : PairBox.gap (vec a t) := by rw [PairBox.gap,de]; simp; norm_num
  obtain ⟨n,p,_,q⟩ := realizes _ _ adm g
  have l : L₄ (lift (vec a t)) = 8/3 := by
    obtain ⟨_,_,_,_,eq,_,tr,_⟩ := frame _ n
    rw [eq] at tr
    apply sort_values _ (ordered _) tr
    intro i
    obtain ⟨j,h⟩ := entry_value (vec a t) i
    rw [h,de]
    generalize PairLift.block j = b
    fin_cases b <;> norm_num
  have d : distanceSq (lift (vec a t)) = 0 := by rw [(variance _ n p).1,l]; ring
  refine ⟨⟨n,p,l,(endpoint_iff _ n p).mp l,d,masses _ _ ta s⟩,?_⟩
  rw [q]
  simp [value,PairBox.W,haf,Fin.sum_univ_succ,vec]
  have q4 : t^4=(1/18)^2 := by rw [←s];ring
  linarith only [q4, ha, congrArg (fun r : ℝ => r*t^4) ha,
    congrArg (fun r : ℝ => a*r) q4]

theorem same_marginal :
    ∃ x y : Input, fixed x ∧ fixed y ∧
      gamma (tensor (load x)) 1 = gamma (tensor (load y)) 1 ∧
      972*P₂ x = 89 ∧ 972*P₂ y = 65 := by
  let t := Real.sqrt (1/18)
  have s : t^2 = 1/18 := Real.sq_sqrt (by norm_num)
  obtain ⟨u,h⟩ := signed 3 t (by norm_num) s
  obtain ⟨v,k⟩ := signed (-3) t (by norm_num) s
  refine ⟨_,_,u,v,?_,by linarith only [h],by linarith only [k]⟩
  have e : degree (vec 3 t) = degree (vec (-3) t) := by
    simp [degree,vec]
  ext i j : 1
  obtain ⟨i,rfl⟩ := NaturalOrbitals.slot.surjective i
  obtain ⟨j,rfl⟩ := NaturalOrbitals.slot.surjective j
  have l := entry (vec 3 t) i j
  rw [e, ←entry (vec (-3) t) i j] at l
  exact mul_left_cancel₀ (by norm_num : (4:ℂ) ≠ 0) l

theorem correct_endpoint (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (l : L₄ x = 8/3) :
    972*P₂ x = 89 ↔ ∃ U : Orbit16.Matrix10, Unitary16.Unitary U ∧
      let y := load (Cut16.move U x)
      CPair.Diagonal y ∧ CPair.occ y = reference ∧ profile y := by
  constructor
  · exact equality_case x n p l
  rintro ⟨U,hu,_,_,_,_,_,_,_,m,v,y,_⟩
  have a := (Cut16.norm_preserved U hu x).trans n
  have b := (Cut16.unchanged U hu x).1.trans p
  have w := Attack91.score _ a b
  rw [←(Cut16.unchanged U hu x).2,w]
  have h := FourCut.split (load (Cut16.move U x))
  rw [m,v,y] at h
  rw [CPair.weight,DeletionFock16.split_total] at h
  change Geom16.W (load (Cut16.move U x)) = _ at h
  linarith only [h]

end EndpointAudit
#check EndpointAudit.same_marginal
#print axioms EndpointAudit.same_marginal
#check EndpointAudit.correct_endpoint
#print axioms EndpointAudit.correct_endpoint
#check EndpointAudit.masses
#print axioms EndpointAudit.masses
#check EndpointAudit.signed
#print axioms EndpointAudit.signed
