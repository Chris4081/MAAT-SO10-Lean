import Upper96.Variations

noncomputable section
namespace MAAT.Fock.Cap
open MAAT.Cone MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

lemma dsquare (a b c : ℝ) :
    HasDerivAt (fun r : ℝ => (a+r*b+r^2*c)^2) (2*a*b) 0 := by
  have t := hasDerivAt_id' (0:ℝ)
  have f := (((hasDerivAt_const (0:ℝ) a).add (t.mul_const b)).add
    ((t.pow 2).mul_const c)).pow 2
  simpa [Pi.pow_apply] using f

lemma denergy (a b c : Space) :
    HasDerivAt (fun r : ℝ => en (a + r • b + r^2 • c)) (2*br b a) 0 := by
  have d := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => dsquare (a i) (b i) (c i))
  have e : (∑ i, 2*a i*b i) = 2*br b a := by
    unfold br; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e] at d
  simpa only [en,br,Pi.add_apply,Pi.smul_apply,smul_eq_mul,pow_two] using d

lemma dnorm (X Y : Four) :
    HasDerivAt (fun r : ℝ => N (X+r • Y)) (2*br (amp0 Y) (amp0 X)) 0 := by
  simpa only [← amp_norm,amp_plus,amp_times,smul_zero,add_zero] using
    denergy (amp0 X) (amp0 Y) 0

lemma dwedge (X Y : Four) :
    HasDerivAt (fun r : ℝ => wedgeSq (X+r • Y)) (2*br (mix Y X) (oct0 X)) 0 := by
  have e (r : ℝ) : oct0 (X+r • Y) = oct0 X+r • mix Y X+r^2 • oct0 Y := by
    rw [oct_add,oct_times,mix_comm,mix_times,pow_two,add_right_comm]
  simpa only [← oct_norm,e] using denergy (oct0 X) (mix Y X) (oct0 Y)

lemma diag_coeff (X Y : Four) (i : Axis) :
    T (X+Y) i i - T X i i - T Y i i = 2 * br (mask i (amp0 X)) (amp0 Y) := by
  simp only [one_mass,amp_plus,br,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases a : i ∈ s <;> simp [mask,a]; ring

lemma dtrace {X : Four} {t : Axis → ℝ} (hd : TM X=Matrix.diagonal t) (Y : Four) :
    HasDerivAt (fun r : ℝ => S (X+r • Y)) (4*br (weightedOp X (amp0 X)) (amp0 Y)) 0 := by
  let c := fun i j => T (X+Y) i j-T X i j-T Y i j
  have f (i j : Axis) (r : ℝ) :
      T (X+r • Y) i j = T X i j + r*c i j + r^2*T Y i j := by
    have qt : QuadF (fun x => T x i j) := by
      simp only [T_partial,partialTr]
      exact (QuadF.sum fun k => quad_gram (i,k) (j,k)).div _
    obtain ⟨b,h⟩ := qt X Y
    have a := h 1 1
    have g := h 1 r
    simp only [one_smul,one_pow,one_mul] at a g
    unfold c
    rw [a,g]
    ring
  have e (i : Axis) : (∑ j, 2*T X i j*c i j) =
       4*br (T X i i • mask i (amp0 X)) (amp0 Y) := by
    rw [Finset.sum_eq_single i]
    · unfold c; rw [diag_coeff,br_smul]; ring
    · intro j _ hj
      have z : T X i j = 0 := by
        change TM X i j = _
        rw [hd,Matrix.diagonal_apply_ne _ (Ne.symm hj)]
      rw [z,mul_zero,zero_mul]
    · simp
  have d := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => dsquare (T X i j) (c i j) (T Y i j)))
  simp only [e,← Finset.mul_sum,← br_sum] at d
  simpa only [S,sqNorm,f,weightedOp] using d

lemma derivs {X : Four} {t : Axis → ℝ} (hd : TM X=Matrix.diagonal t) (hn : N X=1) :
    HasDerivAt (fun r : ℝ => N (X+r • center X)) 0 0 ∧
    HasDerivAt (fun r : ℝ => S (X+r • center X)) (4*V X) 0 ∧
    HasDerivAt (fun r : ℝ => wedgeSq (X+r • center X)) (2*J X-4*S X*wedgeSq X) 0 := by
  have t0 := tangent hd hn
  have t1 : br (weightedOp X (amp0 X)) (amp0 (center X)) = V X := by
    rw [V,← amp_norm,en]
    conv_rhs => lhs; rw [center_amp]
    rw [br_sub,br_smul,br_flip (amp0 X),t0,mul_zero,sub_zero]
  have t2 := dwedge X (center X)
  rw [center_mix,br_sub,br_smul,← en,oct_norm,← J] at t2
  refine ⟨by simpa only [t0,mul_zero] using dnorm X (center X),
    by simpa only [t1] using dtrace hd (center X),?_⟩
  convert t2 using 1
  ring

end MAAT.Fock.Cap
