import TiltPivot

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Fock16 Connect Ten Finset FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

abbrev Free8 (i j : Orb) := ↥((univ.erase i).erase j)
def eightCol (x : Input) (i j : Orb) (l : Free8 i j) :=
  centered x (rot x l.val i)

theorem tensor_mixed (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (m : Ten.Maximal x) (dg : Diag x) (k : ℝ) (s : Slope x k)
    (i j : Orb) (d : ℕ) (f : Fin d → Order10) :
    (compressK x k (Sum.elim (testCol x f) (eightCol x i j))).PosSemidef := by
  let Z := Sum.elim (testCol x f) (eightCol x i j)
  have hc (a) : emb (Z a) ∈ tangent x := by
    cases a with
    | inl a => exact col_tan x f a
    | inr l =>
      obtain ⟨r,q⟩ := center_tan x n p dg (rot x l.val i)
      rw [rot_zero,mul_zero] at q
      exact (mem_tan _ _).mpr ⟨r,q⟩
  apply (matrix_iff_test _ _ _).mpr
  exact fun v a => tangent_second x n p m k s v ((mem_tan x v).mp (span_tan x Z hc v a)).2

def Verdict (x : Input) (k : ℝ) :=
  (0 < ∑ i,h x i^2) ∧ Slope x k ∧
  (∀ v, Kform x k (centered x v) (centered x v) =
    test10 (tiltA x k) v - (9-k)*lost x (centered x v) 0) ∧
  (∀ v : Weight10, ∑ i,v i*h x i = 0 →
    0 ≤ (9-k)*lost x (centered x v) 0 ∧
    (9-k)*lost x (centered x v) 0 ≤ test10 (tiltA x k) v) ∧
  (∑ i,tiltA x k i i) = 36*(56/27)*W x - 4*(9-k)*(2*Var x + ∑ i, ∑ j,cov x i j^2) ∧
  (0 ≤ bill x k ∧ bill x k ≤ 2*gap10 x k) ∧
  ∀ i j : Orb, h x i ≠ 0 → i ≠ j →
    Fintype.card (Free8 i j) = 8 ∧
    (∀ v : Weight10, ∑ l, v l*h x l = 0 → InTest (eightCol x i j) (centered x v)) ∧
    ∀ d (f : Fin d → Order10),
      (compressK x k (Sum.elim (testCol x f) (eightCol x i j))).PosSemidef

theorem verdict (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (m : Ten.Maximal x) (dg : Diag x) (k : ℝ) (s : Slope x k)
    (lt : k < 9) (pos : 0 < Var x) : Verdict x k := by
  refine ⟨h_positive x n dg pos,s,corrected10 x n p dg k s,full10 x n p m dg k s lt,
    ?_,charge x n p m dg k s lt,?_⟩
  · rw [tilt_trace x dg k (of_slope x n p dg k s),weighted_h x n dg]
  intro i j hi ne
  refine ⟨(Fintype.card_coe _).trans (eight_count i j ne),?_,tensor_mixed x n p m dg k s i j⟩
  intro v t0
  obtain ⟨a,eq⟩ := eight x n p dg v t0 i j hi ne
  rw [eq]
  exact Submodule.sum_mem _ fun l hl =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l,hl⟩,rfl⟩)

theorem tensor_tilt (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54)
    (mx : ∀ φ : State, Alternating φ → normalized φ → p₁ φ = 7/54 → p₂ φ ≤ p₂ ψ) :
    ∃ k : ℝ, |k| < 67/10 ∧ Slope (compress ψ) k ∧
      (∃ V : Matrix10, Unitary16.Unitary V ∧ Diag (Cut16.move V (compress ψ))) ∧
      ∀ U : Matrix10, Unitary16.Unitary U →
        let x := Cut16.move U (compress ψ)
        Diag x → N x = 1 ∧ P₁ x = 7/54 ∧ P₂ x = p₂ ψ ∧ Verdict x k := by
  obtain ⟨nx,px,_⟩ := tensor_data ψ alt n p mx
  obtain ⟨k,s,b,d,r⟩ := tensor_recover ψ alt n p mx
  refine ⟨k,b,s,d,?_⟩
  intro U hu x dg
  have ny : N x = 1 := (Cut16.norm_preserved U hu _).trans nx
  have py : P₁ x = 7/54 := (Cut16.unchanged U hu _).1.trans px
  have ey : P₂ x = p₂ ψ := by
    unfold x
    rw [(Cut16.unchanged U hu _).2,P₂,tensor_compress ψ alt]
  have my : Ten.Maximal x := by
    intro z nz pz
    rw [ey]
    exact mx _ (tensor_alt _) ((tensor_norm _ (load_grade z)).trans ((load_norm _).trans nz)) pz
  exact ⟨ny,py,ey,verdict x ny py my dg k (multiplierMove U hu _ k s)
    (by linarith only [b,le_abs_self k]) (r U hu dg).1⟩

end PairProbe
#check PairProbe.tensor_mixed
#print axioms PairProbe.tensor_mixed
#check PairProbe.verdict
#print axioms PairProbe.verdict
#check PairProbe.tensor_tilt
#print axioms PairProbe.tensor_tilt
