import Attack91.Joint
import Proj91.Contrast

/-! Strict unrestricted bound for a single pure complex four-fermion state.
No spectral gap, reality, stationarity, or paired ansatz is required. -/
noncomputable section
namespace Attack91
open Paper16 Purity16 CPair Fock16
set_option maxHeartbeats 4200000

theorem natural (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (o : Antitone (occ x)) (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i^2 = 56/27)
    (diag : Diagonal x) : wt (coeff x) < 11/9 := by
  by_contra! h
  obtain ⟨lo,hi,mix⟩ := mixed_frame x hx unit o tr s diag h
  have b := Proj91.contrast x hx unit lo (by linarith only [hi]) (by linarith only [mix])
  exact (not_lt.mpr h) b

theorem wedge (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    Geom16.W (load x) < 11/9 := by
  obtain ⟨U,_,hx,n,_,o,tr,s,w,diag,_⟩ := frame x unit
  rw [←w]
  exact natural _ hx n o tr (by rw [s,p]; norm_num) diag

theorem unrestricted91 (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    972 * P₂ x < 91 := by
  rw [score x unit p]
  linarith only [wedge x unit p]

theorem real91 (x : Fin 210 → ℝ) (unit : ∑ i, (x i)^2 = 1)
    (p : P₁ (fun i => (x i:ℂ)) = 7/54) : 972*P₂ (fun i => (x i:ℂ)) < 91 :=
  unrestricted91 _ (by simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using unit) p

theorem fock91 (y : Space) (hy : grade 4 y) (unit : ‖y‖^2 = 1)
    (p : p₁ (tensor y) = 7/54) :
    Geom16.W y < 11/9 ∧ p₂ (tensor y) < 91/972 := by
  obtain ⟨x,rfl⟩ := load_surj y hy
  have n := (load_norm x).symm.trans unit
  refine ⟨wedge x n p,?_⟩
  change P₂ x < 91/972
  linarith only [unrestricted91 x n p]

theorem maximum91 :
    ∃ m : ℝ, IsGreatest {q : ℝ | ∃ x : Input, (∑ i, ‖x i‖^2) = 1 ∧ P₁ x = 7/54 ∧ P₂ x = q} m ∧
      89/972 ≤ m ∧ m < 91/972 := by
  obtain ⟨v,u,p,q,_⟩ := PairLift.attained89
  have hv : v ∈ PairLift.fields := ⟨u,p⟩
  have c : Continuous P₂ := PairLift.continuous_purity 2
  obtain ⟨x,hx,maximal⟩ := PairLift.compact.exists_isMaxOn ⟨v,hv⟩ c.continuousOn
  refine ⟨P₂ x,⟨⟨x,hx.1,hx.2,rfl⟩,?_⟩,?_,?_⟩
  · rintro y ⟨z,uz,pz,rfl⟩
    exact maximal (show z ∈ PairLift.fields from ⟨uz,pz⟩)
  · exact q ▸ (show P₂ v ≤ P₂ x from maximal hv)
  · linarith only [unrestricted91 x hx.1 hx.2]

end Attack91
#print axioms Attack91.natural
#print axioms Attack91.wedge
#print axioms Attack91.unrestricted91
#print axioms Attack91.real91
#print axioms Attack91.fock91
#print axioms Attack91.maximum91
