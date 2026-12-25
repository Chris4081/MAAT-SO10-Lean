import Connect.PriceSlope
import Connect.WSlope
import Connect.Variance
import Connect.MoveResponse
noncomputable section
namespace Connect
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89
set_option maxHeartbeats 6100000

def Slope (x : Input) (k : ℝ) : Prop :=
  ∀ v, response x v = k*normalResponse x v

theorem weighted_price (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (diag : ∑ i, CPair.occ (load x) i ^ 2 = 56/27)
    (q : 58 < 972*P₂ x) (k : ℝ) (eq : Slope x k) :
    k < 9 ∧ 0 < normalResponse x (weighted x) ∧
    (8/3)*W x ≤ (9-k)*normalResponse x (weighted x) := by
  obtain ⟨dn,dc⟩ := weightedVariation x (weighted x) n p diag (fun _ => rfl)
  exact wedge_charge x _ n p q k eq dn (wedgeSlope x n) dc

theorem price_cap (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (q : 58 < 972*P₂ x) (k : ℝ) (eq : Slope x k) : k < 9 := by
  obtain ⟨U,hu,_,_,_,_,_,diag,_,_,_⟩ := Attack91.frame x n
  obtain ⟨p1,p2⟩ := Cut16.unchanged U hu x
  have norm : N (Cut16.move U x) = 1 := (Cut16.norm_preserved U hu x).trans n
  rw [p] at diag
  exact (weighted_price _ norm (p1.trans p) (diag.trans (by norm_num))
    (by rw [p2];exact q) k (multiplierMove U hu x k eq)).1

theorem regular_price (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (q : 58 < 972*P₂ x) (c : Critical x) :
    ∃! k : ℝ, Slope x k ∧ k < 9 := by
  obtain ⟨k,e,u⟩ := unique_multiplier x n p q c
  exact ⟨k,⟨e,price_cap x n p q k e⟩,fun i h => u i h.1⟩

theorem tensor_price (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54)
    (mx : ∀ φ : State, Alternating φ → normalized φ → p₁ φ = 7/54 → p₂ φ ≤ p₂ ψ) :
    ∃! k : ℝ, Slope (compress ψ) k ∧ k < 9 := by
  let x := compress ψ
  have nx : N x = 1 := by
    unfold x N
    rw [← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ alt];exact n
  have px : P₁ x = 7/54 := by rw [P₁,show tensor (load x) = ψ from tensor_compress ψ alt,p]
  have e : P₂ x = p₂ ψ := by rw [P₂,show tensor (load x) = ψ from tensor_compress ψ alt]
  have opt : ∀ y : Input, N y = 1 → P₁ y = 7/54 → P₂ y ≤ P₂ x := by
    intro y ny py
    rw [e]
    exact mx _ (tensor_alt _) ((tensor_norm _ (load_grade y)).trans ((load_norm _).trans ny)) py
  have lower := opt starState star_data.1.1 star_data.1.2.1
  exact regular_price x nx px (by linarith only [lower,star_data.2]) (critical x nx px opt)

end Connect
#check Connect.weighted_price
#print axioms Connect.weighted_price
#check Connect.price_cap
#print axioms Connect.price_cap
#check Connect.regular_price
#print axioms Connect.regular_price
#check Connect.tensor_price
#print axioms Connect.tensor_price
