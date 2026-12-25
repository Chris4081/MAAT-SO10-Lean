import Connect.Price
noncomputable section
namespace Connect
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89
set_option maxHeartbeats 5900000

def testValue (u : Input) (d k : ℝ) :=
  d^2 * Q u - d^4 * energy u + k*d*normalResponse (line starState u d) u

/-- The two frames are independent but must represent the very same x. -/
theorem signed_price (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (k : ℝ) (s : Slope x k) (U : Matrix10) (hu : Unitary16.Unitary U)
    (u : Input) (nu : N u = 1) (d : ℝ) (hd : 0 < d)
    (eq : Cut16.move U x = line starState u d) (Δ : ℝ) (e : 972*P₂ x-89 = 27*Δ) :
    testValue u d k = 9*(3-2*d^2)*Δ := by
  have t := multiplierMove U hu x k s u
  have v : N (Cut16.move U x) = 1 := (Cut16.norm_preserved U hu x).trans n
  obtain ⟨p1,p2⟩ := Cut16.unchanged U hu x
  have w := (fixed_energy _ v (p1.trans p)).1
  rw [p2,e] at w
  rw [eq] at v t w
  have a := chord_response u nu hd v
  rw [w,t] at a
  unfold testValue
  linarith only [a]

def SignTest : Prop :=
  ∀ x : Input, N x = 1 → P₁ x = 7/54 → remaining89 x → 58 < 972*P₂ x →
  ∀ k : ℝ, Slope x k → k < 9 →
  ∀ U, Nearest x U → ∀ u : Input, N u = 1 → Normal u →
  ∀ d : ℝ, 0 < d → d^2 = gapSq x U → d^2 ≤ 2 → Cut16.move U x = line starState u d →
  ∀ V, Unitary16.Unitary V →
    let z := load (Cut16.move V x)
    let Δ := required z - totalCost z
    CPair.Diagonal z → CPair.occ z = Attack91.spectrum x →
    972*P₂ x-89 = 27*Δ → d^2+4050*Δ ≤ 4200*distanceSq x →
    (Triangle → d^2 > 0.009604 ∧ distanceSq x > 1/70000) →
    (RadiusGeometry → d^2 > 0.11438 ∧ distanceSq x > 1/8500 ∧ budget x > 1/800) →
    (3-2*d^2)*testValue u d k ≤ 0 ∧ (d^2 = 3/2 → Δ ≤ 0)

theorem sign_iff : Optimum ↔ SignTest := by
  constructor
  · intro mx x n p _ _ k s _ U hu u nu _ d hd _ _ eq V _ z Δ _ _ e _ _ _
    have a : P₂ x ≤ 89/972 := mx.2 ⟨x,n,p,rfl⟩
    have non : Δ ≤ 0 := by linarith only [e,a]
    rw [signed_price x n p k s U hu.1 u nu d hd eq Δ e]
    exact ⟨by linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (3-2*d^2)) non],fun _ => non⟩
  intro test
  apply global_iff.mpr
  rintro ⟨x,n,p,rem,crit,_,U,V,d,u,a,b,hu,hv,diag,spec,positive,e,hd,sq,le,bnd,near,wide,nu,no,eq,_⟩
  have q : 58 < 972*P₂ x := by linarith only [positive,e]
  obtain ⟨k,⟨s,cap⟩,_⟩ := regular_price x n p q crit
  obtain ⟨main,edge⟩ := test x n p rem q k s cap U hu u nu no d hd sq le eq V hv
    diag spec e bnd near wide
  rw [signed_price x n p k s U hu.1 u nu d hd eq _ e] at main
  have nz : 3-2*d^2 ≠ 0 := fun h =>
    (not_lt_of_ge (edge (by linarith only [h]))) positive
  linarith only [main,mul_pos (sq_pos_of_ne_zero nz) positive]

theorem tensor_reduction :
    IsGreatest {q : ℝ | ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧
        p₁ ψ = 7/54 ∧ p₂ ψ = q} (89/972) ↔ SignTest :=
  tensor_iff.trans (global_iff.symm.trans sign_iff)

end Connect
#check Connect.signed_price
#print axioms Connect.signed_price
#check Connect.sign_iff
#print axioms Connect.sign_iff
#check Connect.tensor_reduction
#print axioms Connect.tensor_reduction
