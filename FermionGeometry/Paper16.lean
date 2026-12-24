import FermionGeometry.Bridge16
import FermionGeometry.Density16
/-! Entry points on the 210 complex amplitudes in lexicographic orbital order.
    Blocks use the first four orbitals. Each purity is evaluated on the ordered
    tensor via a partial trace. No independent scalar witness is an input. -/
noncomputable section
namespace Paper16
open Purity16
set_option maxHeartbeats 5400000
abbrev Input := Fin 210 → ℂ
def P₁ (x : Input) := p₁ (tensor (load x))
def P₂ (x : Input) := p₂ (tensor (load x))
def mass (x : Input) (k : ℕ) := Geom16.blocks (load x) k
def K (x : Input) := Geom16.K (load x)

theorem identity (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) :
    Geom16.W (load x) = 2 - 32*P₁ x + 36*P₂ x := by
  have t := fock_purity (load x) (load_grade x) ((load_norm x).trans unit)
  rw [DeletionFock16.split_total] at t
  exact t

theorem universal (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) :
    ∃ L : ℝ, 0.5 ≤ L ∧ L ≤ 1 ∧
      2 - 32*P₁ x + 36*P₂ x ≤
        High15.bound (mass x 0) (mass x 1) (mass x 2) (mass x 3) (mass x 4) (K x) L := by
  rw [← identity x unit]
  exact Geom16.envelope (load x) (load_grade x)

theorem center (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (a : mass x 0 = 0.33465) (b : mass x 1 = 0.1694) (c : mass x 2 = 0.27145)
    (d : mass x 3 = 0.1263) (e : mass x 4 = 0.0982)
    (proj : K x ≤ mass x 2) :
    972*P₂ x ≤ 90.982606 :=
  (Geom16.at_center _ (load_grade x) ((load_norm x).trans unit) p a b c d e).1 proj

theorem necessary (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (a : mass x 0 = 0.33465) (b : mass x 1 = 0.1694) (c : mass x 2 = 0.27145)
    (d : mass x 3 = 0.1263) (e : mass x 4 = 0.0982)
    (big : 91 ≤ 972*P₂ x) : 1.00132*mass x 2 < K x :=
  (Geom16.at_center _ (load_grade x) ((load_norm x).trans unit) p a b c d e).2 big

theorem box (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (a : mass x 0 ≤ 0.33469) (b : mass x 1 ≤ 0.16944) (c : mass x 2 ≤ 0.27149)
    (d : mass x 3 ≤ 0.12634) (e : mass x 4 ≤ 0.09824)
    (proj : K x ≤ mass x 2) :
    972*P₂ x ≤ 90.99914 :=
  Geom16.neighborhood _ (load_grade x) ((load_norm x).trans unit) p a b c d e proj

theorem real_box (x : Fin 210 → ℝ) (unit : ∑ i, (x i)^2 = 1)
    (p : P₁ (fun i => (x i:ℂ)) = 7/54)
    (a : mass (fun i => (x i:ℂ)) 0 ≤ 0.33469) (b : mass (fun i => (x i:ℂ)) 1 ≤ 0.16944)
    (c : mass (fun i => (x i:ℂ)) 2 ≤ 0.27149) (d : mass (fun i => (x i:ℂ)) 3 ≤ 0.12634)
    (e : mass (fun i => (x i:ℂ)) 4 ≤ 0.09824)
    (proj : K (fun i => (x i:ℂ)) ≤ mass (fun i => (x i:ℂ)) 2) :
    972*P₂ (fun i => (x i:ℂ)) ≤ 90.99914 :=
  box _ (by simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using unit) p a b c d e proj

end Paper16
