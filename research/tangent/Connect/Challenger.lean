import Connect.Endpoint
noncomputable section
namespace Connect
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89
set_option maxHeartbeats 6300000

/-- A common physical input, not a collection of unrelated scalar bounds. -/
def Survives (x : Input) : Prop :=
  N x = 1 ∧ P₁ x = 7/54 ∧ remaining89 x ∧ Critical x ∧ ¬ Hits x ∧
  ∃ (U V : Matrix10) (d : ℝ) (u : Input) (a b : ℝ),
    let y := Cut16.move U x
    let z := load (Cut16.move V x)
    let Δ := required z - totalCost z
    Nearest x U ∧ Unitary16.Unitary V ∧ CPair.Diagonal z ∧
    CPair.occ z = Attack91.spectrum x ∧
    0 < Δ ∧ 972*P₂ x-89 = 27*Δ ∧ 0 < d ∧ d^2 = gapSq x U ∧ d^2 ≤ 2 ∧
    d^2 + 4050*Δ ≤ 4200*distanceSq x ∧
    (Triangle → d^2 > 0.009604 ∧ distanceSq x > 1/70000) ∧
    (RadiusGeometry → d^2 > 0.11438 ∧ distanceSq x > 1/8500 ∧ budget x > 1/800) ∧
    N u = 1 ∧ Normal u ∧ y = line starState u d ∧
    Multipliers y a b ∧
    9*b*(3-2*d^2)*Δ = b*(d^2*Q u-d^4*energy u)-a*d*normalResponse y u ∧
    (d^2 < 3/2 → (b = 0 ∧ ∀ v, normalResponse y v = 0) ∨
       b^2 * (d^2*Q u-d^4*energy u) > a*b*d*normalResponse y u)

theorem survivor (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (mx : ∀ y : Input, N y = 1 → P₁ y = 7/54 → P₂ y ≤ P₂ x)
    (q : 89 < 972*P₂ x) : Survives x := by
  have off : ¬ Hits x := fun hit => q.ne' ((orbit_iff _).mp hit).2.2.2
  obtain ⟨U,hu⟩ := nearest_exists x
  obtain ⟨_,V,hv,diag,spec,eq,g⟩ := joined x n p U hu
  obtain ⟨d,u,hd,sq,nu,no,_,e,ny,_,sc⟩ := chord_frame x n p U hu off
  obtain ⟨W,hw,dw⟩ := trivial_distance x n
  obtain ⟨e1,e2⟩ := Cut16.unchanged U hu.1 x
  have m : Critical (Cut16.move U x) := critical _ (by rw [e];exact ny) (e1.trans p)
    (fun z i j => (mx z i j).trans_eq e2.symm)
  obtain ⟨a,b,ab,gp⟩ := m
  have m' : Multipliers (Cut16.move U x) a b := ⟨ab,gp⟩
  have cost : energy (line starState u d) =
      9*(required (load (Cut16.move V x))-totalCost (load (Cut16.move V x))) := by
    linarith only [sc,eq]
  refine ⟨n,p,(global_result.2.2 x n p).2.2 q,critical x n p mx,off,
    U,V,d,u,a,b,hu,hv,diag,spec,by linarith only [q,eq],eq,hd,sq,
    sq.trans_le ((hu.2 W hw).trans dw),by linarith only [sq,g],?_,?_,nu,no,e,m',?_,?_⟩
  · intro h
    refine ⟨?_,lt_of_not_ge fun sm => (not_lt_of_ge (short_spectrum h x n p sm).1) q⟩
    rw [sq]
    exact lt_of_not_ge fun sm => (not_lt_of_ge (conditional_small h x n p ⟨U,hu.1,sm⟩).1) q
  · intro h
    rw [sq]
    exact ⟨wide_distance (wide_of_geometry h) x n p q.le off U hu,
      wide_spectrum (wide_of_geometry h) x n p q.le off⟩
  · rw [e] at m' ⊢
    have link := endpoint_link u nu hd ny m'
    rw [cost] at link
    linarith only [link]
  · rw [e] at m' ⊢
    exact endpoint_test u nu hd ny m' (by linarith only [sc,q])

theorem global_iff : Optimum ↔ ¬ ∃ x : Input, Survives x := by
  constructor
  · rintro opt ⟨x,n,p,_,_,_,U,V,d,u,a,b,_,_,_,_,pos,eq,_⟩
    have ub : P₂ x ≤ 89/972 := opt.2 ⟨x,n,p,rfl⟩
    linarith only [pos,eq,ub]
  intro none
  obtain ⟨m,⟨⟨x,n,p,rfl⟩,mx⟩,_,_⟩ := global_result.1
  have ub : 972*P₂ x ≤ 89 := le_of_not_gt (fun q =>
    none ⟨x,survivor x n p (fun y i j => mx ⟨y,i,j,rfl⟩) q⟩)
  refine ⟨⟨starState,star_data.1.1,star_data.1.2.1,by linarith only [star_data.2]⟩,?_⟩
  exact fun q h => (mx h).trans (by linarith only [ub])
end Connect
#check Connect.survivor
#print axioms Connect.survivor
#check Connect.global_iff
#print axioms Connect.global_iff
