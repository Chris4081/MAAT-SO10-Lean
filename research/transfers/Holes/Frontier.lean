import Holes.Sharp
import Holes.Attain
/-! Full eight- and nine-orbital four-particle boundaries and the dual
    five-particle boundary. Lower sectors have a singleton vertical fibre
    at every feasible value of the one-body purity. -/
noncomputable section
namespace ParticleHole
open Fock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000
variable {ι : Type} [LinearOrder ι] [Fintype ι]

theorem purity_bounds {n : ℕ} (x : H ι) (hx : grade n x) (hu : ‖x‖^2 = 1)
    (hn : 0 < n) (hd : 0 < Fintype.card ι) :
    1/(Fintype.card ι:ℝ) ≤ purity1 n x ∧ purity1 n x ≤ 1/n := by
  have up : S x ≤ n := by
    have e := cross_delta x hx hu
    apply sub_nonneg.mp
    change 0 ≤ delta n x
    rw [← e]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have lo : (n:ℝ)^2 ≤ (Fintype.card ι:ℝ) * S x := by
    have d : (∑ i, (one x i i).re)^2 ≤ (Finset.univ : Finset ι).card *
        ∑ i, (one x i i).re^2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
        (fun _ => (1:ℝ)) (fun i => (one x i i).re)
    rw [trace _ hx hu,Finset.card_univ] at d
    refine d.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
      (by positivity))
    have g : (one x i i).re^2 ≤ ‖one x i i‖^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      nlinarith only [sq_nonneg (one x i i).im]
    exact g.trans (Finset.single_le_sum (f:=fun k => ‖one x i k‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
  rw [purity1]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [lo]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right up (Nat.cast_nonneg n)]

def fibre (ι : Type) [LinearOrder ι] [Fintype ι] (n : ℕ) (p : ℝ) :=
  {q : ℝ | ∃ x : H ι, grade n x ∧ ‖x‖^2=1 ∧ purity1 n x=p ∧ purity2 n x=q}

theorem singleton {n m : ℕ} (dim : Fintype.card ι = n+m) (hn : 2 ≤ n) (h : min n m ≤ 3)
    {p : ℝ} (feasible : (fibre ι n p).Nonempty) :
    fibre ι n p =
      {(count2 n - ((n:ℝ)-2)*(n - (n:ℝ)^2*p))/(count2 n)^2} := by
  have a : ∀ q ∈ fibre ι n p, q = (count2 n - ((n:ℝ)-2)*(n - (n:ℝ)^2*p))/(count2 n)^2 := by
    rintro q ⟨x,hx,hu,hp,rfl⟩
    rw [formula,small_side _ hx hu dim h,delta_purity x (show 0<n by omega),hp,add_zero]
  ext q
  exact ⟨fun hq => a q hq,fun hq => by
    obtain ⟨u,hu⟩ := feasible
    rwa [show q=u from (Set.mem_singleton_iff.mp hq).trans (a u hu).symm]⟩

def F9 (p : ℝ) := if p≤1/8 then Design.branch p else 2/3*p
def F5 (p : ℝ) := (36*F9 ((25*p-1)/16)+25*p-1)/100

theorem sharp8 (p : ℝ) (lo : 1/8 ≤ p) (hi : p ≤ 1/4) :
    IsGreatest (fibre (Fin 8) 4 p) (2/3*p) :=
  StraightWitness.sharp _ (Or.inl rfl) _ lo hi

theorem sharp9 (p : ℝ) (lo : 1/9 ≤ p) (hi : p ≤ 1/4) :
    IsGreatest (fibre (Fin 9) 4 p) (F9 p) := by
  unfold F9
  split
  · exact Design.sharp p lo (by assumption)
  · exact StraightWitness.sharp _ (Or.inr rfl) _ (by linarith) hi

theorem four_five (x : H (Fin 9)) (y : H (Fin 9))
    (d : delta 4 x = delta 5 y) (r : residual 4 x = residual 5 y) :
    purity1 4 x = (25*purity1 5 y-1)/16 ∧
    purity2 5 y = (36*purity2 4 x + 25*purity1 5 y-1)/100 := by
  unfold residual at r
  norm_num [count2,delta,purity1,purity2] at d r ⊢
  constructor <;> linarith only [d,r]

theorem sharp5 (p : ℝ) (lo : 1/9 ≤ p) (hi : p ≤ 1/5) :
    IsGreatest (fibre (Fin 9) 5 p) (F5 p) := by
  obtain ⟨⟨x,hx,hu,hp,hq⟩,up⟩ := sharp9 ((25*p-1)/16) (by linarith) (by linarith)
  constructor
  · have d : Fintype.card (Fin 9) = 4+5 := rfl
    obtain ⟨a,b⟩ := four_five x (dual x) (dual_delta _ hx hu d).symm
      (dual_residual _ hx hu d).symm
    have e : purity1 5 (dual x) = p := by linarith only [a,hp]
    exact ⟨dual x,dual_grade x hx d,dual_unit _ hu,e,by rw [b,hq,e,F5]⟩
  rintro q ⟨y,hy,hv,hp',rfl⟩
  have d : Fintype.card (Fin 9) = 5+4 := rfl
  obtain ⟨a,b⟩ := four_five (dual y) y (dual_delta _ hy hv d) (dual_residual _ hy hv d)
  rw [hp'] at a
  have g : purity2 4 (dual y) ≤ F9 ((25*p-1)/16) :=
    up ⟨dual y,dual_grade y hy d,dual_unit _ hv,a,rfl⟩
  rw [b,hp',F5]
  linarith only [g]

theorem domain8 (p : ℝ) : (fibre (Fin 8) 4 p).Nonempty ↔ p ∈ Set.Icc (1/8) (1/4) := by
  constructor
  · rintro ⟨_,x,hx,hu,rfl,_⟩
    simpa using purity_bounds _ hx hu (by decide) (by decide)
  · exact fun h => ⟨_,(sharp8 p h.1 h.2).1⟩

theorem domain9 (p : ℝ) : (fibre (Fin 9) 4 p).Nonempty ↔ p ∈ Set.Icc (1/9) (1/4) := by
  constructor
  · rintro ⟨_,x,hx,hu,rfl,_⟩
    simpa using purity_bounds _ hx hu (by decide) (by decide)
  · exact fun h => ⟨_,(sharp9 p h.1 h.2).1⟩

theorem domain5 (p : ℝ) : (fibre (Fin 9) 5 p).Nonempty ↔ p ∈ Set.Icc (1/9) (1/5) := by
  constructor
  · rintro ⟨_,x,hx,hu,rfl,_⟩
    simpa using purity_bounds _ hx hu (by decide) (by decide)
  · exact fun h => ⟨_,(sharp5 p h.1 h.2).1⟩

#print axioms sharp8
#print axioms sharp9
#print axioms sharp5
#print axioms singleton
#print axioms domain8
#print axioms domain9
#print axioms domain5
end ParticleHole
