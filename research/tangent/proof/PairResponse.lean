import BladeWeights
import QBlock

noncomputable section
namespace BasisF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

theorem mirror_dir (a b : ℂ) (k : Circle a b) :
    Circle (-conj b) (conj a) ∧ nx (-conj b) (conj a) = -nx a b ∧
    ny (-conj b) (conj a) = -ny a b ∧ nz (-conj b) (conj a) = -nz a b := by
  refine ⟨(circle_iff _ _).mpr ?_,?_,?_,?_⟩
  · simpa [add_comm] using (circle_iff _ _).mp k
  · simp [nx,mul_comm (conj b) a];ring
  · simp [ny,mul_comm (conj b) a];ring
  · simp [nz]

def contrib (x : Input) (i j : Orb) (p : Single.Blade × Single.Blade) (a b : ℂ) :=
  Single.term (turn x i j a b) p + Single.term (turn x i j (-conj b) (conj a)) p

theorem single_response (x : Input) (i j : Orb) (ne : i ≠ j)
    (p : Single.Blade × Single.Blade) :
    ∃ A B C D E : ℝ, ∀ a b : ℂ, Circle a b →
      contrib x i j p a b - contrib x i j p 1 0 =
      quad A B C D E (nx a b) (ny a b) (nz a b) := by
  by_cases h : (p.1 ∩ p.2).card = 1
  · obtain ⟨c,d,e,f,u⟩ := blade_weights x i j ne p.1
    obtain ⟨l,r,s,t,v⟩ := blade_weights x i j ne p.2
    refine ⟨2*(d*r-f*t),d*s+e*r,2*(e*s-f*t),d*t+f*r,e*t+f*s,?_⟩
    intro a b k
    have H (a b : ℂ) (m : Circle a b) : contrib x i j p a b =
        2*c*l + 2*(nx a b*d + ny a b*e + nz a b*f)*(nx a b*r + ny a b*s + nz a b*t) := by
      obtain ⟨n,h1,h2,h3⟩ := mirror_dir a b m
      simp only [contrib, Single.term, if_pos h, u _ _ m, v _ _ m, u _ _ n, v _ _ n,h1,h2,h3]
      ring
    rw [H a b k,H 1 0 (by simp [Circle]),show nx 1 0 = 0 by simp [nx],
      show ny 1 0 = 0 by simp [ny],show nz 1 0 = 1 by simp [nz],quad]
    linear_combination 2*f*t*on_sphere a b k
  exact ⟨0,0,0,0,0,fun _ _ _ => by simp [contrib,Single.term,h,quad]⟩

theorem collective_response (x : Input) (i j : Orb) (ne : i ≠ j)
    (S : Finset (Single.Blade × Single.Blade)) :
    ∃ A B C D E : ℝ, ∀ a b : ℂ, Circle a b →
      (∑ p ∈ S, (contrib x i j p a b - contrib x i j p 1 0)) =
      quad A B C D E (nx a b) (ny a b) (nz a b) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,0,0,0,fun _ _ _ => by simp [quad]⟩
  | @insert p S hs ih =>
    obtain ⟨A,B,C,D,E,w⟩ := ih
    obtain ⟨a,b,c,d,e,t⟩ := single_response x i j ne p
    refine ⟨a+A,b+B,c+C,d+D,e+E,?_⟩
    intro r s h
    rw [Finset.sum_insert hs,t r s h,w r s h]
    unfold quad
    ring

def Profile (x : Input) (i j : Orb) (A B C D E : ℝ) :=
  ∀ a b : ℂ, Circle a b → 2*(oneMass (turn x i j a b)-oneMass x) =
    quad A B C D E (nx a b) (ny a b) (nz a b)

theorem profile_exists (x : Input) (i j : Orb) (ne : i ≠ j) :
    ∃ A B C D E : ℝ, Profile x i j A B C D E := by
  obtain ⟨A,B,C,D,E,h⟩ := collective_response x i j ne Finset.univ
  refine ⟨A,B,C,D,E,?_⟩
  intro a b k
  rw [← h a b k, Finset.sum_sub_distrib]
  have s (p q : ℂ) : (∑ r, contrib x i j r p q) = 2*oneMass (turn x i j p q) := by
    unfold contrib
    rw [Finset.sum_add_distrib]
    change oneMass _ + oneMass _ = _
    rw [mass_opp x i j ne,two_mul]
  rw [s a b,s 1 0,turn_zero x i j ne,mul_sub]

end BasisF
#check BasisF.mirror_dir
#print axioms BasisF.mirror_dir
#check BasisF.single_response
#print axioms BasisF.single_response
#check BasisF.collective_response
#print axioms BasisF.collective_response
#check BasisF.profile_exists
#print axioms BasisF.profile_exists
