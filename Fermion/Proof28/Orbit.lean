import Proof28.Blocks
import Proof28.Phases
noncomputable section
namespace PairBox.Free
open Matrix
open scoped Matrix ComplexConjugate
set_option maxHeartbeats 4200000
abbrev Orb := V × Bool
def orbD (v : V → ℂ) (i : Orb) := if i.2 then 1 else conj (v i.1)
def orbP (p : G) : Equiv.Perm Orb := p.prodCongr (Equiv.refl Bool)
def orbU (p : G) (v : V → ℂ) : Matrix Orb Orb ℂ :=
  Matrix.of fun i j => if orbP p i = j then orbD v j else 0

theorem orbital_unitary (p : G) (v : V → ℂ) (h : ∀ i, ‖v i‖=1) :
    orbU p v * (orbU p v)ᴴ = 1 ∧ (orbU p v)ᴴ * orbU p v = 1 := by
  have l : orbU p v * (orbU p v)ᴴ = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    by_cases e : i = j
    · subst j
      simp [orbU,ite_mul]
      have hv := h (orbP p i).1
      unfold orbD
      split
      · simp
      · simp [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hv]
    · simp [orbU,ite_mul,e,Ne.symm e]
  exact ⟨l,mul_eq_one_comm.mp l⟩

-- For a monomial map there is a single nonzero four-orbital minor per row.
-- Swapping two complete pairs has even sign.
def pairWeight (U : Matrix Orb Orb ℂ) (p : G) (i : V) :=
   U (i,false) (p i,false) * U (i,true) (p i,true)
def pairImage (U : Matrix Orb Orb ℂ) (p : G) (z : CPair) (i j : V) :=
   pairWeight U p i * pairWeight U p j * amplitudes z (p i) (p j)

lemma phase_remove (z : CPair) (v : V → ℂ) (h : ∀ i, ‖v i‖=1)
    (e : phase z = factors v) (i j : V) :
    conj (v i) * conj (v j) * amplitudes z i j = (edge (mag z) i j : ℂ) := by
  have p (k : E) : z k = (mag z k : ℂ) * factors v k := by
    rw [← e]; exact (polar (z k)).symm
  have eq : amplitudes z i j = (edge (mag z) i j : ℂ) * (v i * v j) := by
    fin_cases i <;> fin_cases j <;> simp [amplitudes,edge]
    all_goals first | exact p _ | rw [mul_comm (v _) (v _)]; exact p _
  rw [eq,← map_mul]
  have uu : (v i*v j)*conj (v i*v j)=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_mul,h,h]
    norm_num
  linear_combination (edge (mag z) i j : ℂ)*uu

theorem to_canonical (z : CPair) (h : Feasible (mag z)) (v : cv z=89/972) :
    ∃ (p : G) (u : V → ℂ),
      orbU p u * (orbU p u)ᴴ = 1 ∧ (orbU p u)ᴴ * orbU p u = 1 ∧
      ∀ i j, pairImage (orbU p u) p z i j =
        (edge (witness (Real.sqrt (1/18))) i j : ℂ) := by
  obtain ⟨⟨p,hp⟩,u,hu,he⟩ := (complex_iff z h).mp v
  obtain ⟨l,r⟩ := orbital_unitary p u hu
  refine ⟨p,u,l,r,?_⟩
  intro i j
  have q (t : V) : pairWeight (orbU p u) p t = conj (u (p t)) := by
    simp [pairWeight,orbU,orbD,orbP]
  rw [pairImage,q,q,phase_remove z u hu he,← hp,edge_rel]
end PairBox.Free
