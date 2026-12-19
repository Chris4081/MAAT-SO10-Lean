import MAATSO10.ChannelOperators
/-! Identifying L with the simultaneous rotation generator contraction.
In a fixed pair of slots x,y the infinitesimal action of the (a,b) plane
is e_a ↦ e_b and e_b ↦ -e_a. We sum ordered pairs with factor 1/2. -/
noncomputable section
namespace MAAT.Channels

def spin (x y : Axis) (f : Axis → Axis → ℝ) (a b : Axis) :=
  (kr x b * (kr y b * f a a) - kr x b * (kr y a * f a b)) +
  (kr x a * (kr y a * f b b) - kr x a * (kr y b * f b a))

lemma rotation_slot (x y : Axis) (f : Axis → Axis → ℝ) :
    (∑ a, ∑ b, spin x y f a b) = 2 * ((∑ q, kr x y * f q q) - f y x) := by
  let t (a b : Axis) := kr x b * (kr y b * f a a) - kr x b * (kr y a * f a b)
  have he (a b : Axis) : spin x y f a b = t a b + t b a := rfl
  simp only [he,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => t b a),← two_mul]
  congr 1
  unfold t
  simp only [Finset.sum_sub_distrib]
  rw [kr_flip x y]
  simp [kr]
  by_cases e : x = y
  · subst y; rfl
  · simp [e,Ne.symm e]

set_option maxHeartbeats 1300000
def rotationProduct (T : Eight) (i j : Axis) : Eight := fun ⟨a,b,c,d,e,f,g,h⟩ =>
  spin a e (fun u v => T (u,b,c,d,v,f,g,h)) i j +
  spin a f (fun u v => T (u,b,c,d,e,v,g,h)) i j +
  spin a g (fun u v => T (u,b,c,d,e,f,v,h)) i j +
  spin a h (fun u v => T (u,b,c,d,e,f,g,v)) i j +
  spin b e (fun u v => T (a,u,c,d,v,f,g,h)) i j +
  spin b f (fun u v => T (a,u,c,d,e,v,g,h)) i j +
  spin b g (fun u v => T (a,u,c,d,e,f,v,h)) i j +
  spin b h (fun u v => T (a,u,c,d,e,f,g,v)) i j +
  spin c e (fun u v => T (a,b,u,d,v,f,g,h)) i j +
  spin c f (fun u v => T (a,b,u,d,e,v,g,h)) i j +
  spin c g (fun u v => T (a,b,u,d,e,f,v,h)) i j +
  spin c h (fun u v => T (a,b,u,d,e,f,g,v)) i j +
  spin d e (fun u v => T (a,b,c,u,v,f,g,h)) i j +
  spin d f (fun u v => T (a,b,c,u,e,v,g,h)) i j +
  spin d g (fun u v => T (a,b,c,u,e,f,v,h)) i j +
  spin d h (fun u v => T (a,b,c,u,e,f,g,v)) i j

def byPlanes (T : Eight) : Eight := fun x => (∑ i, ∑ j, rotationProduct T i j x)/2

theorem L_planes (T : Eight) : L T = byPlanes T := by
  funext ⟨a,b,c,d,e,f,g,h⟩
  simp only [L,byPlanes,rotationProduct,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    capAll,capAt,swapOne,Finset.sum_add_distrib,rotation_slot]
  ring

def swapPair (T : Eight) : Eight := fun ⟨a,b,c,d,e,f,g,h⟩ => T (a,b,e,f,c,d,g,h)

theorem R_compression {T : Eight} (ht : Shape T) :
    Shape (R T) ∧ ∀ F, Shape F → ip F (R T) = ip F ((36:ℝ) • swapPair T) := by
  refine ⟨ht.right, fun F hf => ?_⟩
  rw [R_pair hf ht]
  simp only [d022,ip,Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨a,b,c,d,e,f,g,h⟩ _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,swapPair]
  ring

end MAAT.Channels
