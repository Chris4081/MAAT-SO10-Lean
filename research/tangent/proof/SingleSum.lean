import SingleGraph
noncomputable section
namespace Single
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Rest
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

variable {T : Family} {A B D K X Y U V : Blade} {a b : Orb}

def size (x : Input) (X : Blade) := ‖load x X‖
def supp (x : Input) : Family := Finset.univ.filter fun A => load x A ≠ 0
def val (x : Input) (e : Blade × Blade) := size x e.1 * size x e.2
def mass (x : Input) (S : Blade) :=
  ∑ e ∈ edges (supp x) with out e = S, val x e
def squareSum (x : Input) := ∑ S, mass x S ^ 2

theorem on (x : Input) (X : Blade) : X ∈ supp x ↔ load x X ≠ 0 := by simp [supp]

theorem four (x : Input) : Four (supp x) := by
  intro X u
  by_contra v
  exact (on x X).mp u (load_grade x X v)

theorem normalized_size (x : Input) (n : N x = 1) :
    ∑ S ∈ supp x, size x S ^ 2 = 1 := by
  have t : ∑ S, ‖load x S‖^2 = 1 := by rw [←EuclideanSpace.norm_sq_eq,load_norm]; exact n
  rw [←t]
  exact Finset.sum_subset (Finset.subset_univ _) (fun A _ ha => by
    have z := not_ne_iff.mp (mt (on x A).mpr ha)
    simp [size,z])

theorem dual (x : Input) :
    squareSum x = ∑ e ∈ edges (supp x), val x e * mass x (out e) := by
  rw [←Finset.sum_fiberwise _ out]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [pow_two]
  conv_lhs => lhs; unfold mass
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]

theorem group_cs (x : Input) (E : Finset (Blade × Blade)) (s : Family)
    (t : Family) (sub : E ⊆ s ×ˢ t) (inj : Set.InjOn out (E : Set (Blade × Blade))) :
    2*(∑ e ∈ E, val x e * mass x (out e)) ≤
    ((∑ A ∈ s, size x A ^ 2)+(∑ B ∈ t, size x B ^ 2))*Real.sqrt (squareSum x) := by
  let L := ∑ A ∈ s, size x A ^ 2
  let R := ∑ B ∈ t, size x B ^ 2
  have l : 0 ≤ L := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have r : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have q : 0 ≤ squareSum x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : (∑ e ∈ E, val x e ^ 2) ≤ L*R := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => sq_nonneg (val x i))).trans
    unfold L R
    rw [Finset.sum_product,Finset.sum_mul_sum]
    simp only [val,mul_pow,le_refl]
  have m : (∑ e ∈ E, mass x (out e)^2) ≤ squareSum x := by
    have z := Finset.sum_le_univ_sum_of_nonneg (s:=E.image out)
      (fun S => sq_nonneg (mass x S))
    rwa [Finset.sum_image inj] at z
  have d := (Finset.sum_mul_sq_le_sq_mul_sq E (val x) (fun e => mass x (out e))).trans
    (mul_le_mul h m (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg l r))
  change _ ≤ (L+R)*_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt q]
  linarith only [d,mul_nonneg (sq_nonneg (L-R)) q]

theorem tagged (x : Input) (n : N x = 1) (P Q : Blade → Blade)
    (same : ∀ X Y, Ed (supp x) X Y → P X = Q Y)
    (inj : ∀ X Y U V, Ed (supp x) X Y → Ed (supp x) U V → X ∪ Y = U ∪ V →
      P X = P U → X = U) : squareSum x ≤ 1 := by
  have q : 0 ≤ squareSum x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have z (S : Blade) :=
    group_cs x ((edges (supp x)).filter fun e => P e.1 = S)
      ((supp x).filter fun X => P X = S) ((supp x).filter fun X => Q X = S)
      (by
        rintro ⟨X,Y⟩ h
        obtain ⟨e,hs⟩ := Finset.mem_filter.mp h
        have g := (mem X Y).mp e
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨g.1,hs⟩,
          Finset.mem_filter.mpr ⟨g.2.1,(same X Y g).symm.trans hs⟩⟩)
      (by
        rintro ⟨X,Y⟩ h ⟨U,V⟩ g w
        obtain ⟨a,u⟩ := Finset.mem_filter.mp h
        obtain ⟨b,v⟩ := Finset.mem_filter.mp g
        have l := (mem X Y).mp a
        have r := (mem U V).mp b
        have eq := inj X Y U V l r w (u.trans v.symm)
        subst U
        exact Prod.ext rfl (same_right l r w))
  have h := Finset.sum_le_sum (s:=Finset.univ) fun S _ => z S
  rw [←Finset.mul_sum,Finset.sum_fiberwise _ (fun e : Blade × Blade => P e.1),
    ←dual,←Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_fiberwise _ P,
    Finset.sum_fiberwise _ Q,normalized_size x n] at h
  nlinarith only [h,Real.sq_sqrt q,sq_nonneg (Real.sqrt (squareSum x)-1)]

end Single
#check Single.on
#print axioms Single.on
#check Single.four
#print axioms Single.four
#check Single.normalized_size
#print axioms Single.normalized_size
#check Single.dual
#print axioms Single.dual
#check Single.group_cs
#print axioms Single.group_cs
#check Single.tagged
#print axioms Single.tagged
