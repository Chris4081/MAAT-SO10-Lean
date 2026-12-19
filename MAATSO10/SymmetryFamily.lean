import MAATSO10.Symmetry
/-! Identical symmetry sets for positive heavy couplings.
This result makes no assertion about where the vacuum lies. -/
noncomputable section
namespace MAAT.Heavy
variable {v a b l M g k k' : ℝ} {f : Fields → Fields}

lemma Split.mix (h : Split v b M g f) (hM : 0 < M) (hg : 0 < g) (z : Fields) :
    dot (U (f z).1) (f z).2 = dot (U z.1) z.2 := by
  have hf : (f (0,U z.1)).1 = 0 := n_eq_zero ((h.norms _).1.trans n0)
  have he := h.form (0,U z.1) z
  rw [← h.intertwine hM hg]
  simpa only [product,hf,show ∀ x, dot 0 x = 0 from fun x => by simp [dot],zero_add] using he

lemma isolate (z : Fields) :
    energy v a b l M g k z - energy v a b l M g k (z.1,0) =
      M^2*N z.2/2 - M*g*dot (U z.1) z.2 + k*(dot z.1 z.2)^2/2 := by
  simp only [energy,n_sub,N_scale,dot_smul,dot_right,n0,
    show ∀ x, dot 0 x = 0 from fun x => by simp [dot],
    show ∀ x, dot x 0 = 0 from fun x => by simp [dot]]
  rw [dot_comm z.2 (U z.1)]; ring

theorem kappa_transport (ha : 0 < a) (hl : 0 < l) (hM : 0 < M) (hg : 0 < g) (hk : 0 < k)
    (hf : Symmetry (energy v a b l M g k) f) (r : ℝ) :
    Symmetry (energy v a b l M g r) f := by
  have h := split_of_symmetry ha hl hM hk.le hf
  refine ⟨hf.1,hf.2.1,fun z => ?_⟩
  have hr : f (z.1,0) = ((f z).1,0) :=
    Prod.ext (h.horizontal z) (n_eq_zero ((h.norms _).2.trans n0))
  have hd := isolate (v := v) (a := a) (b := b) (l := l) (M := M) (g := g) (k := k) (f z)
  rw [← hr,hf.2.2,hf.2.2,isolate,(h.norms z).2,h.mix hM hg] at hd
  have hsq : dot (f z).1 (f z).2 ^ 2 = dot z.1 z.2 ^ 2 := by
    apply mul_left_cancel₀ hk.ne'
    linarith only [hd]
  have he := hf.2.2 z
  unfold energy at he ⊢
  rw [hsq] at he ⊢
  linarith only [he]

theorem same_symmetries (ha : 0 < a) (hl : 0 < l) (hM : 0 < M) (hg : 0 < g)
    (hk : 0 < k) (hr : 0 < k') :
    Symmetry (energy v a b l M g k) f ↔ Symmetry (energy v a b l M g k') f :=
  ⟨fun h => kappa_transport ha hl hM hg hk h _,fun h => kappa_transport ha hl hM hg hr h _⟩

theorem benchmark (f : Fields → Fields) :
    Symmetry (energy 1 0.08355109347883612 0.14786264428575807 3 6 3 (1/2)) f ↔
    Symmetry (energy 1 0.08355109347883612 0.14786264428575807 3 6 3 4) f := by
  apply same_symmetries <;> norm_num

end MAAT.Heavy
