import Global.Five

/-! Preserve two nested occupation bounds while eliminating two rows.
The initial two-axis reflection must come first. -/
noncomputable section
namespace CPair
open Fock16 Purity16 Finset
set_option maxHeartbeats 4200000

theorem flip_rem (x : Space) (u : V Orb) (n : ‖u‖=1) (z : u 9=0) :
    remW (flipU u x) 9 = remW x 9 := by
  have t := dil_W (flipU u x) 9 0
  rw [dil_flip _ _ _ _ z,flip_energy _ n,dil_W] at t
  unfold remW
  linarith only [t]

theorem nested_rows (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1)
    (diag : Diagonal x) (o : Antitone (occ x)) :
    ∃ a : Space, Frame a (wt (coeff x)) (occ x 9) (occ x 5) ∧
      occ a 7 ≤ occ x 7 ∧ remW a 9 = remW x 9 ∧
      coeff a 9 7=0 ∧ coeff a 9 5=0 ∧ coeff (after a 9 1.44) 7 5=0 := by
  have h : Frame x (wt (coeff x)) (occ x 9) (occ x 5) :=
    ⟨hx,n,rfl,rfl,compressed_init x hx diag (by intro i hi;apply o;revert i;decide)⟩
  have h7 : Compressed x {7,8} (occ x 7) :=
    compressed_init x hx diag (by intro i hi;apply o;revert i;decide)
  obtain ⟨u,nu,su,z7⟩ := flip_zero x 9 7 8 (by decide) (by decide) (by decide)
  have f1 := h.flip nu (r:=7) (s:=8) (by decide) (by decide) su
  have u9 := su 9 (by decide) (by decide)
  have u7 : occ (flipU u x) 7 ≤ occ x 7 := by
    refine compressed_axis (compressed_flip h7 nu ?_) (by decide)
    intro i hi
    simp only [mem_insert,mem_singleton,not_or] at hi
    exact su i hi.1 hi.2
  obtain ⟨v,nv,sv,z5⟩ := flip_zero (flipU u x) 9 5 8 (by decide) (by decide) (by decide)
  have f2 := f1.flip nv (r:=5) (s:=8) (by decide) (by decide) sv
  have v9 := sv 9 (by decide) (by decide)
  have v7 := sv 7 (by decide) (by decide)
  obtain ⟨b,nb,sb,z6⟩ := flip_zero (flipU v (flipU u x)) 9 6 8 (by decide) (by decide) (by decide)
  have f3 := f2.flip nb (r:=6) (s:=8) (by decide) (by decide) sb
  have b9 := sb 9 (by decide) (by decide)
  have b7 := sb 7 (by decide) (by decide)
  let Y := flipU b (flipU v (flipU u x))
  have Y5 : coeff Y 9 5=0 := by
    unfold Y
    rw [flip_keep _ _ nb _ _ b9 (sb 5 (by decide) (by decide)),z5,neg_zero]
  have Y7 : coeff Y 9 7=0 := by
    unfold Y
    rw [flip_keep _ _ nb _ _ b9 b7,flip_keep _ _ nv _ _ v9 v7,z7,neg_zero,neg_zero]
  obtain ⟨d,nd,sd,zd⟩ := flip_zero (after Y 9 1.44) 7 5 6 (by decide) (by decide) (by decide)
  have d9 := sd 9 (by decide) (by decide)
  have d7 := sd 7 (by decide) (by decide)
  refine ⟨flipU d Y,f3.flip nd (r:=5) (s:=6) (by decide) (by decide) sd,?_,?_,?_,
    flip_row _ _ nd _ _ _ d9 sd Y5 z6,?_⟩
  · unfold Y
    rw [keep_occ _ _ _ nd d7,keep_occ _ _ _ nb b7,keep_occ _ _ _ nv v7]
    exact u7
  · unfold Y
    rw [flip_rem _ _ nd d9,flip_rem _ _ nb b9,flip_rem _ _ nv v9,flip_rem _ _ nu u9]
  · rw [flip_keep _ _ nd _ _ d9 d7,Y7,neg_zero]
  · unfold after
    rw [dil_flip _ _ _ _ d9]
    exact zd

#print axioms flip_rem
#print axioms nested_rows
end CPair
