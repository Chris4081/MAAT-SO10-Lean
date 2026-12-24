import Global.Triple

/- Two successive dilations. Keep three directions in the kernel of the
   first complementary row while eliminating a second entry after scaling. -/
noncomputable section
namespace CPair
open Fock16 Purity16 Finset
set_option maxHeartbeats 4200000

def bottom : Finset Orb := {5,6,7,8}
structure Frame (x : Space) (w j f : ℝ) : Prop where
  grade4 : grade 4 x
  unit : ‖x‖^2=1
  energy : wt (coeff x) = w
  last : occ x 9 = j
  space : Compressed x bottom f

theorem Frame.flip {x : Space} {w j f : ℝ} (h : Frame x w j f)
    {u : V Orb} (n : ‖u‖=1) {r s : Orb} (hr : r ∈ bottom) (hs : s ∈ bottom)
    (support : ∀ i, i ≠ r → i ≠ s → u i=0) :
    Frame (flipU u x) w j f := by
  have v (i : Orb) (hi : i ∉ bottom) : u i=0 :=
    support i (fun e => hi (e.symm ▸ hr)) (fun e => hi (e.symm ▸ hs))
  exact ⟨flip_grade u h.grade4,(flip_norm _ n _).trans h.unit,(flip_energy _ n _).trans h.energy,
    (keep_occ _ _ _ n (v 9 (by decide))).trans h.last,compressed_flip h.space n v⟩

theorem two_rows {x : Space} {w j f : ℝ} (h : Frame x w j f) :
    ∃ a : Space, Frame a w j f ∧ coeff a 9 5=0 ∧ coeff a 9 6=0 ∧
      coeff (after a 9 1.4) 5 6=0 := by
  obtain ⟨u,n,s,z⟩ := flip_zero x 9 5 8 (by decide) (by decide) (by decide)
  have f1 := h.flip n (r:=5) (s:=8) (by decide) (by decide) s
  obtain ⟨v,m,t,z6⟩ := flip_zero (flipU u x) 9 6 8 (by decide) (by decide) (by decide)
  have f2 := f1.flip m (r:=6) (s:=8) (by decide) (by decide) t
  let y := flipU v (flipU u x)
  have y5 : coeff y 9 5=0 := by
    unfold y;rw [flip_keep _ _ m _ _ (t 9 (by decide) (by decide))
      (t 5 (by decide) (by decide)),z,neg_zero]
  obtain ⟨b,nb,sb,z7⟩ := flip_zero y 9 7 8 (by decide) (by decide) (by decide)
  have f3 := f2.flip nb (r:=7) (s:=8) (by decide) (by decide) sb
  let Y := flipU b y
  have Y5 : coeff Y 9 5=0 := by
    unfold Y
    rw [flip_keep _ _ nb _ _ (sb 9 (by decide) (by decide)) (sb 5 (by decide) (by decide)),
        y5,neg_zero]
  have Y6 : coeff Y 9 6=0 := by
    unfold Y y
    rw [flip_keep _ _ nb _ _ (sb 9 (by decide) (by decide)) (sb 6 (by decide) (by decide)),
        z6,neg_zero]
  obtain ⟨d,nd,sd,zd⟩ := flip_zero (after Y 9 1.4) 5 6 7 (by decide) (by decide) (by decide)
  have d9 := sd 9 (by decide) (by decide)
  refine ⟨flipU d Y,f3.flip nd (r:=6) (s:=7) (by decide) (by decide) sd,?_,
    flip_row _ _ nd _ _ _ d9 sd Y6 z7,?_⟩
  · rw [flip_keep _ _ nd _ _ d9 (sd 5 (by decide) (by decide)),Y5,neg_zero]
  · unfold after
    rw [dil_flip _ _ _ _ d9]
    exact zd

theorem tail5 (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1)
    (diag : Diagonal x) (o : Antitone (occ x))
    (big : 32/25 ≤ wt (coeff x)) (small : occ x 5+0.65*occ x 9 ≤ 0.3358) :
    DoubleStep.Tail5 (wt (coeff x)) (occ x 9) (occ x 5) := by
  have h : Frame x (wt (coeff x)) (occ x 9) (occ x 5) :=
    ⟨hx,n,rfl,rfl,compressed_init x hx diag (by intro i hi;apply o;revert i;decide)⟩
  obtain ⟨a,ha,a5,a6,z⟩ := two_rows h
  let b := after a 9 1.4
  have v : ∃ i : Orb, i ∈ bottom ∧ i ≠ 9 ∧ coeff a 9 i=0 ∧
      occ b 5 ≤ occ b i ∧ occ b 6 ≤ occ b i := by
    rcases le_total (occ b 5) (occ b 6) with g|g
    · exact ⟨6,by decide,by decide,a6,g,le_rfl⟩
    exact ⟨5,by decide,by decide,a5,le_rfl,g⟩
  obtain ⟨i,hi,ne,zero,g5,g6⟩ := v
  obtain ⟨gb,nb,wb,q⟩ := after_all a ha.grade4 9 1.4 (by norm_num)
  have e := q i
  have r := residual _ _ _ ne zero
  have l := compressed_axis ha.space hi
  rw [ha.unit,ha.last] at r nb
  rw [ha.energy,show (1:ℝ)+1.4=2.4 by norm_num] at wb
  rw [show (1:ℝ)+1.4=2.4 by norm_num] at e
  have t : occ b i ≤ ‖b‖^2/2 := by
    have d := incident a ha.grade4 9
    rw [ha.unit,ha.last] at d
    have w : wt (coeff x)-remW a 9 ≤ 6*occ x 9*(1-occ x 9) := by
      unfold remW; rw [ha.energy]; linarith only [d]
    have p : 0 ≤ occ x 9 := sq_nonneg _
    have u : 0 ≤ occ (dil a 9 0) i := sq_nonneg _
    unfold b
    linarith only [e,nb,l,w,big,small,r,mul_nonneg p u,sq_nonneg (occ x 9),
      sq_nonneg (occ (dil a 9 0) i),p]
  refine ⟨_,_,_,l,r,?_⟩
  rw [← nb,← wb,← e]
  exact triple b gb _ g5 g6 t z

#print axioms two_rows
#print axioms tail5
end CPair
