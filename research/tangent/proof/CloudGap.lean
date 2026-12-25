import JointGap

noncomputable section
namespace BasisF
namespace Cloud
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

section
open PairBox PairBox.Free

theorem two_large (a b c d e : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (de : e ≤ d)
    (n : 0 ≤ e) (l : a+b+c+d+e=2)
    (s : 1.03 < a^2+b^2+c^2+d^2+e^2) : 1.1 < a+b := by
  have large : 0.55 < a := by
    by_contra! h
    have g : a^2+b^2+c^2+d^2+e^2 ≤
        0.55*(a+b+c)+d*(2-3*0.55) := by
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (cd.trans (bc.trans ab))),
        mul_nonneg (sub_nonneg.mpr (ab.trans h)) (sub_nonneg.mpr (cd.trans bc)),
        mul_nonneg (sub_nonneg.mpr (bc.trans (ab.trans h))) (sub_nonneg.mpr cd),
        mul_nonneg n (sub_nonneg.mpr de),congrArg (fun x : ℝ => d*x) l]
    rcases le_total d 0.35 with t|t
    · linarith only [s,g,h,ab,bc,t]
    linarith only [s,g,l,n,t]
  by_contra! k
  have upper : a ≤ 0.8 := by linarith

  let B := 1.1-a
  have hb : b ≤ B := by unfold B;linarith
  have mc := bc.trans hb
  have md := cd.trans mc

  rcases le_total a 0.65 with ha|ha
  · let R := 2-a-2*B
    have g1 := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr bc)
    have g2 := mul_nonneg (show 0 ≤ B+B-b-c by linarith)
        (show 0 ≤ B+c-R-d by unfold R B;linarith)
    have g3 := mul_nonneg n (show 0 ≤ R+d-e by unfold R B;linarith)
    have g : a^2+b^2+c^2+d^2+e^2 ≤ a^2+2*B^2+R^2 := by
      have z : b+c+d+e=2*B+R := by unfold R;linarith
      linarith only [g1,g2,g3,congrArg (fun x : ℝ => (R+d)*x) z]
    unfold R B at g
    linarith only [s,g,mul_nonneg (sub_nonneg.mpr large.le) (sub_nonneg.mpr ha)]
  · let R := 2-a-3*B
    have g1 := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr bc)
    have g2 := mul_nonneg (show 0 ≤ 2*B-b-c by linarith) (sub_nonneg.mpr cd)
    have g3 := mul_nonneg (show 0 ≤ 3*B-b-c-d by linarith)
        (show 0 ≤ B+d-R-e by unfold R B;linarith)
    have g : a^2+b^2+c^2+d^2+e^2 ≤ a^2+3*B^2+R^2 := by
      have z : b+c+d+e=3*B+R := by unfold R;linarith
      linarith only [g1,g2,g3,congrArg (fun x : ℝ => (R+e)*x) z]
    unfold R B at g
    linarith only [s,g,ha,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr upper)]

theorem pick_two (x : PairAmp) (h : PairBox.Free.N x = 1) (k : 1.03 < D x) :
    ∃ i j : Fin 5, i ≠ j ∧ 1.1 < degree x i + degree x j := by
  let p := Tuple.sort (fun i => -degree x i)
  have f : Antitone (fun i => degree x (p i)) :=
    fun _ _ e => neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -degree x i) e)
  have z := degree_sum x h
  rw [←Equiv.sum_comp p] at z
  unfold D at k
  rw [←Equiv.sum_comp p] at k
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty,Finset.sum_empty,add_zero,Fin.succ_zero_eq_one] at z k
  have pos (i : Fin 5) : 0 ≤ degree x i := by
    fin_cases i <;> simp [degree] <;> positivity
  exact ⟨p 0,p 1,p.injective.ne (by decide),two_large _ _ (degree x (p 2)) (degree x (p 3))
    (degree x (p 4)) (f (by decide : (0:Fin 5) ≤ 1)) (f (by decide : (1:Fin 5) ≤ 2))
    (f (by decide : (2:Fin 5) ≤ 3)) (f (by decide : (3:Fin 5) ≤ 4)) (pos _) (by
      simp only [←add_assoc] at z;exact z) (by simp only [←add_assoc] at k;exact k)⟩

theorem reach (x : PairAmp) (h : PairBox.Free.N x = 1)
    (r : ℝ) (rp : 0 ≤ r) (rl : r ≤ 1/3600)
    (lo : 28/27-8*r ≤ D x) (hi : D x ≤ 28/27+12*r) :
    ∃ p : PairAmp, (∀ i, 0 ≤ p i) ∧ (∑ i,p i = 1) ∧
      ∃ t ∈ Set.Icc (0:ℝ) (64*r), curve x p t = 28/27 := by
  have u : 0 ≤ 64*r := by positivity
  have cont (p : PairAmp) : Continuous (curve x p) := by unfold curve;fun_prop
  have zero (p : PairAmp) : curve x p 0 = D x := by simp [curve_formula]
  rcases le_total (D x) (28/27) with a|a
  · obtain ⟨i,j,e,g⟩ := pick_two x h (by linarith only [lo,rl])
    obtain ⟨k,w⟩ := vertex i j e
    have l : 28/27 ≤ curve x (point k) (64*r) := by
      rw [curve_formula,w]
      have ep : 0 ≤ (64*r)^2 * (∑ i,(degree x i-dprob (point k) i)^2) := by positivity
      have m := mul_le_mul_of_nonneg_left (show 1.1 - 28/27 ≤ degree x i + degree x j - D x
        by linarith only [a,g]) u
      linarith only [lo,m,rp,ep]
    refine ⟨point k,fun i => by unfold point;split <;> norm_num,by simp [point],?_⟩
    exact intermediate_value_Icc u (cont _).continuousOn ⟨by rw [zero];exact a,l⟩
  have l : curve x flat (64*r) ≤ 28/27 := by
    rw [flat_curve x h]
    have q : (1-64*r)^2 ≤ 1-64*r := by nlinarith
    have z := mul_le_mul_of_nonneg_right q (show 0 ≤ D x-4/5 by linarith only [a])
    linarith only [z,hi,mul_le_mul_of_nonneg_left a u,rp]
  refine ⟨flat,fun i => by norm_num [flat],by norm_num [flat],?_⟩
  exact intermediate_value_Icc' u (cont _).continuousOn ⟨l,by rw [zero];exact a⟩



/-- Uniform estimate on the paired chart even when D differs from 28/27. -/
theorem robust_chart (x : PairAmp) (h : PairBox.Free.N x = 1) (hx : ∀ i, 0 ≤ x i)
    (r : ℝ) (rp : 0 ≤ r) (rl : r ≤ 1/3600)
    (lo : 28/27-8*r ≤ D x) (hi : D x ≤ 28/27+12*r) :
    27*PairBox.W x ≤ 31+4200*r := by
  obtain ⟨p,hp,np,t,ht,f⟩ := reach x h r rp rl lo hi
  have t1 : t ≤ 1 := by linarith only [ht.2,rl]
  have z : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1,t1⟩
  have feas : Feasible (mix x p t) := by
    refine ⟨mix_unit _ _ h hp np _ z,?_⟩
    have e : D (mix x p t) = curve x p t := by simp only [D,curve,mix_degree x p hp t z]
    rw [e,f]; norm_num
  have ub := (dominance _ _ hx hp _ z).trans (boundW _ feas)
  have lower : 0.95 ≤ (1-t)^2 := by
    nlinarith only [sq_nonneg (t-64/3600),ht.2,rl]
  apply le_of_mul_le_mul_left _ (show 0 < (1-t)^2 by linarith only [lower])
  linarith only [ub,mul_le_mul_of_nonneg_right lower rp,ht.2,rp,sq_nonneg t]

theorem robust_paired (y : Input) (f : Equiv.Perm Purity16.Orb) (hp : ToPair.paired y f)
    (h : N y = 1) (r : ℝ) (rp : 0 ≤ r) (rl : r ≤ 1/3600)
    (lo : 56/27-16*r ≤ ∑ i, t y i ^ 2)
    (hi : (∑ i, t y i ^ 2) ≤ 56/27+24*r) :
    27*FieldHessian.W y ≤ 31+4200*r := by
  have e : (∑ i, t y i ^ 2) = 2*D (ToPair.amp y f) := by
    rw [← Equiv.sum_comp f]
    simp_rw [ToPair.occ_chart y f hp]
    simp [D,Fin.sum_univ_succ,PairLift.block]
    ring
  have b := robust_chart (ToPair.amp y f) ((ToPair.norm_chart _ _ hp).trans h)
    (fun _ => norm_nonneg _) r rp rl (by linarith only [lo,e]) (by linarith only [hi,e])
  linarith only [b,ToPair.total_le y f hp]

end

theorem coeff_bounds (f : Input → ℝ) (h : SafeQuart f)
    (x u : Input) (nx : N x ≤ 1) (nu : N u ≤ 1)
    (norm : ∀ t : ℝ, N (line x u t) ≤ 1+t^2) :
    ∃ l q c : ℝ, (∀ t : ℝ, f (line x u t) = f x + t*l + t^2*q + t^3*c + t^4*f u) ∧
      |l| ≤ 8.1 ∧ |q| ≤ 16 ∧ |c| ≤ 11 := by
  obtain ⟨l,q,c,e⟩ := h.1 x u
  have b (t : ℝ) : 0 ≤ f x+t*l+t^2*q+t^3*c+t^4*f u ∧
      f x+t*l+t^2*q+t^3*c+t^4*f u ≤ 4*(1+t^2)^2 := by
    rw [←e]
    exact ⟨(h.2 _).1,(h.2 _).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (show 0 ≤ N (line x u t) from Finset.sum_nonneg fun _ _ => sq_nonneg _) (norm t) _) (by norm_num))⟩
  have m (y : Input) (ny : N y ≤ 1) : 0 ≤ f y ∧ f y ≤ 4 :=
    ⟨(h.2 _).1,(h.2 _).2.trans (by
      have z : 0 ≤ N y := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith only [ny,z])⟩
  refine ⟨l,q,c,e,?_,?_,?_⟩
  all_goals rw [abs_le];constructor <;> linarith only [b (2/5),b (-2/5),b (5/2),b (-5/2),b 1,b (-1),b 2,b (-2),m x nx,m u nu]


theorem coarse_quart (f : Input → ℝ) (h : SafeQuart f)
    (x u : Input) (nx : N x ≤ 1) (nu : N u ≤ 1)
    (norm : ∀ t : ℝ, N (line x u t) ≤ 1+t^2) (r : ℝ) (p : 0 ≤ r) (s : r ≤ 1/60) :
    |f (line x u r)-f x| ≤ 8.7*r := by
  obtain ⟨l,q,c,e,al,aq,ac⟩ := coeff_bounds f h x u nx nu norm
  have au : |f u| ≤ 4 := by
    rw [abs_of_nonneg (h.2 u).1]
    have z : 0 ≤ N u := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith only [(h.2 u).2,nu,z]
  rw [e,show f x+r*l+r^2*q+r^3*c+r^4*f u-f x=r*l+r^2*q+r^3*c+r^4*f u by ring]
  have low (a : ℝ) (ha : 0 ≤ a) (b : ℝ) (k : ℝ) (hb : |b| ≤ k) :
      |a*b| ≤ a*k := by rw [abs_mul,abs_of_nonneg ha];exact mul_le_mul_of_nonneg_left hb ha
  have small : r^2 ≤ r/60 := by nlinarith
  have k : r^3 ≤ r^2 := by nlinarith only [mul_le_mul_of_nonneg_left (show r ≤ 1 by linarith) (sq_nonneg r)]
  have g : r^4 ≤ r^3 := by nlinarith only [mul_le_mul_of_nonneg_left k p]
  linarith only [abs_add_le (r*l+r^2*q+r^3*c) (r^4*f u),abs_add_le (r*l+r^2*q) (r^3*c),abs_add_le (r*l) (r^2*q),low (r^4) (by positivity) (f u) _ au,low r p l _ al, low _ (sq_nonneg r) q _ aq, low (r^3) (by positivity) c _ ac,small,k,g,p]

theorem coarse_cut (x : Input) (n : N x = 1) (m r : ℝ) (p : 0 ≤ m) (rp : 0 < r)
    (l : r ≤ 1/60) (e : 210*m = r^2) :
    |S x-S (heavy x m)| ≤ 8.7*r ∧ |W x-W (heavy x m)| ≤ 8.7*r := by
  let u := ((r⁻¹:ℝ):ℂ) • light x m
  have sm : N u ≤ 1 := by
    have d := discarded x m p
    have g : N u = (r⁻¹)^2 * N (light x m) := (scaling (light x m) r⁻¹).1
    rw [g,inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos rp)]
    linarith only [e,d]
  have z : N (heavy x m) ≤ 1 := by
    have d : 0 ≤ N (light x m) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [n,d,lossless x m]
  have ns (t : ℝ) : N (line (heavy x m) u t) ≤ 1+t^2 := by
    unfold u
    rw [disjoint_line]
    exact add_le_add z (mul_le_of_le_one_right (sq_nonneg t) sm)
  have ex : line (heavy x m) u r = x := by
    funext i
    simp only [line,u,Pi.smul_apply,smul_eq_mul,←mul_assoc,← Complex.ofReal_mul,
      mul_inv_cancel₀ rp.ne',Complex.ofReal_one,one_mul]
    unfold light heavy
    split <;> simp
  have b := coarse_quart S S_safe _ u z sm ns r rp.le l
  have c := coarse_quart W W_safe _ u z sm ns r rp.le l
  rw [ex] at b c
  exact ⟨b,c⟩

theorem heavy_chart (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (b : 89 < 972*P₂ x) (m r : ℝ) (mp : 0 ≤ m) (rp : 0 < r)
    (l : r ≤ 1/3600) (e : 210*m = r) (h : maxOne x ≤ m^2) :
    ∃ f, ToPair.paired (heavy x m) f := by
  let z := heavy x m
  have d := discarded x m mp
  have eq : N z + N (light x m) = 1 := (lossless x m).trans n
  have nn := (show 0 ≤ N (light x m) from Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have pos : 0 < N z := by linarith only [eq,d,e,l]
  obtain ⟨y,ny,same,w,_⟩ := scaled z pos (by linarith only [eq,nn])
  have clean := cut_clean x m mp h
  have nc : ¬ Meet y 1 := by
    rintro ⟨A,B,a,v,s⟩
    exact clean ⟨A,B,(same A).mp a,(same B).mp v,s⟩
  let u := Real.sqrt r
  have up : 0 < u := Real.sqrt_pos.mpr rp
  have sq : u^2 = r := Real.sq_sqrt rp.le
  have small : u ≤ 1/60 := by nlinarith only [sq,l]
  have we := (coarse_cut x n m u mp up small (e.trans sq.symm)).2
  have zz : W x - W z ≤ 8.7*u := (abs_le.mp we).2
  have yy : 1 < W y := by
    have sc : 972*P₂ x = 58+27*W x := Attack91.score x n p
    linarith only [sc,b,zz,w,small]
  obtain ⟨f,hp⟩ := paired_large y ny yy nc
  exact ⟨f,fun A a => hp A ((same A).mpr a)⟩

theorem projected (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (b : 89 < 972*P₂ x) (m r : ℝ) (mp : 0 ≤ m) (rp : 0 < r)
    (l : r ≤ 1/3600) (e : 210*m = r) (h : maxOne x ≤ m^2) :
    ∃ y : Input, ∃ f : Equiv.Perm Purity16.Orb, ToPair.paired y f ∧ N y = 1 ∧
    56/27-16*r ≤ ∑ i, t y i ^ 2 ∧
    (∑ i, t y i ^ 2) ≤ 56/27+24*r ∧ FieldHessian.W x ≤ FieldHessian.W y + 16*r := by
  obtain ⟨f,hf⟩ := heavy_chart x n p b m r mp rp l e h
  obtain ⟨z,hz,nz,lower,s,w⟩ := complete_chart x n f m mp hf
  obtain ⟨y,ny,same,wy,sy,ys⟩ := scaled z (by linarith only [lower,l,e]) nz
  have hp : ToPair.paired y f := fun A a => hz A ((same A).mp a)
  have ee := trace_pair y f hp
  have sx : S x = 56/27 := by rw [S_purity,p];norm_num
  refine ⟨y,f,hp,ny,?_,?_,?_⟩
  · linarith only [sx,(abs_le.mp s).2,sy,ee,rp,lower,e]
  · linarith only [sx,(abs_le.mp s).1,ys,ee,lower,e,rp]
  linarith only [(abs_le.mp w).2,wy,lower,e,rp]

def gainFloor (q : ℝ) := ((q-89)/1302000)^2

theorem floor_positive (q : ℝ) (b : 89 < q) : 0 < gainFloor q :=
  sq_pos_of_pos (div_pos (sub_pos.mpr b) (by norm_num))

theorem quadratic_gap (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (q : ℝ) (b : 89 < q) (u : q ≤ 972*P₂ x) : gainFloor q < maxOne x := by
  let r := (q-89)/6200
  have rp : 0 < r := div_pos (sub_pos.mpr b) (by norm_num)
  have rl : r ≤ 1/3600 := by unfold r;linarith only [unrestrictedTight x n p,u]
  let m := (q-89)/1302000
  have mp : 0 ≤ m := div_nonneg (sub_nonneg.mpr b.le) (by norm_num)
  have e : 210*m = r := by unfold m r;ring
  by_contra! h
  obtain ⟨y,f,hp,k,lo,hi,w⟩ := projected x n p (b.trans_le u) m r mp rp rl e h
  have z := robust_paired _ _ hp k r rp.le (by linarith only [rl]) lo hi
  have sc : 972*P₂ x = 58+27*W x := Attack91.score x n p
  have d : 6200*r = q-89 := by unfold r;ring
  linarith only [z,sc,w,rp,u,d]

theorem tensor_gap_squared (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) (q : ℝ) (b : 89 < q) (u : q ≤ 972*p₂ ψ) :
    0 < gainFloor q ∧ ∀ U : Matrix10, Unitary16.Unitary U →
      let x := Cut16.move U (compress ψ)
      gainFloor q < oneMass x ∧ ∃ A B : Finset Orb, (A ∩ B).card = 1 ∧
        gainFloor q < ‖load x A‖^2 * ‖load x B‖^2 := by
  refine ⟨floor_positive q b,?_⟩
  intro U hu x
  obtain ⟨nx,px,g⟩ := transport ψ alt n p U hu
  have h := quadratic_gap x nx px q b (by rw [show P₂ x = _ from g];exact u)
  obtain ⟨⟨A,B⟩,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Single.term x)
  change maxOne x = _ at e
  rw [e] at h
  have aux {ι : Type} [Fintype ι] (f : ι → ℝ) (pos : ∀ i, 0 ≤ f i) (j : ι) :
      f j ≤ ∑ i, f i := Finset.single_le_sum (f:=f) (fun i _ => pos i) (Finset.mem_univ j)
  refine ⟨h.trans_le (aux (Single.term x) (one_nonneg x) (A,B)),?_⟩
  simp only [Single.term] at h
  split at h
  · exact ⟨A,B,by assumption,h⟩
  exact ((floor_positive q b).not_ge h.le).elim


end Cloud
end BasisF
#check BasisF.Cloud.two_large
#print axioms BasisF.Cloud.two_large
#check BasisF.Cloud.pick_two
#print axioms BasisF.Cloud.pick_two
#check BasisF.Cloud.reach
#print axioms BasisF.Cloud.reach
#check BasisF.Cloud.robust_chart
#print axioms BasisF.Cloud.robust_chart
#check BasisF.Cloud.robust_paired
#print axioms BasisF.Cloud.robust_paired
#check BasisF.Cloud.coeff_bounds
#print axioms BasisF.Cloud.coeff_bounds
#check BasisF.Cloud.coarse_quart
#print axioms BasisF.Cloud.coarse_quart
#check BasisF.Cloud.coarse_cut
#print axioms BasisF.Cloud.coarse_cut
#check BasisF.Cloud.heavy_chart
#print axioms BasisF.Cloud.heavy_chart
#check BasisF.Cloud.projected
#print axioms BasisF.Cloud.projected
#check BasisF.Cloud.floor_positive
#print axioms BasisF.Cloud.floor_positive
#check BasisF.Cloud.quadratic_gap
#print axioms BasisF.Cloud.quadratic_gap
#check BasisF.Cloud.tensor_gap_squared
#print axioms BasisF.Cloud.tensor_gap_squared
