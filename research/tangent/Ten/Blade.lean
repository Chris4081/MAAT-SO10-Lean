import Ten.Wedge

/- The variation is additive, not a rescaling. Thus the Euler equation
   is tested even at a zero component. Real parameters multiply arbitrary
   complex directions, and in particular 1 and I give both equations. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open DeletionFock16 (pair pair_put pair_neg10)
open scoped ComplexConjugate
set_option maxHeartbeats 6500000

def bladeUnit (j : Fin 210) : Input :=
  fun l => if (numbering l).val = (numbering j).val then 1 else 0

def bladeDir (j : Fin 210) (c : ℂ) : Input := c • bladeUnit j

def bladeWeight (x : Input) (k : ℝ) (j : Fin 210) :=
  W x - (1-k/9)*(occSum x (numbering j).val - 56/27)

def bladeMixed (x : Input) (j : Fin 210) (a b : Orb) :=
  pair (put b (load (bladeUnit j))) (put a (load x))

def bladeContraction (x : Input) (j : Fin 210) : ℂ :=
  (∑ a, ∑ b, conj (CPair.coeff (load x) a b) * bladeMixed x j a b) / 2

theorem bladeLoad (j : Fin 210) (A : Finset Orb) :
    load (bladeUnit j) A = if A = (numbering j).val then 1 else 0 := by
  by_cases h : A.card = 4
  · rw [load_at _ ⟨A,h⟩,bladeUnit,Equiv.apply_symm_apply]
  · have ne : A ≠ (numbering j).val := by
      intro he
      exact h (he.symm ▸ (numbering j).property)
    rw [load_grade _ A h,if_neg ne]

theorem bladeLine (x : Input) (j : Fin 210) (c : ℂ) (r : ℝ) :
    load (line x (bladeDir j c) r) = load x + ((r : ℂ)*c) • load (bladeUnit j) := by
  ext A : 1
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  by_cases ha : A.card = 4
  · rw [load_at _ ⟨A,ha⟩,load_at x ⟨A,ha⟩,load_at (bladeUnit j) ⟨A,ha⟩,
      line,bladeDir,Pi.smul_apply,smul_eq_mul,mul_assoc]
  · simp [load_grade _ A ha]

theorem bladeNormal (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (j : Fin 210) (c : ℂ) :
    HasDerivAt (fun r => N (line x (bladeDir j c) r)) (2*(conj (x j)*c).re) 0 ∧
    normalResponse x (bladeDir j c) =
      4*(conj (x j)*c).re*(occSum x (numbering j).val - 56/27) := by
  let A := (numbering j).val
  let u := bladeDir j c
  let m := (conj (x j)*c).re
  let z (r : ℝ) := r*(2*m)+r^2*‖c‖^2
  have coeff (r : ℝ) (B : Finset Orb) :
      ‖load (line x u r) B‖^2 = ‖load x B‖^2 + (if B=A then z r else 0) := by
    unfold u A
    rw [bladeLine,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,bladeLoad]
    by_cases h : B = (numbering j).val
    · subst B
      rw [if_pos rfl,if_pos rfl,mul_one,load_at,Equiv.symm_apply_apply]
      simp only [z,m,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
        Complex.ofReal_re,Complex.ofReal_im]
      ring
    · simp [h]
  have norm (r : ℝ) : N (line x u r) = 1 + z r := by
    rw [← n]
    unfold N
    rw [← load_norm,← load_norm,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp only [coeff,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have occ (r : ℝ) (i : Orb) :
      CPair.occ (load (line x u r)) i =
        CPair.occ (load x) i + z r*(if i ∈ A then 1 else 0) := by
    have term (B : Finset Orb) :
        (if i ∈ B then ‖load (line x u r) B‖^2 else 0) =
          (if i ∈ B then ‖load x B‖^2 else 0) +
            (if B=A then z r * (if i ∈ A then 1 else 0) else 0) := by
      rw [coeff]
      by_cases h : B=A
      · subst B
        by_cases hi : i ∈ A <;> simp [hi]
      · simp only [if_neg h,add_zero]
    rw [CPair.occ_sum,CPair.occ_sum]
    simp only [term,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have dz : HasDerivAt z (2*m) 0 := by
    have d := hasDerivAt_id' (0:ℝ)
    convert ((d.mul_const (2*m)).add ((d.pow 2).mul_const (‖c‖^2))) using 1
    norm_num
  have dn : HasDerivAt (fun r => N (line x u r)) (2*m) 0 := by
    rw [funext norm]
    exact dz.const_add _
  refine ⟨dn,?_⟩
  have df : HasDerivAt (fun r => level (line x u r)) (normalResponse x u) 0 :=
    (q_diff (quartics x u).2).hasDerivAt
  have dd := df.sub ((((dz.const_mul 2).mul_const (occSum x A)).const_add (56/27)).sub
    ((dn.pow 2).const_mul (56/27)))
  have d := min_deriv (fun r => sub_nonneg.mpr (show
      56/27 + 2*z r*occSum x A - (56/27)*N (line x u r)^2 ≤ level (line x u r)
        from sub_le_sub (occ_support x _ A (z r) dg (occ r)) le_rfl)) (by
        rw [level,S_purity,origin,p]; norm_num [z]) dd
  simp only [origin,n] at d
  change normalResponse x u = 4*m*(occSum x A - 56/27)
  linarith only [d]

theorem bladeCoeff (x : Input) (j : Fin 210) (c : ℂ) (a b : Orb) (r : ℝ) :
    CPair.coeff (load (line x (bladeDir j c) r)) a b =
    CPair.coeff (load x) a b + (r:ℂ)*(2*c*bladeMixed x j a b) +
      (r:ℂ)^2*(c^2*CPair.coeff (load (bladeUnit j)) a b) := by
  have swap : pair (put b (load x)) (put a (load (bladeUnit j))) =
      pair (put b (load (bladeUnit j))) (put a (load x)) := by
    rw [pair_neg10,← pair_put b,pc b a,map_neg,LinearMap.neg_apply,neg_neg,pair_put]
  rw [bladeLine]
  simp only [CPair.coeff,bladeMixed,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul,swap]
  ring

theorem bladeCoeffDeriv (x : Input) (j : Fin 210) (c : ℂ) (a b : Orb) :
    HasDerivAt (fun r => ‖CPair.coeff (load (line x (bladeDir j c) r)) a b‖^2)
      (4*(c*(conj (CPair.coeff (load x) a b)*bladeMixed x j a b)).re) 0 := by
  let z := CPair.coeff (load x) a b
  let y := 2*c*bladeMixed x j a b
  let v := c^2*CPair.coeff (load (bladeUnit j)) a b
  have e : 4*(c*(conj z*bladeMixed x j a b)).re = 2*(conj z*y).re := by
    unfold y
    rw [show conj z * (2*c*bladeMixed x j a b) =
      2*(c*(conj z*bladeMixed x j a b)) by ring,two_mul (c*(conj z*bladeMixed x j a b)),Complex.add_re]
    ring
  rw [e]
  apply (poly_deriv (a:=‖z‖^2) (q:=‖y‖^2+2*(conj z*v).re)
    (c:=2*(conj y*v).re) (e:=‖v‖^2) ?_).1
  intro r
  rw [bladeCoeff]
  change ‖z + (r:ℂ)*y + (r:ℂ)^2*v‖^2 = _
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    ← Complex.ofReal_pow,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem bladeWedge (x : Input) (j : Fin 210) (c : ℂ) :
    HasDerivAt (fun r => W (line x (bladeDir j c) r))
      (4*(c*bladeContraction x j).re) 0 := by
  let f (a b : Orb) (r : ℝ) := ‖CPair.coeff (load (line x (bladeDir j c) r)) a b‖^2
  let g (a b : Orb) := 4*(c*(conj (CPair.coeff (load x) a b)*bladeMixed x j a b)).re
  have H := HasDerivAt.fun_sum (u:=Finset.univ) (A:=fun a r => ∑ b, f a b r)
    (A':=fun a => ∑ b, g a b)
    (fun a _ => HasDerivAt.fun_sum (A:=f a) (A':=g a) (fun b _ => bladeCoeffDeriv x j c a b))
  simp only [wedgeWeight,CPair.wt]
  convert H.div_const 2 using 1
  simp only [bladeContraction,g,←mul_div_assoc,Complex.div_ofNat_re,Finset.mul_sum,
    Complex.re_sum]

theorem bladeReal (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210) (c : ℂ) :
    (c * bladeContraction x j).re = bladeWeight x k j * (conj (x j)*c).re := by
  let u := bladeDir j c
  obtain ⟨dn,dlevel⟩ := bladeNormal x n p dg j c
  have ds := (q_diff (s_quart x u)).hasDerivAt
  have dw := bladeWedge x j c
  have df := (((((dw.add ds).const_mul 9).sub ((dn.pow 2).const_mul 29)).sub
    ((dn.pow 2).const_mul (energy x)))).sub ((ds.sub ((dn.pow 2).const_mul (56/27))).const_mul 9)
  have ss : S x = 56/27 := by rw [S_purity,p];norm_num
  have d0 : HasDerivAt (fun r => level (line x u r)) (normalResponse x u) 0 :=
    (q_diff (quartics x u).2).hasDerivAt
  have d1 := ((q_diff (quartics x u).1).hasDerivAt).sub ((dn.pow 2).const_mul (energy x))
  have g : HasDerivAt (fun r => objective x (line x u r)) (response x u) 0 :=
    d1.differentiableAt.hasDerivAt
  have e := (g.sub (d0.const_mul 9)).unique df
  rw [s u] at e
  simp only [u,dlevel,origin,n,show energy x = 9*(W x+56/27)-29 from by rw [energy,ss,n];ring] at e
  unfold bladeWeight
  linarith only [e]

/-- Every component satisfies the complex Euler equation, with no division
    by the amplitude. This also constrains determinants outside the support. -/
theorem bladeStationarity (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210) :
    bladeContraction x j = (bladeWeight x k j : ℂ) * conj (x j) := by
  have a := bladeReal x n p dg k s j 1
  have b := bladeReal x n p dg k s j Complex.I
  apply Complex.ext
  · simpa [Complex.mul_re] using a
  · simp only [Complex.I_mul_re,Complex.mul_I_re,mul_neg,neg_inj] at b
    simpa [Complex.mul_im] using b

theorem bladeAmplitude (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210) :
    x j * bladeContraction x j = ((bladeWeight x k j * ‖x j‖^2 : ℝ) : ℂ) := by
  rw [bladeStationarity x n p dg k s j,Complex.ofReal_mul,Complex.sq_norm,←Complex.mul_conj]
  ring

theorem bladePhase (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210) :
    (x j * bladeContraction x j).im = 0 := by
  rw [bladeAmplitude x n p dg k s j,Complex.ofReal_im]

theorem bladeEmpty (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210) (e : x j = 0) :
    bladeContraction x j = 0 := by
  simp [bladeStationarity x n p dg k s j,e]

end Ten
#check Ten.bladeLoad
#print axioms Ten.bladeLoad
#check Ten.bladeLine
#print axioms Ten.bladeLine
#check Ten.bladeNormal
#print axioms Ten.bladeNormal
#check Ten.bladeCoeff
#print axioms Ten.bladeCoeff
#check Ten.bladeCoeffDeriv
#print axioms Ten.bladeCoeffDeriv
#check Ten.bladeWedge
#print axioms Ten.bladeWedge
#check Ten.bladeReal
#print axioms Ten.bladeReal
#check Ten.bladeStationarity
#print axioms Ten.bladeStationarity
#check Ten.bladeAmplitude
#print axioms Ten.bladeAmplitude
#check Ten.bladePhase
#print axioms Ten.bladePhase
#check Ten.bladeEmpty
#print axioms Ten.bladeEmpty
