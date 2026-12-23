import ProjectionCompatibility.Bridge
namespace FullPf
open Matrix Finset InnerProductSpace
noncomputable section
abbrev Space (K : Type*) [RCLike K] (r : ℕ) (M : Type*) := EuclideanSpace K (Rows r × M)
variable {K M : Type*} [RCLike K] [Fintype M] {r : ℕ}

def pack (F : Matrix (Rows r) M K) : Space K r M :=
  WithLp.toLp 2 fun p => F p.1 p.2
def mat (X : Space K r M) : Matrix (Rows r) M K := Matrix.of fun i j => X (i,j)
omit [Fintype M] in
@[simp] lemma mat_pack (F : Matrix (Rows r) M K) : mat (pack F) = F := rfl
omit [Fintype M] in
@[simp] lemma pack_mat (X : Space K r M) : pack (mat X) = X := rfl

lemma frob (X : Space K r M) : ‖X‖^2 = mass (mat X) := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type];rfl

lemma ip_real (X Y : Space K r M) : inner ℝ X Y = RCLike.re (inner K X Y) := by
  rw [PiLp.inner_apply,PiLp.inner_apply,map_sum]
  rfl

def unpack : Space K r M →L[K] (Rows r → M → K) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => mat X
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

def val (D : Matrix M M K) (X : Space K r M) : K := g D (mat X)
def amp (D : Matrix M M K) (c : ℝ) (X : Space K r M) := c * ‖val D X‖
def diff (D : Matrix M M K) (X : Space K r M) : Space K r M →L[K] K :=
  (rowDer D (mat X)).comp unpack

theorem dval (D : Matrix M M K) (X : Space K r M) : HasFDerivAt (val D) (diff D X) X :=
  (frechet D ((unpack (K:=K) (M:=M) (r:=r)) X)).comp X (unpack (K:=K) (M:=M) (r:=r)).hasFDerivAt

theorem amp_cont (D : Matrix M M K) (c : ℝ) : Continuous (amp (r:=r) D c) :=
  continuous_const.mul (continuous_iff_continuousAt.mpr (fun x => (dval D x).continuousAt)).norm

variable {D : Matrix M M K} {X : Space K r M}

theorem amp_diff (c : ℝ) (h : val D X ≠ 0) : DifferentiableAt ℝ (amp D c) X :=
  (((dval D X).restrictScalars ℝ).differentiableAt.norm ℝ h).const_mul c

theorem amp_apply (c : ℝ) (h : val D X ≠ 0) (Y : Space K r M) :
    fderiv ℝ (amp D c) X Y = (c / ‖val D X‖) * inner ℝ (val D X) (diff D X Y) := by
  have hd := (dval D X).restrictScalars ℝ
  have h' := (hd.differentiableAt.norm ℝ h).hasFDerivAt
  have hh := congrArg (fun L : Space K r M →L[ℝ] ℝ => L Y)
    ((h'.mul h').unique (show HasFDerivAt (fun y => ‖val D y‖ * ‖val D y‖) (2 • (innerSL ℝ (val D X)).comp ((diff D X).restrictScalars ℝ)) X by simpa only [pow_two] using hd.norm_sq))
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply, two_smul,innerSL_apply] at hh
  rw [show amp (r:=r) D c = fun X => c * ‖val D X‖ from rfl, (h'.const_mul c).fderiv]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  have := norm_pos_iff.mpr h
  field_simp
  change _ + _ = inner ℝ (val D X) (diff D X Y) + inner ℝ (val D X) (diff D X Y) at hh
  linear_combination c/2 * hh

theorem grad_apply (f : Space K r M → ℝ) (X Y : Space K r M) :
    inner ℝ (gradient f X) Y = fderiv ℝ f X Y := toDual_symm_apply

theorem grad_radial (c : ℝ) (h : val D X ≠ 0) :
    inner ℝ (gradient (amp D c) X) X = (2*r:ℕ) * amp D c X := by
  rw [grad_apply,amp_apply c h]
  have hr : diff D X X = ((2*r:ℕ):ℝ) • val D X := by
    rw [RCLike.real_smul_eq_coe_mul,RCLike.ofReal_natCast]; exact radial D (mat X)
  rw [hr,real_inner_smul_right,real_inner_self_eq_norm_sq,amp]
  have := norm_pos_iff.mpr h
  field_simp

variable [DecidableEq M]
def rep (D : Matrix M M K) (X : Space K r M) : Space K r M :=
  pack (Matrix.of fun i j => star (cof D (mat X) i j))

lemma rep_norm (D : Matrix M M K) (X : Space K r M) :
    ‖rep D X‖^2 = mass (cof D (mat X)) := by
  rw [frob];simp [rep,mass,sq]

lemma rep_ip (D : Matrix M M K) (X Y : Space K r M) :
    inner K (rep D X) Y = diff D X Y := by
  change _ = rowDer D (mat X) (mat Y)
  rw [EuclideanSpace.inner_eq_star_dotProduct,derivative_dot,dotProduct,Fintype.sum_prod_type]
  simp [rep,pack,mat,dotProduct]

theorem amp_grad (c : ℝ) (h : val D X ≠ 0) :
    gradient (amp D c) X = (c / ‖val D X‖) • (val D X • rep D X) := by
  apply ext_inner_right ℝ
  intro Y
  rw [grad_apply,amp_apply c h,real_inner_smul_left,ip_real,inner_smul_left,rep_ip]
  rw [real_inner_eq_re_inner K (val D X),RCLike.inner_apply']

theorem grad_norm (c : ℝ) (h : val D X ≠ 0) :
    ‖gradient (amp D c) X‖^2 = c^2 * mass (cof D (mat X)) := by
  rw [amp_grad c h,norm_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow,rep_norm]
  have := norm_pos_iff.mpr h
  field_simp
end
end FullPf
