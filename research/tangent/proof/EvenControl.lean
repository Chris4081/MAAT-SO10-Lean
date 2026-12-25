import PairParity

noncomputable section
namespace BasisF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

theorem n_nonneg (x : Input) : 0 ≤ N x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem even_quart (f : Input → ℝ) (h : SafeQuart f)
    (x u : Input) (nx : N x ≤ 1) (nu : N u = 1)
    (e : N (line x u 1) ≤ 2) (ev : ∀ t : ℝ, f (line x u t) = f (line x u (-t)))
    (r : ℝ) (s : r^2 ≤ 1) : |f (line x u r)-f x| ≤ 16*r^2 := by
  obtain ⟨l,q,c,p⟩ := h.1 x u
  dsimp only at p
  have g : f (line x u r)-f x = r^2*(f (line x u 1)-f x-(1-r^2)*f u) := by
    have d := ev 1
    have a := ev r
    rw [p,p] at d a
    rw [p,p]
    linear_combination a/2 - r^2/2*d
  have b : f x ≤ 4 := by nlinarith only [(h.2 x).2,n_nonneg x,nx]
  have z : f (line x u 1) ≤ 16 := by
    nlinarith only [(h.2 (line x u 1)).2,n_nonneg (line x u 1),e]
  have w := (h.2 u).2
  rw [nu] at w
  rw [g,abs_mul,abs_of_nonneg (sq_nonneg r),mul_comm (16:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
  rw [abs_le]
  constructor <;> linarith only [b,z,w,(h.2 x).1,(h.2 (line x u 1)).1,
    mul_nonneg (sub_nonneg.mpr s) (h.2 u).1,mul_nonneg (sq_nonneg r) (h.2 u).1]

theorem keep_error (f : Input → ℝ) (h : SafeQuart f)
    (inv : ∀ x : Input, ∀ i j : Orb, i ≠ j → f (turn x i j (-1) 0) = f x)
    (x : Input) (nx : N x ≤ 1) (i j : Orb) (ne : i ≠ j) :
    |f x-f (keep i j x)| ≤ 16*(N x-N (keep i j x)) := by
  let z := dropOdd i j x
  let y := keep i j x
  have eq : N y + N z = N x := split_norm i j x
  rcases (n_nonneg z).eq_or_lt with zero|p
  · have same : x = keep i j x := by
      funext k
      by_cases a : agree i j k
      · simp [keep,a]
      have g : ‖z k‖^2 ≤ N z := Finset.single_le_sum (f:=fun i => ‖z i‖^2)
        (fun l _ => sq_nonneg _) (Finset.mem_univ _)
      have t : z k = 0 := norm_eq_zero.mp (by nlinarith only [g,zero])
      simpa [keep,a] using (show x k = 0 by simpa [z,dropOdd,a] using t)
    rw [←same];simp
  let r := Real.sqrt (N z)
  have rp : 0 < r := Real.sqrt_pos.mpr p
  have e : r^2 = N z := Real.sq_sqrt p.le
  let u := ((r⁻¹:ℝ):ℂ) • z
  have nu : N u = 1 := by
    rw [show N u = _ from (scaling z r⁻¹).1, inv_pow, e, inv_mul_cancel₀ p.ne']
  have ny : N y ≤ 1 := by linarith only [nx,p,eq]
  have ev (t : ℝ) : f (line y u t) = f (line y u (-t)) := by
    rw [←inv (line y u t) i j ne,(even_line x i j ne r⁻¹ t).1]
  have n1 : N (line y u 1) ≤ 2 := by
    have k : N (line y u 1) = N y + 1^2 * N u := (even_line x i j ne r⁻¹ 1).2
    linarith only [k,ny,nu]
  have ex : line y u r = x := by
    funext k
    simp only [line,u,Pi.smul_apply,smul_eq_mul,←mul_assoc,← Complex.ofReal_mul,
      mul_inv_cancel₀ rp.ne',Complex.ofReal_one,one_mul]
    by_cases a : agree i j k <;> simp [y,z,keep,dropOdd,a]
  have a := even_quart f h y u ny nu n1 ev r (by linarith only [nx,eq,e,n_nonneg y])
  rw [ex,e,show N z = N x-N y by linarith only [eq]] at a
  exact a

end BasisF
#check BasisF.n_nonneg
#print axioms BasisF.n_nonneg
#check BasisF.even_quart
#print axioms BasisF.even_quart
#check BasisF.keep_error
#print axioms BasisF.keep_error
