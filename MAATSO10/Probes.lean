import MAATSO10.Lines
import MAATSO10.Binary
import MAATSO10.TableRef
noncomputable section
namespace MAAT

def mirror (X : Four) : Four := fun s => if (9 : Axis) ∈ s.val then -X s else X s
def average (f : Four → ℝ) (X : Four) := (f X+f (mirror X))/2

theorem fixed_small {f : ℕ → ℤ} (hf : ∀ i ≥ 512, f i = 0) :
    mirror (integerForm f) = integerForm f := by
  funext s
  unfold mirror
  split_ifs with h
  · have hh : 512 ≤ ∑ i ∈ s.val, wt i :=
      Finset.single_le_sum (f := wt) (fun _ _ => Nat.zero_le _) h
    simp [integerForm,hf _ hh]
  · rfl

theorem fixed_scale {x : Four} (h : mirror x = x) (t : ℝ) :
    mirror (t • x) = t • x := by
  calc
    _ = t • mirror x := by
      ext s; by_cases hs : (9 : Axis) ∈ s.val <;> simp [mirror,hs]
    _ = _ := by rw [h]

theorem fixed_line {x y : Four} (h : mirror x = x) (k : mirror y = y) (t : ℝ) :
    mirror (line x y t) = line x y t := by
  calc
    _ = mirror x + mirror (t • y) := by
      ext s; by_cases hs : (9 : Axis) ∈ s.val <;> simp [mirror,line,hs,add_comm]
    _ = _ := by rw [h,fixed_scale k]; rfl

theorem fixed_reference (v : ℝ) : mirror (X₀ v) = X₀ v := by
  apply fixed_scale
  apply fixed_small
  intro i hi
  simp [simpleCoeff, show i ≠ 15 by omega]

theorem fixed_witness (v b : ℝ) : mirror (XC v b) = XC v b := by
  apply fixed_scale
  apply fixed_small
  intro i hi
  simp [cayleyCoeff]; omega

def single (n : ℕ) : Four := integerForm (fun k => if k = n then 1 else 0)
def y₀ := single 240
def y₁ := single 113
def ypm (s : ℝ) := line (single 51) (single 60) s

theorem fixed_single (n : ℕ) (h : n < 512) : mirror (single n) = single n := by
  apply fixed_small
  intro i hi
  simp [show i ≠ n by omega]

theorem fixed_ypm (s : ℝ) : mirror (ypm s) = ypm s :=
  fixed_line (fixed_single _ (by decide)) (fixed_single _ (by decide)) s

def gradientSq (x : Four) := ∑ i : Blade, (fderiv ℝ C x (Pi.single i 1) / 6)^2
def angular (d p z w : ℝ) (x : Four) := d*D x+p*P x+z*Z4 x+w*C x
def expansion (c r q d p z w : ℝ) (x : Four) :=
  c + r*N x + q*N x^2 + angular d p z w x

/-- Invariant-theory bridge proved in Upper.lean. The input may be orientation-sensitive. -/
def ReflectionSpan : Prop :=
  ∀ f : Four → ℝ, DegreeLE 4 f → Invariant f →
    ∃ c r q d p z w : ℝ, ∀ x, average f x = expansion c r q d p z w x

def row (v : ℝ) (f : Four → ℝ) (y : Four) :=
  iteratedDeriv 2 (fun t => f (line (X₀ v) y t)) 0

/-- Entries required on just four specified lines, before normalization.
The last two probe vectors have squared length two. -/
def ProbeTable (v : ℝ) : Prop :=
  ∀ d p z w : ℝ, let f := angular d p z w
    row v f y₀ = 16*(v^2*d)+24*(v^2*p) ∧
    row v f y₁ = 12*(v^2*d)+24*(v^2*p) ∧
    row v f (ypm 1) = 2*(8*(v^2*d)+16*(v^2*p)+2*(v^2*z)+6*(v*w)) ∧
    row v f (ypm (-1)) = 2*(8*(v^2*d)+16*(v^2*p)+2*(v^2*z)-6*(v*w))

theorem QuartF.smul {f : Four → ℝ} (h : QuartF f) (s : ℝ) (x : Four) :
    f (s • x) = s^4*f x := by
  obtain ⟨_,_,_,he⟩ := h x x
  simpa using he s 0

theorem unit_DZ : D unitBlade = 0 ∧ Z4 unitBlade = 0 := by
  have h : data4 unitBlade = (1,0,0,0,0) := rRefdata
  simp only [data4, Prod.mk.injEq] at h
  exact ⟨h.2.1,h.2.2.2.1⟩

theorem angular_zero (d p z w v : ℝ) :
    angular d p z w (X₀ v) = 0 := by
  simp [angular,X₀,quart_D.smul,quart_Z.smul,unit_DZ.1,unit_DZ.2,P_scale,C_scale,
    unit_data.2.1,unit_data.2.2]

theorem probe_injective {v : ℝ} (hv : 0 < v) (ht : ProbeTable v) (d p z w : ℝ)
    (hz : ∀ y, mirror y = y → row v (angular d p z w) y = 0) :
    d = 0 ∧ p = 0 ∧ z = 0 ∧ w = 0 := by
  obtain ⟨h₀,h₁,hp,hm⟩ := ht d p z w
  rw [hz y₀ (fixed_single _ (by decide))] at h₀
  rw [hz y₁ (fixed_single _ (by decide))] at h₁
  rw [hz _ (fixed_ypm 1)] at hp
  rw [hz _ (fixed_ypm (-1))] at hm
  obtain ⟨a,b,c,e⟩ := transverse_unique h₀.symm h₁.symm
    (show 8*(v^2*d)+16*(v^2*p)+2*(v^2*z)+6*(v*w)=0 by linarith only [hp])
    (show 8*(v^2*d)+16*(v^2*p)+2*(v^2*z)-6*(v*w)=0 by linarith only [hm])
  simpa [hv.ne'] using And.intro a (And.intro b (And.intro c e))

theorem quartic_independence_of_table (ht : ProbeTable 1)
    (q d p z : ℝ) (h : ∀ x, q*N x^2 + angular d p z 0 x = 0) :
    q = 0 ∧ d = 0 ∧ p = 0 ∧ z = 0 := by
  have hq := h (X₀ 1)
  simp only [angular_zero,(reference_data 1).1,one_pow,mul_one,add_zero] at hq
  subst q
  have hf : angular d p z 0 = fun _ => 0 := funext fun x => by simpa using h x
  obtain ⟨a,b,c,_⟩ := probe_injective (by norm_num : (0:ℝ) < 1) ht d p z 0
    (fun y _ => by rw [hf]; simp [row,iteratedDeriv_succ])
  exact ⟨rfl,a,b,c⟩
end MAAT
