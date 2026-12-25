import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic

/- Rational sum-of-squares certificates on the distinct blocks of the
   two projected coefficient tables for K = 729/64. Each form contains
   all its matrix entries before combining symmetric cross terms. -/
noncomputable section
namespace Connect
set_option maxHeartbeats 5500000
set_option maxRecDepth 5000

def block0 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  x0*((16)*x0 + (-16)*x7 + (-16)*x8 + (-16)*x9) +
  x1*((8)*x1 + (-4)*x5 + (-4)*x6 + (-4/3)*x7 + (-4/3)*x8 + (8/3)*x9) +
  x2*((8)*x2 + (-4)*x4 + (-4)*x6 + (-4/3)*x7 + (8/3)*x8 + (-4/3)*x9) +
  x3*((8)*x3 + (-4)*x4 + (-4)*x5 + (8/3)*x7 + (-4/3)*x8 + (-4/3)*x9) +
  x4*((-4)*x2 + (-4)*x3 + (8)*x4 + (-4/3)*x7 + (-4/3)*x8 + (8/3)*x9) +
  x5*((-4)*x1 + (-4)*x3 + (8)*x5 + (-4/3)*x7 + (8/3)*x8 + (-4/3)*x9) +
  x6*((-4)*x1 + (-4)*x2 + (8)*x6 + (8/3)*x7 + (-4/3)*x8 + (-4/3)*x9) +
  x7*((-16)*x0 + (-4/3)*x1 + (-4/3)*x2 + (8/3)*x3 + (-4/3)*x4 + (-4/3)*x5 + (8/3)*x6 + (64/3)*x7 + (40/3)*x8 + (40/3)*x9) +
  x8*((-16)*x0 + (-4/3)*x1 + (8/3)*x2 + (-4/3)*x3 + (-4/3)*x4 + (8/3)*x5 + (-4/3)*x6 + (40/3)*x7 + (64/3)*x8 + (40/3)*x9) +
  x9*((-16)*x0 + (8/3)*x1 + (-4/3)*x2 + (-4/3)*x3 + (8/3)*x4 + (-4/3)*x5 + (-4/3)*x6 + (40/3)*x7 + (40/3)*x8 + (64/3)*x9)

theorem block0_nonneg (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : 0 ≤ block0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 := by
  have h : block0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =
      (16)*((1)*x0 + (-1)*x7 + (-1)*x8 + (-1)*x9)^2 +
      (8)*((1)*x1 + (-1/2)*x5 + (-1/2)*x6 + (-1/6)*x7 + (-1/6)*x8 + (1/3)*x9)^2 +
      (8)*((1)*x2 + (-1/2)*x4 + (-1/2)*x6 + (-1/6)*x7 + (1/3)*x8 + (-1/6)*x9)^2 +
      (8)*((1)*x3 + (-1/2)*x4 + (-1/2)*x5 + (1/3)*x7 + (-1/6)*x8 + (-1/6)*x9)^2 +
      (4)*((1)*x4 + (-1/2)*x5 + (-1/2)*x6 + (-1/6)*x7 + (-1/6)*x8 + (1/3)*x9)^2 +
      (3)*((1)*x5 + (-1)*x6 + (-1/3)*x7 + (1/3)*x8)^2 +
      (32/9)*((1)*x7 + (-1/2)*x8 + (-1/2)*x9)^2 +
      (8/3)*((1)*x8 + (-1)*x9)^2 := by
    unfold block0
    ring
  rw [h]
  positivity

def block1 (x0 x1 x2 x3 x4 x5 : ℝ) : ℝ :=
  x0*((4)*x0 + (-4)*x1 + (-4)*x2 + (-4)*x3 + (4)*x4 + (4)*x5) +
  x1*((-4)*x0 + (4)*x1 + (4)*x2 + (4)*x3 + (-4)*x4 + (-4)*x5) +
  x2*((-4)*x0 + (4)*x1 + (19)*x2 + (-3)*x3 + (-3)*x4 + (3)*x5) +
  x3*((-4)*x0 + (4)*x1 + (-3)*x2 + (19)*x3 + (3)*x4 + (-3)*x5) +
  x4*((4)*x0 + (-4)*x1 + (-3)*x2 + (3)*x3 + (19)*x4 + (-3)*x5) +
  x5*((4)*x0 + (-4)*x1 + (3)*x2 + (-3)*x3 + (-3)*x4 + (19)*x5)

theorem block1_nonneg (x0 x1 x2 x3 x4 x5 : ℝ) : 0 ≤ block1 x0 x1 x2 x3 x4 x5 := by
  have h : block1 x0 x1 x2 x3 x4 x5 =
      (4)*((1)*x0 + (-1)*x1 + (-1)*x2 + (-1)*x3 + (1)*x4 + (1)*x5)^2 +
      (15)*((1)*x2 + (-7/15)*x3 + (1/15)*x4 + (7/15)*x5)^2 +
      (176/15)*((1)*x3 + (7/11)*x4 + (4/11)*x5)^2 +
      (112/11)*((1)*x4 + (-1)*x5)^2 := by
    unfold block1
    ring
  rw [h]
  positivity

def block2 (x0 x1 x2 x3 x4 x5 : ℝ) : ℝ :=
  x0*((4)*x0 + (4)*x1 + (-4)*x2 + (-4)*x3 + (-4)*x4 + (-4)*x5) +
  x1*((4)*x0 + (4)*x1 + (-4)*x2 + (-4)*x3 + (-4)*x4 + (-4)*x5) +
  x2*((-4)*x0 + (-4)*x1 + (19)*x2 + (-3)*x3 + (3)*x4 + (-3)*x5) +
  x3*((-4)*x0 + (-4)*x1 + (-3)*x2 + (19)*x3 + (-3)*x4 + (3)*x5) +
  x4*((-4)*x0 + (-4)*x1 + (3)*x2 + (-3)*x3 + (19)*x4 + (-3)*x5) +
  x5*((-4)*x0 + (-4)*x1 + (-3)*x2 + (3)*x3 + (-3)*x4 + (19)*x5)

theorem block2_nonneg (x0 x1 x2 x3 x4 x5 : ℝ) : 0 ≤ block2 x0 x1 x2 x3 x4 x5 := by
  have h : block2 x0 x1 x2 x3 x4 x5 =
      (4)*((1)*x0 + (1)*x1 + (-1)*x2 + (-1)*x3 + (-1)*x4 + (-1)*x5)^2 +
      (15)*((1)*x2 + (-7/15)*x3 + (-1/15)*x4 + (-7/15)*x5)^2 +
      (176/15)*((1)*x3 + (-7/11)*x4 + (-4/11)*x5)^2 +
      (112/11)*((1)*x4 + (-1)*x5)^2 := by
    unfold block2
    ring
  rw [h]
  positivity

def block3 (x0 x1 x2 x3 x4 x5 : ℝ) : ℝ :=
  x0*((12)*x0 + (-4)*x1 + (-2)*x2 + (6)*x3 + (-6)*x4 + (2)*x5) +
  x1*((-4)*x0 + (12)*x1 + (6)*x2 + (-2)*x3 + (2)*x4 + (-6)*x5) +
  x2*((-2)*x0 + (6)*x1 + (12)*x2 + (-4)*x3 + (-6)*x4 + (2)*x5) +
  x3*((6)*x0 + (-2)*x1 + (-4)*x2 + (12)*x3 + (2)*x4 + (-6)*x5) +
  x4*((-6)*x0 + (2)*x1 + (-6)*x2 + (2)*x3 + (12)*x4 + (-4)*x5) +
  x5*((2)*x0 + (-6)*x1 + (2)*x2 + (-6)*x3 + (-4)*x4 + (12)*x5)

theorem block3_nonneg (x0 x1 x2 x3 x4 x5 : ℝ) : 0 ≤ block3 x0 x1 x2 x3 x4 x5 := by
  have h : block3 x0 x1 x2 x3 x4 x5 =
      (12)*((1)*x0 + (-1/3)*x1 + (-1/6)*x2 + (1/2)*x3 + (-1/2)*x4 + (1/6)*x5)^2 +
      (32/3)*((1)*x1 + (1/2)*x2 + (-1/2)*x5)^2 +
      (9)*((1)*x2 + (-1/3)*x3 + (-7/9)*x4 + (5/9)*x5)^2 +
      (8)*((1)*x3 + (1/3)*x4 + (-2/3)*x5)^2 +
      (8/3)*((1)*x4 + (1)*x5)^2 := by
    unfold block3
    ring
  rw [h]
  positivity

def block4 (x0 x1 x2 x3 x4 x5 : ℝ) : ℝ :=
  x0*((12)*x0 + (4)*x1 + (-2)*x2 + (-6)*x3 + (-6)*x4 + (-2)*x5) +
  x1*((4)*x0 + (12)*x1 + (-6)*x2 + (-2)*x3 + (-2)*x4 + (-6)*x5) +
  x2*((-2)*x0 + (-6)*x1 + (12)*x2 + (4)*x3 + (-6)*x4 + (-2)*x5) +
  x3*((-6)*x0 + (-2)*x1 + (4)*x2 + (12)*x3 + (-2)*x4 + (-6)*x5) +
  x4*((-6)*x0 + (-2)*x1 + (-6)*x2 + (-2)*x3 + (12)*x4 + (4)*x5) +
  x5*((-2)*x0 + (-6)*x1 + (-2)*x2 + (-6)*x3 + (4)*x4 + (12)*x5)

theorem block4_nonneg (x0 x1 x2 x3 x4 x5 : ℝ) : 0 ≤ block4 x0 x1 x2 x3 x4 x5 := by
  have h : block4 x0 x1 x2 x3 x4 x5 =
      (12)*((1)*x0 + (1/3)*x1 + (-1/6)*x2 + (-1/2)*x3 + (-1/2)*x4 + (-1/6)*x5)^2 +
      (32/3)*((1)*x1 + (-1/2)*x2 + (-1/2)*x5)^2 +
      (9)*((1)*x2 + (1/3)*x3 + (-7/9)*x4 + (-5/9)*x5)^2 +
      (8)*((1)*x3 + (-1/3)*x4 + (-2/3)*x5)^2 +
      (8/3)*((1)*x4 + (-1)*x5)^2 := by
    unfold block4
    ring
  rw [h]
  positivity

def block5 (x0 x1 x2 x3 x4 x5 : ℝ) : ℝ :=
  x0*((4)*x0 + (-4)*x1 + (-4)*x2 + (-4)*x3 + (4)*x4 + (4)*x5) +
  x1*((-4)*x0 + (19)*x1 + (-3)*x2 + (4)*x3 + (-3)*x4 + (3)*x5) +
  x2*((-4)*x0 + (-3)*x1 + (19)*x2 + (4)*x3 + (3)*x4 + (-3)*x5) +
  x3*((-4)*x0 + (4)*x1 + (4)*x2 + (4)*x3 + (-4)*x4 + (-4)*x5) +
  x4*((4)*x0 + (-3)*x1 + (3)*x2 + (-4)*x3 + (19)*x4 + (-3)*x5) +
  x5*((4)*x0 + (3)*x1 + (-3)*x2 + (-4)*x3 + (-3)*x4 + (19)*x5)

theorem block5_nonneg (x0 x1 x2 x3 x4 x5 : ℝ) : 0 ≤ block5 x0 x1 x2 x3 x4 x5 := by
  have h : block5 x0 x1 x2 x3 x4 x5 =
      (4)*((1)*x0 + (-1)*x1 + (-1)*x2 + (-1)*x3 + (1)*x4 + (1)*x5)^2 +
      (15)*((1)*x1 + (-7/15)*x2 + (1/15)*x4 + (7/15)*x5)^2 +
      (176/15)*((1)*x2 + (7/11)*x4 + (4/11)*x5)^2 +
      (112/11)*((1)*x4 + (-1)*x5)^2 := by
    unfold block5
    ring
  rw [h]
  positivity

def block6 (x0 x1 x2 x3 x4 x5 : ℝ) : ℝ :=
  x0*((4)*x0 + (-4)*x1 + (-4)*x2 + (4)*x3 + (-4)*x4 + (-4)*x5) +
  x1*((-4)*x0 + (19)*x1 + (-3)*x2 + (-4)*x3 + (3)*x4 + (-3)*x5) +
  x2*((-4)*x0 + (-3)*x1 + (19)*x2 + (-4)*x3 + (-3)*x4 + (3)*x5) +
  x3*((4)*x0 + (-4)*x1 + (-4)*x2 + (4)*x3 + (-4)*x4 + (-4)*x5) +
  x4*((-4)*x0 + (3)*x1 + (-3)*x2 + (-4)*x3 + (19)*x4 + (-3)*x5) +
  x5*((-4)*x0 + (-3)*x1 + (3)*x2 + (-4)*x3 + (-3)*x4 + (19)*x5)

theorem block6_nonneg (x0 x1 x2 x3 x4 x5 : ℝ) : 0 ≤ block6 x0 x1 x2 x3 x4 x5 := by
  have h : block6 x0 x1 x2 x3 x4 x5 =
      (4)*((1)*x0 + (-1)*x1 + (-1)*x2 + (1)*x3 + (-1)*x4 + (-1)*x5)^2 +
      (15)*((1)*x1 + (-7/15)*x2 + (-1/15)*x4 + (-7/15)*x5)^2 +
      (176/15)*((1)*x2 + (-7/11)*x4 + (-4/11)*x5)^2 +
      (112/11)*((1)*x4 + (-1)*x5)^2 := by
    unfold block6
    ring
  rw [h]
  positivity

def block7 (x0 x1 x2 x3 x4 x5 : ℝ) : ℝ :=
  x0*((12)*x0 + (-2)*x1 + (-2)*x2 + (-4)*x3 + (6)*x4 + (6)*x5) +
  x1*((-2)*x0 + (12)*x1 + (-2)*x2 + (6)*x3 + (-4)*x4 + (6)*x5) +
  x2*((-2)*x0 + (-2)*x1 + (12)*x2 + (6)*x3 + (6)*x4 + (-4)*x5) +
  x3*((-4)*x0 + (6)*x1 + (6)*x2 + (12)*x3 + (-2)*x4 + (-2)*x5) +
  x4*((6)*x0 + (-4)*x1 + (6)*x2 + (-2)*x3 + (12)*x4 + (-2)*x5) +
  x5*((6)*x0 + (6)*x1 + (-4)*x2 + (-2)*x3 + (-2)*x4 + (12)*x5)

theorem block7_nonneg (x0 x1 x2 x3 x4 x5 : ℝ) : 0 ≤ block7 x0 x1 x2 x3 x4 x5 := by
  have h : block7 x0 x1 x2 x3 x4 x5 =
      (12)*((1)*x0 + (-1/6)*x1 + (-1/6)*x2 + (-1/3)*x3 + (1/2)*x4 + (1/2)*x5)^2 +
      (35/3)*((1)*x1 + (-1/5)*x2 + (16/35)*x3 + (-9/35)*x4 + (3/5)*x5)^2 +
      (56/5)*((1)*x2 + (4/7)*x3 + (4/7)*x4 + (-1/7)*x5)^2 +
      (32/7)*((1)*x3 + (-1/2)*x4 + (-1/2)*x5)^2 +
      (24/7)*((1)*x4 + (-1)*x5)^2 := by
    unfold block7
    ring
  rw [h]
  positivity

def block8 (x0 x1 : ℝ) : ℝ :=
  x0*((14)*x0 + (-10)*x1) +
  x1*((-10)*x0 + (14)*x1)

theorem block8_nonneg (x0 x1 : ℝ) : 0 ≤ block8 x0 x1 := by
  have h : block8 x0 x1 =
      (14)*((1)*x0 + (-5/7)*x1)^2 +
      (48/7)*((1)*x1)^2 := by
    unfold block8
    ring
  rw [h]
  positivity

def block9 (x0 x1 : ℝ) : ℝ :=
  x0*((14)*x0 + (10)*x1) +
  x1*((10)*x0 + (14)*x1)

theorem block9_nonneg (x0 x1 : ℝ) : 0 ≤ block9 x0 x1 := by
  have h : block9 x0 x1 =
      (14)*((1)*x0 + (5/7)*x1)^2 +
      (48/7)*((1)*x1)^2 := by
    unfold block9
    ring
  rw [h]
  positivity

def block10 (x0 x1 x2 x3 x4 x5 : ℝ) : ℝ :=
  x0*((12)*x0 + (-2)*x1 + (-2)*x2 + (4)*x3 + (-6)*x4 + (-6)*x5) +
  x1*((-2)*x0 + (12)*x1 + (-2)*x2 + (-6)*x3 + (4)*x4 + (-6)*x5) +
  x2*((-2)*x0 + (-2)*x1 + (12)*x2 + (-6)*x3 + (-6)*x4 + (4)*x5) +
  x3*((4)*x0 + (-6)*x1 + (-6)*x2 + (12)*x3 + (-2)*x4 + (-2)*x5) +
  x4*((-6)*x0 + (4)*x1 + (-6)*x2 + (-2)*x3 + (12)*x4 + (-2)*x5) +
  x5*((-6)*x0 + (-6)*x1 + (4)*x2 + (-2)*x3 + (-2)*x4 + (12)*x5)

theorem block10_nonneg (x0 x1 x2 x3 x4 x5 : ℝ) : 0 ≤ block10 x0 x1 x2 x3 x4 x5 := by
  have h : block10 x0 x1 x2 x3 x4 x5 =
      (12)*((1)*x0 + (-1/6)*x1 + (-1/6)*x2 + (1/3)*x3 + (-1/2)*x4 + (-1/2)*x5)^2 +
      (35/3)*((1)*x1 + (-1/5)*x2 + (-16/35)*x3 + (9/35)*x4 + (-3/5)*x5)^2 +
      (56/5)*((1)*x2 + (-4/7)*x3 + (-4/7)*x4 + (1/7)*x5)^2 +
      (32/7)*((1)*x3 + (-1/2)*x4 + (-1/2)*x5)^2 +
      (24/7)*((1)*x4 + (-1)*x5)^2 := by
    unfold block10
    ring
  rw [h]
  positivity

def block11 (x0 x1 : ℝ) : ℝ :=
  x0*((22)*x0 + (-6)*x1) +
  x1*((-6)*x0 + (22)*x1)

theorem block11_nonneg (x0 x1 : ℝ) : 0 ≤ block11 x0 x1 := by
  have h : block11 x0 x1 =
      (22)*((1)*x0 + (-3/11)*x1)^2 +
      (224/11)*((1)*x1)^2 := by
    unfold block11
    ring
  rw [h]
  positivity

def block12 (x0 x1 : ℝ) : ℝ :=
  x0*((22)*x0 + (6)*x1) +
  x1*((6)*x0 + (22)*x1)

theorem block12_nonneg (x0 x1 : ℝ) : 0 ≤ block12 x0 x1 := by
  have h : block12 x0 x1 =
      (22)*((1)*x0 + (3/11)*x1)^2 +
      (224/11)*((1)*x1)^2 := by
    unfold block12
    ring
  rw [h]
  positivity

def block13 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  x0*((14/5)*x0 + (-14/5)*x1 + (-14/5)*x2 + (-14/5)*x3 + (-14/5)*x4 + (-14/5)*x5 + (-14/5)*x6 + (14/5)*x7 + (14/5)*x8 + (14/5)*x9) +
  x1*((-14/5)*x0 + (202/15)*x1 + (-38/15)*x2 + (-38/15)*x3 + (-38/15)*x4 + (82/15)*x5 + (82/15)*x6 + (-82/15)*x7 + (-82/15)*x8 + (38/15)*x9) +
  x2*((-14/5)*x0 + (-38/15)*x1 + (202/15)*x2 + (-38/15)*x3 + (82/15)*x4 + (-38/15)*x5 + (82/15)*x6 + (-82/15)*x7 + (38/15)*x8 + (-82/15)*x9) +
  x3*((-14/5)*x0 + (-38/15)*x1 + (-38/15)*x2 + (202/15)*x3 + (82/15)*x4 + (82/15)*x5 + (-38/15)*x6 + (38/15)*x7 + (-82/15)*x8 + (-82/15)*x9) +
  x4*((-14/5)*x0 + (-38/15)*x1 + (82/15)*x2 + (82/15)*x3 + (202/15)*x4 + (-38/15)*x5 + (-38/15)*x6 + (-82/15)*x7 + (-82/15)*x8 + (38/15)*x9) +
  x5*((-14/5)*x0 + (82/15)*x1 + (-38/15)*x2 + (82/15)*x3 + (-38/15)*x4 + (202/15)*x5 + (-38/15)*x6 + (-82/15)*x7 + (38/15)*x8 + (-82/15)*x9) +
  x6*((-14/5)*x0 + (82/15)*x1 + (82/15)*x2 + (-38/15)*x3 + (-38/15)*x4 + (-38/15)*x5 + (202/15)*x6 + (38/15)*x7 + (-82/15)*x8 + (-82/15)*x9) +
  x7*((14/5)*x0 + (-82/15)*x1 + (-82/15)*x2 + (38/15)*x3 + (-82/15)*x4 + (-82/15)*x5 + (38/15)*x6 + (202/15)*x7 + (-38/15)*x8 + (-38/15)*x9) +
  x8*((14/5)*x0 + (-82/15)*x1 + (38/15)*x2 + (-82/15)*x3 + (-82/15)*x4 + (38/15)*x5 + (-82/15)*x6 + (-38/15)*x7 + (202/15)*x8 + (-38/15)*x9) +
  x9*((14/5)*x0 + (38/15)*x1 + (-82/15)*x2 + (-82/15)*x3 + (38/15)*x4 + (-82/15)*x5 + (-82/15)*x6 + (-38/15)*x7 + (-38/15)*x8 + (202/15)*x9)

theorem block13_nonneg (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : 0 ≤ block13 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 := by
  have h : block13 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =
      (14/5)*((1)*x0 + (-1)*x1 + (-1)*x2 + (-1)*x3 + (-1)*x4 + (-1)*x5 + (-1)*x6 + (1)*x7 + (1)*x8 + (1)*x9)^2 +
      (32/3)*((1)*x1 + (-1/2)*x2 + (-1/2)*x3 + (-1/2)*x4 + (1/4)*x5 + (1/4)*x6 + (-1/4)*x7 + (-1/4)*x8 + (1/2)*x9)^2 +
      (8)*((1)*x2 + (-1)*x3 + (-1/2)*x5 + (1/2)*x6 + (-1/2)*x7 + (1/2)*x8)^2 +
      (8)*((1)*x4 + (-1/2)*x5 + (-1/2)*x6 + (-1/2)*x7 + (-1/2)*x8 + (1)*x9)^2 +
      (6)*((1)*x5 + (-1)*x6 + (-1)*x7 + (1)*x8)^2 := by
    unfold block13
    ring
  rw [h]
  positivity

end Connect
#check Connect.block0_nonneg
#print axioms Connect.block0_nonneg
#check Connect.block1_nonneg
#print axioms Connect.block1_nonneg
#check Connect.block2_nonneg
#print axioms Connect.block2_nonneg
#check Connect.block3_nonneg
#print axioms Connect.block3_nonneg
#check Connect.block4_nonneg
#print axioms Connect.block4_nonneg
#check Connect.block5_nonneg
#print axioms Connect.block5_nonneg
#check Connect.block6_nonneg
#print axioms Connect.block6_nonneg
#check Connect.block7_nonneg
#print axioms Connect.block7_nonneg
#check Connect.block8_nonneg
#print axioms Connect.block8_nonneg
#check Connect.block9_nonneg
#print axioms Connect.block9_nonneg
#check Connect.block10_nonneg
#print axioms Connect.block10_nonneg
#check Connect.block11_nonneg
#print axioms Connect.block11_nonneg
#check Connect.block12_nonneg
#print axioms Connect.block12_nonneg
#check Connect.block13_nonneg
#print axioms Connect.block13_nonneg
