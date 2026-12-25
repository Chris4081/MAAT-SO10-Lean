import Connect.BlockPSD
import FermionGeometry.Paper16
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/- Parallelogram and continuity follow from the explicit polynomials.
   The 420-dimensional geometry enters through the coordinate maps. -/
noncomputable section
namespace Connect
open Paper16
set_option maxHeartbeats 14000000
set_option maxRecDepth 7000

def project (u : Input) := projected_real (fun i => (u i).re) + projected_imag (fun i => (u i).im)

def Regular (f : Input → ℝ) : Prop :=
  Continuous f ∧ ∀ x y, f (x+y)+f (x-y)=2*f x+2*f y

theorem regular_add {f g : Input → ℝ} (hf : Regular f) (hg : Regular g) :
    Regular (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1,fun x y => ?_⟩
  linarith only [hf.2 x y,hg.2 x y]

def realPart (i : Fin 210) : Input →ₗ[ℝ] ℝ where
  toFun := fun x => (x i).re
  map_add' := by intros; simp
  map_smul' := by intros; simp

def imagPart (i : Fin 210) : Input →ₗ[ℝ] ℝ where
  toFun := fun x => (x i).im
  map_add' := by intros; simp
  map_smul' := by intros; simp

theorem regular_block0 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => block0 (x0 t) (x1 t) (x2 t) (x3 t) (x4 t) (x5 t) (x6 t) (x7 t) (x8 t) (x9 t)) := by
  unfold Regular block0
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem regular_block1 (x0 x1 x2 x3 x4 x5 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => block1 (x0 t) (x1 t) (x2 t) (x3 t) (x4 t) (x5 t)) := by
  unfold Regular block1
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem regular_block2 (x0 x1 x2 x3 x4 x5 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => block2 (x0 t) (x1 t) (x2 t) (x3 t) (x4 t) (x5 t)) := by
  unfold Regular block2
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem regular_block3 (x0 x1 x2 x3 x4 x5 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => block3 (x0 t) (x1 t) (x2 t) (x3 t) (x4 t) (x5 t)) := by
  unfold Regular block3
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem regular_block4 (x0 x1 x2 x3 x4 x5 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => block4 (x0 t) (x1 t) (x2 t) (x3 t) (x4 t) (x5 t)) := by
  unfold Regular block4
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem regular_block5 (x0 x1 x2 x3 x4 x5 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => block5 (x0 t) (x1 t) (x2 t) (x3 t) (x4 t) (x5 t)) := by
  unfold Regular block5
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem regular_block6 (x0 x1 x2 x3 x4 x5 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => block6 (x0 t) (x1 t) (x2 t) (x3 t) (x4 t) (x5 t)) := by
  unfold Regular block6
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem regular_block7 (x0 x1 x2 x3 x4 x5 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => block7 (x0 t) (x1 t) (x2 t) (x3 t) (x4 t) (x5 t)) := by
  unfold Regular block7
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem regular_block8 (x0 x1 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => block8 (x0 t) (x1 t)) := by
  unfold Regular block8
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem regular_block9 (x0 x1 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => block9 (x0 t) (x1 t)) := by
  unfold Regular block9
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem regular_block10 (x0 x1 x2 x3 x4 x5 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => block10 (x0 t) (x1 t) (x2 t) (x3 t) (x4 t) (x5 t)) := by
  unfold Regular block10
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem regular_block11 (x0 x1 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => block11 (x0 t) (x1 t)) := by
  unfold Regular block11
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem regular_block12 (x0 x1 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => block12 (x0 t) (x1 t)) := by
  unfold Regular block12
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem regular_block13 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => block13 (x0 t) (x1 t) (x2 t) (x3 t) (x4 t) (x5 t) (x6 t) (x7 t) (x8 t) (x9 t)) := by
  unfold Regular block13
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem regular_real :
    Regular (fun x => projected_real (fun i => realPart i x)) := by
  unfold projected_real
  refine regular_add ?_ (regular_block12 (realPart 169) (realPart 180))
  refine regular_add ?_ (regular_block11 (realPart 168) (realPart 181))
  refine regular_add ?_ (regular_block11 (realPart 167) (realPart 182))
  refine regular_add ?_ (regular_block12 (realPart 166) (realPart 183))
  refine regular_add ?_ (regular_block11 (realPart 163) (realPart 186))
  refine regular_add ?_ (regular_block12 (realPart 162) (realPart 187))
  refine regular_add ?_ (regular_block12 (realPart 161) (realPart 188))
  refine regular_add ?_ (regular_block11 (realPart 160) (realPart 189))
  refine regular_add ?_ (regular_block12 (realPart 78) (realPart 125))
  refine regular_add ?_ (regular_block11 (realPart 77) (realPart 126))
  refine regular_add ?_ (regular_block11 (realPart 76) (realPart 127))
  refine regular_add ?_ (regular_block12 (realPart 75) (realPart 128))
  refine regular_add ?_ (regular_block11 (realPart 72) (realPart 131))
  refine regular_add ?_ (regular_block12 (realPart 71) (realPart 132))
  refine regular_add ?_ (regular_block12 (realPart 70) (realPart 133))
  refine regular_add ?_ (regular_block11 (realPart 69) (realPart 134))
  refine regular_add ?_ (regular_block9 (realPart 62) (realPart 100))
  refine regular_add ?_ (regular_block8 (realPart 61) (realPart 101))
  refine regular_add ?_ (regular_block8 (realPart 60) (realPart 102))
  refine regular_add ?_ (regular_block9 (realPart 59) (realPart 103))
  refine regular_add ?_ (regular_block9 (realPart 57) (realPart 93))
  refine regular_add ?_ (regular_block8 (realPart 56) (realPart 94))
  refine regular_add ?_ (regular_block9 (realPart 55) (realPart 91))
  refine regular_add ?_ (regular_block8 (realPart 54) (realPart 92))
  refine regular_add ?_ (regular_block8 (realPart 53) (realPart 97))
  refine regular_add ?_ (regular_block9 (realPart 52) (realPart 98))
  refine regular_add ?_ (regular_block8 (realPart 51) (realPart 95))
  refine regular_add ?_ (regular_block9 (realPart 50) (realPart 96))
  refine regular_add ?_ (regular_block10 (realPart 49) (realPart 58) (realPart 63) (realPart 90) (realPart 99) (realPart 104))
  refine regular_add ?_ (regular_block8 (realPart 47) (realPart 115))
  refine regular_add ?_ (regular_block9 (realPart 46) (realPart 116))
  refine regular_add ?_ (regular_block9 (realPart 45) (realPart 117))
  refine regular_add ?_ (regular_block8 (realPart 44) (realPart 118))
  refine regular_add ?_ (regular_block8 (realPart 42) (realPart 108))
  refine regular_add ?_ (regular_block9 (realPart 41) (realPart 109))
  refine regular_add ?_ (regular_block8 (realPart 40) (realPart 106))
  refine regular_add ?_ (regular_block9 (realPart 39) (realPart 107))
  refine regular_add ?_ (regular_block9 (realPart 38) (realPart 112))
  refine regular_add ?_ (regular_block8 (realPart 37) (realPart 113))
  refine regular_add ?_ (regular_block9 (realPart 36) (realPart 110))
  refine regular_add ?_ (regular_block8 (realPart 35) (realPart 111))
  refine regular_add ?_ (regular_block7 (realPart 34) (realPart 43) (realPart 48) (realPart 105) (realPart 114) (realPart 119))
  refine regular_add ?_ (regular_block6 (realPart 33) (realPart 67) (realPart 81) (realPart 88) (realPart 122) (realPart 136))
  refine regular_add ?_ (regular_block5 (realPart 32) (realPart 66) (realPart 80) (realPart 89) (realPart 123) (realPart 137))
  refine regular_add ?_ (regular_block6 (realPart 31) (realPart 65) (realPart 83) (realPart 86) (realPart 120) (realPart 138))
  refine regular_add ?_ (regular_block5 (realPart 30) (realPart 64) (realPart 82) (realPart 87) (realPart 121) (realPart 139))
  refine regular_add ?_ (regular_block6 (realPart 29) (realPart 74) (realPart 79) (realPart 84) (realPart 124) (realPart 129))
  refine regular_add ?_ (regular_block5 (realPart 28) (realPart 68) (realPart 73) (realPart 85) (realPart 130) (realPart 135))
  refine regular_add ?_ (regular_block4 (realPart 24) (realPart 25) (realPart 151) (realPart 152) (realPart 197) (realPart 198))
  refine regular_add ?_ (regular_block3 (realPart 23) (realPart 26) (realPart 150) (realPart 153) (realPart 196) (realPart 199))
  refine regular_add ?_ (regular_block4 (realPart 17) (realPart 20) (realPart 144) (realPart 147) (realPart 202) (realPart 205))
  refine regular_add ?_ (regular_block3 (realPart 16) (realPart 21) (realPart 143) (realPart 148) (realPart 201) (realPart 206))
  refine regular_add ?_ (regular_block4 (realPart 15) (realPart 18) (realPart 142) (realPart 145) (realPart 204) (realPart 207))
  refine regular_add ?_ (regular_block3 (realPart 14) (realPart 19) (realPart 141) (realPart 146) (realPart 203) (realPart 208))
  refine regular_add ?_ (regular_block2 (realPart 6) (realPart 11) (realPart 158) (realPart 172) (realPart 177) (realPart 191))
  refine regular_add ?_ (regular_block1 (realPart 5) (realPart 12) (realPart 157) (realPart 171) (realPart 178) (realPart 192))
  refine regular_add ?_ (regular_block2 (realPart 4) (realPart 9) (realPart 156) (realPart 174) (realPart 175) (realPart 193))
  refine regular_add ?_ (regular_block1 (realPart 3) (realPart 10) (realPart 155) (realPart 173) (realPart 176) (realPart 194))
  refine regular_add ?_ (regular_block2 (realPart 2) (realPart 7) (realPart 165) (realPart 170) (realPart 179) (realPart 184))
  refine regular_add ?_ (regular_block1 (realPart 1) (realPart 8) (realPart 159) (realPart 164) (realPart 185) (realPart 190))
  exact regular_block0 (realPart 0) (realPart 13) (realPart 22) (realPart 27) (realPart 140) (realPart 149) (realPart 154) (realPart 195) (realPart 200) (realPart 209)

theorem regular_imag :
    Regular (fun x => projected_imag (fun i => imagPart i x)) := by
  unfold projected_imag
  refine regular_add ?_ (regular_block11 (imagPart 169) (imagPart 180))
  refine regular_add ?_ (regular_block12 (imagPart 168) (imagPart 181))
  refine regular_add ?_ (regular_block12 (imagPart 167) (imagPart 182))
  refine regular_add ?_ (regular_block11 (imagPart 166) (imagPart 183))
  refine regular_add ?_ (regular_block12 (imagPart 163) (imagPart 186))
  refine regular_add ?_ (regular_block11 (imagPart 162) (imagPart 187))
  refine regular_add ?_ (regular_block11 (imagPart 161) (imagPart 188))
  refine regular_add ?_ (regular_block12 (imagPart 160) (imagPart 189))
  refine regular_add ?_ (regular_block11 (imagPart 78) (imagPart 125))
  refine regular_add ?_ (regular_block12 (imagPart 77) (imagPart 126))
  refine regular_add ?_ (regular_block12 (imagPart 76) (imagPart 127))
  refine regular_add ?_ (regular_block11 (imagPart 75) (imagPart 128))
  refine regular_add ?_ (regular_block12 (imagPart 72) (imagPart 131))
  refine regular_add ?_ (regular_block11 (imagPart 71) (imagPart 132))
  refine regular_add ?_ (regular_block11 (imagPart 70) (imagPart 133))
  refine regular_add ?_ (regular_block12 (imagPart 69) (imagPart 134))
  refine regular_add ?_ (regular_block8 (imagPart 62) (imagPart 100))
  refine regular_add ?_ (regular_block9 (imagPart 61) (imagPart 101))
  refine regular_add ?_ (regular_block9 (imagPart 60) (imagPart 102))
  refine regular_add ?_ (regular_block8 (imagPart 59) (imagPart 103))
  refine regular_add ?_ (regular_block8 (imagPart 57) (imagPart 93))
  refine regular_add ?_ (regular_block9 (imagPart 56) (imagPart 94))
  refine regular_add ?_ (regular_block8 (imagPart 55) (imagPart 91))
  refine regular_add ?_ (regular_block9 (imagPart 54) (imagPart 92))
  refine regular_add ?_ (regular_block9 (imagPart 53) (imagPart 97))
  refine regular_add ?_ (regular_block8 (imagPart 52) (imagPart 98))
  refine regular_add ?_ (regular_block9 (imagPart 51) (imagPart 95))
  refine regular_add ?_ (regular_block8 (imagPart 50) (imagPart 96))
  refine regular_add ?_ (regular_block7 (imagPart 49) (imagPart 58) (imagPart 63) (imagPart 90) (imagPart 99) (imagPart 104))
  refine regular_add ?_ (regular_block9 (imagPart 47) (imagPart 115))
  refine regular_add ?_ (regular_block8 (imagPart 46) (imagPart 116))
  refine regular_add ?_ (regular_block8 (imagPart 45) (imagPart 117))
  refine regular_add ?_ (regular_block9 (imagPart 44) (imagPart 118))
  refine regular_add ?_ (regular_block9 (imagPart 42) (imagPart 108))
  refine regular_add ?_ (regular_block8 (imagPart 41) (imagPart 109))
  refine regular_add ?_ (regular_block9 (imagPart 40) (imagPart 106))
  refine regular_add ?_ (regular_block8 (imagPart 39) (imagPart 107))
  refine regular_add ?_ (regular_block8 (imagPart 38) (imagPart 112))
  refine regular_add ?_ (regular_block9 (imagPart 37) (imagPart 113))
  refine regular_add ?_ (regular_block8 (imagPart 36) (imagPart 110))
  refine regular_add ?_ (regular_block9 (imagPart 35) (imagPart 111))
  refine regular_add ?_ (regular_block10 (imagPart 34) (imagPart 43) (imagPart 48) (imagPart 105) (imagPart 114) (imagPart 119))
  refine regular_add ?_ (regular_block5 (imagPart 33) (imagPart 67) (imagPart 81) (imagPart 88) (imagPart 122) (imagPart 136))
  refine regular_add ?_ (regular_block6 (imagPart 32) (imagPart 66) (imagPart 80) (imagPart 89) (imagPart 123) (imagPart 137))
  refine regular_add ?_ (regular_block5 (imagPart 31) (imagPart 65) (imagPart 83) (imagPart 86) (imagPart 120) (imagPart 138))
  refine regular_add ?_ (regular_block6 (imagPart 30) (imagPart 64) (imagPart 82) (imagPart 87) (imagPart 121) (imagPart 139))
  refine regular_add ?_ (regular_block5 (imagPart 29) (imagPart 74) (imagPart 79) (imagPart 84) (imagPart 124) (imagPart 129))
  refine regular_add ?_ (regular_block6 (imagPart 28) (imagPart 68) (imagPart 73) (imagPart 85) (imagPart 130) (imagPart 135))
  refine regular_add ?_ (regular_block3 (imagPart 24) (imagPart 25) (imagPart 151) (imagPart 152) (imagPart 197) (imagPart 198))
  refine regular_add ?_ (regular_block4 (imagPart 23) (imagPart 26) (imagPart 150) (imagPart 153) (imagPart 196) (imagPart 199))
  refine regular_add ?_ (regular_block3 (imagPart 17) (imagPart 20) (imagPart 144) (imagPart 147) (imagPart 202) (imagPart 205))
  refine regular_add ?_ (regular_block4 (imagPart 16) (imagPart 21) (imagPart 143) (imagPart 148) (imagPart 201) (imagPart 206))
  refine regular_add ?_ (regular_block3 (imagPart 15) (imagPart 18) (imagPart 142) (imagPart 145) (imagPart 204) (imagPart 207))
  refine regular_add ?_ (regular_block4 (imagPart 14) (imagPart 19) (imagPart 141) (imagPart 146) (imagPart 203) (imagPart 208))
  refine regular_add ?_ (regular_block1 (imagPart 6) (imagPart 11) (imagPart 158) (imagPart 172) (imagPart 177) (imagPart 191))
  refine regular_add ?_ (regular_block2 (imagPart 5) (imagPart 12) (imagPart 157) (imagPart 171) (imagPart 178) (imagPart 192))
  refine regular_add ?_ (regular_block1 (imagPart 4) (imagPart 9) (imagPart 156) (imagPart 174) (imagPart 175) (imagPart 193))
  refine regular_add ?_ (regular_block2 (imagPart 3) (imagPart 10) (imagPart 155) (imagPart 173) (imagPart 176) (imagPart 194))
  refine regular_add ?_ (regular_block1 (imagPart 2) (imagPart 7) (imagPart 165) (imagPart 170) (imagPart 179) (imagPart 184))
  refine regular_add ?_ (regular_block2 (imagPart 1) (imagPart 8) (imagPart 159) (imagPart 164) (imagPart 185) (imagPart 190))
  exact regular_block13 (imagPart 0) (imagPart 13) (imagPart 22) (imagPart 27) (imagPart 140) (imagPart 149) (imagPart 154) (imagPart 195) (imagPart 200) (imagPart 209)

theorem projected_law (x y : Input) :
    project (x+y) + project (x-y) = 2*project x + 2*project y :=
  (regular_add regular_real regular_imag).2 x y

theorem project_continuous : Continuous project :=
  (regular_add regular_real regular_imag).1

end Connect
#check Connect.regular_add
#print axioms Connect.regular_add
#check Connect.regular_block0
#print axioms Connect.regular_block0
#check Connect.regular_block1
#print axioms Connect.regular_block1
#check Connect.regular_block2
#print axioms Connect.regular_block2
#check Connect.regular_block3
#print axioms Connect.regular_block3
#check Connect.regular_block4
#print axioms Connect.regular_block4
#check Connect.regular_block5
#print axioms Connect.regular_block5
#check Connect.regular_block6
#print axioms Connect.regular_block6
#check Connect.regular_block7
#print axioms Connect.regular_block7
#check Connect.regular_block8
#print axioms Connect.regular_block8
#check Connect.regular_block9
#print axioms Connect.regular_block9
#check Connect.regular_block10
#print axioms Connect.regular_block10
#check Connect.regular_block11
#print axioms Connect.regular_block11
#check Connect.regular_block12
#print axioms Connect.regular_block12
#check Connect.regular_block13
#print axioms Connect.regular_block13
#check Connect.regular_real
#print axioms Connect.regular_real
#check Connect.regular_imag
#print axioms Connect.regular_imag
#check Connect.projected_law
#print axioms Connect.projected_law
#check Connect.project_continuous
#print axioms Connect.project_continuous
