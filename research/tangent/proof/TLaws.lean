import TForms
import Connect.BlockLaw

noncomputable section
namespace FT
set_option maxHeartbeats 26000000
set_option maxRecDepth 9000
open Paper16 Connect

theorem form0_regular (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => form0 (x0 t) (x1 t) (x2 t) (x3 t) (x4 t) (x5 t) (x6 t) (x7 t) (x8 t) (x9 t)) := by
  unfold Regular form0
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem form1_regular (x0 x1 x2 x3 x4 x5 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => form1 (x0 t) (x1 t) (x2 t) (x3 t) (x4 t) (x5 t)) := by
  unfold Regular form1
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem form2_regular (x0 x1 x2 x3 x4 x5 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => form2 (x0 t) (x1 t) (x2 t) (x3 t) (x4 t) (x5 t)) := by
  unfold Regular form2
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem form3_regular (x0 x1 x2 x3 x4 x5 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => form3 (x0 t) (x1 t) (x2 t) (x3 t) (x4 t) (x5 t)) := by
  unfold Regular form3
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem form4_regular (x0 x1 x2 x3 x4 x5 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => form4 (x0 t) (x1 t) (x2 t) (x3 t) (x4 t) (x5 t)) := by
  unfold Regular form4
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem form5_regular (x0 x1 x2 x3 x4 x5 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => form5 (x0 t) (x1 t) (x2 t) (x3 t) (x4 t) (x5 t)) := by
  unfold Regular form5
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem form6_regular (x0 x1 x2 x3 x4 x5 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => form6 (x0 t) (x1 t) (x2 t) (x3 t) (x4 t) (x5 t)) := by
  unfold Regular form6
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem form7_regular (x0 x1 x2 x3 x4 x5 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => form7 (x0 t) (x1 t) (x2 t) (x3 t) (x4 t) (x5 t)) := by
  unfold Regular form7
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem form8_regular (x0 x1 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => form8 (x0 t) (x1 t)) := by
  unfold Regular form8
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem form9_regular (x0 x1 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => form9 (x0 t) (x1 t)) := by
  unfold Regular form9
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem form10_regular (x0 x1 x2 x3 x4 x5 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => form10 (x0 t) (x1 t) (x2 t) (x3 t) (x4 t) (x5 t)) := by
  unfold Regular form10
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem form11_regular (x0 x1 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => form11 (x0 t) (x1 t)) := by
  unfold Regular form11
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem form12_regular (x0 x1 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => form12 (x0 t) (x1 t)) := by
  unfold Regular form12
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

theorem form13_regular (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => form13 (x0 t) (x1 t) (x2 t) (x3 t) (x4 t) (x5 t) (x6 t) (x7 t) (x8 t) (x9 t)) := by
  unfold Regular form13
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring

end FT
#check FT.form0_regular
#print axioms FT.form0_regular
#check FT.form1_regular
#print axioms FT.form1_regular
#check FT.form2_regular
#print axioms FT.form2_regular
#check FT.form3_regular
#print axioms FT.form3_regular
#check FT.form4_regular
#print axioms FT.form4_regular
#check FT.form5_regular
#print axioms FT.form5_regular
#check FT.form6_regular
#print axioms FT.form6_regular
#check FT.form7_regular
#print axioms FT.form7_regular
#check FT.form8_regular
#print axioms FT.form8_regular
#check FT.form9_regular
#print axioms FT.form9_regular
#check FT.form10_regular
#print axioms FT.form10_regular
#check FT.form11_regular
#print axioms FT.form11_regular
#check FT.form12_regular
#print axioms FT.form12_regular
#check FT.form13_regular
#print axioms FT.form13_regular
