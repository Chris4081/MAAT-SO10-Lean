import FermionGeometry.Slice15
noncomputable section
namespace High15
set_option maxHeartbeats 6500000

-- Data relaxes the field problem. These are witnesses only for this predicate.
theorem challenge :
    Data 0.33465 0.1694 0.27145 0.1263 0.0982 (1.01*0.27145)
      0.9 0.896 0.1507 0.4079 0.3282 0.14 := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
  · refine ⟨0.091,0.0072,0.022,0.349,0.27288,Real.sqrt 0.091,Real.sqrt 0.0072,
        Real.sqrt 0.022,Real.sqrt 0.13046,by norm_num,Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num),?_,?_,by norm_num,by norm_num,
        by norm_num,by norm_num⟩
    · rw [Real.sq_sqrt (by norm_num)]
      norm_num
    · have h : (0.30166:ℝ)*0.14832+0.08485*0.36119 ≤
          Real.sqrt 0.091*Real.sqrt 0.022+Real.sqrt 0.0072*Real.sqrt 0.13046 := by
        apply add_le_add <;> apply mul_le_mul <;>
          first | exact Real.le_sqrt_of_sq_le (by norm_num) | positivity
      linarith only [pow_le_pow_left₀ (by norm_num) h 2]
  · refine ⟨0.3,Real.sqrt 0.7,Real.sqrt 0.559,Real.sqrt 0.2,Real.sqrt 0.07145,
      by norm_num,?_,?_,?_,?_,?_⟩
    · rw [Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
      norm_num
    · rw [Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
      norm_num
    · rw [Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
      norm_num
    · rw [Real.sq_sqrt (by norm_num)]
      norm_num
    · have h : (0.83666:ℝ)*0.44721+0.74766*0.26730 ≤
          Real.sqrt 0.7*Real.sqrt 0.2+Real.sqrt 0.559*Real.sqrt 0.07145 := by
        apply add_le_add <;> apply mul_le_mul <;>
          first | exact Real.le_sqrt_of_sq_le (by norm_num) | positivity
      linarith only [pow_le_pow_left₀ (by norm_num) h 2]
  · exact ⟨0.2115,by norm_num [I],by norm_num⟩

theorem challenge_value :
    (58:ℝ)+27*(0.896^2+(0.1507+0.4079)^2+0.3282^2)=91.0092604 := by norm_num

-- A first scalar trial at y=.3286 passed the original rescaling but fails this one.
theorem reject_a :
    (0.312*0.1507+0.897*0.4079)^2+2*(0.3286-0.8339*0.14)^2 ≤
        (I 0.1694 0.27145 0.1263 0.0982)^2/4 ∧
    ((0.504^2*0.1694+2*0.913^2*0.27145+3*0.1263+4*0.713^2*0.0982)^2/4:ℝ) <
        (0.504*0.713*0.1507+0.913*0.4079)^2+2*(0.3286-2*(1-0.913*0.713)*0.14)^2 := by
  norm_num [I]

end High15
