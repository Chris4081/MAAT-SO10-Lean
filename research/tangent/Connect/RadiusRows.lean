import Connect.Radius

/- The eleven exact rational rows. The convexity and all scalar endpoints
   are independent of the external PSD calculation. -/
noncomputable section
namespace Connect
set_option maxHeartbeats 9600000

def radius0 : RadiusRow := ⟨-1, -0.85, -16, 3.43, 2.73, -1.82, 41.32, 78.23, 49.69, 61.60⟩

theorem radiusValid0 : radiusValid radius0 := by
  norm_num [radiusValid, radiusEnd, radiusShift, radiusCost, radiusQ, radius0,
    Set.forall_mem_insert]

def radius1 : RadiusRow := ⟨-0.85, -0.60, -16, 3.43, 2.73, -1.82, 14.79, 114.40, 22.81, 98.24⟩

theorem radiusValid1 : radiusValid radius1 := by
  norm_num [radiusValid, radiusEnd, radiusShift, radiusCost, radiusQ, radius1,
    Set.forall_mem_insert]

def radius2 : RadiusRow := ⟨-0.60, -0.22, -16, 3.43, 2.73, -1.82, 3.78, 133.42, -6.01, 166.40⟩

theorem radiusValid2 : radiusValid radius2 := by
  norm_num [radiusValid, radiusEnd, radiusShift, radiusCost, radiusQ, radius2,
    Set.forall_mem_insert]

def radius3 : RadiusRow := ⟨-0.22, -0.17, -7, 5.50, 1.60, -0.93, -3.96, 97.91, -9.29, 135.89⟩

theorem radiusValid3 : radiusValid radius3 := by
  norm_num [radiusValid, radiusEnd, radiusShift, radiusCost, radiusQ, radius3,
    Set.forall_mem_insert]

def radius4 : RadiusRow := ⟨-0.17, -0.137, -5, 6.12, 1.43, -0.55, -5.65, 90.04, -10.39, 137.78⟩

theorem radiusValid4 : radiusValid radius4 := by
  norm_num [radiusValid, radiusEnd, radiusShift, radiusCost, radiusQ, radius4,
    Set.forall_mem_insert]

def radius5 : RadiusRow := ⟨-0.137, -0.115, -4, 6.50, 1.33, -0.25, -6.32, 86.03, -10.80, 140.11⟩

theorem radiusValid5 : radiusValid radius5 := by
  norm_num [radiusValid, radiusEnd, radiusShift, radiusCost, radiusQ, radius5,
    Set.forall_mem_insert]

def radius6 : RadiusRow := ⟨-0.115, -0.08, -3, 7.00, 1.25, 0, -6.73, 81.67, -10.98, 141.41⟩

theorem radiusValid6 : radiusValid radius6 := by
  norm_num [radiusValid, radiusEnd, radiusShift, radiusCost, radiusQ, radius6,
    Set.forall_mem_insert]

def radius7 : RadiusRow := ⟨-0.08, -0.04, -1.5, 7.40, 1.14, 0.95, -7.66, 75.41, -12.12, 174.89⟩

theorem radiusValid7 : radiusValid radius7 := by
  norm_num [radiusValid, radiusEnd, radiusShift, radiusCost, radiusQ, radius7,
    Set.forall_mem_insert]

def radius8 : RadiusRow := ⟨-0.04, 0.04, 0, 8.20, 0.85, 2.60, -7.62, 66.97, -12.37, 194.31⟩

theorem radiusValid8 : radiusValid radius8 := by
  norm_num [radiusValid, radiusEnd, radiusShift, radiusCost, radiusQ, radius8,
    Set.forall_mem_insert]

def radius9 : RadiusRow := ⟨0.04, 0.10, 2, 9.00, 0.70, 3.40, -6.92, 52.92, -11.60, 184.99⟩

theorem radiusValid9 : radiusValid radius9 := by
  norm_num [radiusValid, radiusEnd, radiusShift, radiusCost, radiusQ, radius9,
    Set.forall_mem_insert]

def radius10 : RadiusRow := ⟨0.10, 1, 6, 10.00, 0, 8.00, -2.40, 17.27, -5.72, 41.67⟩

theorem radiusValid10 : radiusValid radius10 := by
  norm_num [radiusValid, radiusEnd, radiusShift, radiusCost, radiusQ, radius10,
    Set.forall_mem_insert]

def radiusRows := [radius0, radius1, radius2, radius3, radius4, radius5, radius6, radius7, radius8, radius9, radius10]

theorem radius_select (η : ℝ) (low : -1 ≤ η) (high : η ≤ 1) :
    ∃ d ∈ radiusRows, radiusValid d ∧ d.lo ≤ η ∧ η ≤ d.hi := by
  rcases le_total η (-0.85) with cap|low
  · refine ⟨radius0, ?_, radiusValid0, low, cap⟩
    simp [radiusRows]
  rcases le_total η (-0.60) with cap|low
  · refine ⟨radius1, ?_, radiusValid1, low, cap⟩
    simp [radiusRows]
  rcases le_total η (-0.22) with cap|low
  · refine ⟨radius2, ?_, radiusValid2, low, cap⟩
    simp [radiusRows]
  rcases le_total η (-0.17) with cap|low
  · refine ⟨radius3, ?_, radiusValid3, low, cap⟩
    simp [radiusRows]
  rcases le_total η (-0.137) with cap|low
  · refine ⟨radius4, ?_, radiusValid4, low, cap⟩
    simp [radiusRows]
  rcases le_total η (-0.115) with cap|low
  · refine ⟨radius5, ?_, radiusValid5, low, cap⟩
    simp [radiusRows]
  rcases le_total η (-0.08) with cap|low
  · refine ⟨radius6, ?_, radiusValid6, low, cap⟩
    simp [radiusRows]
  rcases le_total η (-0.04) with cap|low
  · refine ⟨radius7, ?_, radiusValid7, low, cap⟩
    simp [radiusRows]
  rcases le_total η (0.04) with cap|low
  · refine ⟨radius8, ?_, radiusValid8, low, cap⟩
    simp [radiusRows]
  rcases le_total η (0.10) with cap|low
  · refine ⟨radius9, ?_, radiusValid9, low, cap⟩
    simp [radiusRows]
  refine ⟨radius10, ?_, radiusValid10, low, high⟩
  simp [radiusRows]

theorem radius_all {t k η Z : ℝ}
    (t0 : 0 < t) (t1 : t ≤ 1) (kl : 1.8739 ≤ k) (ku : k ≤ 1.874)
    (low : -1 ≤ η) (high : η ≤ 1)
    (rows : ∀ d ∈ radiusRows, d.lo ≤ η → η ≤ d.hi → radiusData d t k η Z) :
    Z < -1/10 := by
  obtain ⟨d,hd,h,l,u⟩ := radius_select _ low high
  exact radius_row h t0 t1 kl ku l u (rows d hd l u)

end Connect
#check Connect.radiusValid0
#print axioms Connect.radiusValid0
#check Connect.radiusValid1
#print axioms Connect.radiusValid1
#check Connect.radiusValid2
#print axioms Connect.radiusValid2
#check Connect.radiusValid3
#print axioms Connect.radiusValid3
#check Connect.radiusValid4
#print axioms Connect.radiusValid4
#check Connect.radiusValid5
#print axioms Connect.radiusValid5
#check Connect.radiusValid6
#print axioms Connect.radiusValid6
#check Connect.radiusValid7
#print axioms Connect.radiusValid7
#check Connect.radiusValid8
#print axioms Connect.radiusValid8
#check Connect.radiusValid9
#print axioms Connect.radiusValid9
#check Connect.radiusValid10
#print axioms Connect.radiusValid10
#check Connect.radius_select
#print axioms Connect.radius_select
#check Connect.radius_all
#print axioms Connect.radius_all
