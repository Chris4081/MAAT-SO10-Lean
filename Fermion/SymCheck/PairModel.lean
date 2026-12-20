import SymCheck.Lift
noncomputable section
namespace PairBox
set_option maxHeartbeats 6000000
abbrev PairAmp := Fin 10 → ℝ
def minus (z : X) : PairAmp := ![z 0,z 1,z 2,z 2,z 3,z 4,z 4,z 5,z 5,z 6]
def plus (z : X) : PairAmp := ![z 10,z 11,z 12,z 12,z 11,z 12,z 12,z 13,z 13,z 14]
def degree (x : PairAmp) : Fin 5 → ℝ := ![x 0^2 + x 1^2 + x 2^2 + x 3^2,
  x 0^2 + x 4^2 + x 5^2 + x 6^2,
  x 1^2 + x 4^2 + x 7^2 + x 8^2,
  x 2^2 + x 5^2 + x 7^2 + x 9^2,
  x 3^2 + x 6^2 + x 8^2 + x 9^2]
def haf (x : PairAmp) : Fin 5 → ℝ := ![x 4*x 9 + x 5*x 8 + x 6*x 7,
  x 1*x 9 + x 2*x 8 + x 3*x 7,
  x 0*x 9 + x 2*x 6 + x 3*x 5,
  x 0*x 8 + x 1*x 6 + x 3*x 4,
  x 0*x 7 + x 1*x 5 + x 2*x 4]
def normal (x : PairAmp) (a b c : ℝ) : Fin 10 → ℝ := ![haf x 2*x 9 + haf x 3*x 8 + haf x 4*x 7 - (a+b*(degree x 0+degree x 1)+2*c)*x 0,
  haf x 1*x 9 + haf x 3*x 6 + haf x 4*x 5 - (a+b*(degree x 0+degree x 2)+1*c)*x 1,
  haf x 1*x 8 + haf x 2*x 6 + haf x 4*x 4 - (a+b*(degree x 0+degree x 3)+1*c)*x 2,
  haf x 1*x 7 + haf x 2*x 5 + haf x 3*x 4 - (a+b*(degree x 0+degree x 4)+1*c)*x 3,
  haf x 0*x 9 + haf x 3*x 3 + haf x 4*x 2 - (a+b*(degree x 1+degree x 2)+1*c)*x 4,
  haf x 0*x 8 + haf x 2*x 3 + haf x 4*x 1 - (a+b*(degree x 1+degree x 3)+1*c)*x 5,
  haf x 0*x 7 + haf x 2*x 2 + haf x 3*x 1 - (a+b*(degree x 1+degree x 4)+1*c)*x 6,
  haf x 0*x 6 + haf x 1*x 3 + haf x 4*x 0 - (a+b*(degree x 2+degree x 3)+0*c)*x 7,
  haf x 0*x 5 + haf x 1*x 2 + haf x 3*x 0 - (a+b*(degree x 2+degree x 4)+0*c)*x 8,
  haf x 0*x 4 + haf x 1*x 1 + haf x 2*x 0 - (a+b*(degree x 3+degree x 4)+0*c)*x 9]
def admissible (x : PairAmp) (L : ℝ) : Prop :=
  (∑ i, x i ^2) = 1 ∧ 27*(∑ i, degree x i ^2)=28 ∧ 2*(degree x 0+degree x 1)=L
def W (x : PairAmp) := 4*∑ i,haf x i ^2
def Valid (z : X) : Prop :=
  admissible (minus z) (z 18) ∧ admissible (plus z) (z 18) ∧
  normal (minus z) (z 7) (z 8) (z 9)=0 ∧ normal (plus z) (z 15) (z 16) (z 17)=0 ∧
  W (minus z) = W (plus z)
lemma from_eq (z : X) (h : equations z=0) : Valid z := by
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · have a : eq7 z=0 := congrFun h 7
    simp [Fin.sum_univ_succ,minus]
    unfold eq7 at a
    linarith only [a]
  · have a : eq8 z=0 := congrFun h 8
    simp [Fin.sum_univ_succ,degree,minus]
    unfold eq8 at a
    linarith only [a]
  · have a : eq9 z=0 := congrFun h 9
    simp [degree,minus]
    unfold eq9 at a
    linarith only [a]
  · have a : eq15 z=0 := congrFun h 15
    simp [Fin.sum_univ_succ,plus]
    unfold eq15 at a
    linarith only [a]
  · have a : eq16 z=0 := congrFun h 16
    simp [Fin.sum_univ_succ,degree,plus]
    unfold eq16 at a
    linarith only [a]
  · have a : eq17 z=0 := congrFun h 17
    simp [degree,plus]
    unfold eq17 at a
    linarith only [a]
  · funext i
    fin_cases i
    · have a : eq0 z=0 := congrFun h 0
      simp [normal,haf,degree,minus]
      unfold eq0 at a
      linarith only [a]
    · have a : eq1 z=0 := congrFun h 1
      simp [normal,haf,degree,minus]
      unfold eq1 at a
      linarith only [a]
    · have a : eq2 z=0 := congrFun h 2
      simp [normal,haf,degree,minus]
      unfold eq2 at a
      linarith only [a]
    · have a : eq2 z=0 := congrFun h 2
      simp [normal,haf,degree,minus]
      unfold eq2 at a
      linarith only [a]
    · have a : eq3 z=0 := congrFun h 3
      simp [normal,haf,degree,minus]
      unfold eq3 at a
      linarith only [a]
    · have a : eq4 z=0 := congrFun h 4
      simp [normal,haf,degree,minus]
      unfold eq4 at a
      linarith only [a]
    · have a : eq4 z=0 := congrFun h 4
      simp [normal,haf,degree,minus]
      unfold eq4 at a
      linarith only [a]
    · have a : eq5 z=0 := congrFun h 5
      simp [normal,haf,degree,minus]
      unfold eq5 at a
      linarith only [a]
    · have a : eq5 z=0 := congrFun h 5
      simp [normal,haf,degree,minus]
      unfold eq5 at a
      linarith only [a]
    · have a : eq6 z=0 := congrFun h 6
      simp [normal,haf,degree,minus]
      unfold eq6 at a
      linarith only [a]
  · funext i
    fin_cases i
    · have a : eq10 z=0 := congrFun h 10
      simp [normal,haf,degree,plus]
      unfold eq10 at a
      linarith only [a]
    · have a : eq11 z=0 := congrFun h 11
      simp [normal,haf,degree,plus]
      unfold eq11 at a
      linarith only [a]
    · have a : eq12 z=0 := congrFun h 12
      simp [normal,haf,degree,plus]
      unfold eq12 at a
      linarith only [a]
    · have a : eq12 z=0 := congrFun h 12
      simp [normal,haf,degree,plus]
      unfold eq12 at a
      linarith only [a]
    · have a : eq11 z=0 := congrFun h 11
      simp [normal,haf,degree,plus]
      unfold eq11 at a
      linarith only [a]
    · have a : eq12 z=0 := congrFun h 12
      simp [normal,haf,degree,plus]
      unfold eq12 at a
      linarith only [a]
    · have a : eq12 z=0 := congrFun h 12
      simp [normal,haf,degree,plus]
      unfold eq12 at a
      linarith only [a]
    · have a : eq13 z=0 := congrFun h 13
      simp [normal,haf,degree,plus]
      unfold eq13 at a
      linarith only [a]
    · have a : eq13 z=0 := congrFun h 13
      simp [normal,haf,degree,plus]
      unfold eq13 at a
      linarith only [a]
    · have a : eq14 z=0 := congrFun h 14
      simp [normal,haf,degree,plus]
      unfold eq14 at a
      linarith only [a]
  · have a : eq18 z=0 := congrFun h 18
    simp [W,haf,minus,plus,Fin.sum_univ_succ]
    unfold eq18 at a
    linarith only [a]
theorem pair_root : ∃ z : X, Valid z ∧
    2.562045564859208241628 < z 18 ∧ z 18 < 2.562045564859208241630 ∧
    0.01475 < z 9/18 ∧ z 9/18 < 0.01476 ∧ 0.02157 < z 17/18 ∧ z 17/18 < 0.02158 ∧
    (∀ i, 0 < minus z i) ∧ (∀ i, 0 < plus z i) ∧
    degree (plus z) 0 = degree (plus z) 1 ∧ 0.7 < degree (minus z) 0 ∧
    degree (plus z) 0 < 0.65 := by
  obtain ⟨u,h,v⟩ := rawRoot
  have b (i : Fin 19) : -1 ≤ u i ∧ u i ≤ 1 := by
    exact abs_le.mp (by simpa using (norm_le_pi_norm u i).trans h)
  refine ⟨actual u,from_eq _ v,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [actual,show center 18 = 2562045564859208241628925788286606079 by rfl]; linarith only [(b 18).1,(b 18).2]
  · norm_num [actual,show center 18 = 2562045564859208241628925788286606079 by rfl]; linarith only [(b 18).1,(b 18).2]
  · norm_num [actual,show center 9 = 265538765906001479521168462343109291 by rfl]; linarith only [(b 9).1,(b 9).2]
  · norm_num [actual,show center 9 = 265538765906001479521168462343109291 by rfl]; linarith only [(b 9).1,(b 9).2]
  · norm_num [actual,show center 17 = 388310108042855786393857981936834948 by rfl]; linarith only [(b 17).1,(b 17).2]
  · norm_num [actual,show center 17 = 388310108042855786393857981936834948 by rfl]; linarith only [(b 17).1,(b 17).2]
  · intro i
    fin_cases i
    · norm_num [minus,actual,show center 0 = 648219336127873649174017247125082613 by rfl]; linarith only [(b 0).1]
    · norm_num [minus,actual,show center 1 = 463628636025650393981823205134879900 by rfl]; linarith only [(b 1).1]
    · norm_num [minus,actual,show center 2 = 207494671656192742498551232601357403 by rfl]; linarith only [(b 2).1]
    · norm_num [minus,actual,show center 2 = 207494671656192742498551232601357403 by rfl]; linarith only [(b 2).1]
    · norm_num [minus,actual,show center 3 = 234046338116231909167138392502037001 by rfl]; linarith only [(b 3).1]
    · norm_num [minus,actual,show center 4 = 205923394627027030091747042112392950 by rfl]; linarith only [(b 4).1]
    · norm_num [minus,actual,show center 4 = 205923394627027030091747042112392950 by rfl]; linarith only [(b 4).1]
    · norm_num [minus,actual,show center 5 = 238860211584625522199500602418439858 by rfl]; linarith only [(b 5).1]
    · norm_num [minus,actual,show center 5 = 238860211584625522199500602418439858 by rfl]; linarith only [(b 5).1]
    · norm_num [minus,actual,show center 6 = 158294421708261640444692131900997331 by rfl]; linarith only [(b 6).1]
  · intro i
    fin_cases i
    · norm_num [plus,actual,show center 10 = 689904592804284228488480234138361547 by rfl]; linarith only [(b 10).1]
    · norm_num [plus,actual,show center 11 = 126734605234133841585670364143478211 by rfl]; linarith only [(b 11).1]
    · norm_num [plus,actual,show center 12 = 272471451604113092108767328434534339 by rfl]; linarith only [(b 12).1]
    · norm_num [plus,actual,show center 12 = 272471451604113092108767328434534339 by rfl]; linarith only [(b 12).1]
    · norm_num [plus,actual,show center 11 = 126734605234133841585670364143478211 by rfl]; linarith only [(b 11).1]
    · norm_num [plus,actual,show center 12 = 272471451604113092108767328434534339 by rfl]; linarith only [(b 12).1]
    · norm_num [plus,actual,show center 12 = 272471451604113092108767328434534339 by rfl]; linarith only [(b 12).1]
    · norm_num [plus,actual,show center 13 = 133869982677733808116047648523259641 by rfl]; linarith only [(b 13).1]
    · norm_num [plus,actual,show center 13 = 133869982677733808116047648523259641 by rfl]; linarith only [(b 13).1]
    · norm_num [plus,actual,show center 14 = 398877450125433399581303623187148941 by rfl]; linarith only [(b 14).1]
  · simp [degree,plus]
  · have h0 : 0.648 ≤ actual u 0 := by norm_num [actual,show center 0 = 648219336127873649174017247125082613 by rfl];linarith only [(b 0).1]
    have p0 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.648) h0 2
    have h1 : 0.463 ≤ actual u 1 := by norm_num [actual,show center 1 = 463628636025650393981823205134879900 by rfl];linarith only [(b 1).1]
    have p1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.463) h1 2
    have h2 : 0.207 ≤ actual u 2 := by norm_num [actual,show center 2 = 207494671656192742498551232601357403 by rfl];linarith only [(b 2).1]
    have p2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.207) h2 2
    simp [degree,minus]
    linarith only [p0,p1,p2]
  · have h0 : 0 ≤ actual u 10 := by norm_num [actual,show center 10 = 689904592804284228488480234138361547 by rfl];linarith only [(b 10).1]
    have p0 := pow_le_pow_left₀ h0 (show actual u 10 ≤ 0.690 by norm_num [actual,show center 10 = 689904592804284228488480234138361547 by rfl];linarith only [(b 10).2]) 2
    have h1 : 0 ≤ actual u 11 := by norm_num [actual,show center 11 = 126734605234133841585670364143478211 by rfl];linarith only [(b 11).1]
    have p1 := pow_le_pow_left₀ h1 (show actual u 11 ≤ 0.127 by norm_num [actual,show center 11 = 126734605234133841585670364143478211 by rfl];linarith only [(b 11).2]) 2
    have h2 : 0 ≤ actual u 12 := by norm_num [actual,show center 12 = 272471451604113092108767328434534339 by rfl];linarith only [(b 12).1]
    have p2 := pow_le_pow_left₀ h2 (show actual u 12 ≤ 0.273 by norm_num [actual,show center 12 = 272471451604113092108767328434534339 by rfl];linarith only [(b 12).2]) 2
    simp [degree,plus]
    linarith only [p0,p1,p2]
end PairBox
#print axioms PairBox.pair_root
