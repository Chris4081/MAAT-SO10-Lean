import SymCheck.PairModel
noncomputable section
namespace PairBox
set_option maxHeartbeats 6000000
def gap (x : PairAmp) : Prop :=
  0.5 < degree x 0 ∧ 0.5 < degree x 1 ∧ degree x 2 < 0.5 ∧
  degree x 3 < 0.5 ∧ degree x 4 < 0.5
def value (x : PairAmp) := (W x+58/27)/36
lemma euler (x : PairAmp) (a b c L : ℝ) (adm : admissible x L) (crit : normal x a b c=0) :
    W x = 2*a+(56/27)*b+c*L := by
  have t : W x = 2*(∑i,x i*normal x a b c i)+2*a*(∑i,x i^2)
      +2*b*(∑i,degree x i^2)+2*c*(degree x 0+degree x 1) := by
    simp [W,normal,haf,degree,Fin.sum_univ_succ]
    ring
  obtain ⟨n,d,l⟩ := adm
  rw [crit,n,show (∑i,degree x i^2)=28/27 by linarith only [d]] at t
  rw [← l]
  simp at t
  linarith only [t]
theorem localized :
    ∃ z : X, Valid z ∧ gap (minus z) ∧ gap (plus z) ∧
      0.08879461406121816 < value (minus z) ∧ value (minus z) < 0.08879461406121817 ∧
      value (minus z)=value (plus z) ∧
      2.56204556485920824162892578 < z 18 ∧ z 18 < 2.56204556485920824162892580 ∧
      0 < z 9/18 ∧ z 9/18 < z 17/18 ∧ 0.7 < degree (minus z) 0 ∧ degree (plus z) 0 < 0.65 ∧
      (∀ i, 0 < minus z i) ∧ (∀ i, 0 < plus z i) := by
  obtain ⟨u,h,v⟩ := rawRoot
  have ev := from_eq (actual u) v
  have e := euler _ _ _ _ _ ev.1 ev.2.2.1
  have b (i : Fin 19) : -1 ≤ u i ∧ u i ≤ 1 := by
    exact abs_le.mp (by simpa using (norm_le_pi_norm u i).trans h)
  have l0 : (6482193361278736491739/10000000000000000000000:ℝ) ≤ actual u 0 := by norm_num [actual,show center 0 = 648219336127873649174017247125082613 by rfl];linarith only [(b 0).1,(b 0).2]
  have r0 : (6482193361278736491742/10000000000000000000000:ℝ) ≥ actual u 0 := by norm_num [actual,show center 0 = 648219336127873649174017247125082613 by rfl];linarith only [(b 0).1,(b 0).2]
  have ll0 := pow_le_pow_left₀ (by norm_num : 0 ≤ (6482193361278736491739/10000000000000000000000:ℝ)) l0 2
  have rr0 := pow_le_pow_left₀ (show 0 ≤ actual u 0 by linarith only [l0]) r0 2
  have l1 : (4636286360256503939817/10000000000000000000000:ℝ) ≤ actual u 1 := by norm_num [actual,show center 1 = 463628636025650393981823205134879900 by rfl];linarith only [(b 1).1,(b 1).2]
  have r1 : (4636286360256503939820/10000000000000000000000:ℝ) ≥ actual u 1 := by norm_num [actual,show center 1 = 463628636025650393981823205134879900 by rfl];linarith only [(b 1).1,(b 1).2]
  have ll1 := pow_le_pow_left₀ (by norm_num : 0 ≤ (4636286360256503939817/10000000000000000000000:ℝ)) l1 2
  have rr1 := pow_le_pow_left₀ (show 0 ≤ actual u 1 by linarith only [l1]) r1 2
  have l2 : (2074946716561927424984/10000000000000000000000:ℝ) ≤ actual u 2 := by norm_num [actual,show center 2 = 207494671656192742498551232601357403 by rfl];linarith only [(b 2).1,(b 2).2]
  have r2 : (2074946716561927424987/10000000000000000000000:ℝ) ≥ actual u 2 := by norm_num [actual,show center 2 = 207494671656192742498551232601357403 by rfl];linarith only [(b 2).1,(b 2).2]
  have ll2 := pow_le_pow_left₀ (by norm_num : 0 ≤ (2074946716561927424984/10000000000000000000000:ℝ)) l2 2
  have rr2 := pow_le_pow_left₀ (show 0 ≤ actual u 2 by linarith only [l2]) r2 2
  have l3 : (2340463381162319091670/10000000000000000000000:ℝ) ≤ actual u 3 := by norm_num [actual,show center 3 = 234046338116231909167138392502037001 by rfl];linarith only [(b 3).1,(b 3).2]
  have r3 : (2340463381162319091673/10000000000000000000000:ℝ) ≥ actual u 3 := by norm_num [actual,show center 3 = 234046338116231909167138392502037001 by rfl];linarith only [(b 3).1,(b 3).2]
  have ll3 := pow_le_pow_left₀ (by norm_num : 0 ≤ (2340463381162319091670/10000000000000000000000:ℝ)) l3 2
  have rr3 := pow_le_pow_left₀ (show 0 ≤ actual u 3 by linarith only [l3]) r3 2
  have l4 : (2059233946270270300916/10000000000000000000000:ℝ) ≤ actual u 4 := by norm_num [actual,show center 4 = 205923394627027030091747042112392950 by rfl];linarith only [(b 4).1,(b 4).2]
  have r4 : (2059233946270270300919/10000000000000000000000:ℝ) ≥ actual u 4 := by norm_num [actual,show center 4 = 205923394627027030091747042112392950 by rfl];linarith only [(b 4).1,(b 4).2]
  have ll4 := pow_le_pow_left₀ (by norm_num : 0 ≤ (2059233946270270300916/10000000000000000000000:ℝ)) l4 2
  have rr4 := pow_le_pow_left₀ (show 0 ≤ actual u 4 by linarith only [l4]) r4 2
  have l5 : (2388602115846255221994/10000000000000000000000:ℝ) ≤ actual u 5 := by norm_num [actual,show center 5 = 238860211584625522199500602418439858 by rfl];linarith only [(b 5).1,(b 5).2]
  have r5 : (2388602115846255221997/10000000000000000000000:ℝ) ≥ actual u 5 := by norm_num [actual,show center 5 = 238860211584625522199500602418439858 by rfl];linarith only [(b 5).1,(b 5).2]
  have ll5 := pow_le_pow_left₀ (by norm_num : 0 ≤ (2388602115846255221994/10000000000000000000000:ℝ)) l5 2
  have rr5 := pow_le_pow_left₀ (show 0 ≤ actual u 5 by linarith only [l5]) r5 2
  have l6 : (1582944217082616404445/10000000000000000000000:ℝ) ≤ actual u 6 := by norm_num [actual,show center 6 = 158294421708261640444692131900997331 by rfl];linarith only [(b 6).1,(b 6).2]
  have r6 : (1582944217082616404448/10000000000000000000000:ℝ) ≥ actual u 6 := by norm_num [actual,show center 6 = 158294421708261640444692131900997331 by rfl];linarith only [(b 6).1,(b 6).2]
  have ll6 := pow_le_pow_left₀ (by norm_num : 0 ≤ (1582944217082616404445/10000000000000000000000:ℝ)) l6 2
  have rr6 := pow_le_pow_left₀ (show 0 ≤ actual u 6 by linarith only [l6]) r6 2
  have l7 : (20923328839765669561523/10000000000000000000000:ℝ) ≤ actual u 7 := by norm_num [actual,show center 7 = 2092332883976566956152442887708965777 by rfl];linarith only [(b 7).1,(b 7).2]
  have r7 : (20923328839765669561526/10000000000000000000000:ℝ) ≥ actual u 7 := by norm_num [actual,show center 7 = 2092332883976566956152442887708965777 by rfl];linarith only [(b 7).1,(b 7).2]
  have l8 : (-18401127882035240146781/10000000000000000000000:ℝ) ≤ actual u 8 := by norm_num [actual,show center 8 = -1840112788203524014677919380283998541 by rfl];linarith only [(b 8).1,(b 8).2]
  have r8 : (-18401127882035240146778/10000000000000000000000:ℝ) ≥ actual u 8 := by norm_num [actual,show center 8 = -1840112788203524014677919380283998541 by rfl];linarith only [(b 8).1,(b 8).2]
  have l9 : (2655387659060014795210/10000000000000000000000:ℝ) ≤ actual u 9 := by norm_num [actual,show center 9 = 265538765906001479521168462343109291 by rfl];linarith only [(b 9).1,(b 9).2]
  have r9 : (2655387659060014795213/10000000000000000000000:ℝ) ≥ actual u 9 := by norm_num [actual,show center 9 = 265538765906001479521168462343109291 by rfl];linarith only [(b 9).1,(b 9).2]
  have l10 : (6899045928042842284883/10000000000000000000000:ℝ) ≤ actual u 10 := by norm_num [actual,show center 10 = 689904592804284228488480234138361547 by rfl];linarith only [(b 10).1,(b 10).2]
  have r10 : (6899045928042842284886/10000000000000000000000:ℝ) ≥ actual u 10 := by norm_num [actual,show center 10 = 689904592804284228488480234138361547 by rfl];linarith only [(b 10).1,(b 10).2]
  have ll10 := pow_le_pow_left₀ (by norm_num : 0 ≤ (6899045928042842284883/10000000000000000000000:ℝ)) l10 2
  have rr10 := pow_le_pow_left₀ (show 0 ≤ actual u 10 by linarith only [l10]) r10 2
  have l11 : (1267346052341338415855/10000000000000000000000:ℝ) ≤ actual u 11 := by norm_num [actual,show center 11 = 126734605234133841585670364143478211 by rfl];linarith only [(b 11).1,(b 11).2]
  have r11 : (1267346052341338415858/10000000000000000000000:ℝ) ≥ actual u 11 := by norm_num [actual,show center 11 = 126734605234133841585670364143478211 by rfl];linarith only [(b 11).1,(b 11).2]
  have ll11 := pow_le_pow_left₀ (by norm_num : 0 ≤ (1267346052341338415855/10000000000000000000000:ℝ)) l11 2
  have rr11 := pow_le_pow_left₀ (show 0 ≤ actual u 11 by linarith only [l11]) r11 2
  have l12 : (2724714516041130921086/10000000000000000000000:ℝ) ≤ actual u 12 := by norm_num [actual,show center 12 = 272471451604113092108767328434534339 by rfl];linarith only [(b 12).1,(b 12).2]
  have r12 : (2724714516041130921089/10000000000000000000000:ℝ) ≥ actual u 12 := by norm_num [actual,show center 12 = 272471451604113092108767328434534339 by rfl];linarith only [(b 12).1,(b 12).2]
  have ll12 := pow_le_pow_left₀ (by norm_num : 0 ≤ (2724714516041130921086/10000000000000000000000:ℝ)) l12 2
  have rr12 := pow_le_pow_left₀ (show 0 ≤ actual u 12 by linarith only [l12]) r12 2
  have l13 : (1338699826777338081159/10000000000000000000000:ℝ) ≤ actual u 13 := by norm_num [actual,show center 13 = 133869982677733808116047648523259641 by rfl];linarith only [(b 13).1,(b 13).2]
  have r13 : (1338699826777338081162/10000000000000000000000:ℝ) ≥ actual u 13 := by norm_num [actual,show center 13 = 133869982677733808116047648523259641 by rfl];linarith only [(b 13).1,(b 13).2]
  have ll13 := pow_le_pow_left₀ (by norm_num : 0 ≤ (1338699826777338081159/10000000000000000000000:ℝ)) l13 2
  have rr13 := pow_le_pow_left₀ (show 0 ≤ actual u 13 by linarith only [l13]) r13 2
  have l14 : (3988774501254333995812/10000000000000000000000:ℝ) ≤ actual u 14 := by norm_num [actual,show center 14 = 398877450125433399581303623187148941 by rfl];linarith only [(b 14).1,(b 14).2]
  have r14 : (3988774501254333995815/10000000000000000000000:ℝ) ≥ actual u 14 := by norm_num [actual,show center 14 = 398877450125433399581303623187148941 by rfl];linarith only [(b 14).1,(b 14).2]
  have ll14 := pow_le_pow_left₀ (by norm_num : 0 ≤ (3988774501254333995812/10000000000000000000000:ℝ)) l14 2
  have rr14 := pow_le_pow_left₀ (show 0 ≤ actual u 14 by linarith only [l14]) r14 2
  have l17 : (3883101080428557863937/10000000000000000000000:ℝ) ≤ actual u 17 := by norm_num [actual,show center 17 = 388310108042855786393857981936834948 by rfl];linarith only [(b 17).1,(b 17).2]
  have r17 : (3883101080428557863940/10000000000000000000000:ℝ) ≥ actual u 17 := by norm_num [actual,show center 17 = 388310108042855786393857981936834948 by rfl];linarith only [(b 17).1,(b 17).2]
  have l18 : (25620455648592082416288/10000000000000000000000:ℝ) ≤ actual u 18 := by norm_num [actual,show center 18 = 2562045564859208241628925788286606079 by rfl];linarith only [(b 18).1,(b 18).2]
  have r18 : (25620455648592082416291/10000000000000000000000:ℝ) ≥ actual u 18 := by norm_num [actual,show center 18 = 2562045564859208241628925788286606079 by rfl];linarith only [(b 18).1,(b 18).2]
  refine ⟨actual u,ev,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [degree,minus] <;> linarith only [ll0,rr0, ll1,rr1, ll2,rr2, ll3,rr3, ll4,rr4, ll5,rr5, ll6,rr6]
  · refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [degree,plus] <;> linarith only [ll10,rr10, ll11,rr11, ll12,rr12, ll13,rr13, ll14,rr14]
  · rw [value,e]
    linarith only [l7,l8,mul_le_mul l9 l18 (by norm_num) (by linarith only [l9])]
  · rw [value,e]
    linarith only [r7,r8,mul_le_mul r9 r18 (by linarith only [l18]) (by norm_num)]
  · rw [value,value,ev.2.2.2.2]
  · norm_num [actual,show center 18 = 2562045564859208241628925788286606079 by rfl];linarith only [(b 18).1]
  · norm_num [actual,show center 18 = 2562045564859208241628925788286606079 by rfl];linarith only [(b 18).2]
  · linarith only [l9]
  · linarith only [l17,r9]
  · simp [degree,minus];linarith only [ll0,ll1,ll2]
  · simp [degree,plus];linarith only [rr10,rr11,rr12]
  · intro j; fin_cases j <;> simp [minus] <;> linarith only [l0,l1,l2,l3,l4,l5,l6]
  · intro j; fin_cases j <;> simp [plus] <;> linarith only [l10,l11,l12,l13,l14]
end PairBox
#print axioms PairBox.localized
