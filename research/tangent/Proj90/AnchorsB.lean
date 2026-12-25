import Proj90.Curve

/-! Thirty tangent intervals with affine prices. -/
noncomputable section
namespace Proj90.Adapt
open Proj91
set_option maxHeartbeats 4200000

theorem anchor0 : pays 1.15543506 0.0015574 0.00162902 := by
  intro q g z s t i j hz hu n ip cap p c
  apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.5757095079 1.7336884633 0.5806178822 hz hu hz hu n ip cap p c <;>
      norm_num [check,top,other,tangent]

theorem anchor1 : pays 1.15977587 0.01375083 0.01405704 := by
  intro q g z s t i j hz hu n ip cap p c
  apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.5592988552 1.7497297996 0.6118574844 hz hu hz hu n ip cap p c <;>
      norm_num [check,top,other,tangent]

theorem anchor2 : pays 1.1698376 0.03963909 0.03834559 := by
  intro q g z s t i j hz hu n ip cap p c
  rcases le_or_gt z 0.3065973237 with h0|h0
  · apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.5179924101 1.787470724 0.6807111915 hz hu hz h0 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.5773502692 1.7320508076 0.5773502692 hz hu h0.le hu n ip cap p c <;>
      norm_num [check,top,other,tangent]

theorem anchor3 : pays 1.18962071 0.08125767 0.0703366 := by
  intro q g z s t i j hz hu n ip cap p c
  rcases le_or_gt z 0.2320886349 with h0|h0
  · apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.4259102232 1.8589786027 0.7982486853 hz hu hz h0 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.5414227994 1.7665174941 0.6432127989 hz hu h0.le hu n ip cap p c <;>
      norm_num [check,top,other,tangent]

theorem anchor4 : pays 1.22027523 0.12743081 0.08801916 := by
  intro q g z s t i j hz hu n ip cap p c
  rcases le_or_gt z 0.1148765285 with h0|h0
  · apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.2640360947 1.9470117673 0.9276690581 hz hu hz h0 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  rcases le_or_gt z 0.2337557953 with h1|h1
  · apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.428369932 1.8572823168 0.7956119674 hz hu h0.le h1 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.5411077693 1.7668070483 0.6437427778 hz hu h1.le hu n ip cap p c <;>
      norm_num [check,top,other,tangent]

theorem anchor5 : pays 1.24997203 0.15513682 0.06440017 := by
  intro q g z s t i j hz hu n ip cap p c
  rcases le_or_gt z 0.0526483929 with h0|h0
  · apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.1788157318 1.9758731746 0.9674967019 hz hu hz h0 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  rcases le_or_gt z 0.114732679 with h1|h1
  · apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.2917062099 1.9351285387 0.9109418062 hz hu h0.le h1 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  rcases le_or_gt z 0.2068062195 with h2|h2
  · apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.3905687679 1.8821179859 0.8336138645 hz hu h1.le h2 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.5221286183 1.7838568098 0.6743614846 hz hu h2.le hu n ip cap p c <;>
      norm_num [check,top,other,tangent]

theorem anchor6 : pays 1.27014357 0.16928987 0.03100008 := by
  intro q g z s t i j hz hu n ip cap p c
  rcases le_or_gt z 0.0435959226 with h0|h0
  · apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.1708572919 1.9779846707 0.9703687812 hz hu hz h0 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  rcases le_or_gt z 0.0831601961 with h1|h1
  · apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.2537841525 1.9510973353 0.9333740986 hz hu h0.le h1 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  rcases le_or_gt z 0.1347918734 with h2|h2
  · apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.3263043818 1.9184828254 0.8871588926 hz hu h1.le h2 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  rcases le_or_gt z 0.2423959288 with h3|h3
  · apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.4106770461 1.8692332897 0.814056956 hz hu h2.le h3 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.5738766909 1.7355104813 0.5842354724 hz hu h3.le hu n ip cap p c <;>
      norm_num [check,top,other,tangent]

theorem anchor7 : pays 1.2903136 0.18284558 0.00310569 := by
  intro q g z s t i j hz hu n ip cap p c
  rcases le_or_gt z 0.0408719488 with h0|h0
  · apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.17052385 1.9780709921 0.9704860809 hz hu hz h0 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  rcases le_or_gt z 0.0706213441 with h1|h1
  · apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.238755442 1.9567798846 0.9412713094 hz hu h0.le h1 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  rcases le_or_gt z 0.1091922872 with h2|h2
  · apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.2949779701 1.9336400884 0.9088322146 hz hu h1.le h2 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  rcases le_or_gt z 0.1861168585 with h3|h3
  · apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.3683915366 1.8954849056 0.8535662549 hz hu h2.le h3 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.4969011945 1.8053441801 0.7114621604 hz hu h3.le hu n ip cap p c <;>
      norm_num [check,top,other,tangent]

theorem anchor8 : pays 1.31057679 0.19695792 0.00021326 := by
  intro q g z s t i j hz hu n ip cap p c
  rcases le_or_gt z 0.0382777345 with h0|h0
  · apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.1630825996 1.9799525745 0.9730406628 hz hu hz h0 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  rcases le_or_gt z 0.0795953939 with h1|h1
  · apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.2336907502 1.9586132594 0.9438099737 hz hu h0.le h1 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  rcases le_or_gt z 0.1910086124 with h2|h2
  · apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.3371447977 1.9128513158 0.879014659 hz hu h1.le h2 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.5400432815 1.7677838562 0.6455280847 hz hu h2.le hu n ip cap p c <;>
      norm_num [check,top,other,tangent]

theorem anchor9 : pays 1.39827883 0.25460251 0.00097248 := by
  intro q g z s t i j hz hu n ip cap p c
  rcases le_or_gt z 0.0826911753 with h0|h0
  · apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.1779095254 1.9761185699 0.9678307711 hz hu hz h0 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.4285253543 1.8571747527 0.7954445559 hz hu h0.le hu n ip cap p c <;>
      norm_num [check,top,other,tangent]

theorem anchor10 : pays 1.62963948 0.39644633 0.00516527 := by
  intro q g z s t i j hz hu n ip cap p c
  apply Proj90.chord _ _ _ _ _ _ _ _ _ _ _ _ 0.329369392 1.9169109032 0.8848907318 hz hu hz hu n ip cap p c <;>
      norm_num [check,top,other,tangent]

end Proj90.Adapt
#print axioms Proj90.Adapt.anchor0
#print axioms Proj90.Adapt.anchor1
#print axioms Proj90.Adapt.anchor2
#print axioms Proj90.Adapt.anchor3
#print axioms Proj90.Adapt.anchor4
#print axioms Proj90.Adapt.anchor5
#print axioms Proj90.Adapt.anchor6
#print axioms Proj90.Adapt.anchor7
#print axioms Proj90.Adapt.anchor8
#print axioms Proj90.Adapt.anchor9
#print axioms Proj90.Adapt.anchor10
