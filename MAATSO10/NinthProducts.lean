import MAATSO10.NinthGeometry
/-! Exact positive combinations for the two spectral ranges.
R is the square of the maximum simple overlap. -/
noncomputable section
namespace MAAT.Cone
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

theorem nine_low (n a b c d e f g h i j R W : ℝ)
    (ht : a+b+c+d+e+f+g+h+i+j = 4*n)
    (u : a ≤ n) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (de : e ≤ d)
    (ef : f ≤ e) (fg : g ≤ f) (gh : h ≤ g) (hi : i ≤ h) (ij : j ≤ i) (lo : 0 ≤ j)
    (s : a+b+c ≤ 2*n+R) (v : a+b+c+d+e ≤ 3*n+R)
    (low : 0*n ≤ R) (high : R ≤ 0.29*n)
    (cap : W ≤ 6*a*(n-a)+(n-a)^2)
    (tail6 : 2*W ≤ 6*(g*(n-g)+h*(n-h)+i*(n-i)+j*(n-j)))
    (dim9 : 8*W ≤ 4*(4*n^2-(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2))+44*j*(n-j))
    (sharp : 4*W ≤ 3*(4*n^2-(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2))) :
    1.804*n^2 ≤ 2*(4*n^2-(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2))-W := by
  have h0 := sub_nonneg.mpr ab
  have h1 := sub_nonneg.mpr bc
  have h2 := sub_nonneg.mpr cd
  have h3 := sub_nonneg.mpr de
  have h4 := sub_nonneg.mpr ef
  have h5 := sub_nonneg.mpr fg
  have h6 := sub_nonneg.mpr gh
  have h7 := sub_nonneg.mpr hi
  have h8 := sub_nonneg.mpr ij
  have h10 := sub_nonneg.mpr u
  have h11 := sub_nonneg.mpr s
  have h12 := sub_nonneg.mpr v
  have h13 := sub_nonneg.mpr low
  have h14 := sub_nonneg.mpr high
  have hn : n = (a+b+c+d+e+f+g+h+i+j)/4 := by linarith only [ht]
  rw [hn] at h10 h11 h12 h13 h14 cap tail6 dim9 sharp ⊢
  linear_combination
    (4586924145397/2173053008438250) * (sq_nonneg ((a+b+c+d+e+f+g+h+i+j)/4)) +
    (42813146134825/104306544405036) * (mul_nonneg h0 h1) +
    (22960787265625/52153272202518) * (mul_nonneg h0 h2) +
    (11715337918075/11589616045004) * (mul_nonneg h0 h3) +
    (4736634428075/8692212033753) * (mul_nonneg h0 h4) +
    (8508121272200/26076636101259) * (mul_nonneg h0 h5) +
    (59802119543375/104306544405036) * (mul_nonneg h0 h10) +
    (6471444844975/34768848135012) * (mul_nonneg h0 h12) +
    (386508858933175/336098865305116) * (mul_nonneg h0 h13) +
    (2588768642835650/2268667340809533) * (mul_nonneg h0 h14) +
    (11859998618050/8692212033753) * (mul_nonneg h1 h2) +
    (19109947813000/8692212033753) * (mul_nonneg h1 h3) +
    (25022243595250/26076636101259) * (mul_nonneg h1 h4) +
    (5105820352600/8692212033753) * (mul_nonneg h1 h5) +
    (1698781486600/26076636101259) * (mul_nonneg h1 h7) +
    (3397562973200/26076636101259) * (mul_nonneg h1 h8) +
    (1698781486600/8692212033753) * (mul_nonneg h1 lo) +
    (14011389145600/8692212033753) * (mul_nonneg h1 h11) +
    (95590231200200/78229908303777) * (mul_nonneg h1 h14) +
    (41238626998525/17384424067506) * (mul_nonneg h2 h3) +
    (4736634428075/2897404011251) * (mul_nonneg h2 h4) +
    (8508121272200/8692212033753) * (mul_nonneg h2 h5) +
    (17302842361475/17384424067506) * (mul_nonneg h2 h11) +
    (21187560900275/17384424067506) * (mul_nonneg h2 h12) +
    (83186427733475/252074148978837) * (mul_nonneg h2 h13) +
    (1481463893988650/756222446936511) * (mul_nonneg h2 h14) +
    (4842144137600/8692212033753) * (mul_nonneg h3 h5) +
    (22111405923200/8692212033753) * (mul_nonneg h3 h11) +
    (137978111088400/78229908303777) * (mul_nonneg h3 h14) +
    (12544089630380/8692212033753) * (mul_nonneg h4 h5) +
    (2841980656845/2897404011251) * (mul_nonneg h4 h6) +
    (1894653771230/2897404011251) * (mul_nonneg h4 h7) +
    (947326885615/2897404011251) * (mul_nonneg h4 h8) +
    (17827507784900/26076636101259) * (mul_nonneg h4 h11) +
    (12867513705970/8692212033753) * (mul_nonneg h4 h12) +
    (359566277503510/756222446936511) * (mul_nonneg h4 h13) +
    (3775973431565500/2268667340809533) * (mul_nonneg h4 h14) +
    (9581436376600/26076636101259) * (mul_nonneg h5 h6) +
    (27095494925950/78229908303777) * (mul_nonneg h5 h7) +
    (3966311086375/17384424067506) * (mul_nonneg h5 h8) +
    (6317446273600/2897404011251) * (mul_nonneg h5 h12) +
    (74435612350000/78229908303777) * (mul_nonneg h5 h14) +
    (69722935490450/78229908303777) * (mul_nonneg h6 h7) +
    (13805478812675/8692212033753) * (mul_nonneg h6 h8) +
    (53857691144950/26076636101259) * (mul_nonneg h6 lo) +
    (38663398766300/26076636101259) * (mul_nonneg h6 h12) +
    (154642432647725/156459816607554) * (mul_nonneg h7 h8) +
    (128838518093450/78229908303777) * (mul_nonneg h7 lo) +
    (19506052676000/26076636101259) * (mul_nonneg h7 h11) +
    (69394175359850/78229908303777) * (mul_nonneg h7 h12) +
    (363782578744750/2268667340809533) * (mul_nonneg h7 h13) +
    (44578845245000/756222446936511) * (mul_nonneg h7 h14) +
    (12913901907775/17384424067506) * (mul_nonneg h8 lo) +
    (39012105352000/26076636101259) * (mul_nonneg h8 h11) +
    (6754763389825/17384424067506) * (mul_nonneg h8 h12) +
    (844695397774525/1512444893873022) * (mul_nonneg h8 h13) +
    (1027301154811250/2268667340809533) * (mul_nonneg h8 h14) +
    (19506052676000/8692212033753) * (mul_nonneg lo h11) +
    (4598623706600/78229908303777) * (mul_nonneg h12 h14) +
    (2142985501736200/756222446936511) * (mul_nonneg h13 h14) +
    (6562316592700000/2268667340809533) * (mul_nonneg h14 h14) +
    (661745295640/2897404011251) * cap +
    (12236586519025/156459816607554) * tail6 +
    (210681534775/26076636101259) * dim9 +
    (10767460491968/78229908303777) * sharp

theorem nine_mid (n a b c d e f g h i j R W : ℝ)
    (ht : a+b+c+d+e+f+g+h+i+j = 4*n)
    (u : a ≤ n) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (de : e ≤ d)
    (ef : f ≤ e) (fg : g ≤ f) (gh : h ≤ g) (hi : i ≤ h) (ij : j ≤ i) (lo : 0 ≤ j)
    (s : a+b+c ≤ 2*n+R) (v : a+b+c+d+e ≤ 3*n+R)
    (low : 0.29*n ≤ R) (high : R ≤ 0.36*n)
    (cap : W ≤ 6*a*(n-a)+(n-a)^2)
    (tail6 : 2*W ≤ 6*(g*(n-g)+h*(n-h)+i*(n-i)+j*(n-j)))
    (dim9 : 8*W ≤ 4*(4*n^2-(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2))+44*j*(n-j))
    (sharp : 4*W ≤ 3*(4*n^2-(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2)))
    (defect : W ≤ 7*(2*(4*n^2-(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2))-W-8*R*(n-R))) :
    1.804*n^2 ≤ 2*(4*n^2-(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2))-W := by
  have h0 := sub_nonneg.mpr ab
  have h1 := sub_nonneg.mpr bc
  have h2 := sub_nonneg.mpr cd
  have h3 := sub_nonneg.mpr de
  have h4 := sub_nonneg.mpr ef
  have h5 := sub_nonneg.mpr fg
  have h6 := sub_nonneg.mpr gh
  have h7 := sub_nonneg.mpr hi
  have h8 := sub_nonneg.mpr ij
  have h10 := sub_nonneg.mpr u
  have h11 := sub_nonneg.mpr s
  have h12 := sub_nonneg.mpr v
  have h13 := sub_nonneg.mpr low
  have h14 := sub_nonneg.mpr high
  have hn : n = (a+b+c+d+e+f+g+h+i+j)/4 := by linarith only [ht]
  rw [hn] at h10 h11 h12 h13 h14 cap tail6 dim9 sharp defect ⊢
  linear_combination
    (189100493737199/523723994613542750) * (sq_nonneg ((a+b+c+d+e+f+g+h+i+j)/4)) +
    (2097844160606425/8379583913816684) * (mul_nonneg h0 h1) +
    (1125078576015625/4189791956908342) * (mul_nonneg h0 h2) +
    (34214993522325/55493933204084) * (mul_nonneg h0 h3) +
    (696285260927025/2094895978454171) * (mul_nonneg h0 h4) +
    (416897942337800/2094895978454171) * (mul_nonneg h0 h5) +
    (2930303857625375/8379583913816684) * (mul_nonneg h0 h10) +
    (951302392211325/8379583913816684) * (mul_nonneg h0 h12) +
    (6954424871900275/2094895978454171) * (mul_nonneg h0 h13) +
    (24350058112790025/8379583913816684) * (mul_nonneg h0 h14) +
    (1743419796853350/2094895978454171) * (mul_nonneg h1 h2) +
    (2809162328511000/2094895978454171) * (mul_nonneg h1 h3) +
    (1226089936167250/2094895978454171) * (mul_nonneg h1 h4) +
    (750555591832200/2094895978454171) * (mul_nonneg h1 h5) +
    (83240292843400/2094895978454171) * (mul_nonneg h1 h7) +
    (166480585686800/2094895978454171) * (mul_nonneg h1 h8) +
    (249720878530200/2094895978454171) * (mul_nonneg h1 lo) +
    (2059674204403200/2094895978454171) * (mul_nonneg h1 h11) +
    (149797679108000/2094895978454171) * (mul_nonneg h1 h13) +
    (6062078168783175/4189791956908342) * (mul_nonneg h2 h3) +
    (2088855782781075/2094895978454171) * (mul_nonneg h2 h4) +
    (1250693827013400/2094895978454171) * (mul_nonneg h2 h5) +
    (2543517827136825/4189791956908342) * (mul_nonneg h2 h11) +
    (3114571452340425/4189791956908342) * (mul_nonneg h2 h12) +
    (2232078167931150/2094895978454171) * (mul_nonneg h2 h13) +
    (1746914982402975/2094895978454171) * (mul_nonneg h2 h14) +
    (711795188227200/2094895978454171) * (mul_nonneg h3 h5) +
    (3250376670710400/2094895978454171) * (mul_nonneg h3 h11) +
    (1843981175665860/2094895978454171) * (mul_nonneg h4 h5) +
    (1253313469668645/2094895978454171) * (mul_nonneg h4 h6) +
    (835542313112430/2094895978454171) * (mul_nonneg h4 h7) +
    (417771156556215/2094895978454171) * (mul_nonneg h4 h8) +
    (873547881460100/2094895978454171) * (mul_nonneg h4 h11) +
    (1891524514777590/2094895978454171) * (mul_nonneg h4 h12) +
    (2938437062440880/2094895978454171) * (mul_nonneg h4 h13) +
    (2516963942524570/2094895978454171) * (mul_nonneg h4 h14) +
    (469490382453400/2094895978454171) * (mul_nonneg h5 h6) +
    (1327679251371550/6284687935362513) * (mul_nonneg h5 h7) +
    (583047729697125/4189791956908342) * (mul_nonneg h5 h8) +
    (2785993806657600/2094895978454171) * (mul_nonneg h5 h12) +
    (336720554940000/2094895978454171) * (mul_nonneg h5 h13) +
    (3416423839032050/6284687935362513) * (mul_nonneg h6 h7) +
    (2029405385463225/2094895978454171) * (mul_nonneg h6 h8) +
    (2639026866102550/2094895978454171) * (mul_nonneg h6 lo) +
    (1894506539548700/2094895978454171) * (mul_nonneg h6 h12) +
    (1164376667492500/2094895978454171) * (mul_nonneg h6 h13) +
    (7577479199738525/12569375870725026) * (mul_nonneg h7 h8) +
    (6313087386579050/6284687935362513) * (mul_nonneg h7 lo) +
    (955796581124000/2094895978454171) * (mul_nonneg h7 h11) +
    (3400314592632650/6284687935362513) * (mul_nonneg h7 h12) +
    (5263929872663000/6284687935362513) * (mul_nonneg h7 h13) +
    (2546478051213250/6284687935362513) * (mul_nonneg h7 h14) +
    (1898343580442925/4189791956908342) * (mul_nonneg h8 lo) +
    (1911593162248000/2094895978454171) * (mul_nonneg h8 h11) +
    (992950218304275/4189791956908342) * (mul_nonneg h8 h12) +
    (3479586518739100/2094895978454171) * (mul_nonneg h8 h13) +
    (5912867784421675/4189791956908342) * (mul_nonneg h8 h14) +
    (2867389743372000/2094895978454171) * (mul_nonneg lo h11) +
    (1168567096312000/2094895978454171) * (mul_nonneg h11 h13) +
    (8318549179371200/2094895978454171) * (mul_nonneg h13 h14) +
    (291829675377240/2094895978454171) * cap +
    (599592739432225/12569375870725026) * tail6 +
    (127678251483200/2094895978454171) * defect +
    (10323395203975/2094895978454171) * dim9 +
    (374391662326592/6284687935362513) * sharp

end MAAT.Cone
