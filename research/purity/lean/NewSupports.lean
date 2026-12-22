import Finish
noncomputable section
namespace Sharper
open SharedR
set_option maxHeartbeats 8000000

theorem support1 (m v L : ℝ) (b0 : Blocks m v L) :
    m+9/50*v ≤ 19357/10000-349303/1000000*L := by
  obtain ⟨a,b,c,d,U,R,h,z,l,n,x,y,k,p,q,r,s,t,ha,hb,hc,hd,hU,hR,tot,deg,hh,hzmax,
    hz,hz1,el,en,hl,hn,mass,root,pp,qq,rr,ss,tt,m0,v0⟩ := b0
  have bh : 0 ≤ b-h := by linarith only [hzmax,mul_nonneg hz hb]
  have cap := (pair_root l n x y k z hl hn hz1 el en mass root).2
  have tan : k ≤ 248125*z/2447928 + 25541567/22680000 := by
    linarith only [cap,el,en,sq_nonneg (l-4857/10000),sq_nonneg (n-1134/625)]
  have pq := blend z b c d h q t (21808764/52939027) (16860970387/19357000000) (62893123/567000000 - 248125*z/2447928) (1586397/1000000) (9/50)
    hc hd hh hzmax qq tt hz1 (by linarith only) (by linarith only [hz1])
    (by linarith only [hz1]) (by linarith only [hz,hz1])
    (by linarith only [hz,hz1,mul_nonneg hz (sub_nonneg.mpr hz1)])
  have pa : p ≤ 67311/125000*a+125000/67311*U := by
    apply young _ _ _ (by linarith only [ha]) (by linarith only [hU])
    linarith only [pp]
  have rb : 9/50*r ≤ 21808764/52939027*(b-h)+52939027/673110000*U := by
    apply young _ _ _ (by linarith only [bh]) (by linarith only [hU])
    linarith only [rr]
  have sb : 9/50*s ≤ 324/19357*b+19357/10000*R := by
    apply young _ _ _ (by linarith only [hb]) (by linarith only [hR])
    linarith only [ss]
  linarith only [tot,deg,pa,rb,sb,pq,m0,v0,mul_nonneg hc (sub_nonneg.mpr tan)]
#print axioms support1

theorem support2 (m v L : ℝ) (b0 : Blocks m v L) :
    m+13/50*v ≤ 20957/10000-6201/15625*L := by
  obtain ⟨a,b,c,d,U,R,h,z,l,n,x,y,k,p,q,r,s,t,ha,hb,hc,hd,hU,hR,tot,deg,hh,hzmax,
    hz,hz1,el,en,hl,hn,mass,root,pp,qq,rr,ss,tt,m0,v0⟩ := b0
  have bh : 0 ≤ b-h := by linarith only [hzmax,mul_nonneg hz hb]
  have cap := (pair_root l n x y k z hl hn hz1 el en mass root).2
  have tan : k ≤ 190125*z/1405151 + 205239541/183480000 := by
    linarith only [cap,el,en,sq_nonneg (l-919/2000),sq_nonneg (n-4587/2500)]
  have pq := blend z b c d h q t (85893236/162817377) (4573087089/5239250000) (841157039/4587000000 - 190125*z/1405151) (424709/250000) (13/50)
    hc hd hh hzmax qq tt hz1 (by linarith only) (by linarith only [hz1])
    (by linarith only [hz1]) (by linarith only [hz,hz1])
    (by linarith only [hz,hz1,mul_nonneg hz (sub_nonneg.mpr hz1)])
  have pa : p ≤ 127061/250000*a+250000/127061*U := by
    apply young _ _ _ (by linarith only [ha]) (by linarith only [hU])
    linarith only [pp]
  have rb : 13/50*r ≤ 85893236/162817377*(b-h)+162817377/1270610000*U := by
    apply young _ _ _ (by linarith only [bh]) (by linarith only [hU])
    linarith only [rr]
  have sb : 13/50*s ≤ 676/20957*b+20957/10000*R := by
    apply young _ _ _ (by linarith only [hb]) (by linarith only [hR])
    linarith only [ss]
  linarith only [tot,deg,pa,rb,sb,pq,m0,v0,mul_nonneg hc (sub_nonneg.mpr tan)]
#print axioms support2

theorem support3 (m v L : ℝ) (b0 : Blocks m v L) :
    m+31/100*v ≤ 1100151/500000-106793/250000*L := by
  obtain ⟨a,b,c,d,U,R,h,z,l,n,x,y,k,p,q,r,s,t,ha,hb,hc,hd,hU,hR,tot,deg,hh,hzmax,
    hz,hz1,el,en,hl,hn,mass,root,pp,qq,rr,ss,tt,m0,v0⟩ := b0
  have bh : 0 ≤ b-h := by linarith only [hzmax,mul_nonneg hz hb]
  have cap := (pair_root l n x y k z hl hn hz1 el en mass root).2
  have tan : k ≤ 11950000*z/83439967 + 51354303/45977500 := by
    linarith only [cap,el,en,sq_nonneg (l-4537/10000),sq_nonneg (n-18391/10000)]
  have pq := blend z b c d h q t (11811026350/20424816857) (481376668343/550075500000) (2105896189/9195500000 - 11950000*z/83439967) (177313/100000) (31/100)
    hc hd hh hzmax qq tt hz1 (by linarith only) (by linarith only [hz1])
    (by linarith only [hz1]) (by linarith only [hz,hz1])
    (by linarith only [hz,hz1,sq_nonneg (z-2732476718501586040778888388293/13611367688015632081950000000000)])
  have pa : p ≤ 245807/500000*a+500000/245807*U := by
    apply young _ _ _ (by linarith only [ha]) (by linarith only [hU])
    linarith only [pp]
  have rb : 31/100*r ≤ 11811026350/20424816857*(b-h)+20424816857/122903500000*U := by
    apply young _ _ _ (by linarith only [bh]) (by linarith only [hU])
    linarith only [rr]
  have sb : 31/100*s ≤ 48050/1100151*b+1100151/500000*R := by
    apply young _ _ _ (by linarith only [hb]) (by linarith only [hR])
    linarith only [ss]
  linarith only [tot,deg,pa,rb,sb,pq,m0,v0,mul_nonneg hc (sub_nonneg.mpr tan)]
#print axioms support3

theorem support4 (m v L : ℝ) (b0 : Blocks m v L) :
    m+2/5*v ≤ 2391293/1000000-240563/500000*L := by
  obtain ⟨a,b,c,d,U,R,h,z,l,n,x,y,k,p,q,r,s,t,ha,hb,hc,hd,hU,hR,tot,deg,hh,hzmax,
    hz,hz1,el,en,hl,hn,mass,root,pp,qq,rr,ss,tt,m0,v0⟩ := b0
  have bh : 0 ≤ b-h := by linarith only [hzmax,mul_nonneg hz hb]
  have cap := (pair_root l n x y k z hl hn hz1 el en mass root).2
  have tan : k ≤ 100*z/707 + 102692003/91910000 := by
    linarith only [cap,el,en,sq_nonneg (l-91/200),sq_nonneg (n-9191/5000)]
  have pq := blend z b c d h q t (74686240000/116229268177) (421348500819/478258600000) (2865115531/9191000000 - 100*z/707) (1910167/1000000) (2/5)
    hc hd hh hzmax qq tt hz1 (by linarith only) (by linarith only [hz1])
    (by linarith only [hz1]) (by linarith only [hz,hz1])
    (by linarith only [hz,hz1,sq_nonneg (z-67770871742077201686213039953/328698523993600947888000000000)])
  have pa : p ≤ 466789/1000000*a+1000000/466789*U := by
    apply young _ _ _ (by linarith only [ha]) (by linarith only [hU])
    linarith only [pp]
  have rb : 2/5*r ≤ 74686240000/116229268177*(b-h)+116229268177/466789000000*U := by
    apply young _ _ _ (by linarith only [bh]) (by linarith only [hU])
    linarith only [rr]
  have sb : 2/5*s ≤ 160000/2391293*b+2391293/1000000*R := by
    apply young _ _ _ (by linarith only [hb]) (by linarith only [hR])
    linarith only [ss]
  linarith only [tot,deg,pa,rb,sb,pq,m0,v0,mul_nonneg hc (sub_nonneg.mpr tan)]
#print axioms support4
end Sharper
