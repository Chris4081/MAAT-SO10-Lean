"""Generate four rational supporting inequalities including the common z test."""
from pathlib import Path
import sympy as sp
z=sp.Symbol('z');R=sp.Rational
dst=Path(__file__).with_name('NewSupports.lean')
out="""import Finish
noncomputable section
namespace Sharper
open SharedR
set_option maxHeartbeats 8000000
"""
def fmt(f):return str(sp.expand(f)).replace('**','^')
for idx,row in enumerate([('.18', '.349303', '1.9357', '.4857', '1.8144'), ('.26', '.396864', '2.09570', '.4595', '1.8348'), ('.31', '.427172', '2.200302', '.4537', '1.8391'), ('.4', '.481126', '2.391293', '.455', '1.8382')],1):
 t,l,d,p,q=map(R,row)
 A=d-4*l;G=d-3*l-t*t/d;beta=t*t/(d-1/A)
 n=p/4+q/4+1/q;m=1/(4*p)-3/(4*q)
 E=d-l; C=d-2*l-n-m*z
 y=G-beta*z
 F=sp.expand(C*(E*y-(1-z))-R(3,2)*t*t*y)
 J=-F.coeff(z)/(2*F.coeff(z,2))
 test=f'sq_nonneg (z-{J})' if F.coeff(z,2)>0 else 'mul_nonneg hz (sub_nonneg.mpr hz1)'
 assert min(F.subs(z,i) for i in [0,R(1,3),J])>0
 assert 0<beta<G and 0<A
 print('support',idx,'F(0),F(1/3),F(vertex)',*(float(F.subs(z,i)) for i in [0,R(1,3),J]))
 out+=f"""
theorem support{idx} (m v L : ℝ) (b0 : Blocks m v L) :
    m+{t}*v ≤ {d}-{l}*L := by
  obtain ⟨a,b,c,d,U,R,h,z,l,n,x,y,k,p,q,r,s,t,ha,hb,hc,hd,hU,hR,tot,deg,hh,hzmax,
    hz,hz1,el,en,hl,hn,mass,root,pp,qq,rr,ss,tt,m0,v0⟩ := b0
  have bh : 0 ≤ b-h := by linarith only [hzmax,mul_nonneg hz hb]
  have cap := (pair_root l n x y k z hl hn hz1 el en mass root).2
  have tan : k ≤ {fmt(n+m*z)} := by
    linarith only [cap,el,en,sq_nonneg (l-{p}),sq_nonneg (n-{q})]
  have pq := blend z b c d h q t ({beta}) ({G}) ({fmt(C)}) ({E}) ({t})
    hc hd hh hzmax qq tt hz1 (by linarith only) (by linarith only [hz1])
    (by linarith only [hz1]) (by linarith only [hz,hz1])
    (by linarith only [hz,hz1,{test}])
  have pa : p ≤ {A}*a+{1/A}*U := by
    apply young _ _ _ (by linarith only [ha]) (by linarith only [hU])
    linarith only [pp]
  have rb : {t}*r ≤ {beta}*(b-h)+{t*t/beta}*U := by
    apply young _ _ _ (by linarith only [bh]) (by linarith only [hU])
    linarith only [rr]
  have sb : {t}*s ≤ {t*t/d}*b+{d}*R := by
    apply young _ _ _ (by linarith only [hb]) (by linarith only [hR])
    linarith only [ss]
  linarith only [tot,deg,pa,rb,sb,pq,m0,v0,mul_nonneg hc (sub_nonneg.mpr tan)]
#print axioms support{idx}
"""
dst.write_text(out+'end Sharper\n')
