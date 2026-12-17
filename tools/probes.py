"""Generate exact sparse certificates for Q and Q Q^t on the four probe lines."""
from itertools import product, combinations
from pathlib import Path
from fractions import Fraction
src = Path(__file__).resolve().parents[1] / 'MAATSO10'
pairs=list(product(range(10),repeat=2))
def cert(name,coeff):
    q={}
    for i,j in product(pairs,repeat=2):
        v=i+j
        if len(set(v))!=4: continue
        x=coeff.get(sum(2**t for t in v),0)
        if x: q[i,j]=x*(-1)**sum(a>b for a,b in combinations(v,2))
    g={}
    for (i,k),x in q.items():
        for j in pairs:
            if (j,k) in q: g[i,j]=g.get((i,j),0)+x*q[j,k]
    n=sum(v*v for v in q.values())
    c=sum(val*q.get(k,0) for k,val in g.items())
    u=sum(v*v for v in g.values())
    t=sum(sum(g.get(((a,i),(b,i)),0) for i in range(10))**2 for a,b in pairs)
    s=sum(val*g.get(((a,c),(b,d)),0) for ((a,b),(c,d)),val in g.items())
    nv=n//24
    vals=(nv,4*nv**2-Fraction(t,36),6*nv**2-Fraction(u,16),Fraction(u-2*s,32),Fraction(c,8))
    def emit(msg): print(msg,file=f)
    expr=' '.join(f'if k = {k} then {z} else' for k,z in coeff.items())
    emit(f'def {name}f (k : ℕ) : ℤ := {expr} 0')
    for suf,m in [('Q',q),('G',g)]:
        emit(f'def {name}{suf} (i : PairIx) : Row :=\n  match i.1.val * 10 + i.2.val with')
        for i in pairs:
            row=[f'(({j[0]},{j[1]}),{m[i,j]})' for j in pairs if m.get((i,j))]
            if row: emit(f'  | {10*i[0]+i[1]} => [{", ".join(row)}]')
        emit('  | _ => []')
    emit(f'''theorem {name}q : validTable {name}f {name}Q = true := by decide +kernel
theorem {name}g : gtest {name}f {name}Q {name}G = true := by decide +kernel
theorem {name}calc : invZ {name}f {name}G = {(n,c,u,t,s)} := by decide +kernel
theorem {name}data : data4 (integerForm {name}f) = ({", ".join(map(str,vals))}) := by
  rw [data4_cert {name}q {name}g, {name}calc]; norm_num [decode]
''')
    print(name,*vals)
for letter,probe in [('Ref',{}),('A',{240:1}),('B',{113:1}),('C',{51:1,60:1}),('D',{51:1,60:-1})]:
    with (src/f'Table{letter}.lean').open('w') as f:
        print('import MAATSO10.Values\nnamespace MAAT\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 8000',file=f)
        if probe:
            cert('v'+letter,probe)
            cert('p'+letter,{15:1,**probe})
            cert('m'+letter,{15:1,**{k:-v for k,v in probe.items()}})
        else: cert('rRef',{15:1})
        print('end MAAT',file=f)
with (src/'Rows.lean').open('w') as f:
    def emit(msg): print(msg,file=f)
    emit('import MAATSO10.Interpolation')
    for ch in 'ABCD': emit('import MAATSO10.Table'+ch)
    emit('''noncomputable section
namespace MAAT

set_option linter.unusedSimpArgs false in
theorem probe_table (v : ℝ) : ProbeTable v := by
  intro d p z w
  let F : Four → ℝ := fun x => d*D x+p*P x+z*Z4 x
  have hf : QuartF F := ((QuartF.scale d quart_D).add (QuartF.scale p quart_P)).add
    (QuartF.scale z quart_Z)
  have he : angular d p z w = fun x => F x + w*C x := rfl
  have hu : data4 unitBlade = (1,0,0,0,0) := rRefdata
  simp only [data4,Prod.mk.injEq] at hu
  refine ⟨?_,?_,?_,?_⟩''')
    for ch,y in zip('ABCD',['y₀','y₁','(ypm 1)','(ypm (-1))']):
        emit('  · rw [he,interpolation hf]')
        for typ,s in [('v',''),('p','unitBlade + '),('m','unitBlade - ')]:
            k=typ+ch
            pr='rfl' if typ=='v' and ch in 'AB' else f"""by
      funext i
      simp only [y₀,y₁,ypm,line,unitBlade,single,simpleCoeff,integerForm,
        Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,{k}f]
      split_ifs <;> first | (exfalso; omega) | norm_num"""
            emit(f'''    have e{typ} : {s}{y} = integerForm {k}f := {pr}
    have h{typ} := {k}data
    rw [← e{typ}] at h{typ}
    simp only [data4,Prod.mk.injEq] at h{typ}''')
        emit('    simp only [F,hv,hp,hm,hu]; ring')
    emit('''theorem quartic_independence (q d p z : ℝ)
    (h : ∀ x, q*N x^2 + angular d p z 0 x = 0) :
    q = 0 ∧ d = 0 ∧ p = 0 ∧ z = 0 :=
  quartic_independence_of_table (probe_table 1) q d p z h

end MAAT''')
