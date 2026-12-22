"""Generate exact positive-polynomial certificates. No floating-point calculations."""
from params import *
from pathlib import Path
if not __debug__:raise ValueError('enable assertions')
def lean(v):
    return '(%d/%d)'%(v.numerator,v.denominator)
def write():
 out=['import ColumnCost','noncomputable section','namespace Columns','set_option maxHeartbeats 6000000']
 points=[[501162,499079],[345171,587248],[609361,533391]]
 for t in (0,1,2):
    for i,rec in enumerate(rows(t)[:3]):
        n='cert%d%d'%(t,i)
        out+=[f'theorem {n} : Valid '+ ' '.join(map(lean,rec))+' := by','  intro a ha hb','  unfold poly','  dsimp only']
        if i<2:
            h=lean(R(points[t][i],10**6))
            out+=['  have b := sub_nonneg.mpr hb',f'  have s := sq_nonneg (a-{h})',
                  '  linarith only [ha,b,mul_nonneg ha s,mul_nonneg b s,mul_nonneg (mul_nonneg ha b) s]']
        else:
            out+=['  have b := sub_nonneg.mpr hb','  linarith only [sq_nonneg (a^2),mul_nonneg (pow_nonneg ha 3) b,',
                  '    sq_nonneg (a*(1-a)),mul_nonneg ha (pow_nonneg b 3),sq_nonneg ((1-a)^2)]']
        out.append(f'#print axioms {n}')
 out+=['end Columns']
 Path(__file__).with_name('Certificates.lean').write_text('\n'.join(out)+'\n')
if __name__=='__main__':write()
