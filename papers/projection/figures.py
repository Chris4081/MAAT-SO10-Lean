"""Recreate the vector figures with Python 3.11, NumPy 2.4.6 and Matplotlib 3.10.6."""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import MaxNLocator
out = Path(__file__).parent/'figures'
out.mkdir(exist_ok=True)
ink, teal, clay, violet = '#193149', '#007770', '#be502b', '#64549b'
plt.rcParams.update({'font.size':9.2,'axes.spines.top':False,'axes.spines.right':False,
    'axes.labelcolor':ink,'axes.edgecolor':'#91a7af','text.color':ink,'xtick.color':ink,
    'ytick.color':ink,'lines.linewidth':2.0,'pdf.fonttype':42,'axes.axisbelow':True,
    'mathtext.fontset':'stix','axes.titlesize':10.2,'legend.fontsize':8.6,
    'legend.frameon':False,'axes.titleweight':'bold','axes.titlepad':9})
def panels(left, right):
    fig,ax=plt.subplots(1,2,figsize=(7.1,2.88))
    fig.subplots_adjust(left=.085,right=.97,bottom=.2,top=.855,wspace=.36)
    for a,title in zip(ax,(left,right)):
        a.set_title(title,loc='left')
        a.grid(True,color='#dde7eb',lw=.6)
        a.tick_params(length=2)
        a.yaxis.set_major_locator(MaxNLocator(5))
    return fig,*ax
def save(fig,key):
    fig.savefig(out/(key+'.pdf'),metadata={'CreationDate':None,'ModDate':None,
                'Creator':'ProjectionCompatibility','Title':key})
    plt.close(fig)
def profile(r,M=1):
    n=2*r
    t=np.linspace(0,np.arcsin(1/np.sqrt(n)),1201)
    A=M*2**r/(n-1)**((n-1)/2)
    Q=M*r**(-r)
    u=np.sin(t)**2
    q=A*np.sin(t)*np.cos(t)**(n-1)
    G=A*A*(1-u)**(n-2)*(1-n*u)**2
    assert np.isclose(q[-1],Q) and np.isclose(G[-1],0)
    return t,q,G,A,Q
f,a,b=panels('A   Normalized profile','B   Unequal pair strengths')
for r,c,style in [(1,ink,'-'),(2,teal,'--'),(3,clay,'-.'),(6,violet,':')]:
    t,q,G,A,Q=profile(r)
    a.plot(q/Q,G/A**2,style,color=c,label=f'$r={r}$')
a.set(xlabel=r'Level $q/Q$',ylabel=r'$\mathcal{G}_D(q)/A^2$',xlim=(0,1.01),ylim=(0,1.04))
a.legend(loc='lower left')
for M,c,style in [(2,ink,'-'),(1.5,teal,'--'),(1,clay,'-.')]:
    t,q,G,A,Q=profile(2,M)
    b.plot(q,G,style,color=c,label=f'$M={M}$')
b.set(xlabel='Level $q$',ylabel=r'$\mathcal{G}_D(q)$',ylim=(0,2.51),xlim=(0,.51))
b.legend(loc='upper right')
save(f,'profiles')
f,a,b=panels('A   Distance from a fixed level','B   Bounds from level zero')
t,q,G,A,Q=profile(2)
s=np.clip(q/Q,0,1)
s[-1]=1.
for v,c,style in [(0,ink,'-'),(.5,teal,'--'),(.9,clay,'-.')]:
    a.plot(s,abs(t-np.interp(v,s,t)),style,color=c,label=f'$q_1/Q={v:g}$')
a.legend(loc='upper left',ncol=1)
a.set(xlabel=r'Second level $q_2/Q$',ylabel='Distance (rad)',xlim=(0,1.01),ylim=(0,.56))
for y,l,c,style in [(t,'Exact',ink,'-'),(np.arcsin(s)*Q/A,'Angle',teal,'--'),
                     (np.arcsin(q/A),'Sine bound',clay,'-.'),(q/A,'Linear',violet,':')]:
    assert np.max(y-t)<1e-10
    b.plot(s,y,style,color=c,label=l)
b.legend(loc='upper left')
b.set(xlabel=r'Level $q/Q$',ylabel='Lower bound (rad)',xlim=(0,1.01),ylim=(0,.56))
save(f,'distances')
f,a,b=panels('A   The attaining two-plane','B   Level along the arc')
a.grid(False)
a.axis('off')
a.set_aspect('equal')
a.set(xlim=(-.12,1.30),ylim=(-.11,.75))
a.annotate('',(1.18,0),(0,0),arrowprops={'arrowstyle':'->','color':ink})
a.annotate('',(0,.68),(0,0),arrowprops={'arrowstyle':'->','color':ink})
a.text(1.19,-.02,'$X$',fontsize=12)
a.text(-.09,.66,'$Y$',fontsize=12)
a.plot(np.cos(t),np.sin(t),color=teal,lw=3)
b.plot(t,q/Q,color=teal)
for index,c,label in [(0,ink,'0'),(360,violet,'s'),(860,clay,'t'),(1200,ink,'*')]:
    v=t[index]
    x,y=np.cos(v),np.sin(v)
    a.plot([0,x],[0,y],lw=1,color=c)
    a.scatter([x],[y],c=c,s=22,zorder=3)
    a.text(x+.035,y+.01 if index else -.065,'$F('+ ('t_*' if label=='*' else label)+')$',color=c,fontsize=10)
    b.scatter([v],[s[index]],c=c,s=22,zorder=3)
    if index in (360,860):
        b.vlines(v,0,s[index],colors=c,linestyles='--',linewidth=1)
        b.text(v+.01,.06,'$'+label+'$',color=c,fontsize=12)
v=np.linspace(t[360],t[860],100)
a.plot(.51*np.cos(v),.51*np.sin(v),color=ink,lw=1)
a.text(.39,.106,'$t-s$',fontsize=9.6,rotation=15,ha='center',va='center')
b.set(xlabel='Arc parameter (rad)',ylabel=r'$p(F(t))/Q$',xlim=(-.01,.55),ylim=(-.018,1.05))
save(f,'arc')
