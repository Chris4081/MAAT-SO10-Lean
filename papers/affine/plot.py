"""Generate the vector figure with ReportLab. Run in this directory."""
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
import reportlab
fonts = Path(reportlab.__file__).parent / "fonts"
for face,file in [('Sans','Vera.ttf'), ('Bold','VeraBd.ttf')]:
    pdfmetrics.registerFont(TTFont(face, str(fonts / file)))
ink,teal,rust,grey,pale=map(HexColor,('#152F46','#006F6D','#AC451E','#425D70','#D6E2E8'))
c=canvas.Canvas("pairs.pdf",pagesize=(458,220),invariant=True,initialFontName="Sans",initialFontSize=9)
c.setTitle('Two branches of the signed pairing family')
def label(x,y,t,col=ink,size=9,anchor='left',face='Sans'):
    c.setFillColor(col)
    c.setFont(face,size)
    {'left':c.drawString,'right':c.drawRightString,'center':c.drawCentredString}[anchor](x,y,t)
def segment(x,y,x1,y1,col,w=0.6,dash=()):
    c.setLineWidth(w);c.setDash(dash);c.setStrokeColor(col);c.line(x,y,x1,y1)
def dot(x,y,col,r=3.0):
    c.setFillColor(col);c.setStrokeColorRGB(1,1,1);c.setDash();c.setLineWidth(.9);c.circle(x,y,r,stroke=1,fill=1)
def xx(x):return 42+(x-0.1)*399/.15
def yy(y):return 35+(y-.045)*148/.13
def value(s):
    d=1+9*s*s
    return (33*s**4+6*s*s+1)/(4*d*d), (37*s**4+8*s**3+4*s*s+1)/(6*d*d)
for x,t,col,dash in [(44,'Affine bound',ink,[5,3]),(172,'Positive sign',teal,()),(308,'Negative sign',rust,[2.5,1.8])]:
    segment(x,209,x+21,209,col,1.9,dash)
    label(x+26,205.8,t,col,9.3,'left','Bold')
label(16,183,'p',ink,10,'left','Bold')
label(23,180,'2',ink,7,'left','Bold')
for t,txt in ((.05,'0.05'),(1/12,'1/12'),(.125,'1/8'),(1/6,'1/6')):
    segment(42,yy(t),441,yy(t),pale)
    label(35,yy(t)-3.4,txt,grey,9.2,'right')
for t,txt in ((.1,'1/10'),(7/54,'7/54'),(.15,'0.15'),(.2,'0.20'),(.25,'1/4')):
    segment(xx(t),35,xx(t),183,grey if t==7/54 else pale,.65,[2,2] if t==7/54 else ())
    label(xx(t),21,txt,ink if t==7/54 else grey,9.2,'center','Bold' if t==7/54 else 'Sans')
segment(42,35,441,35,grey,.7)
segment(42,35,42,183,grey,.7)
label(240,3,'One-particle purity',ink,9.3,'center','Bold')
segment(xx(.1),yy(1/12),xx(.25),yy(1/6),ink,1.65,[5,3])
for sign,col,dash in [(1,teal,()),(-1,rust,[2.5,1.8])]:
    c.setStrokeColor(col);c.setDash(dash);c.setLineWidth(1.95)
    q=c.beginPath()
    for j in range(601):
        x,y=value(sign*(1-j/600))
        (q.lineTo if j else q.moveTo)(xx(x),yy(y))
    c.drawPath(q)
for x,y,col in [(.1,1/12,teal),(.1,17/300,rust),(.25,1/6,ink),(7/54,97/972,ink),(7/54,89/972,teal),(7/54,65/972,rust)]:
    dot(xx(x), yy(y),col,3.4)
label(xx(.102),yy(1/12)+11,'Yang',teal,9,'left','Bold')
label(xx(.249),yy(1/6)+7,'Slater',ink,9,'right','Bold')
label(xx(7/54)-4,yy(97/972)+6,'97/972',ink,8.5,'right')
label(xx(7/54)+15,yy(89/972)-7,'89/972',teal,8.5)
label(xx(7/54)+6,yy(65/972)-11,'65/972',rust,8.5)
c.showPage();c.save()
