"""Make the paper's vector figure with Python and ReportLab.
The pdfLaTeX archive already includes this PDF. Run here to regenerate it.
"""
from pathlib import Path
from math import sqrt
import reportlab
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor as color
root=Path(reportlab.__file__).parent/"fonts"
for face,fn in (("V","Vera.ttf"),("VB","VeraBd.ttf"),("VI","VeraIt.ttf")):
    pdfmetrics.registerFont(TTFont(face, str(root/fn)))
W,H=440,171
paper=Path(__file__).with_name("frontiers.pdf")
c=Canvas(str(paper),pagesize=(W,H),invariant=True,initialFontName="V",initialFontSize=9)
c.setTitle("Two sharp trade-offs for three unit pairs")
c.setAuthor("")
ink="#243944"
grid="#D1DDE0"
grey="#415B65"
def text(x,y,t,sz=8,f="V",col=ink,align="left"):
    c.setFillColor(color(col))
    c.setFont(f,sz)
    getattr(c,{"left":"drawString","right":"drawRightString","center":"drawCentredString"}[align])(x,y,t)
def line(x,y,i,j,col=grid,weight=.47):
    c.setStrokeColor(color(col))
    c.setLineWidth(weight)
    c.line(x,y,i,j)
def ring(x,y,col,open=True):
    c.setFillColor(color("#FFFFFF" if open else col))
    c.setStrokeColor(color(col))
    c.setLineWidth(1.45)
    c.circle(x,y,2.85,stroke=1,fill=1)
def plot(x,lab,caption,formula,col,point,tag):
    X=lambda s:x+20+57*s
    Y=lambda r:19+48*r
    text(x+1,158,lab,9.5,"VB",col)
    text(x+197,158,caption,9,"V",ink,"right")
    for t in [0,1,2]:
        line(X(0),Y(t),X(3),Y(t))
        text(X(0)-6,Y(t)-3,str(t),8.4,col=grey,align="right")
    for t in [0,1,2,3]:
        line(X(t),Y(0),X(t),Y(2.35))
        text(X(t),Y(0)-13,str(t),8.4,col=grey,align="center")
    line(X(0),Y(0),X(3.1),Y(0),grey,.7)
    line(X(0),Y(0),X(0),Y(2.4),grey,.7)
    text(X(3)+11,Y(0)-3,"s",9.5,"VI")
    text(X(0)-3,Y(2.4)+6,"r",9.5,"VI")
    c.setLineCap(1)
    path=c.beginPath()
    path.moveTo(X(0),Y(formula(0)))
    for i in range(1,301):
        z=i/100
        path.lineTo(X(z),Y(formula(z)))
    c.setLineWidth(2)
    c.setStrokeColor(color(col))
    c.drawPath(path)
    ring(X(3),Y(1),col)
    ring(X(3),Y(0),col,False)
    a=point
    ring(X(a),Y(formula(a)),col,False)
    text(X(a)-2,Y(formula(a))+13,tag,8.5,"VB",col,"center")
plot(3,"Three allowed cuts","(0, s, r, r)",lambda s:sqrt(5-max(0,s-1)**2),"#006C6A",2,"(2, 2)")
plot(234,"Four allowed cuts","(s, r, r, r)",lambda s:sqrt(4-s*s/3),"#9D451D",sqrt(3),"s = r")
line(219,5,219,166,grid,.65)
c.showPage()
c.save()


W,H=440,204
paper=Path(__file__).with_name("fidelity.pdf")
c=Canvas(str(paper),pagesize=(W,H),invariant=True,initialFontName="V",initialFontSize=9)
c.setTitle("Limiting squared fidelity for nested cut families")
c.setAuthor("")
X=lambda r:32+(r-1.35)*226
Y=lambda f:27+135*f
def clip(z):return min(1,max(0,z))
curves=[
    ("1 cut",lambda r:clip(r-2),"#785588",[]),
    ("2 cuts",lambda r:clip(sqrt(r*r-1)-1),"#AB5319",[4,2]),
    ("3 cuts",lambda r:clip(r-2/r),"#006E69",[]),
    ("4 cuts",lambda r:clip(sqrt(max(0,r*r-2))),"#3265AC",[6,2,1,2])]
for v,t in [(0,"0"),(.25,"0.25"),(.5,"0.50"),(.75,"0.75"),(1,"1")]:
    line(X(1.35),Y(v),X(3.04),Y(v))
    text(X(1.35)-7,Y(v)-3,t,8.5,col=grey,align="right")
for r,t in [(sqrt(2),"1.41"),(sqrt(3),"1.73"),(2,"2"),(sqrt(5),"2.24"),(2.5,"2.5"),(3,"3")]:
    line(X(r),Y(0),X(r),Y(1),grey if t=="1.73" else grid,.65 if t=="1.73" else .47)
    text(X(r),Y(0)-14,t,8.5,"VB" if t=="1.73" else "V",ink if t=="1.73" else grey,"center")
text(X(3.04)+9,Y(0)-3,"r",9.8,"VI")
line(X(1.35),Y(0),X(3.04),Y(0),grey,.75)
line(X(1.35),Y(0),X(1.35),Y(1),grey,.75)
for i,(t,fn,col,dash) in enumerate(curves):
    c.setDash(dash)
    line(35+96*i,188,55+96*i,188,col,2)
    text(61+96*i,184.7,t,9,"VB",col)
    path=c.beginPath()
    pts=[(1.35+i*1.69/1600) for i in range(1601)]
    pts=sorted(pts+[sqrt(2),sqrt(3),2,sqrt(5),3])
    for k,z in enumerate(pts):
        (path.moveTo if k==0 else path.lineTo)(X(z),Y(fn(z)))
    c.setStrokeColor(color(col))
    c.setLineWidth(1.95)
    c.drawPath(path)
    c.setDash([])
for t,fn,col,_ in curves:
    ring(X(sqrt(3)),Y(fn(sqrt(3))),col,False)
c.showPage()
c.save()
