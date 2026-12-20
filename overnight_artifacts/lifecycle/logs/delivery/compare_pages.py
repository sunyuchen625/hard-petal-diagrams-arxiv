from pathlib import Path
from hashlib import sha256
import sys
import pymupdf as pdf

if not __debug__:
    raise SystemExit("Assertions required.")

if len(sys.argv)!=5:
    raise SystemExit("Expected previous tree, previous Birkhäuser PDF, final tree and final Birkhäuser PDF.")

previous,before_birk,now,after_birk=map(Path,sys.argv[1:])
outputs=[
    ('paper/main.pdf',20),
    ('paper/supplement.pdf',20),
    ('paper/zh/main.pdf',15),
    ('paper/zh/supplement.pdf',15),
    ('submission/initial-cover-letter.pdf',1),
    ('submission/title-page-and-declarations.pdf',1),
    ('submission/ESM_1.pdf',20),
    ('overnight_artifacts/diff/diff_main.pdf',29),
    ('overnight_artifacts/diff/diff_supplement.pdf',21),
]
def image(p):
    pixmap=p.get_pixmap(dpi=300,colorspace=pdf.csRGB,alpha=False,annots=True)
    return pixmap.width,pixmap.height,sha256(pixmap.samples_mv).hexdigest()

def compare(left,right,number,offset=0):
    assert len(left)==number
    rows=[]
    for i in range(number):
        x,y=left[i],right[i+offset]
        assert x.rect==y.rect and x.rotation==y.rotation
        a=image(x)
        b=image(y)
        assert a==b,(left.name,right.name,i+1,a,b)
        rows.append(a)
        print('page',i+1,'to',i+1+offset,*a)
    print('same 300 dpi RGB, pages',number,'from',left.name,'to',right.name,
          'raster sequence',sha256(repr(rows).encode()).hexdigest())
    return number

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

total=0
for a,b,n in [(previous/p,now/p,n) for p,n in outputs]+[(before_birk,after_birk,20)]:
    with pdf.open(a) as left, pdf.open(b) as right:
        print('files',digest(a),digest(b),a,b)
        assert len(right)==n
        total+=compare(left,right,n)
assert total==162
print('[OK] 162 pages matched the independent build.')
for lang,base,n in [('en','paper',20),('zh','paper/zh',15)]:
    combined=now/'overnight_artifacts/lifecycle/visual'/(lang+'-combined.pdf')
    with pdf.open(combined) as right:
        assert len(right)==2*n
        for d,f in enumerate(('main','supplement')):
            with pdf.open(now/base/(f+'.pdf')) as left:
                total+=compare(left,right,n,n*d)
assert total==232
print('[OK] Another 70 matched pages inside both reading copies.')
