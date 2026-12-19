"""Build the actual TikZ sources with a 3pt margin. Emit a vector master and 600 dpi uncompressed grayscale TIFFs."""
import hashlib
from pathlib import Path
import re
import sys
from subprocess import run, check_output
from tempfile import TemporaryDirectory
from PIL import Image, ImageChops
import pymupdf as pdf

if not __debug__:
    raise SystemExit('Run without optimization')
out=Path(sys.argv[1]).resolve()
out.mkdir(parents=True,exist_ok=True)
source=Path('paper/main.tex').read_text()
pictures=re.findall(r'\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}', source, re.S)
assert len(pictures)==2
tex = source.split(r'\newtheorem')[0]+r"""
\usepackage[active,tightpage]{preview}
\PreviewEnvironment{tikzpicture}
\setlength\PreviewBorder{3pt}
\begin{document}
""" + '\n'.join(pictures) + '\n' + r'\end{document}' + '\n'
with TemporaryDirectory() as tmp:
    work=Path(tmp)
    (work/'pictures.tex').write_text(tex)
    run(['pdflatex','-halt-on-error','-interaction=nonstopmode','pictures.tex'],
        cwd=work,check=True,stdout=open(work/'run.log','w'))
    master=work/'pictures.pdf'
    assert len(pdf.open(master))==2
    assert all('yes' in s.split()[-5] for s in check_output(
        ['pdffonts',str(master)],text=True).splitlines()[2:])
    for ext in ('.tex','.pdf'):
        (out/('pictures'+ext)).write_bytes((work/('pictures'+ext)).read_bytes())
    for i in (1,2):
        base=work/f'Fig{i}'
        img=Path(f'submission/Fig{i}.tif')
        for opts in (['-tiff','-tiffcompression','none'], ['-png']):
            run(['pdftoppm','-f',str(i),'-l',str(i),'-singlefile','-r','600','-gray',
                 *opts,str(master),str(base)],check=True)
        ref=Image.open(base.with_suffix('.png'))
        if ref.mode=='RGB':
            channels=ref.split()
            assert all(not ImageChops.difference(channels[0],x).getbbox() for x in channels)
            ref=channels[0]
        assert ref.mode=='L'
        tif=Image.open(base.with_suffix('.tif'))
        for x in [tif,Image.open(img)]:
            assert x.mode=='L' and x.info['dpi']==(600,600) and x.tag_v2[259]==1
        assert tif.size==ref.size and not ImageChops.difference(tif,ref).getbbox()
        if '--refresh' in sys.argv:
            img.write_bytes(base.with_suffix('.tif').read_bytes())
        old=Image.open(img)
        print(img,'old/current pixels',old.size,tif.size,'sha256',hashlib.sha256(img.read_bytes()).hexdigest())
        assert tif.size==old.size
        err=sum(ImageChops.difference(tif,old).histogram()[1:])
        print('uncompressed L, 600 dpi, rendered TIFF vs PNG 0, submitted differing pixels',err)
        assert err==0
