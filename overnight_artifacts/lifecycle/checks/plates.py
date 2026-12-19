"""Crop the two editions at their actual captions and rules. Never change the PDFs."""
from pathlib import Path
import re
import sys
from PIL import Image, ImageOps
import pymupdf as pdf

out = Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=True)
for lang, directory in (('en', Path('paper')), ('zh', Path('paper/zh'))):
    keys = set()
    for filename in ('main', 'supplement'):
        for page in pdf.open(directory / f'{filename}.pdf'):
            art = page.get_drawings()
            for x0, top, x1, bot, block, *_ in page.get_text('blocks'):
                match = re.match(r'^(Figure |Table |图\s*|表\s*)(S?[1-4])\.', block)
                if not match:
                    continue
                figure = match[1].strip() in ('Figure', '图')
                key = ('fig' if figure else 'tab') + match[2]
                assert key not in keys
                keys.add(key)
                if figure:
                    ends = [item['rect'].y1 for item in art
                            if item['rect'].height > 40 and item['rect'].y1 < top]
                    assert ends
                    shape_height = 140 if key=='fig1' else 244
                    bottom, top = bot+5, top-shape_height
                else:
                    rules = sorted(item['rect'].y1 for item in art
                                   if item['rect'].width > 80 and item['rect'].height < 1.5
                                   and item['rect'].y1 >= bot-2)
                    last = 3 if key == 'tab1' else 2
                    assert len(rules) > last
                    top, bottom = top-3, rules[last]+4
                clip = pdf.Rect(75,top,page.rect.width-75,bottom)
                pix = page.get_pixmap(dpi=300, colorspace=pdf.csGRAY, clip=clip)
                name = f'{lang}-{key}'
                pix.save(str(out / (name+'.png')))
                print(name,filename,page.number+1,clip,pix.width,pix.height)
                if figure and lang == 'en':
                    anchor = max(ends)
                    if key == 'fig2':
                        xp = min(t['rect'].x0 for t in art if t['rect'].height>95 and t['rect'].y1<top+shape_height)
                        region = pdf.Rect(xp+51,anchor-121,xp+157,anchor-56)
                        for other,clip in [('b',pdf.Rect(xp+210,anchor-70,xp+248,anchor-34)),
                                           ('a',pdf.Rect(xp+22,anchor-62,xp+84,anchor-24))]:
                            page.get_pixmap(dpi=2400, colorspace=pdf.csGRAY, clip=clip).save(str(out/(name+'-'+other+'.png')))
                    else:
                        region = pdf.Rect(169,anchor-131,266,anchor-66)
                    page.get_pixmap(dpi=1200, colorspace=pdf.csGRAY, clip=region).save(str(out/(name+'-detail.png')))
    expected={'fig1','fig2','tab1','tabS1','tabS2','tabS3'}
    if '--baseline' not in sys.argv:
        expected.add('tabS4')
    assert keys == expected,keys
for i in (1,2):
    im = Image.open(f'submission/Fig{i}.tif')
    assert im.mode=='L' and im.tag_v2[259]==1 and im.info['dpi']==(600,600)
    im.save(out/f'Fig{i}-tiff.png',dpi=(600,600))
    print('TIFF',i,im.size,im.info.get('dpi'),im.mode,im.tag_v2[259])
