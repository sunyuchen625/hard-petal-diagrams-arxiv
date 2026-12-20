"""Audit both papers, both supplements and the two submission pages. Run from root."""
from collections import Counter, defaultdict
from pdfminer.pdfdevice import PDFDevice
from pdfminer.pdfpage import PDFPage
from pdfminer.pdfinterp import PDFResourceManager, PDFPageInterpreter
import hashlib
from importlib.metadata import version
from pathlib import Path
import re
import subprocess
import sys
import unicodedata
from pdfminer.high_level import extract_text
from pypdf import PdfReader
import pymupdf as pdf
from runpy import run_path

bookmarks=run_path(str(Path(__file__).with_name("bookmarks.py")))

if not __debug__:
    raise SystemExit("Run without optimization")
PAGES = {'paper/main': 20, 'paper/supplement': 20, 'paper/zh/main': 15,
         'paper/zh/supplement': 15, 'submission/initial-cover-letter': 1,
         'submission/title-page-and-declarations': 1}
TITLE = 'Obstructions to simplifying petal diagrams of knots'
AUTHORS = 'Yuchen Sun and Cheng Chen'
GB = '纽结花瓣图的化简障碍'
REPO = 'https://github.com/sunyuchen625/hard-petal-diagrams-arxiv'
ORCIDS = {'https://orcid.org/' + x for x in ['0009-0000-5839-061X', '0009-0006-0696-5948']}
VERN = 'https://arxiv.org/abs/2610.01596'
MAIL = 'mailto:yuchensun@stu.ouc.edu.cn'
MAIN_LINKS = ORCIDS | {MAIL, REPO, VERN, 'https://arxiv.org/abs/2612.09626',
                      'https://arxiv.org/abs/2310.09569', 'https://arxiv.org/abs/2605.25322v7',
                      'https://2018.permutationpatterns.com/docs/pp2018-program.pdf'}
FAIL = re.compile(r'Overfull|Underfull|Undefined control sequence|Reference .* undefined|'
                  r'Citation .* undefined|[Mm]ultiply[- ]defined|There were undefined references|'
                  r'Missing character|^!|[Ww]arning[: (]|LaTeX Error|Fatal error', re.M)


def run(*args):
    proc = subprocess.run(args, text=True, capture_output=True, check=True)
    if proc.stderr.strip():
        raise AssertionError((args, proc.stderr[:500]))
    return proc.stdout


def digest(b):
    return hashlib.sha256(b).hexdigest()


def normalize(s):
    return ''.join(unicodedata.normalize('NFKC', s).casefold().split())


def links(doc, reader, path):
    name = path.stem
    targets, uris = Counter(), set()
    for page, other in zip(doc, reader.pages):
        actual = page.get_links()
        expected = [a.get_object() for a in other.get('/Annots', [])
                    if a.get_object().get('/Subtype') == '/Link']
        assert len(actual) == len(expected)
        for item, annot in zip(actual, expected):
            assert page.rect.contains(item['from']) and not item['from'].is_empty, item
            act = annot['/A']
            if act['/S'] == '/URI':
                assert item['kind'] == pdf.LINK_URI and act['/URI'] == item['uri']
                uris.add(item['uri'])
            else:
                assert act['/S'] == '/GoTo' and act['/D'] in reader.named_destinations, act
                dest = reader.named_destinations[act['/D']]
                i = reader.get_destination_page_number(dest)
                assert 0 <= i < len(doc) and item['page'] == i, (i, item)
                assert item.get('nameddest', act['/D']) == act['/D']
                if 'to' in item:
                    assert item['to'] in (doc[i].rect + (-1, -1, 1, 1)), item
                targets[act['/D']] += 1
    if name in ('main', 'supplement'):
        assert targets and doc.get_toc()
        bookmarks['check'](doc,reader,path.with_suffix('.tex'))
        if name=='main':
            first=normalize(doc[0].get_text())
            addr='中国海洋大学，中国青岛' if 'zh' in path.parts else 'Ocean University of China, Qingdao, China'
            assert normalize(addr) in first and MAIL.split(':')[1] in first
            first_uris={a.get('uri') for a in doc[0].get_links()}
            assert {MAIL} | ORCIDS <= first_uris and all(a.rsplit('/',1)[1] in ''.join(doc[0].get_text().split()) for a in ORCIDS)
        assert all(1 <= i <= len(doc) for level, title, i in doc.get_toc())
        assert uris == (MAIN_LINKS if name == 'main' else {VERN}), uris
    elif name == 'initial-cover-letter':
        assert uris == {'mailto:yuchensun@stu.ouc.edu.cn'}
    else:
        assert uris == ORCIDS | {REPO}
    print('links: destinations', len(reader.named_destinations), 'jumps', sum(targets.values()),
          'bookmarks', len(doc.get_toc()), 'uris', sorted(uris))
    print('jump frequencies', sorted(targets.items()))
    return targets


def glyphs(path):
    used = defaultdict(dict)
    class Audit(PDFDevice):
        def render_string(self, state, seq, *args):
            font=state.font
            name=font.fontname.split('+')[-1]
            if not name.startswith(('Fandol','CMEX','CMSY')):
                return
            for data in seq:
                if not isinstance(data,bytes):
                    continue
                for cid in font.decode(data):
                    value=font.to_unichr(cid)
                    assert value and all(c not in '?\ufffd' and unicodedata.category(c)
                                         not in ('Co','Cc','Cn','Cs') for c in value), (name,cid,value)
                    if cid in used[name]:
                        assert used[name][cid] == value
                    used[name][cid]=value
    manager=PDFResourceManager()
    parser=PDFPageInterpreter(manager,Audit(manager))
    with path.open('rb') as fp:
        for page in PDFPage.get_pages(fp):
            parser.process_page(page)
    cm={}
    for name,mapping in sorted(used.items()):
        table=' '.join(f'{cid:02X}:{mapping[cid]}' for cid in sorted(mapping))
        if name.startswith('Fandol'):
            print(name, len(mapping), 'used codes SHA-256',digest(table.encode()))
        else:
            print(name,table)
            cm[name]=mapping
    if path.stem in ('main','supplement'):
        assert cm['CMEX10'][0x58]=='∑'
        assert cm['CMSY10'][0x15]=='≥' and cm['CMSY10'][0x62]=='⌊'
        if path.stem=='main':
            assert cm['CMEX10'][0x2e]=='/' and cm['CMSY10'][7]=='∓'
            assert cm['CMSY10'][0x12]=='⊆'
            assert cm['CMEX10'][0x14]=='[' and cm['CMEX10'][0x15]==']'
            assert cm['CMSY10'][0x31]=='∞'
            assert cm['CMSY9'][0x37]=='|' and cm['CMSY9'][0x21]=='→'
        else:
            assert cm['CMEX10'][0x52]==cm['CMEX10'][0x5a]=='∫'
            assert cm['CMSY10'][0x0e]=='∘'
            assert cm['CMSY10'][0x36]=='\u0338'
    if 'zh' in path.parts:
        assert sum(name.startswith('Fandol') for name in used) == 3
    return cm


def check(path, count):
    zh = 'zh' in path.parts
    name = path.stem
    data = path.read_bytes()
    print('\n', path, digest(data))
    if '--pdf-only' not in sys.argv:
        bad = FAIL.findall(path.with_suffix('.log').read_text(errors='replace'))
        assert not bad, (name, bad)
        if name in ('main','supplement'):
            blg=path.with_suffix('.blg').read_text(errors='replace')
            assert 'This is BibTeX' in blg and not re.search(
                r'(?i)Warning--|error message|couldn.t open|undefined|repeated entry',blg), blg[-1000:]
    info = run('pdfinfo', str(path))
    print(info.rstrip())
    assert re.search(rf'^Pages:\s+{count}$', info, re.M)
    fonts = run('pdffonts', str(path))
    print(fonts.rstrip())
    fontlist = fonts.splitlines()[2:]
    assert fontlist and 'Type 3' not in fonts
    for row in fontlist:
        emb, sub, uni, obj, gen = row.split()[-5:]
        assert emb == uni == 'yes', row
    if name in ('main', 'supplement'):
        for f in ('CMEX10', 'CMSY10'):
            assert f in fonts, f
    reader = PdfReader(path)
    doc = pdf.open(path)
    assert len(doc) == len(reader.pages) == count
    assert doc.metadata['author'] == reader.metadata.author == AUTHORS
    assert doc.metadata['title'] == reader.metadata.title
    assert (GB if zh else TITLE) in reader.metadata.title
    targets = links(doc, reader, path)
    cm = glyphs(path)
    texts = [('Poppler', run('pdftotext', '-enc', 'UTF-8', str(path), '-')),
             ('PyMuPDF', ''.join(p.get_text() for p in doc)),
             ('pdfminer.six', extract_text(path)),
             ('pypdf', ''.join(p.extract_text() for p in reader.pages))]
    doc.close()
    for engine, txt in texts:
        bad = {c for c in txt if c == '\ufffd' or
               (unicodedata.category(c) in ('Co', 'Cc', 'Cn', 'Cs') and not c.isspace())}
        assert not bad and '??' not in txt and '(cid:' not in txt, (path, engine, bad)
        assert normalize(GB if zh else TITLE) in normalize(txt)
        for term in ('Yuchen Sun', 'Cheng Chen'):
            assert normalize(term) in normalize(txt)
        symbols = {'main':'≥≤⊆∓⌊⌋∑∏⨁∩→[]∞', 'supplement':'≥≤⌊⌋⌈⌉∑∏∫⋂∩→∘'}.get(name, '')
        assert all(c in txt for c in symbols), (engine, set(symbols) - set(txt))
        if name=='supplement':
            assert txt.count('∘')==1 and '◦' not in txt, (engine, name)
        if zh:
            for phrase in ('花瓣', '化简', '纽结', '参考文献'):
                assert phrase in normalize(txt), (engine, phrase)
        if name in ('main','supplement'):
            for mail in ('yuchensun@stu.ouc.edu.cn', 'chencheng5999@stu.ouc.edu.cn'):
                assert mail in normalize(txt), (engine, mail)
        print(engine, len(txt), digest(txt.encode()), symbols, 'clean', normalize(txt)[:48])
        for code in ('→', '\u0338', '≠', '↦'):
            i=txt.find(code)
            if i>=0:
                sample=txt[max(i-5,0):i+6]
                print(engine,'compound context',repr(sample),' '.join(f'U+{ord(c):04X}' for c in sample))
    return targets,cm


if __name__ == '__main__':
    print('check mode','PDF only' if '--pdf-only' in sys.argv else 'PDF and final TeX logs')
    print(subprocess.run(['pdftotext','-v'], capture_output=True, text=True,
                         check=True).stderr.splitlines()[0])
    for pkg in ('PyMuPDF','pdfminer.six','pypdf'):
        print(pkg, version(pkg))
    freq = {s:check(Path(s+'.pdf'), n) for s,n in PAGES.items()}
    for part in ('main','supplement'):
        assert freq['paper/'+part] == freq['paper/zh/'+part], part
    print('[OK] Six PDFs. All named jump counts and used CMEX/CMSY slots agree between editions.')
