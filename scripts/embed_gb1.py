"""Supply explicit ToUnicode for the Fandol CID fonts in *our* XeTeX PDFs.

Use the Adobe mapping shipped with TeX Live (adobemapping), with its
license header intact. Never infer a mapping from a font name alone.
Run from the repository root after compiling the two Chinese documents.
"""
import hashlib
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import pymupdf as pdf

if not __debug__:
    raise SystemExit("Run without optimization")


def render(doc):
    return [hashlib.sha256(p.get_pixmap(dpi=180, colorspace=pdf.csGRAY,
                                       annots=True).samples).hexdigest() for p in doc]


def attach(file, cmap):
    print(file, 'input SHA-256', hashlib.sha256(file.read_bytes()).hexdigest())
    with pdf.open(file) as doc:
        refs = {f[0]: f for p in doc for f in p.get_fonts() if 'Fandol' in f[3]}
        assert refs
        missing = []
        for n, f in refs.items():
            assert f[2] == 'Type0' and f[5] == 'Identity-H', f
            m = re.fullmatch(r'\[\s*(\d+) 0 R\s*\]', doc.xref_get_key(n, 'DescendantFonts')[1])
            assert m, f
            cid = int(m[1])
            for key, value in (('Registry','Adobe'), ('Ordering','GB1'), ('Supplement','5')):
                assert doc.xref_get_key(cid, 'CIDSystemInfo/' + key)[1] == value, (f, key)
            kind, value = doc.xref_get_key(n, 'ToUnicode')
            if kind == 'null':
                missing.append(n)
            else:
                assert kind == 'xref'
                raw = doc.xref_stream(int(value.split()[0]))
                assert raw, ('empty ToUnicode', f)
                print(f[3], 'existing explicit map SHA-256',hashlib.sha256(raw).hexdigest())
        if not missing:
            print(file, 'already mapped')
            return
        before = render(doc)
        ref = doc.get_new_xref()
        doc.update_object(ref, '<< >>')
        doc.update_stream(ref, cmap, compress=True)
        for n in missing:
            doc.xref_set_key(n, 'ToUnicode', f'{ref} 0 R')
        with TemporaryDirectory(dir=file.parent) as base:
            new = Path(base)/file.name
            doc.save(new, no_new_id=True)
            with pdf.open(new) as out:
                assert out.metadata == doc.metadata and out.get_toc() == doc.get_toc()
                assert render(out) == before, 'visible change'
                assert out.xref_stream(ref) == cmap
                for n in missing:
                    assert out.xref_get_key(n,'ToUnicode') == ('xref', f'{ref} 0 R')
                for old, updated in zip(doc, out):
                    assert old.read_contents() == updated.read_contents()
                    assert old.get_links() == updated.get_links()
            new.replace(file)
        print(file, 'output SHA-256', hashlib.sha256(file.read_bytes()).hexdigest())
        print(file, len(missing), 'Fandol fonts, identical page streams, links and 180 dpi pixels on',
              len(before), 'pages, combined page digest',
              hashlib.sha256(''.join(before).encode()).hexdigest())


if __name__ == '__main__':
    name = subprocess.check_output(['kpsewhich','--format=cmap','Adobe-GB1-UCS2'], text=True).strip()
    cmap = Path(name).read_bytes()
    assert b'/CMapName /Adobe-GB1-UCS2' in cmap and b'/Supplement 5' in cmap
    print('Adobe-GB1-UCS2', hashlib.sha256(cmap).hexdigest())
    for part in ('main', 'supplement'):
        attach(Path('paper/zh') / (part + '.pdf'), cmap)
