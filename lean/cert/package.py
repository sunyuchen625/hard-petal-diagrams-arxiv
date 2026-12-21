"""Create the source-only review bundle from the checker's exact input list."""

from hashlib import sha256
from pathlib import Path
import runpy
import sys
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED


def package(out):
    here = Path(__file__).resolve().parent.parent
    x = runpy.run_path(str(here/'check-medjm.py'))
    a, b = x['inventory'](False)
    paths = x['input_list'](a | b, True, True)
    manifest = x['hashes'](paths).encode()
    data = {p.relative_to(here.parent).as_posix(): p.read_bytes() for p in paths}
    data['review-inputs.sha256'] = manifest
    data['README.md'] = (here.parent/'LEAN_CHECKS.md').read_bytes()
    if len(data) != len(paths)+2 or any('..' in Path(n).parts or Path(n).is_absolute() for n in data):
        raise ValueError('unsafe or duplicate member')
    root = 'medjm-lean/'
    with ZipFile(out, 'x') as z:
        for name, blob in sorted(data.items()):
            info = ZipInfo(root+name, (2026, 12, 20, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, blob, compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(out) as z:
        if z.testzip() or z.namelist() != [root+n for n in sorted(data)]:
            raise ValueError('invalid archive')
        if any(z.read(root+k) != v for k, v in data.items()) or x['hashes'](paths).encode() != manifest:
            raise ValueError('source changed during packaging')
    print(len(paths), 'verified inputs, plus manifest and README')
    print(sha256(manifest).hexdigest(), ' review-inputs.sha256')
    print(sha256(out.read_bytes()).hexdigest(), '', out.name)


if __name__ == '__main__':
    package(Path(sys.argv[1]))
