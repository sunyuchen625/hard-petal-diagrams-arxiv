"""Exact comparison. SHA-256 is only a portable description of each sorted file."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit('Assertions are required.')
expected=[
    (0,9,0,0), (0,9,1584,0), (0,9,1628,240786),
    (7,171,2002,252902), (14,1503,45375,388492),
]
alphabet={n:list(range(65,65+n)) for n in (7,9,11,13)}
expected_counts={(i,n):k for i,row in enumerate(expected)
                 for n,k in zip(alphabet,row,strict=True) if k}


def validate(record):
    assert len(record)>=10 and record[0] in b'01234', 'layer'
    assert record[1:3]==b' A' and record[-1:]==b'\n', 'header or terminator'
    n=len(record)-3
    assert n in alphabet and sorted(record[2:-1])==alphabet[n], 'permutation'
    return record[0]-48,n


def ordered(records):
    records.sort()
    counts=Counter()
    prev=b''
    for record in records:
        assert prev!=record, 'duplicate'
        prev=record
        counts[validate(record)]+=1
    assert counts==expected_counts, 'counts'
    return records


def identical(a,b):
    if a!=b:
        first=next(((i,p,q) for i,(p,q) in enumerate(zip(a,b)) if p!=q),None)
        raise AssertionError(('different sets',len(a),len(b),first))


def negative_tests(reference):
    good=reference[0]
    for name,data in [
        ('layer',[b'5'+good[1:]]),('header or terminator',[good[:-1]]),
        ('permutation',[good[:3]+b'A'+good[4:]]),('duplicate',[good,good]),
        ('counts',[good])
    ]:
        try:
            ordered(data)
        except AssertionError as exc:
            assert exc.args==(name,),exc
        else:
            raise AssertionError(('accepted invalid record',name))
    # Substitute a different, valid word in the first row without changing
    # a single count. This must fail only at the member-by-member comparison.
    swap=b'0 ABCDEFGHI\n'
    assert validate(swap)==validate(good) and swap not in reference
    edited=ordered([swap,*reference[1:]])
    try:
        identical(reference,edited)
    except AssertionError as exc:
        assert exc.args[0][0]=='different sets'
    else:
        raise AssertionError('silent equal-count substitution')
    print('Six rejection controls including a valid equal-count substitution passed')


def read(folder,name):
    with (folder/(name+'.records')).open('rb') as src:
        records=ordered(src.readlines())
    print(name,len(records),sha256(b''.join(records)).hexdigest())
    return records


if __name__=='__main__':
    folder=Path(sys.argv[1])
    baseline=read(folder,'cpp')
    negative_tests(baseline)
    for i in range(5):
        content=b''.join(row for row in baseline if row[0]==48+i)
        print('layer',i,content.count(b'\n'),sha256(content).hexdigest())
    identical(baseline,read(folder,'python'))
    identical(baseline,read(folder,'lean'))
    print('[OK] 934491 records, five layers, three exact sorted sequences agree.')
