"""Check normalized bibliographic fields from the recorded Crossref and DataCite snapshot.
With --raw DIR, repeat from downloaded JSON responses. With --download DIR, also
download missing records to DIR. Use --write with --raw DIR to update the snapshot.
A registration entry checks metadata, not the scope or proof of a cited result.
"""
import argparse
import hashlib
import html
import json
from pathlib import Path
import re
from subprocess import check_output

if not __debug__:
    raise SystemExit("Assertions required")
here=Path(__file__).resolve().parent
snapshot=here/'registry.json'
args=argparse.ArgumentParser()
source=args.add_mutually_exclusive_group()
source.add_argument('--raw',type=Path)
source.add_argument('--download',type=Path)
args.add_argument('--write',action='store_true')
opts=args.parse_args()
if opts.write and not opts.raw:
    args.error('--write requires a saved --raw directory')
raw=opts.raw or opts.download
if opts.download:
    raw.mkdir(exist_ok=True,parents=True)

def plain(s):
    return html.unescape(s).replace(r'{\"u}','ü').replace(r'{\l}','ł').replace(
        r'\&','&').replace('{','').replace('}','').replace('--','-').strip().casefold()

def record(k,d):
    datacite=d.startswith(('10.48550/','10.5281/'))
    url=('https://api.datacite.org/dois/' if datacite else 'https://api.crossref.org/works/')+d
    p=raw/(k+'.json')
    if opts.download and not p.exists():
        data=check_output(['curl','--max-time','40','--retry','2','-fsSL',url])
        json.loads(data)
        p.write_bytes(data)
    body=p.read_bytes()
    q=json.loads(body)
    if datacite:
        a=q['data']['attributes']
        row=dict(doi=a['doi'],title=a['titles'][0]['title'],authors=[v['name'] for v in a['creators']],
            year=a['publicationYear'],state=a['state'],registered=a['registered'],url=a['url'])
    else:
        a=q['message']
        row=dict(doi=a['DOI'],title=a['title'][0],
            authors=[v['family']+', '+v['given'] for v in a['author']],
            year=a['published']['date-parts'][0][0],volume=a.get('volume'),issue=a.get('issue'),
            pages=a.get('page') or a['article-number'],container=html.unescape(a['container-title'][0]))
    row.update(source=url,raw_sha256=hashlib.sha256(body).hexdigest())
    return row

rows={} if raw else json.loads(snapshot.read_text())
bib=Path('paper/references.bib').read_text()
entries=re.findall(r'(?ms)^@\w+\{([^,\n]+),(.+?)\n\}',bib)
added={'Nie2023':'10.48550/arXiv.2310.09569','Ozawa2026':'10.48550/arXiv.2605.25322'}
assert set(added)<={k for k,_ in entries} and len({k for k,_ in entries}-set(added))==16
assert len(entries)==len(set(k for k,_ in entries))==18
for k,b in entries:
    fields=dict(re.findall(r'(?m)^\s+(\w+)\s*=\s*\{(.*)\},?\s*$',b))
    if 'doi' not in fields:
        assert k=='EvenZohar2018Permutations'
        assert fields['pages']=='75--81' and fields['year']=='2018'
        assert fields['author']=='Even-Zohar, Chaim' and fields['title']=='Knots and permutations'
        assert 'https://2018.permutationpatterns.com/docs/pp2018-program.pdf' in fields['booktitle']
        print(k,'program checked separately, pp. 75-81')
        continue
    doi=fields['doi']
    if k in added:
        assert doi==added[k]
    if raw:
        rows[k]=record(k,doi)
    row=rows[k]
    assert row['doi'].casefold()==doi.casefold() and row['source'].endswith(doi)
    assert row['year']==int(fields['year'])
    assert plain(row['title'])==plain(fields['title']),(row['title'],fields['title'])
    authors=[plain(a) for a in fields['author'].split(' and ')]
    actual=[plain(a) for a in row['authors']]
    if k=='Dynnikov2006Arc':
        assert authors==['dynnikov, ivan a.'] and actual==['dynnikov, i. a.']
    elif k=='HassLagarias2001':
        assert authors==['hass, joel','lagarias, jeffrey c.']
        assert actual==['hass, joel','lagarias, jeffrey']
    else:
        assert authors==actual,(k,authors,actual)
    if doi.startswith(('10.48550/','10.5281/')):
        assert row['state']=='findable'
        if k=='Tauraso2006Dinner':
            assert fields['volume']=='6' and fields['pages']=='A11' and fields['journal']=='Integers'
        else:
            assert row['url'] in fields['howpublished']
            if k=='Ozawa2026':
                # Theorem 11.11 has a different statement in v6.
                assert fields['howpublished']==(
                    r'\href{https://arxiv.org/abs/2605.25322v7}'
                    r'{arXiv:\allowbreak 2605.25322v7}'), 'Ozawa version'
            if k=='Nie2023':
                assert fields['howpublished']==(
                    r'\href{https://arxiv.org/abs/2310.09569}'
                    r'{arXiv:2310.09569}'), 'Nie link'
    else:
        assert plain(row['container'])==plain(fields.get('journal',fields.get('booktitle')))
        assert plain(row['pages'])==plain(fields['pages'])
        for name,field in [('volume','volume'),('issue','number')]:
            if field in fields or row[name] is not None:
                assert int(row[name])==int(fields[field])
    print(k,row['year'],doi,row.get('state','Crossref'))
assert set(rows)=={k for k,_ in entries}-{'EvenZohar2018Permutations'}
assert len(set(rows[k]['doi'].casefold() for k in rows if k not in added))==15
assert len(set(x['doi'].casefold() for x in rows.values()))==17
if opts.write:
    snapshot.write_text(json.dumps(rows,ensure_ascii=False,sort_keys=True,indent=2)+'\n')
print('[OK] 12 Crossref, 5 DataCite and 1 conference program. Name variants for Dynnikov and Lagarias.')
