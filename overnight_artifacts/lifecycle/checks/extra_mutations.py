"""Check coverage of the 29 additional modules with isolated negative controls.

Only called by extra_proofs.py. Lean source files and oleans in the real
project and in the positive build are never overwritten.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import subprocess as sp

if not __debug__:
    raise SystemExit('Assertions required')


def replace_once(body, before, after):
    assert body.count(before)==1, before
    return body.replace(before,after)


def rejection(here, env, src, pattern, report):
    dest=here/(src.stem+'.olean')
    assert not dest.exists()
    result=sp.run(['lean','-j1','-o',str(dest),src.name],cwd=here,env=env,
                  stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    print(result.stdout, file=report)
    assert result.returncode==1 and not dest.exists(),(src,result.returncode)
    assert 'error:' in result.stdout and re.search(pattern,result.stdout),result.stdout[:1000]
    assert not re.search(r'unknown module|unknown identifier|object file|unexpected token|'
                         r'invalid import|not found in the search path|timeout|maximum recursion|'
                         r'out of memory|stack overflow',result.stdout,re.I),result.stdout[:1000]
    return result.stdout


def run(api,work,env,out,base,target):
    spec=Path(__file__).with_name('extra_contracts.lean.in').read_bytes()
    reference=work/'Contracts.lean'
    reference.write_bytes(spec)
    check=api['check_imports']
    compile_file=api['compile_file']
    checked=api['sources']()
    lines=target.read_text().splitlines()
    check(lines,base)
    compile_file(reference,work,env,out/'contracts-before.log')
    (out/'Contracts.lean').write_bytes(spec)
    # Source names and import counts alone miss spurious hypotheses.
    # Each mutated result below must still compile and have the same
    # standard axiom boundary. Both independent checks must then fail.
    weaken=[
        ('Contracted','theorem14_fixed','(safe : Safe p)\n    (bound',
         '(safe : Safe p) (_extra : Rigid p)\n    (bound'),
        ('FiniteTheorem','theorem51_finite','(hm : 2≤m) :','(hm : 2≤m) (_extra : m≠2) :')]
    broken=[
        ('Contracted','exchanges','Counts w p 1 2','Counts w p 1 1',r'type mismatch|application type mismatch'),
        ('FiniteTheorem','loss','L≤3/8*','L≤3/80*',r'type mismatch|application type mismatch'),
        ('Peel','boundary','[N+3,0] ++ raised 2 C ++ [1,N+2]))','[N+3,0] ++ raised 2 C ++ [N+2,1]))',
         r'type mismatch|unsolved goals|rewrite.*failed'),
        ('EvenSide','interval','2*t+5,Ico (2*t+5) (2*m+5)','2*t+5,Ico (2*t+4) (2*m+5)',
         r'omega could not prove|omega.*failed')]
    with (out/'rejection.log').open('w') as report:
        assert len(weaken)==2 and len(broken)==4
        for mod,key,before,after in weaken:
            with TemporaryDirectory(prefix='knot-hypothesis-') as folder:
                temp=Path(folder).resolve()
                local=dict(env,LEAN_PATH=f'{temp}:'+env['LEAN_PATH'])
                src=temp/checked[mod].name
                src.write_text(replace_once(checked[mod].read_text(),before,after))
                print('HYPOTHESIS',mod,key,flush=True,file=report)
                print(compile_file(src,temp,local),file=report)
                probe=temp/'Contracts.lean'
                probe.write_bytes(spec)
                rejected=rejection(temp,local,probe,r'(?i)type mismatch',report)
                call=[i for i,s in enumerate(spec.decode().splitlines(),1) if key in s]
                assert len(call)==1 and key in rejected
                assert re.findall(r'Contracts\.lean:(\d+):\d+: error:',rejected)==[str(call[0])]
                assert ('Rigid p' if mod=='Contracted' else 'm ≠ 2') in rejected
                evidence=temp/'inventory'
                evidence.mkdir()
                try:
                    api['record'](temp,local,evidence)
                except AssertionError as exc:
                    assert str(exc)=='Additional theorem or definition changed',exc
                else:
                    raise AssertionError(('unrecognized new hypothesis',mod))
                def theorem_row(p):
                    found=[line for line in p.read_text().splitlines() if
                           line.startswith('TYPE\t') and line.split('\t')[1].endswith('.'+key)]
                    assert len(found)==1
                    return found[0]
                old=theorem_row(api['manifest'])
                new=theorem_row(evidence/'declarations.tsv')
                assert old!=new
                print(old,new,sep='\n',file=report)
                print('[REJECTED]',key,'added premise. Contract and declaration checks.',flush=True)
        for mod,key,before,after,pattern in broken:
            with TemporaryDirectory(prefix='knot-proof-') as folder:
                temp=Path(folder).resolve()
                local=dict(env,LEAN_PATH=f'{temp}:'+env['LEAN_PATH'])
                src=temp/checked[mod].name
                src.write_text(replace_once(checked[mod].read_text(),before,after))
                print('PROOF',mod,key,flush=True,file=report)
                rejection(temp,local,src,'(?i)'+pattern,report)
                print('[REJECTED]',key,'Lean elaboration.',flush=True)
        for key,changed in [('drop',lines[:-1]),('substitute',lines[:-1]+['import Std']),
                            ('duplicate',lines[:-1]+lines[-2:-1]),('order',lines[:-2]+lines[-2:][::-1])]:
            try:
                check(changed,base)
            except AssertionError:
                print('[REJECTED]',key,'import manifest.',flush=True)
            else:
                raise AssertionError(key)
    assert reference.read_bytes()==spec
    check(target.read_text().splitlines(),base)
    compile_file(reference,work,env,out/'contracts-after.log')
    print('[OK] Contract calls before and after 2 premise, 4 proof and 4 import controls.')
