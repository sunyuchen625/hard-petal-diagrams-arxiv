"""Corrupt both editions together. Every change must fail the data comparison."""
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import copyfile
import subprocess
import sys
root=Path(__file__).resolve().parents[2]
names=['lean/MedJM/ArrayInput.lean','lean/MedJM/RoundingRows.lean','lean/MedJM/PrintedData.lean','lean/MedJM/PrintedTables.lean','lean/MedJM/FrequencyStatement.lean','lean/HardPetalProofs/ShieldCertificates.lean','lean/HardPetalProofs/TriplePaths.lean','lean/cert/article.py']+['paper/'+d+f+'.tex' for f in ('main','supplement') for d in ('','zh/')]
with TemporaryDirectory() as tmp:
    for n in names:
        t=Path(tmp)/n
        t.parent.mkdir(exist_ok=True,parents=True)
        copyfile(root/n,t)
    def test():
        return subprocess.run([sys.executable,'-I','lean/cert/article.py'],cwd=tmp,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)

    if test().returncode:
        raise RuntimeError('positive control')
    trials=[
      ('S1 base height', 'supplement', 'X_{10,8,11}', 'X_{11,8,11}'),
      ('S1 deletion', 'supplement', 'D_{10}', 'D_{11}'),
      ('S1 cut', 'supplement','I^{+}_{3,6}', 'I^{+}_{4,6}'),
      ('S1 orientation','supplement','I^{-}_{3,7}', 'I^{+}_{3,7}'),
      ('Section 4 fixed block', 'main','I^{-}_{11,15}', 'I^{-}_{10,15}'),
      ('S1 exchange arc', 'supplement',r'\(C,D\)&',r'\(D\)&'),
      ('S2 empty range', 'supplement',r'$0\le i\le k-4$',r'$0\le i\le k-3$'),
      ('S2 residue','supplement',r'$(2k+14)\bmod N$',r'$(2k+13)\bmod N$'),
      ('S3 closing edge','supplement',r'$(2k+1-2i,(2k+7+2i)\bmod N)$',r'$(2k+1-2i,(2k+5+2i)\bmod N)$'),
      ('Table 1 offset','main',r'\(2k-2,\ 2(k-5-i)\)',r'\(2k-2,\ 2(k-4-i)\)'),
      ('S3 crossing column','supplement','(2k+2,3k+3,1)','(2k+2,3k+1,1)'),
      ('S3 crossing row','supplement','(6,29/4)','(6,27/4)'),
      ('S3 crossing role','supplement','BD_2&U&O&U&O&U','BD_2&U&O&U&O&O'),
      ('S3 grid columns','supplement','0,5,1,6,2,7,3,8,4','0,5,1,6,2,7,4,8,3'),
      ('S1 layer size','supplement','388{,}492','388{,}491'),
      ('S2 end sum','supplement','(28,0).','(28,1).'),
      ('S2 forced pair','supplement','(4,6)&6&(10,2)','(4,6)&6&(10,3)'),
      ('S3 upper row','supplement',r'4m+4,\ 0\le m<k-1',r'4m+4,\ 0\le m<k'),
      ('S3 vertex','supplement',r'(c_{n+j+1},8j+12)',r'(c_{n+j+1},8j+8)'),
      ('S3 fixed point','supplement',r'(X_i,u_i)',r'(X_i,b_i)'),
      ('block endpoint marks','main','10100101','10100100'),
      ('block end runs','main','(6,4),(4,4),(8,6),(6,4)','(6,4),(4,4),(8,4),(6,4)'),
      ('block positions','main','(2,0),(0,2,6),(14,14),(16,12)','(2,0),(0,2,6),(14,13),(16,12)'),
      ('join cancellation','main','10-12=6-8','10-12=6-9'),
      ('double marks','main',r'-\frac{e^{-2}}{2N^2}',r'-\frac{e^{-2}}{3N^2}'),
      ('exit weights','main',r'\(2,2,1,1\)',r'\(2,2,1,2\)'),
      ('group sizes','main',r'\(2,4,6\)',r'\(2,4,7\)'),
      ('incoming paths','main',r'(L+L^2)\mathbf1_H',r'L\mathbf1_H'),
      ('multiple exchanges','main',r'\setminus D_N)=6e^{-2}',r'\setminus D_N)=5e^{-2}'),
      ('S4 event label','supplement',r'\(R_N\)&\(D_N\)',r'\(D_N\)&\(R_N\)'),
      ('S4 number','supplement','41,876,858','41,876,859')]
    for n,f,x,y in trials:
        for d in ('','zh/'):
            p='paper/'+d+f+'.tex'
            s=(root/p).read_text()
            if x not in s:
                raise ValueError((n,p,x))
            (Path(tmp)/p).write_text(s.replace(x,y))
        res=test()
        if res.returncode==0 or 'ValueError:' not in res.stdout:
            raise ValueError((n,res.stdout[-500:]))
        print('rejected',n,res.stdout.splitlines()[-1].removeprefix('ValueError: '))
        for d in ('','zh/'):
            p='paper/'+d+f+'.tex'
            copyfile(root/p,Path(tmp)/p)

    if test().returncode:
        raise RuntimeError('positive control')
    print('Passed in isolated copies',len(trials))
