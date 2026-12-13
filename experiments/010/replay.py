"""Replay the group comparisons from stored GAP tables using Python 3.10+."""
import gzip
import hashlib
import io
from pathlib import Path
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory
from extended import orders

FILES = ['gap.log','q288.txt','q36.txt','affine.txt','boundary.log'] + [
    f'order{n}.txt' for n in orders()]
ARCHIVE = Path('tables.tar.xz')


def pack(folder):
    with tarfile.open(ARCHIVE,'w:xz',format=tarfile.USTAR_FORMAT) as tar:
        for name in FILES:
            body = (folder/name).read_bytes()
            if not name.endswith('.log'):
                assert all(c in b'0123456789 \n' for c in body)
            entry = tarfile.TarInfo(name)
            entry.size = len(body)
            tar.addfile(entry,io.BytesIO(body))


def replay(folder):
    with tarfile.open(ARCHIVE,'r:xz') as tar:
        assert tar.getnames()==FILES
        for entry in tar:
            assert entry.isfile() and entry.size<10_000_000
            (folder/entry.name).write_bytes(tar.extractfile(entry).read())
    for script in ('extended','coverage','mixed','boundary'):
        output = subprocess.check_output([sys.executable,script+'.py',str(folder)])
        if script=='boundary':
            assert (folder/'boundary.log').read_bytes()==Path('boundary.txt').read_bytes()
            assert Path('boundary.txt').read_bytes().endswith(output)
        else:
            assert output==Path(script+'.txt').read_bytes(),script
        print(script,'OK',flush=True)
    assert (folder/'pairs.txt').read_bytes()==Path('pairs.txt').read_bytes()
    # Generated permutations can differ if the search chooses a different
    # isomorphism. Verify the stored ones separately on the exported maps.
    from extended import read
    seen = []
    last = None
    with gzip.open('permutations.txt.gz','rt') as stream:
        for line in stream:
            n,i,j,*images = map(int,line.split())
            if last!=n:
                _,data = read(folder/f'order{n}.txt',n)
                last = n
            f = [k-1 for k in images]
            assert sorted(f)==list(range(n))
            for t in range(42):
                a,b = data[i].power(t),data[j].power(t)
                assert all(f[x]==b[y] for x,y in zip(a,f))
            seen.append(f'{n} {i} {j}')
    assert seen==Path('pairs.txt').read_text().splitlines()
    print(len(seen),'stored permutations OK')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    if len(sys.argv)==3 and sys.argv[1]=='--pack':
        pack(Path(sys.argv[2]))
    elif len(sys.argv)==1:
        for line in Path('SHA256SUMS').read_text().splitlines():
            digest,name = line.split()
            assert hashlib.sha256(Path(name).read_bytes()).hexdigest()==digest,name
        with TemporaryDirectory() as work:
            replay(Path(work))
    else:
        raise SystemExit('python3 replay.py [--pack DIRECTORY]')
