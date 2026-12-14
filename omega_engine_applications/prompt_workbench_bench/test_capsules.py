"""Distribution custody and standalone offline replay; never changes a capsule."""
import hashlib
import json
from pathlib import Path, PurePosixPath
import stat
import subprocess
import sys
import uuid
import zipfile


def unpack_checked(archive, destination):
    destination.mkdir(parents=True,exist_ok=False)
    with zipfile.ZipFile(archive) as z:
        names=z.namelist()
        assert len(names)==len(set(n.lower() for n in names))
        assert sum(i.file_size for i in z.infolist())<128*1024*1024
        for i in z.infolist():
            p=PurePosixPath(i.filename)
            assert not p.is_absolute() and '..' not in p.parts
            assert ':' not in i.filename and '\\' not in i.filename
            assert stat.S_IFMT(i.external_attr>>16)!=stat.S_IFLNK
            target=destination.joinpath(*p.parts)
            assert target.resolve().is_relative_to(destination.resolve())
        inventory=json.loads(z.read('inventory.json' if 'inventory.json' in names else 'custody-inventory.json'))
        inventory_name='inventory.json' if 'inventory.json' in names else 'custody-inventory.json'
        assert set(names)==set(inventory)|{inventory_name}
        assert all(hashlib.sha256(z.read(n)).hexdigest()==h for n,h in inventory.items())
        z.extractall(destination)


def test_complete_capsules_replay_from_zip_without_monorepo_imports():
    owner=Path(__file__).resolve().parent;root=owner/'evidence/v7'
    index=json.loads((root/'capsules.json').read_bytes())
    assert {e['name'] for e in index['capsules']}=={'label-pilot-0','label-corrected-pilot-0','margin-pilot-0','deadline-pilot-0','deadline-pilot-1','deadline-pilot-2','holdout-main','holdout-retry'}
    assert len(index['capsules'])==8
    scratch=owner/'test-scratch'/('standalone-v7-'+uuid.uuid4().hex)
    for entry in index['capsules']:
        archive=root/entry['archive']
        assert archive.resolve().is_relative_to(root.resolve())
        assert hashlib.sha256(archive.read_bytes()).hexdigest()==entry['archive_sha256']
        target=scratch/entry['name'];unpack_checked(archive,target)
        result=subprocess.run([sys.executable,'-B','-E',str(target/'implementation-used/hard_evidence.py'),'verify',str(target),'--expected-manifest',entry['manifest_sha256']],cwd=target,capture_output=True,text=True)
        assert result.returncode==0,result.stdout+'\n'+result.stderr
        assert json.loads(result.stdout)['calls']==entry['calls']


def test_partial_and_zero_call_archives_retain_exact_custody():
    root=Path(__file__).resolve().parent/'evidence/v7'
    scratch=Path(__file__).resolve().parent/'test-scratch'/('partial-v7-'+uuid.uuid4().hex)
    for folder in ['partial','preflight']:
        receipts=list((root/folder).glob('*.custody.json'))
        assert len(receipts)==(2 if folder=='partial' else 1)
        for receipt in receipts:
            record=json.loads(receipt.read_bytes());archive=receipt.with_name(receipt.name.replace('.custody.json','.zip'))
            assert hashlib.sha256(archive.read_bytes()).hexdigest()==record['archive_sha256']
            unpack_checked(archive,scratch/archive.stem)
