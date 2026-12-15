"""Portable synthetic-run evidence, with offline integrity and scoring replay.

Never copies environment files, binaries, caches or credential databases.
The inventory binds bytes; it is not a provider signature or a spend audit.
"""
import base64
import hashlib
import json
from pathlib import Path
import shutil
import os
from prepare import canonical, sha, regular_bytes, atomic_write, judge_hashes
from audit_accounting import audit
from score import extraction_ok, grade, exact_mcnemar
from reporting import aggregate


def controlled_read(root, name):
    root, relative = Path(root), Path(name)
    if root.is_symlink() or root.is_junction() or not root.is_dir():
        raise ValueError('indirect evidence root')
    if relative.is_absolute() or '..' in relative.parts or ':' in name or chr(92) in name:
        raise ValueError('unsafe evidence member')
    current = root
    for part in relative.parts[:-1]:
        current = current/part
        if current.is_symlink() or current.is_junction() or not current.is_dir():
            raise ValueError('indirect evidence directory')
    return regular_bytes(root/relative)


def members(root):
    result = []
    def fail(error):
        raise error
    for current, directories, files in os.walk(root, onerror=fail, followlinks=False):
        for name in directories:
            p = Path(current)/name
            if p.is_symlink() or p.is_junction():
                raise ValueError('indirect retained directory')
        result.extend((Path(current)/name).relative_to(root).as_posix() for name in files)
    if len({n.lower() for n in result}) != len(result):
        raise ValueError('case-colliding members')
    return sorted(result)


def pack(source, destination, verifier=None):
    source, destination = Path(source), Path(destination)
    destination.mkdir(parents=True, exist_ok=False)
    names = ['tasks.jsonl', 'prompts.jsonl', 'manifest.json', 'manifest.sha256',
             'results.json', 'results.frozen.json', 'scores.jsonl',
             'source.snapshot.json', 'build.provenance.json', 'accounting-states.jsonl', 'calibration.json', 'parents.jsonl', 'parent-manifest.json', 'admission.json', 'strict-sequence.json']
    manifest = json.loads(controlled_read(source, 'manifest.json'))
    names += [f'pricing-{i}.json' for i in range(manifest['budget']['max_shards'])]
    selected = [source/name for name in names if (source/name).is_file()]
    selected += list((source/'implementation-used').iterdir())
    for p in selected:
        if p.is_symlink():
            raise ValueError('symlink refused')
        dst = destination/p.relative_to(source)
        dst.parent.mkdir(parents=True, exist_ok=True)
        atomic_write(dst, controlled_read(source, p.relative_to(source).as_posix()))
    records, wires = [], []
    for p in sorted((source/'replies').glob('*.json')):
        record = json.loads(controlled_read(source, 'replies/'+p.name))
        action = p.stem
        wire = source/f"accounting-{record['shard']}.sqlite3.replies"/(sha(action.encode())+'.wire')
        records.append(controlled_read(source, 'replies/'+p.name).rstrip(b'\r\n')+b'\n')
        wires.append(canonical(dict(action=action, bytes_base64=base64.b64encode(controlled_read(source, wire.relative_to(source).as_posix())).decode()))+b'\n')
    (destination/'replies.jsonl').write_bytes(b''.join(records))
    (destination/'wires.jsonl').write_bytes(b''.join(wires))
    inventory = {name: sha(controlled_read(destination, name)) for name in members(destination)}
    (destination/'inventory.json').write_bytes(canonical(inventory)+b'\n')
    return (verifier or verify)(destination)


def verify(root, expected_manifest=None):
    if not __debug__:
        raise RuntimeError("verification requires Python assertions enabled")
    root = Path(root)
    inventory_body = controlled_read(root, 'inventory.json')
    inventory = json.loads(inventory_body)
    if canonical(inventory)+b'\n' != inventory_body or members(root) != sorted(list(inventory)+['inventory.json']):
        raise ValueError('noncanonical inventory or unlisted member')
    for name, digest in inventory.items():
        p = root/name
        if p.resolve().is_relative_to(root.resolve()) is False or p.is_symlink() or sha(controlled_read(root, name)) != digest:
            raise ValueError('inventory mismatch: '+name)
    manifest_bytes = controlled_read(root, 'manifest.json')
    assert sha(manifest_bytes) == controlled_read(root, 'manifest.sha256').decode().strip()
    if expected_manifest and sha(manifest_bytes) != expected_manifest:
        raise ValueError('untrusted manifest digest')
    manifest = json.loads(manifest_bytes)
    assert manifest['protocol']=='procurement-format-v6' and manifest['n']==60 and manifest['samples']==3 and manifest['arms']==['A','B','C']
    assert manifest['budget']['max_shards']==9 and manifest['budget']['shard_estimated_microusd']==50000
    assert manifest['legacy_binary_sha256']=='8a452221d98e5fcd73ccfa6c343b722d544e9127a1e5a1da6d07dd48faa90f35'
    assert manifest['legacy_manifest_sha256']=='e28ab57d6e8df4b5348d2bd2bcea7bb112b3c92857ad38012082009867eb4d90'
    for name, digest in manifest['files'].items():
        assert sha(controlled_read(root, name)) == digest, name
    for name, digest in manifest['implementation'].items():
        assert sha(controlled_read(root,'implementation-used/'+name))==digest, name
    assert judge_hashes(controlled_read(root,'implementation-used/score.py'))==manifest['independent_judge_sha256']
    for name, source in json.loads(controlled_read(root,'source.snapshot.json')).items():
        assert not Path(name).is_absolute() and '..' not in Path(name).parts
        assert sha(base64.b64decode(source['bytes_base64'],validate=True))==source['sha256']
    sources=json.loads(controlled_read(root,'source.snapshot.json'))
    assert sources['omega_engine/crates_rs/omega_prompt_workbench/src/check.rs']['sha256']==manifest['checker_v5_source_sha256']
    tasks = {t['id']: t for t in map(json.loads, controlled_read(root,'tasks.jsonl').decode().splitlines())}
    prompts = {t['id']: t for t in map(json.loads, controlled_read(root,'prompts.jsonl').decode().splitlines())}
    for p in prompts.values():
        assert p['B']==p['legacy_run']['prompts'] and p['C']==p['run']['prompts']
        assert p['run']['task_id']==p['legacy_run']['task_id'] and p['run']['input_digest']==p['legacy_run']['input_digest']
        assert p['run']['family']==p['legacy_run']['family'] and p['run']['unresolved']==p['legacy_run']['unresolved']
    wires = {w['action']: base64.b64decode(w['bytes_base64'], validate=True) for w in map(json.loads, controlled_read(root,'wires.jsonl').decode().splitlines())}
    scores, seen = [], set()
    cost = 0
    policy = 'aligned'
    for record in map(json.loads, controlled_read(root,'replies.jsonl').decode().splitlines()):
        action = f"{record['id']}-{record['arm']}-{record['sample']}"
        assert action not in seen
        seen.add(action)
        assert sha(record['reply'].encode()) == record['reply_sha256']
        assert sha(wires[action]) == record['wire_sha256']
        wire = json.loads(wires[action])
        assert wire['choices'][0]['message']['content'] == record['reply']
        assert record['accounting_state']=='CompletedSettled'
        assert record['requested_model']==record['served_model']==manifest['model']
        assert record['provider']=='openrouter'
        prompt = prompts[record['id']][record['arm']]
        binding = dict(system=prompt['system'], user=prompt['user'], model=manifest['model'], temperature=manifest['temperature'], max_tokens=manifest['max_tokens'])
        assert sha(canonical(binding)) == record['request_sha256']
        task = tasks[record['id']]
        measured = grade(task, prompts[record['id']]['run'], record['reply'], )
        scores.append(dict(id=record['id'], slice=task['slice'], arm=record['arm'], sample=record['sample'], complete=True, extraction_ok=extraction_ok(task,prompts[record['id']]['run']), host_accepted=record.get('host_check',{}).get('all_host_checks_passed'), **measured))
        assert type(record['cost_usd']) in (int,float)
        cost += record['cost_usd']
    expected = {f'{i}-{a}-{s}' for i in tasks for a in manifest['arms'] for s in range(3)}
    assert seen==expected==set(wires)
    assert len(tasks)==60 and len(wires)==540
    assert len(controlled_read(root,'wires.jsonl').decode().splitlines())==540
    result = {}
    stored = json.loads(controlled_read(root,'results.json'))
    replayed=aggregate(list(tasks.values()),prompts,scores,manifest['arms'])
    for subset in ['id','ood','all']:
        assert replayed[subset]==stored[subset], subset
        result[subset]=replayed[subset]['correct_tasks']
    assert replayed['primary_format']==stored['primary_format']
    assert abs(cost-stored['cost_usd_reported']) < 1e-10
    ledger=audit(root)
    assert members(root)==sorted(list(inventory)+['inventory.json'])
    for name,digest in inventory.items():
        assert sha(controlled_read(root,name))==digest
    assert controlled_read(root,'inventory.json')==inventory_body
    return dict(manifest_sha256=sha(manifest_bytes),files=len(inventory),calls=len(seen),reported_cost_usd=cost,task_majorities=result,primary_format=replayed['primary_format'],accounting=ledger)


if __name__ == '__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('root',type=Path)
    p.add_argument('--pack-to',type=Path)
    p.add_argument('--expected-manifest')
    a=p.parse_args()
    print(json.dumps(pack(a.root,a.pack_to) if a.pack_to else verify(a.root,a.expected_manifest),indent=2))
