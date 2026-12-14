"""Predeclared calibration -> fresh main -> optional matched retry sequence.

No resampling to hit a target. An incomplete/unknown outcome raises and stops.
Existing roots refuse reuse; use the shared runner's explicit reconciliation
path for an interrupted phase, never start a replacement paid sequence.
"""
import argparse
import json
from pathlib import Path
from hard_study import freeze, analyze, freeze_retry
from hard_evidence import verify
from evidence import pack
from run_arms import run
from prepare import canonical, atomic_write


def sequence(base, repository, binary, build_receipt, env_file):
    base=Path(base);summary=dict(protocol='procurement-hard-v7',phases=[],main_started=False,
        prior_session_reserve_usd='2.00',maximum_new_host_allowances_usd='2.40')
    index_path=base/'v7-sequence.json'
    if index_path.exists() or any((base/f'run-v7-pilot-{i}-primary').exists() for i in range(3)):
        raise ValueError('existing v7 sequence; refuse replacement calls')
    atomic_write(index_path,canonical(summary)+b'\n')
    def phase(name, mode, level, pilot=0, parent=None):
        root=base/f'run-v7-{name}-primary';mirror=base/f'run-v7-{name}-mirror'
        prepared=freeze_retry(parent,root,mirror,binary,repository,build_receipt) if parent else freeze(root,mirror,binary,repository,build_receipt,mode,level,pilot)
        print(json.dumps(dict(phase=name,prepared=prepared)),flush=True)
        run(root,mirror,binary,env_file)
        result=analyze(root)
        # Analysis products and every ledger were already byte verified; mirror
        # them before sealing both copies for independent offline replay.
        from prepare import write_both, regular_bytes
        for member in ['scores.jsonl','results.json','accounting-states.jsonl']:
            write_both(root,mirror,member,regular_bytes(root/member))
        sealed=base/f'sealed-evidence-v7-{name}'
        packed=pack(root,sealed,verifier=verify)
        summary['phases'].append(dict(name=name,manifest_sha256=packed['manifest_sha256'],root=str(root),mirror=str(mirror),sealed=str(sealed),results=result))
        atomic_write(index_path,canonical(summary)+b'\n')
        print(json.dumps(dict(phase=name,results=result)),flush=True)
        return root,result
    selected=None
    for level in range(3):
        _,result=phase(f'pilot-{level}','pilot',level,level)
        if result['calibration_qualified']:
            selected=level;break
    if selected is None:
        summary['stopping_reason']='No pilot met A 60-70% and B <=85%; no main or retry sent. Calibration failure is not an efficacy loss.'
    else:
        summary['main_started']=True;summary['selected_level']=selected
        atomic_write(index_path,canonical(summary)+b'\n')
        root,result=phase('main','main',selected)
        if result['sample_correct']['C']<180:
            # Native rejects and oracle errors are distinct; freeze_retry selects
            # only actual host rejection and never reads oracle errors to choose.
            from prepare import regular_bytes
            records=[json.loads(regular_bytes(p)) for p in (root/'replies').glob('*.json')]
            rejected=any(r['arm']=='C' and any(c['verdict']=='Rejected' for c in r['host_check']['checks']) for r in records)
            if rejected:phase('retry','retry',selected,parent=root)
        summary['stopping_reason']='Fixed main completed; optional retries separately reported. No sample extension.'
    atomic_write(index_path,canonical(summary)+b'\n')
    return summary


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--base',required=True,type=Path);p.add_argument('--repository',required=True,type=Path);p.add_argument('--binary',required=True,type=Path);p.add_argument('--build-receipt',required=True,type=Path);p.add_argument('--env-file',required=True,type=Path);a=p.parse_args()
    print(json.dumps(sequence(a.base,a.repository,a.binary,a.build_receipt,a.env_file),indent=2))
