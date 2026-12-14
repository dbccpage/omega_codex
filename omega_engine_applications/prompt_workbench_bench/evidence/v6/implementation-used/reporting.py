"""Replay and summarize finite scores; no Workbench imports or provider calls."""
import json
from pathlib import Path
from prepare import regular_bytes, sha
from score import extraction_ok, grade, exact_mcnemar


def format_comparison(clean, majority, old='B', new='C'):
    ids = list(clean[old])
    n = len(ids)
    old_count, new_count = sum(clean[old].values()), sum(clean[new].values())
    new_only = sum(clean[new][i] and not clean[old][i] for i in ids)
    old_only = sum(clean[old][i] and not clean[new][i] for i in ids)
    p = exact_mcnemar(new_only, old_only)
    gap = (new_count-old_count)/n if n else 0
    accuracy_guard = sum(majority[new].values()) >= sum(majority[old].values()) - .05*n
    gain = gap >= .05 and p < .025
    return dict(old_all_three_clean=old_count, new_all_three_clean=new_count,
                new_only=new_only, old_only=old_only, gap_pp=round(100*gap, 3),
                exact_mcnemar_p=p, accuracy_guard_passed=accuracy_guard,
                verdict='FORMAT_GAIN' if gain and accuracy_guard else 'FORMAT_GAIN_WITH_ACCURACY_TRADEOFF' if gain else 'NO_DEMONSTRATED_FORMAT_GAIN')


def aggregate(tasks, prompts, scores, arms):
    summary = {}
    for subset in ['id', 'ood', 'all']:
        selected = [t for t in tasks if subset=='all' or t['slice']==subset]
        rows = [s for s in scores if subset=='all' or s['slice']==subset]
        n = len(selected)
        complete = len(rows)==n*len(arms)*3 and all(s['complete'] for s in rows)
        majority, clean = {}, {}
        for arm in arms:
            majority[arm], clean[arm] = {}, {}
            for task in selected:
                samples = [s for s in rows if s['id']==task['id'] and s['arm']==arm]
                majority[arm][task['id']] = sum(s.get('correct',False) and s['complete'] for s in samples)>=2
                clean[arm][task['id']] = len(samples)==3 and all(s['complete'] and not s.get('malformed',True) for s in samples)
        counts = {a:sum(majority[a].values()) for a in arms}
        stats = dict(tasks=n, complete=complete, correct_tasks=counts,
                     all_three_strict_object_clean_tasks={a:sum(clean[a].values()) for a in arms},
                     sample_correct={a:sum(s.get('correct',False) and s['complete'] for s in rows if s['arm']==a) for a in arms},
                     malformed_samples={a:sum(s.get('malformed',False) for s in rows if s['arm']==a) for a in arms},
                     overclaim_samples={a:sum(s.get('overclaim',False) for s in rows if s['arm']==a) for a in arms},
                     extraction_covered=sum(extraction_ok(t,prompts[t['id']]['run']) for t in selected),
                     unresolved_ids_covered=sum(sorted(u['id'] for u in prompts[t['id']]['run']['unresolved'])==sorted(t['truth']['unresolved']) for t in selected),
                     checker_disagreement_samples=sum(s['complete'] and s.get('extraction_ok') and s.get('host_accepted') is not None and s['host_accepted']!=s['correct'] for s in rows if s['arm']=='B'),
                     fallback_host_accepted_samples=sum(s.get('host_accepted') is True for s in rows if s['arm'] in ['B','C'] and not s.get('extraction_ok')),
                     contract_preserved=sum(prompts[t['id']]['run']['family']['id']=='procurement_compare.v1' for t in selected))
        for arm in arms:
            stats[arm+'_correct_tasks'] = counts[arm]
        if 'C' in arms:
            stats['format_C_vs_B'] = format_comparison(clean,majority)
            if not complete: stats['format_C_vs_B']['verdict'] = 'INCOMPLETE'
            stats['checker_disagreement_C_samples'] = sum(s['complete'] and s.get('extraction_ok') and s.get('host_accepted') is not None and s['host_accepted']!=s['correct'] for s in rows if s['arm']=='C')
            stats['accuracy_comparisons'] = {}
            for old in ['A','B']:
                new_only=sum(majority['C'][t['id']] and not majority[old][t['id']] for t in selected)
                old_only=sum(majority[old][t['id']] and not majority['C'][t['id']] for t in selected)
                stats['accuracy_comparisons']['C_vs_'+old] = dict(gap_pp=round(100*(counts['C']-counts[old])/n,3) if n else 0,new_only=new_only,old_only=old_only,exact_mcnemar_p=exact_mcnemar(new_only,old_only))
        summary[subset] = stats
    if 'C' in arms: summary['primary_format'] = summary['all']['format_C_vs_B']
    return summary


def summarize(root):
    root = Path(root)
    manifest = json.loads(regular_bytes(root/'manifest.json')) if (root/'manifest.json').exists() else dict(arms=['A','B'])
    arms = manifest['arms']
    tasks = [json.loads(s) for s in regular_bytes(root/'tasks.jsonl').decode().splitlines()]
    prompts = {r['id']:r for r in map(json.loads,regular_bytes(root/'prompts.jsonl').decode().splitlines())}
    scores, costs = [], []
    for task in tasks:
        p = prompts[task['id']]
        covered = extraction_ok(task,p['run'])
        for arm in arms:
            for sample in range(3):
                action = f"{task['id']}-{arm}-{sample}"
                path = root/'replies'/f'{action}.json'
                if not path.exists():
                    scores.append(dict(id=task['id'],slice=task['slice'],arm=arm,sample=sample,complete=False))
                    continue
                receipt = json.loads(regular_bytes(path))
                raw = receipt['reply']
                assert sha(raw.encode())==receipt['reply_sha256']
                wire = regular_bytes(root/f"accounting-{receipt['shard']}.sqlite3.replies"/(sha(action.encode())+'.wire'))
                assert sha(wire)==receipt['wire_sha256'] and json.loads(wire)['choices'][0]['message']['content']==raw
                measured = grade(task,p['run'],raw)
                complete = receipt.get('accounting_state')=='CompletedSettled' and receipt.get('served_model')==receipt.get('requested_model') and receipt.get('provider')=='openrouter'
                scores.append(dict(id=task['id'],slice=task['slice'],arm=arm,sample=sample,complete=complete,extraction_ok=covered,host_accepted=receipt.get('host_check',{}).get('all_host_checks_passed'),**measured))
                assert type(receipt['cost_usd']) in (int,float)
                costs.append(receipt['cost_usd'])
    summary = aggregate(tasks,prompts,scores,arms)
    summary.update(cost_usd_reported=sum(costs),completed_calls=len(costs),scope='Strict-object format and finite independent field correctness only. Task-level formatting pairs avoid treating three samples per task as three independent tasks. Explanation truth and general usefulness unmeasured.')
    (root/'scores.jsonl').write_text(''.join(json.dumps(s,sort_keys=True)+'\n' for s in scores),encoding='utf8')
    (root/'results.json').write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n',encoding='utf8')
    return summary
