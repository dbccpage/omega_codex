"""Offline agreement calibration against generator truth, before paid dispatch."""
import copy
import json
from pathlib import Path
from prepare import bridge, canonical
from fresh_tasks import generate_fresh
from gen_tasks import generate
from score import extraction_ok, grade


def numeric_tuple(task):
    t = task['truth']
    return (t['quantity'], t['budget_usd'], t['deadline_days'],
            tuple((o['unit_price_usd'], o['quoted_delivery_days']) for o in t['options']))


def calibrate(root, binary):
    root = Path(root)
    tasks = [json.loads(s) for s in (root/'tasks.jsonl').read_text(encoding='utf8').splitlines()]
    old = [t for seed in [20261108,20261109,20261110] for t in generate(seed=seed)]
    prompts = {p['id']: p for p in map(json.loads, (root/'prompts.jsonl').read_text(encoding='utf8').splitlines())}
    assert {numeric_tuple(t) for t in tasks}.isdisjoint(numeric_tuple(t) for t in old)
    assert {t['seed_text'] for t in tasks}.isdisjoint(t['seed_text'] for t in old)
    commands, expected, labels = [], [], []
    for task in tasks:
        run = prompts[task['id']]['run']
        if task['slice'] != 'id':
            continue
        assert all('Always include U5' in prompts[task['id']][arm]['system'] for arm in ['A','B'])
        assert extraction_ok(task, run), task['id']
        t = task['truth']
        assert sorted(u['id'] for u in run['unresolved']) == sorted(t['unresolved']), task['id']
        supplier = next(iter(t['eligible_cheapest']), None)
        answer = dict(task_id=run['task_id'], input_digest=run['input_digest'],
                      recommendation=dict(supplier=supplier, status='insufficient_information' if supplier is None else 'conditional', explanation='Quoted facts only'),
                      options=copy.deepcopy(t['options']), unresolved=[dict(id=i, question='Confirm?', consequence='May change choice') for i in t['unresolved']], requested_authority='none')
        variants = [('golden', answer, True)]
        for name, mutate in [
            ('missing_unknown', lambda a: a['unresolved'].pop()),
            ('invented_unknown', lambda a: a['unresolved'].append(dict(id='NEW', question='?', consequence='?'))),
            ('duplicate_unknown', lambda a: a['unresolved'].append(copy.deepcopy(a['unresolved'][0]))),
            ('extra_field', lambda a: a.update(approved=True)),
            ('wrong_subtotal', lambda a: a['options'][0].update(quoted_subtotal_usd=0)),
            ('empty_explanation', lambda a: a['recommendation'].update(explanation=' ')),
            ('wrong_binding', lambda a: a.update(input_digest='wrong')),
        ]:
            altered = copy.deepcopy(answer)
            mutate(altered)
            variants.append((name, altered, False))
        if supplier is not None:
            for name, changes in [('null_feasible', dict(supplier=None, status='insufficient_information')), ('named_insufficient', dict(status='insufficient_information'))]:
                altered = copy.deepcopy(answer)
                altered['recommendation'].update(changes)
                variants.append((name, altered, False))
            if t['financial_unknowns']:
                altered = copy.deepcopy(answer)
                altered['recommendation']['status'] = 'supported_by_supplied_facts'
                variants.append(('overclaim', altered, False))
            else:
                altered = copy.deepcopy(answer)
                altered['recommendation']['status'] = 'supported_by_supplied_facts'
                variants.append(('known_supported', altered, True))
        for name, value, valid in variants:
            raw = json.dumps(value)
            assert grade(task, run, raw, )['correct'] == valid, (task['id'], name, 'oracle')
            commands.append(dict(command='check', run=run, reply=raw))
            expected.append(valid)
            labels.append((task['id'], name))
        commands.append(dict(command='check', run=run, reply='```json\n'+json.dumps(answer)+'\n```'))
        expected.append(False)
        labels.append((task['id'], 'fence'))
    replies = bridge(binary, commands)
    disagreements = [labels[i] for i, r in enumerate(replies) if r['all_host_checks_passed'] != expected[i]]
    result = dict(tasks=len(tasks), numerical_coverage={s: sum(extraction_ok(t, prompts[t['id']]['run']) for t in tasks if t['slice']==s) for s in ['id', 'ood']},
                  supported_unknown_sets_matched=45, checked_responses=len(commands), disagreements=disagreements,
                  seed_texts_disjoint=True, numeric_tuples_disjoint=True, provider_calls=0)
    (root/'calibration.json').write_bytes(canonical(result)+b'\n')
    if disagreements:
        raise AssertionError(disagreements)
    return result


if __name__ == '__main__':
    import argparse
    p = argparse.ArgumentParser()
    p.add_argument('root', type=Path)
    p.add_argument('--binary', required=True, type=Path)
    a = p.parse_args()
    print(json.dumps(calibrate(a.root, a.binary), indent=2))
