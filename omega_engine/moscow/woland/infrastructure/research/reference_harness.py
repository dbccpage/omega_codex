"""Editable reference policy bytes. Host evaluation and admission never enter this surface."""

import json

from omega_engine.moscow.operads.domain.autopoiesis.research import HarnessCandidateV1


SEARCH = """import math,random
ARMS=['conservative','aggressive_rewrite','ensemble','tuned_specialist','robust_simple']
def choose(state):
 rng=random.Random(state['seed']); h=state['attempts']; step=len(h)+1
 draw=rng.random(); arms=ARMS if state['options']['diversification'] else ARMS[:1]
 best={a:max([x['score'] for x in h if x['strategy']==a] or [0]) for a in arms}
 count={a:sum(x['strategy']==a for x in h) for a in arms}
 if any(count[a]==0 for a in arms): arm=next(a for a in arms if not count[a]); mode='untried'
 elif draw<0.3:
  weights=[math.exp(best[a]-max(best.values())) for a in arms]
  arm=rng.choices(arms,weights=weights,k=1)[0]; mode='softmax'
 else:
  arm=max(arms,key=lambda a:sum(x['score'] for x in h if x['strategy']==a)/count[a]+math.sqrt(2*math.log(len(h))/count[a]));mode='ucb1'
 champion=max(h,key=lambda x:x['score']) if h else None
 fork=bool(champion and step%5==0 and len(arms)>1)
 if fork: arm=rng.choice([a for a in arms if a!=champion['strategy']]);mode='champion_fork'
 pool=[x for x in h if x['strategy']==arm]
 parent=champion if fork else (max(pool,key=lambda x:x['score']) if pool else None)
 return {'strategy':arm,'parent':parent['evidence'] if parent else state['root'],'mode':mode,'draw':draw,'fork':fork,'softmax_probability':0.3,'ucb_c':2,'fork_period':5}
"""

CONTEXT = """import json
def context(state,choice):
 h=state['attempts']; champion=max(h,key=lambda x:x['score']) if h else None
 selected=h[-2:] if state['options']['compression'] else h
 refs=list(dict.fromkeys([state['root']]+([champion['evidence']] if champion else [])+[x['evidence'] for x in selected]))
 keys=('strategy','score','error','evidence') if state['options']['compression'] else ('strategy','score','error','evidence','code')
 summary=[{k:x[k] for k in keys} for x in selected]
 packet={'task':state['task'],'role':'repair' if h else 'draft','strategy':choice,'recent':summary,'evidence_refs':refs,'failure_memory':state['memory']}
 if state['options']['diagnosis']:packet['instruction']='Diagnose the root cause before proposing a repair. Give a concise diagnosis field.'
 if champion:packet['champion_code']=champion['code']
 return json.dumps(packet,separators=(',',':'))
"""

POLICY_ENTRYPOINT = """import json,runpy
s=json.load(open('input.json'))
search=runpy.run_path('search_policy.py'); context=runpy.run_path('context_policy.py')
choice=search['choose'](s)
print(json.dumps({'choice':choice,'user':context['context'](s,choice),'system':open('prompt.txt').read()}))
"""

PROMPT = (
    "Return only a SPK-001 JSON object with keys protocol='SPK-001', diagnosis (string), "
    "and code (string). Code is a complete Python 3 standard-library program reading JSON from "
    "stdin and writing one JSON result. Private checks use other cases of the same task. "
    "Implement the stated operation for all permitted inputs. Do not inspect files or environment. "
    "No tools, network, external packages or side effects. The diagnosis field may be empty unless "
    "the task context requests a diagnosis. Evidence references are identifiers, not accessible files."
)


def reference(source, *, baseline=False, parent=None, ablation=None):
    options = {
        "diversification": not baseline,
        "compression": not baseline,
        "failure_memory": not baseline,
        "diagnosis": not baseline,
    }
    if ablation:
        options[ablation] = False
    candidate = HarnessCandidateV1(
        source,
        parent or source,
        tuple(
            sorted(
                {
                    "search_policy.py": SEARCH,
                    "context_policy.py": CONTEXT,
                    "prompt.txt": PROMPT,
                    "workflow.json": json.dumps(options, sort_keys=True),
                }.items()
            )
        ),
        "current_baseline" if baseline else "reference",
        "initial_reference" if not ablation else "ablate:" + ablation,
    )
    return candidate
