"""Bounded audit probe of the current Omega verifier; no legacy code executes."""
import hashlib
import json
from pathlib import Path
import sys
from dataclasses import replace
from fractions import Fraction

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(REPO/'code/python/src'))
from wdp.cochains import FiniteComplex
from wdp.obstruction import QuotientCertificate, verify_quotient_certificate

def main():
    zero = Fraction(0)
    control = QuotientCertificate(FiniteComplex((0,1),((0,1),)),
        (zero,), (Fraction(1),), (zero,zero), (zero,), zero, (zero,))
    cases = [('well_shaped_zero_certificate',control),
             ('missing_potential',replace(control,potential=())),
             ('missing_dual',replace(control,dual=()))]
    results = []
    for name, cert in cases:
        try:
            result = verify_quotient_certificate(cert)
            results.append({'case':name,'outcome':type(result).__name__})
        except Exception as exc:
            results.append({'case':name,'outcome':type(exc).__name__,'message':str(exc)})
    expected = ['Accepted','IndexError','IndexError']
    observed = [r['outcome'] for r in results]
    report = {'scope':'Three exact cases on a two-vertex one-edge zero cochain. Demonstrates missing certificate-length refusal guards only; not a mathematical proof or general solver validation.',
              'source_hashes':{p:hashlib.sha256((REPO/p).read_bytes()).hexdigest() for p in ['code/python/src/wdp/obstruction.py','code/python/src/wdp/cochains.py','code/python/src/wdp/core.py']},
              'results':results,'expected_static_findings_reproduced':observed==expected,
              'implementation_changed':False,'legacy_code_executed':False}
    (HERE/'omega_certificate_length_reproduction.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report))
    if observed != expected:
        raise SystemExit('Probe differs from the source-reading prediction; investigate before reporting.')

if __name__=='__main__':
    main()
