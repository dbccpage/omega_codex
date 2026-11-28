# Slice 3: canonical unsigned GCD in holonomy class counts

The [pre-edit routine](slice3_holonomy_gcd_routine.jsonl) binds the actual
private scalar loop and its single call in compute_smith_gauge_classes.
The surrounding file remains a pure-math holonomy implementation; the generic
integer GCD belongs to number theory.

Retire only the private u64 Euclidean loop and call the existing
engine_number_theory::rational::gcd_u64 directly. Its full-width and zero
conventions match: gcd(0,n)=n, including (0,0)=0. The public class-count API
already refuses order zero before modular arithmetic. Keep all cell handling,
Smith reduction, ordered invariant factors, checked residue conversion,
BigUint products and the free-rank power. No type, facade or mathematical
backend is added.

Add one normal number-theory dependency and its lock entry. Confirm no return
path from number theory to holonomy. All other existing function bodies and
historical records must remain unchanged.

Two new unit methods will exercise literal zero-residue/full-u64-order counts,
a large invariant, and bounded two-generator presentations against direct
modular equation enumeration. Select these plus the two existing canonical
unsigned-GCD unit methods. All four executions are currently unrun; keep the
finding open until actual local verification. These checks do not establish
per-file 85 percent unit-only executable-line coverage.
