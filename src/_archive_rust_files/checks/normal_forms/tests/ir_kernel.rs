//! Replays tests/test_ir_kernel.py for `normal_forms::ir::kernel`.
//!
//! The expected lines were printed by the Python source (commit 17a9adf) with
//! the same inputs; the seeded trials regenerate the Python fixtures through
//! `PyRandom`, so every trial is compared line for line.

#[path = "ir_support.rs"]
mod support;

use std::collections::BTreeSet;

use normal_forms::cochain::pyval::py_eq;
use normal_forms::composition::verify_loss_ledger_integrity;
use normal_forms::domain::relational::{attr_set, FunctionalDependency};
use normal_forms::ir::*;
use serde_json::{json, Value};
use support::{assert_firewall, receipt_line, row, rows};

const PY_MATRIX: &str = r#"
sub|False|SubsingletonCollapseRefusal|Refuse|0/0/1|r1,r1,subsingleton_carrier,id,'r1',None,None|-|Support floor failed: carrier has 1 element(s); kernel requires |X| >= 2.
empty|False|SubsingletonCollapseRefusal|Refuse|0/0/1|<empty_carrier>,<empty_carrier>,subsingleton_carrier,id,'<empty_carrier>',None,None|-|Support floor failed: carrier has 0 element(s); kernel requires |X| >= 2.
irr|False|RequireIrreflexivityDeclaration|Refuse|0/0/1|r1,r1,undeclared_irreflexivity,id,'r1','r1',None|-|Irreflexivity law must be declared before asserting distinctions.
self|False|IrreflexivityViolation|Reject|0/0/1|r1,r1,self_difference,id,'r1','r1',None|-|Term 'r1' asserted distinct from itself; violates irreflexivity.
ghost|False|GhostDistinctionViolation|Reject|0/0/1|r1,r2,ghost_distinction,a,5,5,None|-|Asserted distinction (r1, r2) has zero witnessing differences across ('a', 'b').
unrel|False|RequireProtectedLawDeclaration|Refuse|1/0/1|r1,r1,unrelativized_obstruction,<missing_protected_law>,None,None,None|-|OBNF requires an explicit protected_law_fields declaration to relativize collisions.
adm|True|AcceptAdmissibleCollision|Preserve|1/1/0|-|-|All carrier collisions preserve the declared protected law.
obs|False|PromoteToObstruction|Reject|1/0/1|r1,r2,obstructed_collision,b,10,99,(1,)|-|Collision on ('a',)=(1,) between 'r1' and 'r2' violates protected field 'b': 10 != 99.
cut|True|AdmittedCut|Preserve|1/0/0|-|-|All carrier collisions preserve the declared protected law.
missing|False|PromoteToObstruction|Reject|1/0/1|r1,r1,obstructed_collision,b,None,None,'<missing_attribute>'|-|Row 'r1' has a missing or null attribute 'b' required by kernel law.
nokey|False|PromoteToObstruction|Reject|1/0/1|row_0,row_1,obstructed_collision,b,2.5,3,(1,)|-|Collision on ('a',)=(1,) between 'row_0' and 'row_1' violates protected field 'b': 2.5 != 3.
pairs|True|AdmittedCut|Preserve|1/0/0|-|-|All carrier collisions preserve the declared protected law.
fw1|True|AdmittedCut|Preserve|1/0/0|-|-|All carrier collisions preserve the declared protected law.
fw2|True|DegradedTransportWithLoss|Quarantine|1/1/0|-|8bffde8643d4cf75fd10c2371f0892f4e763457196df928627afdab83e64ef58|Lossy quotient projection certified with sealed LossLedger over erased attributes ['extra'].
drop|False|TransportViolation|Reject|1/0/1|1,2,obstructed_collision,k,'a',None,'<dropped_protected_field>'|-|Protected field 'k' was dropped from target projection ('id', 'v').
nullp|False|TransportViolation|Reject|1/0/1|2,2,obstructed_collision,k,None,None,'<null_protected_field>'|-|Row '2' is missing or has null protected field 'k'.
dupk|False|TransportViolation|Reject|3/0/2|1,2,obstructed_collision,k,'a','a',('a',)|-|Protected determinant collision between '1' and '2' on ('k',).
nk|True|AcceptAdmissibleCollision|Preserve|1/1/0|-|-|Projection preserves all protected determinants with zero unsealed attribute loss.
nofd|True|AdmittedCut|Preserve|1/0/0|-|-|All carrier collisions preserve the declared protected law.
twofd|False|PromoteToObstruction|Reject|3/0/1|1,3,obstructed_collision,extra,'x','z',(10,)|-|Collision on ('v',)=(10,) between '1' and '3' violates protected field 'extra': 'x' != 'z'.
ledger|True|DegradedTransportWithLoss|Quarantine|1/1/0|-|1134a8fded5fb9fd3ba8ebdb5d3374f4032ae140963cacd806f97b2cf94e7089|Lossy quotient projection certified with sealed LossLedger over erased attributes ['extra', 'v'].
"#;
const PY_FD: &str = r#"
0|True|AcceptAdmissibleCollision|Preserve|10/6/0|-|-|All carrier collisions preserve the declared protected law.
1|False|PromoteToObstruction|Reject|28/1/7|t1_r0,t1_r1,obstructed_collision,dept,'sales','sales_conflict',('mgr',)|-|Collision on ('role',)=('mgr',) between 't1_r0' and 't1_r1' violates protected field 'dept': 'sales' != 'sales_conflict'.
2|True|AcceptAdmissibleCollision|Preserve|105/31/0|-|-|All carrier collisions preserve the declared protected law.
3|False|PromoteToObstruction|Reject|55/7/17|t3_r0,t3_r1,obstructed_collision,dept,'eng','eng_conflict',('L5',)|-|Collision on ('band',)=('L5',) between 't3_r0' and 't3_r1' violates protected field 'dept': 'eng' != 'eng_conflict'.
4|True|AcceptAdmissibleCollision|Preserve|66/19/0|-|-|All carrier collisions preserve the declared protected law.
5|False|PromoteToObstruction|Reject|78/6/25|t5_r0,t5_r1,obstructed_collision,dept,'ops','ops_conflict',('L5',)|-|Collision on ('band',)=('L5',) between 't5_r0' and 't5_r1' violates protected field 'dept': 'ops' != 'ops_conflict'.
6|True|AcceptAdmissibleCollision|Preserve|15/7/0|-|-|All carrier collisions preserve the declared protected law.
7|False|PromoteToObstruction|Reject|120/0/10|t7_r0,t7_r1,obstructed_collision,band,'L5','L5_conflict',('sales', 'dir')|-|Collision on ('dept', 'role')=('sales', 'dir') between 't7_r0' and 't7_r1' violates protected field 'band': 'L5' != 'L5_conflict'.
8|True|AcceptAdmissibleCollision|Preserve|45/7/0|-|-|All carrier collisions preserve the declared protected law.
9|False|PromoteToObstruction|Reject|15/1/3|t9_r0,t9_r1,obstructed_collision,role,'ic','ic_conflict',('L4',)|-|Collision on ('band',)=('L4',) between 't9_r0' and 't9_r1' violates protected field 'role': 'ic' != 'ic_conflict'.
10|True|AcceptAdmissibleCollision|Preserve|91/28/0|-|-|All carrier collisions preserve the declared protected law.
11|False|PromoteToObstruction|Reject|15/0/2|t11_r0,t11_r1,obstructed_collision,role,'ic','ic_conflict',('L4', 'ops')|-|Collision on ('band', 'dept')=('L4', 'ops') between 't11_r0' and 't11_r1' violates protected field 'role': 'ic' != 'ic_conflict'.
12|True|AcceptAdmissibleCollision|Preserve|55/5/0|-|-|All carrier collisions preserve the declared protected law.
13|False|PromoteToObstruction|Reject|28/1/3|t13_r0,t13_r1,obstructed_collision,role,'dir','dir_conflict',('L4', 'ops')|-|Collision on ('band', 'dept')=('L4', 'ops') between 't13_r0' and 't13_r1' violates protected field 'role': 'dir' != 'dir_conflict'.
14|True|AcceptAdmissibleCollision|Preserve|91/9/0|-|-|All carrier collisions preserve the declared protected law.
15|False|PromoteToObstruction|Reject|105/6/7|t15_r0,t15_r1,obstructed_collision,salary,120,'120_conflict',('L4', 'ic')|-|Collision on ('band', 'role')=('L4', 'ic') between 't15_r0' and 't15_r1' violates protected field 'salary': 120 != '120_conflict'.
16|True|AcceptAdmissibleCollision|Preserve|36/12/0|-|-|All carrier collisions preserve the declared protected law.
17|False|PromoteToObstruction|Reject|36/1/11|t17_r0,t17_r1,obstructed_collision,office,'SFO','SFO_conflict',('L4',)|-|Collision on ('band',)=('L4',) between 't17_r0' and 't17_r1' violates protected field 'office': 'SFO' != 'SFO_conflict'.
18|True|AcceptAdmissibleCollision|Preserve|91/40/0|-|-|All carrier collisions preserve the declared protected law.
19|False|PromoteToObstruction|Reject|66/1/8|t19_r0,t19_r1,obstructed_collision,dept,'eng','eng_conflict',('L4', 'ic')|-|Collision on ('band', 'role')=('L4', 'ic') between 't19_r0' and 't19_r1' violates protected field 'dept': 'eng' != 'eng_conflict'.
20|True|AcceptAdmissibleCollision|Preserve|21/6/0|-|-|All carrier collisions preserve the declared protected law.
21|False|PromoteToObstruction|Reject|91/3/35|t21_r0,t21_r1,obstructed_collision,dept,'eng','eng_conflict',('ic',)|-|Collision on ('role',)=('ic',) between 't21_r0' and 't21_r1' violates protected field 'dept': 'eng' != 'eng_conflict'.
22|True|AcceptAdmissibleCollision|Preserve|120/37/0|-|-|All carrier collisions preserve the declared protected law.
23|False|PromoteToObstruction|Reject|36/3/13|t23_r0,t23_r1,obstructed_collision,dept,'sales','sales_conflict',('mgr',)|-|Collision on ('role',)=('mgr',) between 't23_r0' and 't23_r1' violates protected field 'dept': 'sales' != 'sales_conflict'.
24|True|AcceptAdmissibleCollision|Preserve|45/5/0|-|-|All carrier collisions preserve the declared protected law.
25|False|PromoteToObstruction|Reject|15/0/4|t25_r0,t25_r1,obstructed_collision,office,'LON','LON_conflict',('L4', 'ic')|-|Collision on ('band', 'role')=('L4', 'ic') between 't25_r0' and 't25_r1' violates protected field 'office': 'LON' != 'LON_conflict'.
26|True|AcceptAdmissibleCollision|Preserve|78/27/0|-|-|All carrier collisions preserve the declared protected law.
27|False|PromoteToObstruction|Reject|91/1/12|t27_r0,t27_r1,obstructed_collision,role,'ic','ic_conflict',('L4', 'sales')|-|Collision on ('band', 'dept')=('L4', 'sales') between 't27_r0' and 't27_r1' violates protected field 'role': 'ic' != 'ic_conflict'.
28|True|AcceptAdmissibleCollision|Preserve|36/5/0|-|-|All carrier collisions preserve the declared protected law.
29|False|PromoteToObstruction|Reject|36/0/4|t29_r0,t29_r1,obstructed_collision,role,'dir','dir_conflict',('L5', 'eng')|-|Collision on ('band', 'dept')=('L5', 'eng') between 't29_r0' and 't29_r1' violates protected field 'role': 'dir' != 'dir_conflict'.
30|True|AdmittedCut|Preserve|15/0/0|-|-|All carrier collisions preserve the declared protected law.
31|False|PromoteToObstruction|Reject|28/1/11|t31_r0,t31_r1,obstructed_collision,dept,'sales','sales_conflict',('L5',)|-|Collision on ('band',)=('L5',) between 't31_r0' and 't31_r1' violates protected field 'dept': 'sales' != 'sales_conflict'.
32|True|AcceptAdmissibleCollision|Preserve|66/7/0|-|-|All carrier collisions preserve the declared protected law.
33|False|PromoteToObstruction|Reject|28/4/3|t33_r0,t33_r1,obstructed_collision,salary,180,'180_conflict',('sales',)|-|Collision on ('dept',)=('sales',) between 't33_r0' and 't33_r1' violates protected field 'salary': 180 != '180_conflict'.
34|True|AcceptAdmissibleCollision|Preserve|36/3/0|-|-|All carrier collisions preserve the declared protected law.
35|False|PromoteToObstruction|Reject|91/8/24|t35_r0,t35_r1,obstructed_collision,office,'SFO','SFO_conflict',('L4',)|-|Collision on ('band',)=('L4',) between 't35_r0' and 't35_r1' violates protected field 'office': 'SFO' != 'SFO_conflict'.
36|True|AcceptAdmissibleCollision|Preserve|15/1/0|-|-|All carrier collisions preserve the declared protected law.
37|False|PromoteToObstruction|Reject|120/0/17|t37_r0,t37_r1,obstructed_collision,office,'LON','LON_conflict',('eng', 'ic')|-|Collision on ('dept', 'role')=('eng', 'ic') between 't37_r0' and 't37_r1' violates protected field 'office': 'LON' != 'LON_conflict'.
38|True|AcceptAdmissibleCollision|Preserve|55/12/0|-|-|All carrier collisions preserve the declared protected law.
39|False|PromoteToObstruction|Reject|45/0/5|t39_r0,t39_r1,obstructed_collision,salary,100,'100_conflict',('L5', 'dir')|-|Collision on ('band', 'role')=('L5', 'dir') between 't39_r0' and 't39_r1' violates protected field 'salary': 100 != '100_conflict'.
40|True|AcceptAdmissibleCollision|Preserve|78/28/0|-|-|All carrier collisions preserve the declared protected law.
41|False|PromoteToObstruction|Reject|91/1/8|t41_r0,t41_r1,obstructed_collision,office,'NYC','NYC_conflict',('eng', 'ic')|-|Collision on ('dept', 'role')=('eng', 'ic') between 't41_r0' and 't41_r1' violates protected field 'office': 'NYC' != 'NYC_conflict'.
42|True|AdmittedCut|Preserve|10/0/0|-|-|All carrier collisions preserve the declared protected law.
43|False|PromoteToObstruction|Reject|28/0/5|t43_r0,t43_r1,obstructed_collision,dept,'sales','sales_conflict',('L5', 'dir')|-|Collision on ('band', 'role')=('L5', 'dir') between 't43_r0' and 't43_r1' violates protected field 'dept': 'sales' != 'sales_conflict'.
44|True|AcceptAdmissibleCollision|Preserve|45/4/0|-|-|All carrier collisions preserve the declared protected law.
45|False|PromoteToObstruction|Reject|66/1/2|t45_r0,t45_r1,obstructed_collision,band,'L6','L6_conflict',('eng', 'ic')|-|Collision on ('dept', 'role')=('eng', 'ic') between 't45_r0' and 't45_r1' violates protected field 'band': 'L6' != 'L6_conflict'.
46|True|AcceptAdmissibleCollision|Preserve|55/4/0|-|-|All carrier collisions preserve the declared protected law.
47|False|PromoteToObstruction|Reject|45/3/15|t47_r0,t47_r1,obstructed_collision,office,'LON','LON_conflict',('eng',)|-|Collision on ('dept',)=('eng',) between 't47_r0' and 't47_r1' violates protected field 'office': 'LON' != 'LON_conflict'.
48|True|AcceptAdmissibleCollision|Preserve|91/10/0|-|-|All carrier collisions preserve the declared protected law.
49|False|PromoteToObstruction|Reject|45/0/12|t49_r0,t49_r1,obstructed_collision,band,'L4','L4_conflict',('eng',)|-|Collision on ('dept',)=('eng',) between 't49_r0' and 't49_r1' violates protected field 'band': 'L4' != 'L4_conflict'.
50|True|AcceptAdmissibleCollision|Preserve|10/2/0|-|-|All carrier collisions preserve the declared protected law.
51|False|PromoteToObstruction|Reject|28/1/6|t51_r0,t51_r1,obstructed_collision,role,'dir','dir_conflict',('L6',)|-|Collision on ('band',)=('L6',) between 't51_r0' and 't51_r1' violates protected field 'role': 'dir' != 'dir_conflict'.
52|True|AcceptAdmissibleCollision|Preserve|28/9/0|-|-|All carrier collisions preserve the declared protected law.
53|False|PromoteToObstruction|Reject|28/0/2|t53_r0,t53_r1,obstructed_collision,office,'NYC','NYC_conflict',('L6', 'sales')|-|Collision on ('band', 'dept')=('L6', 'sales') between 't53_r0' and 't53_r1' violates protected field 'office': 'NYC' != 'NYC_conflict'.
54|True|AcceptAdmissibleCollision|Preserve|91/26/0|-|-|All carrier collisions preserve the declared protected law.
55|False|PromoteToObstruction|Reject|21/0/3|t55_r0,t55_r1,obstructed_collision,dept,'sales','sales_conflict',('L6', 'ic')|-|Collision on ('band', 'role')=('L6', 'ic') between 't55_r0' and 't55_r1' violates protected field 'dept': 'sales' != 'sales_conflict'.
56|True|AcceptAdmissibleCollision|Preserve|28/11/0|-|-|All carrier collisions preserve the declared protected law.
57|False|PromoteToObstruction|Reject|45/1/7|t57_r0,t57_r1,obstructed_collision,band,'L5','L5_conflict',('sales', 'ic')|-|Collision on ('dept', 'role')=('sales', 'ic') between 't57_r0' and 't57_r1' violates protected field 'band': 'L5' != 'L5_conflict'.
58|True|AcceptAdmissibleCollision|Preserve|21/5/0|-|-|All carrier collisions preserve the declared protected law.
59|False|PromoteToObstruction|Reject|21/0/6|t59_r0,t59_r1,obstructed_collision,office,'LON','LON_conflict',('eng',)|-|Collision on ('dept',)=('eng',) between 't59_r0' and 't59_r1' violates protected field 'office': 'LON' != 'LON_conflict'.
60|True|AcceptAdmissibleCollision|Preserve|66/7/0|-|-|All carrier collisions preserve the declared protected law.
61|False|PromoteToObstruction|Reject|45/3/3|t61_r0,t61_r1,obstructed_collision,salary,180,'180_conflict',('L4', 'mgr')|-|Collision on ('band', 'role')=('L4', 'mgr') between 't61_r0' and 't61_r1' violates protected field 'salary': 180 != '180_conflict'.
62|True|AcceptAdmissibleCollision|Preserve|120/11/0|-|-|All carrier collisions preserve the declared protected law.
63|False|PromoteToObstruction|Reject|45/1/4|t63_r0,t63_r1,obstructed_collision,office,'SFO','SFO_conflict',('L4', 'mgr')|-|Collision on ('band', 'role')=('L4', 'mgr') between 't63_r0' and 't63_r1' violates protected field 'office': 'SFO' != 'SFO_conflict'.
64|True|AcceptAdmissibleCollision|Preserve|120/35/0|-|-|All carrier collisions preserve the declared protected law.
65|False|PromoteToObstruction|Reject|91/0/9|t65_r0,t65_r1,obstructed_collision,band,'L5','L5_conflict',('sales', 'dir')|-|Collision on ('dept', 'role')=('sales', 'dir') between 't65_r0' and 't65_r1' violates protected field 'band': 'L5' != 'L5_conflict'.
66|True|AcceptAdmissibleCollision|Preserve|10/3/0|-|-|All carrier collisions preserve the declared protected law.
67|False|PromoteToObstruction|Reject|21/0/6|t67_r0,t67_r1,obstructed_collision,office,'SFO','SFO_conflict',('sales',)|-|Collision on ('dept',)=('sales',) between 't67_r0' and 't67_r1' violates protected field 'office': 'SFO' != 'SFO_conflict'.
68|True|AcceptAdmissibleCollision|Preserve|36/3/0|-|-|All carrier collisions preserve the declared protected law.
69|False|PromoteToObstruction|Reject|45/4/8|t69_r0,t69_r1,obstructed_collision,salary,180,'180_conflict',('ops',)|-|Collision on ('dept',)=('ops',) between 't69_r0' and 't69_r1' violates protected field 'salary': 180 != '180_conflict'.
70|True|AcceptAdmissibleCollision|Preserve|66/5/0|-|-|All carrier collisions preserve the declared protected law.
71|False|PromoteToObstruction|Reject|55/2/19|t71_r0,t71_r1,obstructed_collision,dept,'ops','ops_conflict',('L5',)|-|Collision on ('band',)=('L5',) between 't71_r0' and 't71_r1' violates protected field 'dept': 'ops' != 'ops_conflict'.
72|True|AdmittedCut|Preserve|10/0/0|-|-|All carrier collisions preserve the declared protected law.
73|False|PromoteToObstruction|Reject|66/2/3|t73_r0,t73_r1,obstructed_collision,band,'L5','L5_conflict',('ops', 'ic')|-|Collision on ('dept', 'role')=('ops', 'ic') between 't73_r0' and 't73_r1' violates protected field 'band': 'L5' != 'L5_conflict'.
74|True|AcceptAdmissibleCollision|Preserve|66/8/0|-|-|All carrier collisions preserve the declared protected law.
75|False|PromoteToObstruction|Reject|10/0/4|t75_r0,t75_r1,obstructed_collision,role,'ic','ic_conflict',('ops',)|-|Collision on ('dept',)=('ops',) between 't75_r0' and 't75_r1' violates protected field 'role': 'ic' != 'ic_conflict'.
76|True|AcceptAdmissibleCollision|Preserve|45/7/0|-|-|All carrier collisions preserve the declared protected law.
77|False|PromoteToObstruction|Reject|91/2/9|t77_r0,t77_r1,obstructed_collision,band,'L6','L6_conflict',('ops', 'dir')|-|Collision on ('dept', 'role')=('ops', 'dir') between 't77_r0' and 't77_r1' violates protected field 'band': 'L6' != 'L6_conflict'.
78|True|AcceptAdmissibleCollision|Preserve|55/6/0|-|-|All carrier collisions preserve the declared protected law.
79|False|PromoteToObstruction|Reject|21/0/7|t79_r0,t79_r1,obstructed_collision,dept,'eng','eng_conflict',('L5',)|-|Collision on ('band',)=('L5',) between 't79_r0' and 't79_r1' violates protected field 'dept': 'eng' != 'eng_conflict'.
"#;
const PY_CODA: &str = r#"
0|True|TransportOk|Preserve|6/0/0|-|-|Projection preserves all protected determinants with zero unsealed attribute loss.
1|True|DegradedTransportWithLoss|Quarantine|45/1/0|-|76c51f3fdf80eef7f92a8fd304cf66a4868994c8f2cda4362e466cfa2c12aba8|Lossy quotient projection certified with sealed LossLedger over erased attributes ['audit_nonce', 'debug_note'].
2|False|TransportViolation|Reject|45/0/1|rec_2_0,rec_2_1,obstructed_collision,tenant_id,'ten_0',None,'<dropped_protected_field>'|-|Protected field 'tenant_id' was dropped from target projection ('rec_id', 'amount').
3|False|TransportViolation|Reject|21/0/1|rec_3_0,rec_3_1,obstructed_collision,tenant_id,'ten_0','ten_0',('ten_0',)|-|Protected determinant collision between 'rec_3_0' and 'rec_3_1' on ('tenant_id',).
4|True|TransportOk|Preserve|6/0/0|-|-|Projection preserves all protected determinants with zero unsealed attribute loss.
5|True|DegradedTransportWithLoss|Quarantine|6/1/0|-|95586f7e7a1221fabdbd7b753bad7f9cad623ddb63481feb30ba631b1c085487|Lossy quotient projection certified with sealed LossLedger over erased attributes ['audit_nonce', 'debug_note'].
6|False|TransportViolation|Reject|45/0/1|rec_6_0,rec_6_1,obstructed_collision,tenant_id,'ten_0',None,'<dropped_protected_field>'|-|Protected field 'tenant_id' was dropped from target projection ('rec_id', 'amount').
7|False|TransportViolation|Reject|36/0/1|rec_7_0,rec_7_1,obstructed_collision,tenant_id,'ten_0','ten_0',('ten_0',)|-|Protected determinant collision between 'rec_7_0' and 'rec_7_1' on ('tenant_id',).
8|True|TransportOk|Preserve|6/0/0|-|-|Projection preserves all protected determinants with zero unsealed attribute loss.
9|True|DegradedTransportWithLoss|Quarantine|36/1/0|-|eeb86e074d350f374b416d7410ecb047fc5787b23629b465253e3a10e279139a|Lossy quotient projection certified with sealed LossLedger over erased attributes ['audit_nonce', 'debug_note'].
10|False|TransportViolation|Reject|28/0/1|rec_10_0,rec_10_1,obstructed_collision,tenant_id,'ten_0',None,'<dropped_protected_field>'|-|Protected field 'tenant_id' was dropped from target projection ('rec_id', 'amount').
11|False|TransportViolation|Reject|21/0/1|rec_11_0,rec_11_1,obstructed_collision,tenant_id,'ten_0','ten_0',('ten_0',)|-|Protected determinant collision between 'rec_11_0' and 'rec_11_1' on ('tenant_id',).
12|True|TransportOk|Preserve|10/0/0|-|-|Projection preserves all protected determinants with zero unsealed attribute loss.
13|True|DegradedTransportWithLoss|Quarantine|45/1/0|-|3bae6678500bd4d55e930c9a4964ea7f866204ab87a9955a812aaa5406faae1c|Lossy quotient projection certified with sealed LossLedger over erased attributes ['audit_nonce', 'debug_note'].
14|False|TransportViolation|Reject|21/0/1|rec_14_0,rec_14_1,obstructed_collision,tenant_id,'ten_0',None,'<dropped_protected_field>'|-|Protected field 'tenant_id' was dropped from target projection ('rec_id', 'amount').
15|False|TransportViolation|Reject|21/0/1|rec_15_0,rec_15_1,obstructed_collision,tenant_id,'ten_0','ten_0',('ten_0',)|-|Protected determinant collision between 'rec_15_0' and 'rec_15_1' on ('tenant_id',).
16|True|TransportOk|Preserve|28/0/0|-|-|Projection preserves all protected determinants with zero unsealed attribute loss.
17|True|DegradedTransportWithLoss|Quarantine|15/1/0|-|f875714975a23aa8863e6612b5e421fff9f3f748d9234b3a5cec31d9c6c65662|Lossy quotient projection certified with sealed LossLedger over erased attributes ['audit_nonce', 'debug_note'].
18|False|TransportViolation|Reject|28/0/1|rec_18_0,rec_18_1,obstructed_collision,tenant_id,'ten_0',None,'<dropped_protected_field>'|-|Protected field 'tenant_id' was dropped from target projection ('rec_id', 'amount').
19|False|TransportViolation|Reject|36/0/1|rec_19_0,rec_19_1,obstructed_collision,tenant_id,'ten_0','ten_0',('ten_0',)|-|Protected determinant collision between 'rec_19_0' and 'rec_19_1' on ('tenant_id',).
20|True|TransportOk|Preserve|3/0/0|-|-|Projection preserves all protected determinants with zero unsealed attribute loss.
21|True|DegradedTransportWithLoss|Quarantine|15/1/0|-|76dd6bfd44a4a770c5ae09bf6895405f61c0e417301d6d229dabae5f8e48ea23|Lossy quotient projection certified with sealed LossLedger over erased attributes ['audit_nonce', 'debug_note'].
22|False|TransportViolation|Reject|45/0/1|rec_22_0,rec_22_1,obstructed_collision,tenant_id,'ten_0',None,'<dropped_protected_field>'|-|Protected field 'tenant_id' was dropped from target projection ('rec_id', 'amount').
23|False|TransportViolation|Reject|36/0/1|rec_23_0,rec_23_1,obstructed_collision,tenant_id,'ten_0','ten_0',('ten_0',)|-|Protected determinant collision between 'rec_23_0' and 'rec_23_1' on ('tenant_id',).
24|True|TransportOk|Preserve|36/0/0|-|-|Projection preserves all protected determinants with zero unsealed attribute loss.
25|True|DegradedTransportWithLoss|Quarantine|45/1/0|-|8cb8f9fe26d3382aa62e68edf5661aa456e64af706141df11c0c312e24af9a4a|Lossy quotient projection certified with sealed LossLedger over erased attributes ['audit_nonce', 'debug_note'].
26|False|TransportViolation|Reject|45/0/1|rec_26_0,rec_26_1,obstructed_collision,tenant_id,'ten_0',None,'<dropped_protected_field>'|-|Protected field 'tenant_id' was dropped from target projection ('rec_id', 'amount').
27|False|TransportViolation|Reject|10/0/1|rec_27_0,rec_27_1,obstructed_collision,tenant_id,'ten_0','ten_0',('ten_0',)|-|Protected determinant collision between 'rec_27_0' and 'rec_27_1' on ('tenant_id',).
28|True|TransportOk|Preserve|15/0/0|-|-|Projection preserves all protected determinants with zero unsealed attribute loss.
29|True|DegradedTransportWithLoss|Quarantine|45/1/0|-|bc9073ad0513c0dc63cbce1f90da24a376cfc0d7c33d9e7e07c60a6d0a5f04f5|Lossy quotient projection certified with sealed LossLedger over erased attributes ['audit_nonce', 'debug_note'].
30|False|TransportViolation|Reject|10/0/1|rec_30_0,rec_30_1,obstructed_collision,tenant_id,'ten_0',None,'<dropped_protected_field>'|-|Protected field 'tenant_id' was dropped from target projection ('rec_id', 'amount').
31|False|TransportViolation|Reject|10/0/1|rec_31_0,rec_31_1,obstructed_collision,tenant_id,'ten_0','ten_0',('ten_0',)|-|Protected determinant collision between 'rec_31_0' and 'rec_31_1' on ('tenant_id',).
32|True|TransportOk|Preserve|36/0/0|-|-|Projection preserves all protected determinants with zero unsealed attribute loss.
33|True|DegradedTransportWithLoss|Quarantine|36/1/0|-|aa891b80fcc6c9c12c52e4814599e0013c0157bdbc44d0411ee5d4a9bbc287f9|Lossy quotient projection certified with sealed LossLedger over erased attributes ['audit_nonce', 'debug_note'].
34|False|TransportViolation|Reject|6/0/1|rec_34_0,rec_34_1,obstructed_collision,tenant_id,'ten_0',None,'<dropped_protected_field>'|-|Protected field 'tenant_id' was dropped from target projection ('rec_id', 'amount').
35|False|TransportViolation|Reject|10/0/1|rec_35_0,rec_35_1,obstructed_collision,tenant_id,'ten_0','ten_0',('ten_0',)|-|Protected determinant collision between 'rec_35_0' and 'rec_35_1' on ('tenant_id',).
36|True|TransportOk|Preserve|45/0/0|-|-|Projection preserves all protected determinants with zero unsealed attribute loss.
37|True|DegradedTransportWithLoss|Quarantine|45/1/0|-|ab5111a3b38a91d8b40a802d2a491f3e9ad80237945c51996439a609b60d3017|Lossy quotient projection certified with sealed LossLedger over erased attributes ['audit_nonce', 'debug_note'].
38|False|TransportViolation|Reject|28/0/1|rec_38_0,rec_38_1,obstructed_collision,tenant_id,'ten_0',None,'<dropped_protected_field>'|-|Protected field 'tenant_id' was dropped from target projection ('rec_id', 'amount').
39|False|TransportViolation|Reject|3/0/1|rec_39_0,rec_39_1,obstructed_collision,tenant_id,'ten_0','ten_0',('ten_0',)|-|Protected determinant collision between 'rec_39_0' and 'rec_39_1' on ('tenant_id',).
40|True|TransportOk|Preserve|45/0/0|-|-|Projection preserves all protected determinants with zero unsealed attribute loss.
41|True|DegradedTransportWithLoss|Quarantine|45/1/0|-|4fdc3115ac3c0982d8aba5c78840f0e0c99dd1361a0276feb9cda16c2d511c5f|Lossy quotient projection certified with sealed LossLedger over erased attributes ['audit_nonce', 'debug_note'].
42|False|TransportViolation|Reject|36/0/1|rec_42_0,rec_42_1,obstructed_collision,tenant_id,'ten_0',None,'<dropped_protected_field>'|-|Protected field 'tenant_id' was dropped from target projection ('rec_id', 'amount').
43|False|TransportViolation|Reject|28/0/1|rec_43_0,rec_43_1,obstructed_collision,tenant_id,'ten_0','ten_0',('ten_0',)|-|Protected determinant collision between 'rec_43_0' and 'rec_43_1' on ('tenant_id',).
44|True|TransportOk|Preserve|21/0/0|-|-|Projection preserves all protected determinants with zero unsealed attribute loss.
45|True|DegradedTransportWithLoss|Quarantine|45/1/0|-|8478478d60078f9bcef4f1ee14715ba23afb98313f810f44eece37e08b4f5bdc|Lossy quotient projection certified with sealed LossLedger over erased attributes ['audit_nonce', 'debug_note'].
46|False|TransportViolation|Reject|3/0/1|rec_46_0,rec_46_1,obstructed_collision,tenant_id,'ten_0',None,'<dropped_protected_field>'|-|Protected field 'tenant_id' was dropped from target projection ('rec_id', 'amount').
47|False|TransportViolation|Reject|36/0/1|rec_47_0,rec_47_1,obstructed_collision,tenant_id,'ten_0','ten_0',('ten_0',)|-|Protected determinant collision between 'rec_47_0' and 'rec_47_1' on ('tenant_id',).
48|True|TransportOk|Preserve|15/0/0|-|-|Projection preserves all protected determinants with zero unsealed attribute loss.
49|True|DegradedTransportWithLoss|Quarantine|45/1/0|-|677ad166c1262fad3c685b3f4e87bff5e279e81b879781274ac20839e0fc8014|Lossy quotient projection certified with sealed LossLedger over erased attributes ['audit_nonce', 'debug_note'].
50|False|TransportViolation|Reject|45/0/1|rec_50_0,rec_50_1,obstructed_collision,tenant_id,'ten_0',None,'<dropped_protected_field>'|-|Protected field 'tenant_id' was dropped from target projection ('rec_id', 'amount').
51|False|TransportViolation|Reject|6/0/1|rec_51_0,rec_51_1,obstructed_collision,tenant_id,'ten_0','ten_0',('ten_0',)|-|Protected determinant collision between 'rec_51_0' and 'rec_51_1' on ('tenant_id',).
52|True|TransportOk|Preserve|15/0/0|-|-|Projection preserves all protected determinants with zero unsealed attribute loss.
53|True|DegradedTransportWithLoss|Quarantine|3/1/0|-|b6021f59d37813ccac1478bebe88b1cdae9f10e6398d19b5dfca94495af83536|Lossy quotient projection certified with sealed LossLedger over erased attributes ['audit_nonce', 'debug_note'].
54|False|TransportViolation|Reject|36/0/1|rec_54_0,rec_54_1,obstructed_collision,tenant_id,'ten_0',None,'<dropped_protected_field>'|-|Protected field 'tenant_id' was dropped from target projection ('rec_id', 'amount').
55|False|TransportViolation|Reject|21/0/1|rec_55_0,rec_55_1,obstructed_collision,tenant_id,'ten_0','ten_0',('ten_0',)|-|Protected determinant collision between 'rec_55_0' and 'rec_55_1' on ('tenant_id',).
56|True|TransportOk|Preserve|6/0/0|-|-|Projection preserves all protected determinants with zero unsealed attribute loss.
57|True|DegradedTransportWithLoss|Quarantine|3/1/0|-|34fb0edf20a44064fdcd28db87662983c82874ccb00e955b543ac261d55c7dc7|Lossy quotient projection certified with sealed LossLedger over erased attributes ['audit_nonce', 'debug_note'].
58|False|TransportViolation|Reject|21/0/1|rec_58_0,rec_58_1,obstructed_collision,tenant_id,'ten_0',None,'<dropped_protected_field>'|-|Protected field 'tenant_id' was dropped from target projection ('rec_id', 'amount').
59|False|TransportViolation|Reject|10/0/1|rec_59_0,rec_59_1,obstructed_collision,tenant_id,'ten_0','ten_0',('ten_0',)|-|Protected determinant collision between 'rec_59_0' and 'rec_59_1' on ('tenant_id',).
60|True|TransportOk|Preserve|28/0/0|-|-|Projection preserves all protected determinants with zero unsealed attribute loss.
61|True|DegradedTransportWithLoss|Quarantine|36/1/0|-|9b610db3dd584c91aeb90840c3102f5184b1bffd98a47408e730c9b59802b37d|Lossy quotient projection certified with sealed LossLedger over erased attributes ['audit_nonce', 'debug_note'].
62|False|TransportViolation|Reject|6/0/1|rec_62_0,rec_62_1,obstructed_collision,tenant_id,'ten_0',None,'<dropped_protected_field>'|-|Protected field 'tenant_id' was dropped from target projection ('rec_id', 'amount').
63|False|TransportViolation|Reject|21/0/1|rec_63_0,rec_63_1,obstructed_collision,tenant_id,'ten_0','ten_0',('ten_0',)|-|Protected determinant collision between 'rec_63_0' and 'rec_63_1' on ('tenant_id',).
64|True|TransportOk|Preserve|10/0/0|-|-|Projection preserves all protected determinants with zero unsealed attribute loss.
65|True|DegradedTransportWithLoss|Quarantine|10/1/0|-|63d71322777e1454a038285c1774e4ae52688235e113a35f6f4e98689e0d4294|Lossy quotient projection certified with sealed LossLedger over erased attributes ['audit_nonce', 'debug_note'].
66|False|TransportViolation|Reject|36/0/1|rec_66_0,rec_66_1,obstructed_collision,tenant_id,'ten_0',None,'<dropped_protected_field>'|-|Protected field 'tenant_id' was dropped from target projection ('rec_id', 'amount').
67|False|TransportViolation|Reject|3/0/1|rec_67_0,rec_67_1,obstructed_collision,tenant_id,'ten_0','ten_0',('ten_0',)|-|Protected determinant collision between 'rec_67_0' and 'rec_67_1' on ('tenant_id',).
68|True|TransportOk|Preserve|28/0/0|-|-|Projection preserves all protected determinants with zero unsealed attribute loss.
69|True|DegradedTransportWithLoss|Quarantine|36/1/0|-|a6f1fddfce4e600532812c710006727af0fc02a814e0ccf52d44c572da120411|Lossy quotient projection certified with sealed LossLedger over erased attributes ['audit_nonce', 'debug_note'].
70|False|TransportViolation|Reject|15/0/1|rec_70_0,rec_70_1,obstructed_collision,tenant_id,'ten_0',None,'<dropped_protected_field>'|-|Protected field 'tenant_id' was dropped from target projection ('rec_id', 'amount').
71|False|TransportViolation|Reject|45/0/1|rec_71_0,rec_71_1,obstructed_collision,tenant_id,'ten_0','ten_0',('ten_0',)|-|Protected determinant collision between 'rec_71_0' and 'rec_71_1' on ('tenant_id',).
72|True|TransportOk|Preserve|6/0/0|-|-|Projection preserves all protected determinants with zero unsealed attribute loss.
73|True|DegradedTransportWithLoss|Quarantine|3/1/0|-|ca9908a3384e21a3e202fd83adb1489f2de7c6cc4d18e14e74706c396aef90d9|Lossy quotient projection certified with sealed LossLedger over erased attributes ['audit_nonce', 'debug_note'].
74|False|TransportViolation|Reject|15/0/1|rec_74_0,rec_74_1,obstructed_collision,tenant_id,'ten_0',None,'<dropped_protected_field>'|-|Protected field 'tenant_id' was dropped from target projection ('rec_id', 'amount').
75|False|TransportViolation|Reject|15/0/1|rec_75_0,rec_75_1,obstructed_collision,tenant_id,'ten_0','ten_0',('ten_0',)|-|Protected determinant collision between 'rec_75_0' and 'rec_75_1' on ('tenant_id',).
76|True|TransportOk|Preserve|6/0/0|-|-|Projection preserves all protected determinants with zero unsealed attribute loss.
77|True|DegradedTransportWithLoss|Quarantine|28/1/0|-|86827fc71484e70edba4d024a1eca2736be053885f86e151072e3cbf828d9649|Lossy quotient projection certified with sealed LossLedger over erased attributes ['audit_nonce', 'debug_note'].
78|False|TransportViolation|Reject|21/0/1|rec_78_0,rec_78_1,obstructed_collision,tenant_id,'ten_0',None,'<dropped_protected_field>'|-|Protected field 'tenant_id' was dropped from target projection ('rec_id', 'amount').
79|False|TransportViolation|Reject|3/0/1|rec_79_0,rec_79_1,obstructed_collision,tenant_id,'ten_0','ten_0',('ten_0',)|-|Protected determinant collision between 'rec_79_0' and 'rec_79_1' on ('tenant_id',).
"#;

fn lines(text: &str) -> Vec<&str> {
    text.lines().filter(|l| !l.is_empty()).collect()
}

fn fd(det: &[&str], dep: &[&str]) -> FunctionalDependency {
    FunctionalDependency::new(attr_set(det.iter().copied()), attr_set(dep.iter().copied())).unwrap()
}

fn pairs(p: &[(&str, &str)]) -> Vec<(String, String)> {
    p.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect()
}

fn base_spec() -> NFKernelSpec {
    NFKernelSpec::new("nf.wdp.wdnf", "id", &["a", "b"], &["a"], &["b"])
}

fn adm_spec() -> NFKernelSpec {
    NFKernelSpec::new("nf.derivation.obnf", "id", &["a", "b", "c"], &["a"], &["b"])
}

fn coda(src: &[&str], tgt: &[&str], key: &str, prot: &[&str], cid: &str) -> NFKernelSpec {
    lower_coda_mur_to_kernel_spec(src, tgt, key, prot, cid, false)
}

/// The receipts of the Python matrix dump, in the dump's order.
fn matrix_receipts() -> Vec<(&'static str, KernelEvaluationReceipt)> {
    let ok = rows(json!([{"id": "r1", "a": 1, "b": 10}, {"id": "r2", "a": 2, "b": 20}]));
    let base = base_spec();
    let mut unrel = NFKernelSpec::new::<&str>("nf.derivation.obnf", "id", &["a", "b"], &["a"], &[]);
    unrel.require_support_floor = true;
    let adm = adm_spec();
    let fw_rows = rows(json!([
        {"id": "1", "k": "a", "v": 10, "extra": "x"},
        {"id": "2", "k": "b", "v": 20, "extra": "y"}
    ]));
    let heading = ["id", "k", "v", "extra"];
    let mut three = fw_rows.clone();
    three.push(row(json!({"id": "3", "k": "a", "v": 10, "extra": "z"})));
    vec![
        ("sub", evaluate_nf_kernel(&base, &rows(json!([{"id": "r1", "a": 1, "b": 10}])))),
        ("empty", evaluate_nf_kernel(&base, &[])),
        ("irr", evaluate_nf_kernel_with(&base, &ok, None, false)),
        ("self", evaluate_nf_kernel_with(&base, &ok, Some(&pairs(&[("r1", "r1")])), true)),
        (
            "ghost",
            evaluate_nf_kernel_with(
                &base,
                &rows(json!([{"id": "r1", "a": 5, "b": 50}, {"id": "r2", "a": 5, "b": 50}])),
                Some(&pairs(&[("r1", "r2")])),
                true,
            ),
        ),
        ("unrel", evaluate_nf_kernel(&unrel, &ok)),
        (
            "adm",
            evaluate_nf_kernel(
                &adm,
                &rows(json!([{"id": "r1", "a": 1, "b": 10, "c": "x"}, {"id": "r2", "a": 1, "b": 10, "c": "y"}])),
            ),
        ),
        (
            "obs",
            evaluate_nf_kernel(
                &adm,
                &rows(json!([{"id": "r1", "a": 1, "b": 10, "c": "x"}, {"id": "r2", "a": 1, "b": 99, "c": "y"}])),
            ),
        ),
        (
            "cut",
            evaluate_nf_kernel(
                &adm,
                &rows(json!([{"id": "r1", "a": 1, "b": 10, "c": "x"}, {"id": "r2", "a": 2, "b": 99, "c": "y"}])),
            ),
        ),
        (
            "missing",
            evaluate_nf_kernel(&adm, &rows(json!([{"id": "r1", "a": 1, "c": "x"}, {"id": "r2", "a": 2, "b": 99, "c": "y"}]))),
        ),
        ("nokey", evaluate_nf_kernel(&adm, &rows(json!([{"a": 1, "b": 2.5, "c": "x"}, {"a": 1, "b": 3, "c": "y"}])))),
        (
            "pairs",
            evaluate_nf_kernel_with(
                &adm,
                &rows(json!([{"id": "r1", "a": 1, "b": 10, "c": "x"}, {"id": "r2", "a": 2, "b": 10, "c": "y"}])),
                Some(&pairs(&[("r2", "r1"), ("r1", "r2")])),
                true,
            ),
        ),
        (
            "fw1",
            evaluate_nf_kernel(&lower_fd_to_kernel_spec(&fd(&["k"], &["v"]), "id", &heading, "nf.classical.bcnf", false), &fw_rows),
        ),
        ("fw2", evaluate_nf_kernel(&coda(&heading, &["id", "k", "v"], "id", &["id", "k"], "nf.coda.mur_transport"), &fw_rows)),
        ("drop", evaluate_nf_kernel(&coda(&["id", "k", "v"], &["id", "v"], "id", &["id", "k"], "nf.coda.mur_transport"), &fw_rows)),
        (
            "nullp",
            evaluate_nf_kernel(
                &coda(&["id", "k", "v"], &["id", "k", "v"], "id", &["k"], "nf.coda.mur_transport"),
                &[fw_rows[0].clone(), row(json!({"id": "2", "k": null, "v": 1}))],
            ),
        ),
        (
            "dupk",
            evaluate_nf_kernel(
                &coda(&["id", "k", "v"], &["id", "k", "v"], "id", &["k"], "nf.coda.mur_transport"),
                &[fw_rows[0].clone(), row(json!({"id": "2", "k": "a", "v": 1})), row(json!({"id": "3", "k": "a", "v": 1}))],
            ),
        ),
        (
            "nk",
            evaluate_nf_kernel(
                &coda(&["id", "k", "v"], &["id", "k", "v"], "id", &["id"], "nf.derivation.sernf"),
                &rows(json!([{"id": "1", "k": "a", "v": 1}, {"id": "2", "k": "a", "v": 1.0}])),
            ),
        ),
        ("nofd", evaluate_fds_via_kernel(&fw_rows, &[], "id", &heading, "nf.classical.bcnf")),
        (
            "twofd",
            evaluate_fds_via_kernel(&three, &[fd(&["k"], &["v"]), fd(&["v"], &["extra"])], "id", &heading, "nf.classical.bcnf"),
        ),
        ("ledger", evaluate_nf_kernel(&coda(&heading, &["id", "k"], "id", &["id", "k"], "nf.coda.mur_transport"), &fw_rows)),
    ]
}

#[test]
fn refusal_and_witness_matrix_matches_python_lines() {
    let got = matrix_receipts();
    let want = lines(PY_MATRIX);
    assert_eq!(got.len(), want.len());
    for ((tag, r), w) in got.iter().zip(want) {
        assert_eq!(receipt_line(tag, r), w);
        assert_firewall(r);
        assert_eq!(r.certified, r.admitted);
    }
}

#[test]
fn wdnf_and_obnf_kernel_refusal_and_witness_matrix() {
    // The assertions of test_wdnf_and_obnf_kernel_refusal_and_witness_matrix.
    let m: std::collections::BTreeMap<_, _> = matrix_receipts().into_iter().collect();
    let sub = &m["sub"];
    assert!(!sub.admitted);
    assert_eq!(sub.local_terminal, "SubsingletonCollapseRefusal");
    assert_eq!(sub.canonical_terminal, "Refuse");
    assert_eq!(sub.minimal_counterexample.as_ref().unwrap().witness_kind, "subsingleton_carrier");
    assert_eq!(m["irr"].local_terminal, "RequireIrreflexivityDeclaration");
    assert_eq!(m["irr"].canonical_terminal, "Refuse");
    let s = m["self"].minimal_counterexample.as_ref().unwrap();
    assert_eq!((s.left_id.as_str(), s.right_id.as_str(), s.witness_kind.as_str()), ("r1", "r1", "self_difference"));
    assert_eq!(m["self"].canonical_terminal, "Reject");
    assert_eq!(m["ghost"].local_terminal, "GhostDistinctionViolation");
    assert_eq!(m["ghost"].minimal_counterexample.as_ref().unwrap().witness_kind, "ghost_distinction");
    assert_eq!(m["unrel"].local_terminal, "RequireProtectedLawDeclaration");
    assert_eq!(m["unrel"].canonical_terminal, "Refuse");
    let adm = &m["adm"];
    assert!(adm.admitted);
    assert_eq!(adm.local_terminal, "AcceptAdmissibleCollision");
    assert_eq!(adm.admissible_collisions.len(), 1);
    assert_eq!((adm.admissible_collisions[0].left_id.as_str(), adm.admissible_collisions[0].right_id.as_str()), ("r1", "r2"));
    let obs = m["obs"].minimal_counterexample.as_ref().unwrap();
    assert_eq!(m["obs"].local_terminal, "PromoteToObstruction");
    assert_eq!((obs.left_id.as_str(), obs.right_id.as_str(), obs.feature.as_str()), ("r1", "r2", "b"));
    assert_eq!((obs.left_value.clone(), obs.right_value.clone()), (json!(10), json!(99)));
}

/// Python `check_instance_satisfies_fds` (multi_hop_composition.py), the
/// test's independent reference.
fn reference_satisfies(rows: &[Row], f: &FunctionalDependency) -> bool {
    let det: Vec<&String> = f.determinant.iter().collect();
    let dep: Vec<&String> = f.dependent.iter().collect();
    let mut seen: Vec<(Vec<Value>, Vec<Value>)> = Vec::new();
    for r in rows {
        if det.iter().chain(&dep).any(|c| !r.contains_key(*c)) {
            return false;
        }
        let dv: Vec<Value> = det.iter().map(|c| r[*c].clone()).collect();
        let pv: Vec<Value> = dep.iter().map(|c| r[*c].clone()).collect();
        let eq = |a: &[Value], b: &[Value]| a.iter().zip(b).all(|(x, y)| py_eq(x, y));
        if let Some(pos) = seen.iter().position(|(k, _)| eq(k, &dv)) {
            if !eq(&seen[pos].1, &pv) {
                return false;
            }
            seen[pos].1 = pv;
        } else {
            seen.push((dv, pv));
        }
    }
    true
}

#[test]
fn relational_fd_lowering_equivalence_and_minimal_witness_80_trials() {
    let mut rng = PyRandom::new(20261101);
    let heading = ["row_id", "dept", "role", "band", "salary", "office"];
    let candidate = ["dept", "role", "band", "salary", "office"];
    let want = lines(PY_FD);
    let (mut satisfied, mut violated) = (0, 0);
    for trial in 0..80usize {
        let det_size = rng.randint(1, 2) as usize;
        let mut det: Vec<&str> = rng.sample(&candidate[..3], det_size);
        det.sort();
        let rem: Vec<&str> = candidate.iter().copied().filter(|c| !det.contains(c)).collect();
        let k = rng.randint(1, 2) as usize;
        let mut dep: Vec<&str> = rng.sample(&rem, k);
        dep.sort();
        let f = fd(&det, &dep);
        let num_rows = rng.randint(5, 16);
        let inject = trial % 2 == 1;
        let mut det_map: Vec<(Vec<Value>, Row)> = Vec::new();
        let mut data: Vec<Row> = Vec::new();
        for r_idx in 0..num_rows {
            let mut r = row(json!({
                "row_id": format!("t{trial}_r{r_idx}"),
                "dept": rng.choice(&["eng", "sales", "ops"]),
                "role": rng.choice(&["ic", "mgr", "dir"]),
                "band": rng.choice(&["L4", "L5", "L6"]),
                "salary": rng.choice(&[100, 120, 150, 180]),
                "office": rng.choice(&["NYC", "SFO", "LON"]),
            }));
            let key: Vec<Value> = det.iter().map(|c| r[*c].clone()).collect();
            if !inject {
                if let Some((_, m)) = det_map.iter().find(|(k, _)| *k == key) {
                    for dc in &dep {
                        r.insert(dc.to_string(), m[*dc].clone());
                    }
                } else {
                    det_map.push((key, dep.iter().map(|dc| (dc.to_string(), r[*dc].clone())).collect()));
                }
            }
            data.push(r);
        }
        if inject {
            for dc in &det {
                let v = data[0][*dc].clone();
                data[1].insert(dc.to_string(), v);
            }
            let td = dep[0];
            let conflict = format!("{}_conflict", normal_forms::cochain::pyval::py_str(&data[0][td]));
            data[1].insert(td.to_string(), json!(conflict));
        }
        let ref_ok = reference_satisfies(&data, &f);
        let r = evaluate_fds_via_kernel(&data, std::slice::from_ref(&f), "row_id", &heading, "nf.classical.bcnf");
        assert_eq!(receipt_line(&trial.to_string(), &r), want[trial], "trial {trial}");
        assert_eq!(r.admitted, ref_ok, "trial {trial}");
        assert_firewall(&r);
        if ref_ok {
            satisfied += 1;
            assert_eq!(r.canonical_terminal, "Preserve");
            assert!(r.minimal_counterexample.is_none());
        } else {
            violated += 1;
            assert_eq!(r.canonical_terminal, "Reject");
            let cx = r.minimal_counterexample.as_ref().unwrap();
            let by_id = |name: &str| data.iter().find(|x| x["row_id"] == json!(name)).unwrap();
            let (l, rr) = (by_id(&cx.left_id), by_id(&cx.right_id));
            for dc in &det {
                assert!(py_eq(&l[*dc], &rr[*dc]));
            }
            assert!(dep.contains(&cx.feature.as_str()));
            assert!(!py_eq(&l[cx.feature.as_str()], &rr[cx.feature.as_str()]));
            assert!(py_eq(&cx.left_value, &l[cx.feature.as_str()]));
            assert!(py_eq(&cx.right_value, &rr[cx.feature.as_str()]));
        }
    }
    assert_eq!((satisfied, violated), (40, 40));
}

#[test]
fn coda_mur_lowering_equivalence_and_loss_ledger_80_trials() {
    let mut rng = PyRandom::new(20261102);
    let source = ["rec_id", "tenant_id", "amount", "audit_nonce", "debug_note"];
    let want = lines(PY_CODA);
    let (mut preserve, mut quarantine, mut reject) = (0, 0, 0);
    for trial in 0..80usize {
        let num_rows = rng.randint(3, 10);
        let mut data: Vec<Row> = (0..num_rows)
            .map(|idx| {
                let amount = rng.randint(10, 500);
                let nonce = rng.randint(1000, 9999);
                row(json!({
                    "rec_id": format!("rec_{trial}_{idx}"),
                    "tenant_id": format!("ten_{idx}"),
                    "amount": amount,
                    "audit_nonce": format!("nonce_{nonce}"),
                    "debug_note": format!("note_{idx}"),
                }))
            })
            .collect();
        let mode = trial % 4;
        let (tgt, prot): (Vec<&str>, Vec<&str>) = match mode {
            0 => (source.to_vec(), vec!["rec_id", "tenant_id"]),
            1 => (vec!["rec_id", "tenant_id", "amount"], vec!["rec_id", "tenant_id"]),
            2 => (vec!["rec_id", "amount"], vec!["rec_id", "tenant_id"]),
            _ => {
                let v = data[0]["tenant_id"].clone();
                data[1].insert("tenant_id".into(), v);
                (vec!["rec_id", "tenant_id", "amount"], vec!["tenant_id"])
            }
        };
        let spec = coda(&source, &tgt, "rec_id", &prot, "nf.coda.mur_transport");
        assert_eq!(spec.require_loss_ledger_on_admissible_collision, mode != 0);
        let r = evaluate_nf_kernel(&spec, &data);
        assert_eq!(receipt_line(&trial.to_string(), &r), want[trial], "trial {trial}");
        assert_firewall(&r);
        match mode {
            0 => {
                preserve += 1;
                assert_eq!((r.local_terminal.as_str(), r.canonical_terminal.as_str()), ("TransportOk", "Preserve"));
                assert!(r.loss_ledger.is_none());
            }
            1 => {
                quarantine += 1;
                assert_eq!(r.local_terminal, "DegradedTransportWithLoss");
                assert_eq!(r.canonical_terminal, "Quarantine");
                let ledger = r.loss_ledger.as_ref().unwrap();
                assert_eq!(verify_loss_ledger_integrity(ledger).unwrap(), (true, None));
                assert_eq!(ledger["erased_attributes"], json!(["audit_nonce", "debug_note"]));
                // Tampering with one erased value breaks the seal.
                let mut forged = ledger.clone();
                forged["entries"][0]["erased_fields"]["debug_note"] = json!("forged");
                assert!(!verify_loss_ledger_integrity(&forged).unwrap().0);
            }
            _ => {
                reject += 1;
                assert!(!r.admitted);
                assert_eq!((r.local_terminal.as_str(), r.canonical_terminal.as_str()), ("TransportViolation", "Reject"));
                assert!(r.minimal_counterexample.is_some());
            }
        }
    }
    assert_eq!((preserve, quarantine, reject), (20, 20, 40));
}

#[test]
fn authority_firewall_invariants_across_all_kernel_receipts() {
    let data = rows(json!([
        {"id": "1", "k": "a", "v": 10, "extra": "x"},
        {"id": "2", "k": "b", "v": 20, "extra": "y"}
    ]));
    let heading = ["id", "k", "v", "extra"];
    let specs = [
        lower_fd_to_kernel_spec(&fd(&["k"], &["v"]), "id", &heading, "nf.classical.bcnf", false),
        coda(&heading, &["id", "k", "v"], "id", &["id", "k"], "nf.coda.mur_transport"),
    ];
    for spec in &specs {
        let r = evaluate_nf_kernel(spec, &data);
        assert!(r.certified);
        assert_firewall(&r);
    }
}

#[test]
fn lowering_shapes_follow_python() {
    let spec = lower_fd_to_kernel_spec(&fd(&["b", "a"], &["d", "c"]), "id", &["id", "a", "b", "c", "d"], "nf.classical.3nf", true);
    assert_eq!(spec.collapse_fields, ["a", "b"]);
    assert_eq!(spec.protected_law_fields, ["c", "d"]);
    assert_eq!(spec.law_mode, LawMode::FunctionalDependency);
    assert!(spec.require_support_floor && !spec.require_loss_ledger_on_admissible_collision);
    let lossless = coda(&["id", "x"], &["x", "id"], "id", &["id"], "nf.coda.mur_transport");
    assert!(!lossless.require_loss_ledger_on_admissible_collision);
    assert_eq!(lossless.law_mode.as_str(), "representation_transport");
}

/// Property: on every small FD carrier over values {0, 1, 1.0, "1"}, the
/// kernel admits exactly when the reference check holds, and every obstructed
/// witness collides on X and differs on Y.
#[test]
fn fd_kernel_agrees_with_reference_on_small_boxes() {
    let vals = [json!(0), json!(1), json!(1.0), json!("1")];
    let f = fd(&["x"], &["y"]);
    let spec = lower_fd_to_kernel_spec(&f, "id", &["id", "x", "y"], "nf.classical.bcnf", false);
    let mut checked = 0;
    for a in 0..4usize.pow(4) {
        let pick = |i: usize| vals[(a / 4usize.pow(i as u32)) % 4].clone();
        let data = vec![
            row(json!({"id": "p", "x": pick(0), "y": pick(1)})),
            row(json!({"id": "q", "x": pick(2), "y": pick(3)})),
        ];
        let r = evaluate_nf_kernel(&spec, &data);
        assert_eq!(r.admitted, reference_satisfies(&data, &f));
        for w in &r.obstructed_collisions {
            assert!(!py_eq(&w.left_value, &w.right_value));
        }
        let ids: BTreeSet<_> = r.distinction_witnesses.iter().map(|w| (w.left_id.clone(), w.right_id.clone())).collect();
        assert!(ids.len() <= 1);
        checked += 1;
    }
    assert_eq!(checked, 256);
}
