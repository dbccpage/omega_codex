"""Update the count literals in tests after registering the wave (values derived from the DAG and audit)."""
import json, re, sys
from pathlib import Path
repo = Path(sys.argv[1]); old = json.loads(sys.argv[2])   # old counts: {"total":400,"der":345,"owe":45,"adm":523,"inv":234,"perf":340,"cond":4,"non":56}
dag = json.loads((repo/"dag/derivation_dag.json").read_text(encoding="utf-8"))
aud = json.loads((repo/"dag/tripartite_correspondence_audit.json").read_text(encoding="utf-8"))["summary"]
c = {"total": len(dag["nodes"]), "der": dag["buckets"]["DERIVED"]["count"], "owe": dag["buckets"]["OWED"]["count"],
     "adm": sum(1 for e in dag["edges"] if e["kind"] == "requires_admission"), "inv": len(dag["lean_inventory"]), "edges": len(dag["edges"]),
     "thm": sum(x["theorems_checked"] for x in dag["lean_inventory"]),
     "py": aud["python_unique_check_scripts"], "perf": aud["perfected_count"], "cond": aud["conditionally_perfected_count"], "non": aud["non_perfected_count"]}
aud_cond = sorted(json.loads((repo/"dag/tripartite_correspondence_audit.json").read_text(encoding="utf-8"))["conditionally_perfected_nodes"], key=lambda x: int(x[4:]))
new_owed = sorted((n["id"] for n in dag["nodes"] if n["bucket"] == "OWED" and n["id"].startswith("OWE-")), key=lambda x: int(x[4:]))
o, n = old, c
R = [  # (file, regex, replacement)
 ("*", rf'\["total_nodes"\], {o["total"]}\)', f'["total_nodes"], {n["total"]})'),
 ("*", rf'\["total_edges"\], {o["edges"]}\)', f'["total_edges"], {n["edges"]})'),
 ("*", rf'len\(self\.dag\["edges"\]\), {o["edges"]}\)', f'len(self.dag["edges"]), {n["edges"]})'),
 ("*", rf'\["lean_modules_verified"\], {o["inv"]}\)', f'["lean_modules_verified"], {n["inv"]})'),
 ("*", rf'\b{o["thm"]}\b', f'{n["thm"]}'),
 ("*", rf'\["lean_formalized_total_modules"\], {o["inv"]}\)', f'["lean_formalized_total_modules"], {n["inv"]})'),
 ("*", rf'\["perfected_count"\], {o["perf"]}\)', f'["perfected_count"], {n["perf"]})'),
 ("*", rf'\["conditionally_perfected_count"\], {o["cond"]}\)', f'["conditionally_perfected_count"], {n["cond"]})'),
 ("*", rf'len\(dropped\), {o["adm"]-1}\)', f'len(dropped), {n["adm"]-1})'),
 ("*", rf'len\(dups\), {o["edges"]+1}\)', f'len(dups), {n["edges"]+1})'),
 ("*", r'\{"DER-12", "DER-22", "DER-23", "DER-82"\}', "{" + ", ".join(f'"{x}"' for x in aud_cond) + "}"),
 ("*", rf'\["python_unique_check_scripts"\], {o["py"]}\)', f'["python_unique_check_scripts"], {n["py"]})'),
 ("*", rf'\["total_lean_theorems"\], {o["thm"]}\)', f'["total_lean_theorems"], {n["thm"]})'),
 ("*", rf'\["requires_admission_edges"\], {o["adm"]}\)', f'["requires_admission_edges"], {n["adm"]})'),
 ("*", rf'\{{"DERIVED": {o["der"]}, "OWED": {o["owe"]}, "IMAGINED": 10\}}', f'{{"DERIVED": {n["der"]}, "OWED": {n["owe"]}, "IMAGINED": 10}}'),
 ("*", rf'len\((order|seen|dag_ids|dag_node_ids|catalog_node_ids)\), {o["total"]}\)', rf'len(\1), {n["total"]})'),
 ("*", rf'len\(adm_edges\), {o["adm"]}\)', f'len(adm_edges), {n["adm"]})'),
 ("*", rf'All {o["adm"]} admission edges', f'All {n["adm"]} admission edges'),
 ("*", rf'\["non_perfected_count"\], {o["non"]}\)', f'["non_perfected_count"], {n["non"]})'),
 ("*", rf'len\(non_perfected\), {o["non"]}\)', f'len(non_perfected), {n["non"]})'),
 ("*", rf'len\(perfected\), {o["perf"]}\)', f'len(perfected), {n["perf"]})'),
 ("*", rf'len\(cond_perfected\), {o["cond"]}\)', f'len(cond_perfected), {n["cond"]})'),
 ("*", rf'\["total_nodes_audited"\], {o["total"]}\)', f'["total_nodes_audited"], {n["total"]})'),
 ("*", rf'calc_non_perf, {o["total"]}\)', f'calc_non_perf, {n["total"]})'),
 ("*", rf'len\(self\.dag\["lean_inventory"\]\), {o["inv"]}\)', f'len(self.dag["lean_inventory"]), {n["inv"]})'),
 ("*", rf'len\(dropped\), {o["owe"]-1}\)', f'len(dropped), {n["owe"]-1})'),
 ("*", rf'declared=11, actual={o["owe"]}"', f'declared=11, actual={n["owe"]}"'),
 ("*", rf'declared=999, actual={o["der"]}"', f'declared=999, actual={n["der"]}"'),
 ("*", rf'declared={o["owe"]}, actual={o["owe"]-1}"', f'declared={n["owe"]}, actual={n["owe"]-1}"'),
 ("*", rf'"DERIVED": {o["der"]-1}, "OWED": {o["owe"]}, "IMAGINED": 10\}}', f'"DERIVED": {n["der"]-1}, "OWED": {n["owe"]}, "IMAGINED": 10}}'),
 ("*", rf'bad_buckets\["DERIVED"\], {o["der"]}\)', f'bad_buckets["DERIVED"], {n["der"]})'),
]
files = ["test_derivation_dag.py", "test_adversarial_dag_stress.py", "test_dag_mutations.py", "test_e2e_wdp_suite.py",
         "test_test_gap_catalog.py", "test_tripartite_correspondence_audit.py"]
for f in files:
    p = repo/"tests"/f; raw = p.read_bytes(); crlf = b"\r\n" in raw; s = raw.decode("utf-8"); t = s
    for _, rx, rep in R:
        t = re.sub(rx, rep, t)
    # expected OWED id set in test_e2e_wdp_suite
    m = re.search(r'"OWE-42", "OWE-43", "OWE-44", "OWE-45", "OWE-46"\s*\n', t)
    if m and "OWE-51" not in t:
        extra = [x for x in new_owed if int(x[4:]) > 46]
        lines = "".join(",\n            " + ", ".join(f'"{x}"' for x in extra[i:i+6]) for i in range(0, len(extra), 6))
        t = t[:m.start()] + '"OWE-42", "OWE-43", "OWE-44", "OWE-45", "OWE-46"' + lines + "\n" + t[m.end():]
    if t != s:
        p.write_bytes(t.encode("utf-8")); print("updated", f)
print(c)
