"""Versioned structural condition index and proof-free transport for a closed fragment."""

import json
import os
import subprocess
from itertools import permutations
from pathlib import Path

from ..infrastructure.corpus_shards import _canonical_json as encode
from ..infrastructure.corpus_oleans import _sha256_file
from ..infrastructure.corpus_shards import _digest
from ..domain.generalize import anti_unify
from ..infrastructure.verify_elaborated import _peel_pi

SCHEMA = """
CREATE TABLE IF NOT EXISTS worker_condition(
 decl_id INTEGER, position INTEGER, role TEXT, key TEXT, canonical TEXT,
 PRIMARY KEY(decl_id,position));
CREATE INDEX IF NOT EXISTS condition_join ON worker_condition(role,key);
CREATE TABLE IF NOT EXISTS worker_normal(
 decl_id INTEGER PRIMARY KEY, bucket TEXT, normal TEXT, mapping TEXT, residual TEXT);
CREATE INDEX IF NOT EXISTS normal_join ON worker_normal(bucket);
CREATE TABLE IF NOT EXISTS worker_pair(
 lhs INTEGER,rhs INTEGER,kind TEXT,evidence TEXT,PRIMARY KEY(lhs,rhs,kind));
CREATE VIEW IF NOT EXISTS current_pair AS SELECT p.* FROM worker_pair p
 JOIN current_declaration l ON l.id=p.lhs JOIN current_declaration r ON r.id=p.rhs
 JOIN current_job j ON j.fingerprint=r.fingerprint AND j.stage='REPLAY' AND j.status='done';
"""

TRUE = ["c", [None, "True"], []]


def translate(t, names):
    """Replace de Bruijn references by their positions in a proposed telescope."""
    if t[0] == "v":
        if not 0 <= t[1] < len(names) or names[-1 - t[1]] is None:
            raise ValueError("unavailable binder")
        return ["ref", names[-1 - t[1]]]
    if t[0] == "@":
        return ["@", translate(t[1], names), translate(t[2], names)]
    if t[0] in ("c", "sort", "nat", "str"):
        return t
    raise ValueError("nested binder or unsupported expression")


def canonical(tree, universes):
    binders, goal = _peel_pi(tree)
    if len(binders) > 5:
        raise ValueError("permutation budget")
    keep = []
    for i, (kind, domain) in enumerate(binders):
        if kind == 0 and domain == TRUE:
            names = list(range(len(binders)))
            names[i] = None
            try:
                for j, (_, later) in enumerate(binders[i + 1 :], i + 1):
                    translate(later, names[:j])
                translate(goal, names)
                continue
            except ValueError:
                pass
        keep.append(i)
    best = None
    for order in permutations(keep):
        names = [None] * len(binders)
        domains = []
        try:
            for pos, i in enumerate(order):
                info, dom = binders[i]
                domains.append([info, translate(dom, names[:i])])
                names[i] = pos
            key = encode(["pi-unit/v1", universes, domains, translate(goal, names)])
        except ValueError:
            continue
        if best is None or key < best[0]:
            best = key, names
    if best is None:
        raise ValueError("no supported well-scoped permutation")
    return best


def render(t, context=()):
    """Closed allowlist. Never interpolate a name from the corpus."""
    if t[0] == "pi" and t[1] == 0:
        x = "_x" + str(len(context))
        return f"(∀ ({x} : {render(t[2], context)}), {render(t[3], (*context, x))})"
    if t[0] == "v" and 0 <= t[1] < len(context):
        return context[-1 - t[1]]
    if t == ["sort", ["0"]]:
        return "Prop"
    if t[0] == "@":
        return f"({render(t[1], context)} {render(t[2], context)})"
    if t[0] == "c" and t[1][0] is None:
        name = t[1][1]
        if name in ("Nat", "Bool", "True", "False", "And", "Or", "Iff") and t[2] == []:
            return "@" + name
        if name == "Eq" and t[2] in ([["0"]], [["s", ["0"]]]):
            return "@Eq.{" + ("0" if t[2] == [["0"]] else "1") + "}"
    raise ValueError("outside certificate vocabulary")


def transport(src, dst):
    xs = ["_x" + str(i) for i in range(len(dst))]
    args = ["True.intro" if i is None else xs[dst.index(i)] for i in src]
    return "fun " + " ".join(["h", *xs]) + " => " + " ".join(["h", *args])


def certificate(left, right):
    a, x = canonical(left, 0)
    b, y = canonical(right, 0)
    if a != b:
        raise ValueError("structural mismatch")
    return (
        f"theorem transported : {render(left)} ↔ {render(right)} :=\n"
        f"  ⟨{transport(x, y)}, {transport(y, x)}⟩\n#print axioms transported\n"
    )


def certify(left, right, compiler, path):
    try:
        code = certificate(left, right)
    except ValueError as exc:
        return {"status": "unsupported", "reason": str(exc)}
    return check_transport(code, compiler, path)


def certify_identity(db, lhs, rhs, receipt, path):
    """Transport identical monomorphic types through the current imported closure."""
    from ..infrastructure.reconstruction import CHECKER_SOURCE
    from ..infrastructure.verify_env import _module_relpath
    from ..infrastructure.verify_names import validate_name

    rows = db.execute(
        """SELECT d.name,d.module,d.record_json,d.universe_count,j.result
        FROM current_declaration d JOIN current_job j ON j.fingerprint=d.fingerprint
        WHERE j.stage='INDEX' AND d.id IN (?,?) ORDER BY d.id""",
        (lhs, rhs),
    ).fetchall()
    if (
        len(rows) != 2
        or any(r["universe_count"] for r in rows)
        or json.loads(rows[0]["record_json"])["type_tree"]
        != json.loads(rows[1]["record_json"])["type_tree"]
    ):
        return {"status": "unsupported", "reason": "requires two identical closed types"}
    spec = receipt["spec"]
    try:
        module = validate_name(spec["modules"][0])
        names = [validate_name(row["name"]) for row in rows]
        owners = [validate_name(row["module"]) for row in rows]
    except ValueError as exc:
        return {"status": "unsupported", "reason": str(exc)}
    for row, owner in zip(rows, owners):
        member = json.loads(row["result"])
        imported = Path(spec["artifact_root"]) / _module_relpath(owner, ".olean")
        if receipt["artifacts"].get(str(imported)) != member["artifacts"][member["artifact"]]:
            return {"status": "unsupported", "reason": "different build closures"}
    # The proof is fixed. It does not specialize on either declaration value.
    code = f"""import {module}
{CHECKER_SOURCE}
theorem transported : (type_of% @_root_.{names[0]}) ↔ (type_of% @_root_.{names[1]}) := Iff.rfl
run_cmd do
  let env := (← getEnv).setExporting false
  let some (.thmInfo proof) := env.find? `transported | throwError "missing proof"
  let mut target := none
  for (name, owner) in #[(`{names[0]}, `{owners[0]}), (`{names[1]}, `{owners[1]})] do
    let some (.thmInfo t) := env.find? name | throwError "missing target"
    let some idx := env.getModuleIdxFor? name | throwError "missing owner"
    unless env.header.moduleNames[idx.toNat]? == some owner do throwError "wrong owner"
    unless t.levelParams.isEmpty do throwError "open universes"
    if let some prior := target then
      unless t.type == prior do throwError "different types"
    target := some t.type
    let roots := proof.value.getUsedConstants ++ proof.type.getUsedConstants
    if let .error msg := AlephIR.Reconstruct.support env name roots then throwError msg
#print axioms transported
"""
    return check_transport(
        code, spec["lean_bin"], path, dict(os.environ, LEAN_PATH=os.pathsep.join(spec["lean_path"]))
    )


def check_transport(code, compiler, path, env=None):
    path.write_text(code, encoding="utf-8")
    proc = subprocess.run(
        [compiler, "-DwarningAsError=true", str(path)],
        cwd=path.parent,
        env=env,
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )
    checked = proc.returncode == 0 and "'transported' does not depend on any axioms" in proc.stdout
    return {
        "status": "CHECKED" if checked else "FAILED",
        "source": code,
        "sha256": _sha256_file(path),
        "log": (proc.stdout + proc.stderr)[:2000],
    }


def normalize(db, fp, receipt, work):
    db.executescript(SCHEMA)
    skeletons = {}
    pairs = []
    with db:
        for row in db.execute(
            "SELECT * FROM current_declaration WHERE fingerprint=? ORDER BY id", (fp,)
        ):
            rec = json.loads(row["record_json"])
            i, tree, u = row["id"], rec["type_tree"], row["universe_count"]
            binders, goal = _peel_pi(tree)
            ctx = []
            for pos, (kind, expr) in enumerate([*binders, (None, goal)]):
                role = {None: "conclusion", 3: "instance"}.get(kind, "domain")
                value = ["context/v1", u, ctx, kind, expr]
                db.execute(
                    "INSERT OR REPLACE INTO worker_condition VALUES (?,?,?,?,?)",
                    (i, pos, role, _digest(value), encode(value)),
                )
                ctx.append([kind, expr])
            if row["kind"] != "theorem":
                continue
            try:
                key, mapping = canonical(tree, u)
                bucket = _digest(key)
                error = None
                # Use one representative, including earlier completed shards.
                # A bucket hit alone can never qualify a pair.
                match = db.execute(
                    """SELECT d.id,d.record_json FROM worker_normal n
                     JOIN current_declaration d ON d.id=n.decl_id
                     WHERE n.bucket=? AND n.normal=? AND d.id!=?
                     AND (d.fingerprint!=? OR d.id<?)
                     ORDER BY d.id LIMIT 1""",
                    (bucket, key, i, fp, i),
                ).fetchone()
                if match:
                    pairs.append((match[0], i, json.loads(match[1])["type_tree"], tree))
            except ValueError as exc:
                key = mapping = bucket = None
                error = str(exc)
            db.execute(
                "INSERT OR REPLACE INTO worker_normal VALUES (?,?,?,?,?)",
                (i, bucket, key, encode(mapping), error),
            )
            j, other = skeletons.setdefault((u, row["skeleton_key"]), (i, tree))
            if j != i:
                proposal = anti_unify(other, tree)
                db.execute(
                    "INSERT OR REPLACE INTO worker_pair VALUES (?,?,?,?)",
                    (j, i, "LGG", encode(proposal)),
                )
    for n, (j, i, left, right) in enumerate(pairs):
        result = (
            certify(left, right, receipt["spec"]["lean_bin"], work / f"Pair{n}.lean")
            if n < 12
            else {"status": "budget"}
        )
        if result["status"] == "unsupported" and left == right:
            result = certify_identity(db, j, i, receipt, work / f"Pair{n}.lean")
        with db:
            db.execute(
                "INSERT OR REPLACE INTO worker_pair VALUES (?,?,?,?)",
                (j, i, "transport", encode(result)),
            )
    return len(pairs)


def metrics(db, verifier):
    result = {}
    result["unique_conditions"] = db.execute("""SELECT count(DISTINCT canonical)
      FROM worker_condition c JOIN current_declaration d ON c.decl_id=d.id""").fetchone()[0]
    result["candidate_pairs"], result["certified_pairs"] = db.execute("""SELECT count(*),
      count(CASE WHEN json_extract(evidence,'$.status')='CHECKED' THEN 1 END)
      FROM current_pair WHERE kind='transport'""").fetchone()
    result["candidate_generators"], result["verified_generators"] = db.execute(
        """
      SELECT count(DISTINCT construction),count(DISTINCT CASE WHEN a.status='CHECKED' THEN construction END)
      FROM reconstruction_attempt a JOIN current_declaration d ON a.decl_id=d.id
      JOIN current_job j ON j.fingerprint=d.fingerprint AND j.stage='REPLAY' AND j.status='done'
      WHERE a.verifier_sha256=?""",
        (verifier,),
    ).fetchone()
    return result


def query(db, kind, name):
    """Structural leads only. Comparisons use payload equality as well as digests."""
    if kind in ("domain", "conclusion", "instance"):
        return db.execute(
            """SELECT DISTINCT b.module,b.name FROM current_declaration a
          JOIN worker_condition x ON x.decl_id=a.id JOIN worker_condition y
          ON x.role=y.role AND x.key=y.key AND x.canonical=y.canonical
          JOIN current_declaration b ON y.decl_id=b.id
          WHERE x.role=? AND a.name=? AND a.id!=b.id ORDER BY 1,2""",
            (kind, name),
        )
    if kind in ("proof", "value", "type"):
        return db.execute(
            """SELECT DISTINCT d.module,d.name FROM current_declaration d
          JOIN decl_dep e ON d.id=e.decl_id WHERE e.target_name=? AND
          (CASE WHEN e.slot='type' THEN 'type' WHEN d.kind='theorem' THEN 'proof'
          ELSE 'value' END)=? ORDER BY 1,2""",
            (name, kind),
        )
    if kind == "affected":
        return db.execute(
            """WITH RECURSIVE callers(name) AS (SELECT ? UNION
          SELECT d.name FROM current_declaration d JOIN decl_dep e ON e.decl_id=d.id
          JOIN callers c ON c.name=e.target_name)
          SELECT module,name FROM current_declaration WHERE name IN callers ORDER BY 1,2""",
            (name,),
        )
    if kind == "skeleton":
        return db.execute(
            """SELECT DISTINCT b.module,b.name FROM current_declaration a
          JOIN current_declaration b USING(skeleton_key) WHERE a.name=? AND a.id!=b.id ORDER BY 1,2""",
            (name,),
        )
    if kind == "mechanism":
        from ..infrastructure.reconstruction import VERIFIER_SHA256

        return db.execute(
            """SELECT DISTINCT b.module,b.name FROM current_declaration a
          JOIN reconstruction_attempt x ON a.id=x.decl_id JOIN reconstruction_attempt y
          ON x.construction=y.construction AND y.verifier_sha256=x.verifier_sha256
          JOIN current_declaration b ON b.id=y.decl_id
          WHERE a.name=? AND a.id!=b.id AND x.verifier_sha256=? ORDER BY 1,2""",
            (name, VERIFIER_SHA256),
        )
    if kind == "generalization":
        return db.execute(
            """SELECT DISTINCT b.module,b.name FROM current_pair p
          JOIN current_declaration a ON a.id IN (p.lhs,p.rhs)
          JOIN current_declaration b ON b.id IN (p.lhs,p.rhs)
          WHERE a.name=? AND a.id!=b.id AND p.kind='LGG'
          AND json_extract(p.evidence,'$.reconstructs')=1 ORDER BY 1,2""",
            (name,),
        )
    return db.execute(
        """SELECT DISTINCT b.module,b.name FROM current_declaration a
      JOIN worker_normal x ON a.id=x.decl_id JOIN worker_normal y
      ON x.bucket=y.bucket AND x.normal=y.normal JOIN current_declaration b ON b.id=y.decl_id
      WHERE a.name=? AND a.id!=b.id AND
      ((?='permutation' AND json_array_length(x.mapping)=json_array_length(y.mapping)
        AND x.mapping!=y.mapping AND instr(x.mapping,'null')=0 AND instr(y.mapping,'null')=0)
       OR (?='extra-true' AND abs(json_array_length(x.mapping)-json_array_length(y.mapping))=1))
      ORDER BY 1,2""",
        (name, kind, kind),
    )
