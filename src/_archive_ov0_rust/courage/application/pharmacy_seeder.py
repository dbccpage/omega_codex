import os
import json
import glob
from collections import defaultdict
import datetime
import re

# Paths
ROOT_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
COURAGE_INTEL_DIR = os.path.join(ROOT_DIR, "courage", ".intelligence")
PHARMACY_LIB_DIR = os.path.join(ROOT_DIR, "omega_core", "src", "omega_engine_os", ".intelligence", ".pharmacy", ".library")

def clean_failure_mode(fm):
    # e.g. "H^1 semantic detachment: some explanation" -> "h_1_semantic_detachment"
    fm = fm.split(":")[0].strip().lower()
    fm = re.sub(r'[^a-z0-9]', '_', fm)
    fm = re.sub(r'_+', '_', fm).strip('_')
    return fm

def infer_domain(failure_class):
    if "semantic" in failure_class or "meaning" in failure_class:
        return "sem"
    elif "formal" in failure_class or "bound" in failure_class or "math" in failure_class:
        return "formal"
    elif "struct" in failure_class:
        return "struct"
    elif "parse" in failure_class or "syntax" in failure_class:
        return "comp"
    else:
        return "sem" # default

def generate_short_code(domain, failure_class):
    parts = [p for p in failure_class.split('_') if p]
    if len(parts) >= 2:
        suffix = f"{parts[0][:4].upper()}_{parts[1][:6].upper()}"
    elif len(parts) == 1:
        suffix = parts[0][:8].upper()
    else:
        suffix = "ERR"
    return f"{domain.upper()}_{suffix}"

def load_legacy_data():
    failures = defaultdict(lambda: {"count": 0, "descriptions": [], "severity": 0})

    # 1. Pontius Pilate
    pp_file = os.path.join(COURAGE_INTEL_DIR, ".knowledge", "pontius_pilate_crystallizations.jsonl")
    if os.path.exists(pp_file):
        with open(pp_file, 'r', encoding='utf-8') as f:
            for line in f:
                if not line.strip(): continue
                data = json.loads(line)
                for fm in data.get("failure_modes", []):
                    clean_fm = clean_failure_mode(fm)
                    if not clean_fm: continue
                    failures[clean_fm]["count"] += 1
                    failures[clean_fm]["severity"] = max(failures[clean_fm]["severity"], 3)
                    
                    cryst = data.get("crystallization", {})
                    if isinstance(cryst, dict):
                        defs = cryst.get("structural_deficiencies", [])
                        if defs:
                            failures[clean_fm]["descriptions"].extend(defs)
                        else:
                            # Try raw
                            raw = cryst.get("raw_response", "")
                            if raw:
                                # extract structural_deficiencies from raw string if json
                                pass

    # 2. Antibodies
    anti_path = os.path.join(COURAGE_INTEL_DIR, ".antibodies", "*.json")
    for fpath in glob.glob(anti_path):
        with open(fpath, 'r', encoding='utf-8') as f:
            data = json.loads(f.read())
            cat = clean_failure_mode(data.get("category", os.path.basename(fpath).replace('.json', '')))
            freq = data.get("frequency", 1)
            desc = data.get("constraint", "")
            failures[cat]["count"] += freq
            failures[cat]["severity"] = max(failures[cat]["severity"], 4)
            if desc:
                failures[cat]["descriptions"].append(desc)

    # 3. Node Failure Motifs (Deprecated - handed by PIIS now)
    return failures

def seed_catalog():
    os.makedirs(PHARMACY_LIB_DIR, exist_ok=True)
    failures = load_legacy_data()

    catalogs_by_domain = defaultdict(list)

    for failure_class, info in failures.items():
        count = info["count"]
        if count < 2:
            continue  # Noise filter

        domain = infer_domain(failure_class)
        am_id = f"am_{domain}_{failure_class}_v1"
        dis_name = " ".join(word.capitalize() for word in failure_class.split('_'))

        # Grab a description
        desc = "No description available."
        if info["descriptions"]:
            # Grab the longest or most descriptive
            info["descriptions"].sort(key=len, reverse=True)
            desc = info["descriptions"][0]
            # Strip excessive length if needed
            if len(desc) > 255:
                desc = desc[:252] + "..."

        anti_morphism = {
            "anti_morphism_id": am_id,
            "display_name": dis_name,
            "domain": domain,
            "subdomain": "legacy_import",
            "failure_class": failure_class,
            "failure_code": generate_short_code(domain, failure_class),
            "description": desc,
            "times_seen": count,
            "distinct_runs": count, # approximate
            "distinct_traces": count,
            "severity_summary": {
                "avg": round(info["severity"] * 0.8, 1),
                "max": info["severity"]
            },
            "score": count * info["severity"],
            "minimum_recurrence_required": 3,
            "operatorizability": "repairable" if "parse" not in failure_class else "fatal",
            "candidate_operator_ids": [],
            "runtime_action": "repair" if "parse" not in failure_class else "abort",
            "pharmacy_status": "candidate"
        }
        catalogs_by_domain[domain].append(anti_morphism)

    # Write out domain catalogs
    for domain, ams in catalogs_by_domain.items():
        # Sort by frequency
        ams.sort(key=lambda x: x["times_seen"], reverse=True)
        catalog_path = os.path.join(PHARMACY_LIB_DIR, f"{domain}_catalog.json")
        
        # Load existing if any
        existing_ams = []
        if os.path.exists(catalog_path):
            try:
                with open(catalog_path, 'r', encoding='utf-8') as f:
                    existing_data = json.load(f)
                    if "domains" in existing_data and domain in existing_data["domains"]:
                        existing_ams = existing_data["domains"][domain].get("anti_morphisms", [])
            except:
                pass
        
        # Merge prioritizing existing by ID
        existing_ids = {am["anti_morphism_id"] for am in existing_ams}
        final_ams = list(existing_ams)
        for am in ams:
            if am["anti_morphism_id"] not in existing_ids:
                final_ams.append(am)
                
        out_data = {
            "catalog_version": "1.0.0",
            "updated_at": datetime.datetime.utcnow().isoformat() + "Z",
            "domains": {
                domain: {
                    "anti_morphisms": final_ams
                }
            }
        }
        
        with open(catalog_path, 'w', encoding='utf-8') as f:
            json.dump(out_data, f, indent=2)

    print(f"Catalog seeding complete. Processed {len(failures)} raw classes into {sum(len(v) for v in catalogs_by_domain.values())} distinct AntiMorphism categories.")

if __name__ == "__main__":
    seed_catalog()
