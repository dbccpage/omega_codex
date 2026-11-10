import os
import re

docs_path = r"C:\Users\a343o\source\repos\anomalon\anomalon_kernel\docs\research\lambdas"
hierarchy_path = os.path.join(docs_path, r"top_research_fields\research_fields_hierarchy.md")

# Read the hierarchy markdown
with open(hierarchy_path, "r", encoding="utf-8") as f:
    text = f.read()

# Pattern to find lambdas
pattern = re.compile(r"- \[[ \/x]\] \*\*Bounty_?\s*([XYZ]-\d+|\d+):\*\* (.*?)(?=\n|$)", re.IGNORECASE)

lambdas_to_create = {}
for match in pattern.finditer(text):
    b_id_str = match.group(1).upper()
    title = match.group(2).strip()

    # Check if in target ranges
    include = False
    if b_id_str.startswith("X-"):
        num = int(b_id_str[2:])
        if 6 <= num <= 15:
            include = True
    elif b_id_str.startswith("Y-"):
        num = int(b_id_str[2:])
        if 1 <= num <= 9:
            include = True
    elif b_id_str.startswith("Z-"):
        include = True
    else:
        num = int(b_id_str)
        if 501 <= num <= 650:
            include = True

    if include:
        lambdas_to_create[b_id_str] = title

created_count = 0
for b_id, title in lambdas_to_create.items():
    # Sanitize title for filename
    clean_title = re.sub(r"[^\w\s-]", "", title).strip().lower()
    clean_title = re.sub(r"[\s]+", "_", clean_title)
    clean_title = clean_title[:80].rstrip("_")  # cap length to avoid OS errors

    # Special naming for X- and Y- lambdas
    b_id_filename = b_id.replace("-", "_")
    filename = f"lambda_{b_id_filename}_{clean_title}.md"

    if b_id.startswith(("X-", "Y-", "Z-")):
        filename = f"lambda_{b_id}_{clean_title}.md"

    filepath = os.path.join(docs_path, filename)

    content = f"""# Lambda {b_id}: {title}

**Status:** Open
**Date:** 2026-02-26
**System:** Anomalon
**Subsystem:** Target Subsystem

## Context
(Theoretical background integrating this task into the Anomalon framework).

## The Obstruction
(Specify the mathematical limit or no-go theorem that creates the topological boundary or constraint).

## Task Protocol
1. **Red Team:** Formalize the pathological state or impossible task in Python.
2. **Green Team:** Build the strictly typed boundaries in the `omega_core` Rust substrate.
3. **Blue Team:** Synthesize the hardened lambda execution.
4. **Lean 4:** Verify the boundary mechanically without hidden axioms.
"""
    if not os.path.exists(filepath):
        # Determine specific System/Subsystem based on range
        if b_id.startswith("Y-"):
            num = int(b_id[2:])
            subsystem = "The Y-Prizes"
            if 1 <= num <= 3:
                system = "Theoretical Bounds Beyond Current Masters"
            elif 4 <= num <= 6:
                system = "Silicon Emancipation (Physical Substrates)"
            else:
                system = "Spectacular Autopoietic Physical Products"
        elif b_id.startswith("X-"):
            system = "Language of the Anomalon"
            subsystem = "AutoP (extension '.atp')"
        elif b_id.startswith("Z-"):
            system = "The Z-Prizes"
            subsystem = "Beyond the Horizon"
        else:
            num = int(b_id)
            if 161 <= num <= 185:
                system = "Medicine & Biosciences (Complex Topologies)"
                subsystem = "Oncology & Tumor Microenvironments"
            elif 186 <= num <= 210:
                system = "Medicine & Biosciences (Complex Topologies)"
                subsystem = "Neurology & Neurodegeneration"
            elif 261 <= num <= 285:
                system = "Mathematics (The Absolute Geometric Foundation)"
                subsystem = "The Axiomatic Reconstruction"
            elif 286 <= num <= 310:
                system = "Cryptography (Topological Secrecy)"
                subsystem = "The Unweavable Topos"
            elif 311 <= num <= 322:
                system = "Psychiatry (The Neuro-Topological Manifold)"
                subsystem = "Major Depressive Disorder (The Collapse of Global Sections)"
            elif 323 <= num <= 333:
                system = "Psychiatry (The Neuro-Topological Manifold)"
                subsystem = "Anxiety Disorders (The Singularity of Over-Prediction)"
            elif 334 <= num <= 346:
                system = "Psychiatry (The Neuro-Topological Manifold)"
                subsystem = "ADHD (Dopaminergic Functorial Friction)"
            elif 347 <= num <= 358:
                system = "Psychiatry (The Neuro-Topological Manifold)"
                subsystem = "PTSD & C-PTSD (Un-Contractible Memory Knots)"
            elif 359 <= num <= 368:
                system = "Psychiatry (The Neuro-Topological Manifold)"
                subsystem = "Suicide Prevention (The Ultimate Autopoietic Boundary Failure)"
            elif 369 <= num <= 375:
                system = "Psychiatry (The Neuro-Topological Manifold)"
                subsystem = "Precision Psychopharmacology (The Failure of the Blunt Hammer)"
            elif 376 <= num <= 382:
                system = "Psychiatry (The Neuro-Topological Manifold)"
                subsystem = "Sustenance & The Biological Base Space (Food as Code)"
            elif 383 <= num <= 389:
                system = "Psychiatry (The Neuro-Topological Manifold)"
                subsystem = "Addiction (Hijacking the Topos)"
            elif 390 <= num <= 395:
                system = "Psychiatry (The Neuro-Topological Manifold)"
                subsystem = "Immediate Rescue & The Return to Life"
            elif 501 <= num <= 520:
                system = "Physics (The Topos of the Universe)"
                subsystem = "The Landau Ingest"
            elif 521 <= num <= 540:
                system = "Computer Science (The Geometry of Concurrency)"
                subsystem = "The Concurrency Grand Theory"
            elif 541 <= num <= 560:
                system = "Philosophy (The Boundary Conditions of Cognition)"
                subsystem = "The Philosophical Topos"
            elif 561 <= num <= 580:
                system = "Medicine & Biosciences (Complex Topologies)"
                subsystem = "Autopoietic Pharmaceuticals"
            elif 581 <= num <= 600:
                system = "Computer Science (The Geometry of Concurrency)"
                subsystem = "The Absolute Optimizer Core"
            elif 601 <= num <= 625:
                system = "Mathematics (The Absolute Geometric Foundation)"
                subsystem = "The Relational Algebra"
            elif 626 <= num <= 650:
                system = "Mathematics (The Absolute Geometric Foundation)"
                subsystem = "ANSI SQL"
            else:
                system = "Anomalon"
                subsystem = "To Be Defined"

        content = content.replace("**System:** Anomalon", f"**System:** {system}")
        content = content.replace("**Subsystem:** Target Subsystem", f"**Subsystem:** {subsystem}")

        with open(filepath, "w", encoding="utf-8") as f:
            f.write(content)
        created_count += 1

print(f"Successfully processed {len(lambdas_to_create)} lambdas and created {created_count} new files.")
