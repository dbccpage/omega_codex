"""Build the printable overview alongside the detailed Atlas map.

Run python ops/atlas/build_wall_map.py after refreshing the HTML and pictured
steps TSV. The SVG uses only the Python standard library. Inkscape exports the
same drawing as a single 36 × 24 inch vector PDF.
"""
import csv
import json
import math
from pathlib import Path
import subprocess
from xml.etree import ElementTree as ET

from build_reconstruction_edition import read_edition

ATLAS = Path(__file__).resolve().parents[2] / "atlas"
SVG = "http://www.w3.org/2000/svg"
XLINK = "http://www.w3.org/1999/xlink"
ET.register_namespace("", SVG)
ET.register_namespace("xlink", XLINK)

PAPER = "#fbf8ef"
INK = "#173a37"
MUTED = "#465e56"
GREEN = "#26745d"
GOLD = "#94651c"
RUST = "#a54427"
OTHER = "#84928c"
RULE = "#b7c6b9"
SANS = "DM Sans, Liberation Sans, sans-serif"
SERIF = "Baskervville, Noto Serif, serif"
MONO = "IBM Plex Mono, DejaVu Sans Mono, monospace"

# Selection and captions are editorial. All statuses, counts and drawn edges
# below are resolved against the snapshot carried by the interactive map.
RUNGS = [
    ("OWE-203", "To read U0 as a bit, choose an end and decide equality."),
    ("DER-183", "The partner flips a bit. NAND supplies conjunction."),
    ("DER-500", "An injective step, fresh origin and induction recover counting."),
    ("DER-16111", "Finite block counts extend to rates on real-analysis terms."),
    ("DER-600", "Decide sameness with finite contexts and decidable readings."),
    ("DER-14302", "Witnessed paths retain the symmetries of a presentation."),
    ("DER-14901", "A rewrite system checks reach. Self-hosting stays open."),
]
EXIT = {
    "MET_WITH_BORROWED_TWO": ("BORROWED TWO", GOLD),
    "MET_WITH_PRICED_EXCLUDED_MIDDLE": ("LOGIC PRICED", GOLD),
    "PARTLY_MET": ("PARTLY MET", RUST),
    "MET_FOR_FINITE": ("FINITE CLASS", GREEN),
    "NOT_MET": ("EXIT OPEN", RUST),
}
HOST_INPUTS = {
    "OWE-01": ("The formal host", "Lean core supplies the language and its rules."),
    "DER-800": ("Order an unordered pair", "Choosing an order uniformly costs BinarySelection."),
    "DER-402": ("Read off an ordered edge", "Uniform extraction of the pointing costs UniqueChoice."),
    "DER-400": ("Locate a difference", "Each cell costs excluded middle plus unique choice into Bool."),
    "DER-14102": ("Choose across U0 families", "A section for every orbit family costs BinarySelection."),
    "DER-16120": ("Restrict to finite inputs", "On Fin n, every total relation has a section in Prop."),
}
EDGE_STYLE = {
    "supplies_terms": ("Supplies terms", GOLD, "3 5"),
    "motivates_bridge": ("Motivates the question", RUST, "9 5"),
    "extends_to": ("Partial result", GREEN, ""),
}

FORK_TASK = "../dag/derivations/01_pregenesis/owe_200/fork_quotient_task.md"


def element(parent, name, **attrs):
    return ET.SubElement(parent, f"{{{SVG}}}{name}", {
        k.replace("_", "-"): str(v) for k, v in attrs.items()
    })


def text(parent, x, y, value, size, color=INK, family=SANS, **attrs):
    element(parent, "text", x=x, y=y, fill=color, font_size=size,
            font_family=family, **attrs).text = value


def rect(parent, x, y, width, height, fill, **attrs):
    return element(parent, "rect", x=x, y=y, width=width, height=height, fill=fill, **attrs)


def path(parent, shape, color, width=1, **attrs):
    return element(parent, "path", d=shape, fill="none", stroke=color,
                   stroke_width=width, **attrs)


def link(parent, href, title):
    anchor = element(parent, "a", href=href)
    anchor.set(f"{{{XLINK}}}href", href)
    element(anchor, "title").text = title
    return anchor


def record(parent, node):
    return link(parent, "reconstruction_map.html#" + node["id"], node["id"] + " · " + node["title"])


def read_sources():
    html = (ATLAS / "reconstruction_map.html").read_text(encoding="utf-8")
    data = read_edition(html)
    with (ATLAS / "reconstruction_steps.tsv").open(encoding="utf-8", newline="") as f:
        steps = list(csv.DictReader(f, delimiter="\t"))
    seen = set()
    for row in steps:
        key = row["dag_id"]
        if key in seen or data["spine"]["assignments"].get(key) != row["rung"]:
            raise ValueError(f"Stale pictured route at {key}")
        seen.add(key)
        if (row["dag_revision"] != data["dag_revision"] or row["claim_map_revision"] != data["revision"]
                or row["dag_status"] != data["nodes"][key]["status_detail"]):
            raise ValueError(f"Stale status at {key}")
    if seen != {k for k,v in data["spine"]["assignments"].items() if v.startswith("R")}:
        raise ValueError("Missing records from the seven-rung route")
    return data, steps


def draw_spine(svg, data):
    text(svg, 58, 213, "The seven rungs", 37, family=SERIF)
    text(svg, 59, 242, "Reading order from the supplied floor to the engine", 18, MUTED)
    path(svg, "M76 289 V726", RULE, 2)
    rungs = data["spine"]["rungs"]
    if len(rungs) != len(RUNGS):
        raise ValueError("Review the wall captions for the current spine")
    for i, (rung, (key, caption)) in enumerate(zip(rungs, RUNGS)):
        if data["spine"]["assignments"].get(key) != rung["key"]:
            raise ValueError(f"{key} has moved from {rung['key']}")
        y = 289 + i * 73
        label, color = EXIT[rung["status"]]
        node = record(svg, data["nodes"][key])
        element(node, "circle", cx=76, cy=y, r=18, fill=PAPER, stroke=INK, stroke_width=1.4)
        text(node, 76, y+5, rung["key"], 14, family=MONO, text_anchor="middle", font_weight="bold")
        text(node, 107, y+2, rung["name"], 25, family=SERIF)
        text(node, 619, y+1, label, 13, color, MONO, text_anchor="end", font_weight="bold")
        text(node, 108, y+30, caption, 17, MUTED)
        if rung["key"] == "R1" and "DER-9167" in data["nodes"]:
            junction = record(svg, data["nodes"]["DER-9167"])
            path(junction, f"M227 {y-5} h15 m10 0 h15 M293 {y} l14 -12 14 12", GREEN, 2)
            for x, dy in [(227, -5), (242, -5), (252, -5), (267, -5), (293, 0), (307, -12), (321, 0)]:
                element(junction, "circle", cx=x, cy=y+dy, r=2.8, fill=GREEN)
            text(junction, 334, y, "Do the edges meet?", 15, GREEN)
        if rung["key"] in ("R3", "R4"):
            sheet = "succession" if rung["key"] == "R3" else "information"
            companion = link(svg, f"reconstruction_{sheet}_wall.svg", f"Open the {rung['name']} wall sheet")
            text(companion, 390, y, "Wall sheet →", 15, GREEN, text_anchor="middle")
        if i < len(rungs)-1:
            path(svg, f"M107 {y+47} H619", RULE, .65)


def draw_host_question(svg, data):
    nodes = data["nodes"]
    incoming = [e for e in data["edges"] if e["to"] == "OWE-200"]
    kinds = {e["from"]: e["kind"] for e in incoming}
    if len(kinds) != len(incoming) or kinds.keys() != HOST_INPUTS.keys():
        raise ValueError("Review the six recorded inputs to OWE-200")
    if nodes["OWE-200"]["status_detail"] != "OPEN_PROOF_OBLIGATION":
        raise ValueError("Review the status and interpretation of OWE-200")
    text(svg, 679, 213, "Where distinction stops", 37, family=SERIF)
    text(svg, 680, 242, "Every incoming edge to OWE-200, with its recorded role", 18, MUTED)
    for (key, (title, price)), y, port in zip(HOST_INPUTS.items(), range(294, 720, 80),
                                              [434, 455, 476, 497, 518, 539]):
        node = record(svg, nodes[key])
        text(node, 680, y, key, 15, MUTED, MONO, font_weight="bold")
        text(node, 808, y+1, title, 24, family=SERIF)
        text(node, 681, y+28, price, 18)
        path(svg, f"M681 {y+45} H1170", RULE, .65)
        _, color, dash = EDGE_STYLE[kinds[key]]
        edge = path(svg, f"M1191 {y+1} C1281 {y+1} 1301 {port} 1387 {port}", color, 2.5,
                    stroke_dasharray=dash or "none")
        element(edge, "title").text = f"{key} {kinds[key]} OWE-200"
        element(svg, "circle", cx=1191, cy=y+1, r=4, fill=color)
        element(svg, "path", d=f"M1380 {port-4} l9 4 -9 4 z", fill=color)
    target = record(svg, nodes["OWE-200"])
    rect(target, 1390, 354, 351, 307, "#f6e7d5", rx=7, stroke=RUST, stroke_width=1.8)
    text(target, 1415, 387, "OWE-200   /   OPEN", 16, RUST, MONO, font_weight="bold")
    text(target, 1413, 433, "The host question", 31, family=SERIF)
    for i, line in enumerate(["Which principles hold in", "choice-free Lean 4?"]):
        text(target, 1415, 472+27*i, line, 22)
    text(target, 1415, 531, "EM · WLEM · BoolComp", 15, RUST, MONO)
    text(target, 1415, 553, "UniqueChoiceBool · UniqueChoice", 15, RUST, MONO)
    path(target, "M1415 570 H1716", "#c6ab91")
    for i, line in enumerate(["A separation argument needs", "a sound interpretation of the", "intended rules in its model."]):
        text(target, 1415, 597+i*23, line, 18, MUTED)
    for x, (label, color, dash) in zip([680, 940, 1290], EDGE_STYLE.values()):
        path(svg, f"M{x} 750 h48", color, 2.5, stroke_dasharray=dash or "none")
        text(svg, x+59, 755, label, 16, MUTED)


def draw_next(svg, data, steps):
    r3 = [row for row in steps if row["rung"] == "R3"]
    priced = sum(len(json.loads(row["priced_intermediate_steps"])) for row in r3)
    rect(svg, 0, 793, 1800, 192, "#e5ece3")
    panels = [
        ("R3  /  COMPANION SHEET", "When does a step count?", "reconstruction_succession_wall.svg", [
            f"{len(r3)} records and {priced} priced steps. See the three",
            "counterexamples for counting and the separate",
            "price of generating a fresh event."]),
        ("FINITE QM  /  SOURCE GRAPH", "Read the imported routes", "reconstruction_map.html#tfqm", [
            f'{len(data["tfqm"]["graph"]["nodes"]):,} nodes and {len(data["tfqm"]["graph"]["routes"]):,} routes. Each route needs all',
            "its inputs. Routes to the same output are alternatives.",
            "Parent links trace the source record's reading order."]),
        ("OWE-200  /  FORK CALCULATION", "A quotient rule survives", FORK_TASK, [
            "Lifting commutes with a change of context on",
            "the fork. The left-only atom has no Boolean",
            "classifier. Transfer to Lean syntax stays open."]),
    ]
    for x, (label, title, href, lines) in zip([59, 623, 1196], panels):
        node = link(svg, href, title)
        text(node, x, 826, label, 14, GREEN, MONO, letter_spacing=".7", font_weight="bold")
        text(node, x-1, 873, title, 31, family=SERIF)
        for j,line in enumerate(lines):
            text(node, x, 911+24*j, line, 18)
    for x in (593, 1165):
        path(svg, f"M{x} 819 V958", RULE)


def record_color(status):
    if status == "OPEN_PROOF_OBLIGATION":
        return RUST
    if status in {"SUPPLIED_HOST_TERMS", "PRICED_PROOF_OBLIGATION",
                  "UNFREEZING_CHOICE", "DERIVED_CONDITIONALLY"}:
        return GOLD
    if status == "DISCHARGED_PROOF_OBLIGATION" or "VERIFIED" in status:
        return GREEN
    return OTHER


def source_color(status):
    if status == "OPEN":
        return RUST
    if status in {"PROVED_LEAN", "COMPUTATIONALLY_CHECKED"}:
        return GREEN
    if status in {"CONDITIONAL", "IMPORTED_ASSUMPTION", "ADMITTED_PRIMITIVE"}:
        return GOLD
    return OTHER


def draw_register(svg, data):
    text(svg, 58, 1032, "The full register", 32, family=SERIF)
    text(svg, 323, 1031, "One square per native or TFQM node", 17, MUTED)
    for x, label, color in [(798, "Checked / discharged", GREEN), (1037, "Open obligation", RUST),
                             (1241, "Supplied / priced / conditional", GOLD), (1593, "Other status", OTHER)]:
        rect(svg, x, 1018, 12, 12, color)
        text(svg, x+21, 1030, label, 15)
    groups = {name: [] for name in ["Seven rungs", "Other bands", "Recovered intake", "Unplaced"]}
    assignments = data["spine"]["assignments"]
    for key, node in data["nodes"].items():
        place = assignments.get(key)
        if place is None:
            group = "Unplaced"
        elif place == "B-INTAKE":
            group = "Recovered intake"
        elif place.startswith("R"):
            group = "Seven rungs"
        else:
            group = "Other bands"
        groups[group].append(node)
    groups["TFQM source"] = data["tfqm"]["graph"]["nodes"]
    columns = sum(math.ceil(len(nodes)/10) for nodes in groups.values())
    gap = 34
    pitch = (1682 - (len(groups)-1)*gap)/columns
    x = 59
    for name,nodes in groups.items():
        text(svg, x, 1071, f"{name} · {len(nodes):,}", 16, font_weight="bold")
        foreign = name == "TFQM source"
        for i,node in enumerate(nodes):
            col,row = divmod(i,10)
            if foreign:
                anchor = link(svg, "reconstruction_map.html#tfqm/node/"+node["id"], "TFQM · "+node["id"]+" · "+node["status"])
                color = source_color(node["status"])
            else:
                anchor = record(svg, node)
                color = record_color(node["status_detail"])
            rect(anchor, round(x+col*pitch,2), round(1085+row*pitch,2),
                 round(pitch-.65,2), round(pitch-.65,2), color)
        opened = sum(n["status"] == "OPEN" for n in nodes) if foreign else sum(n["status_detail"] == "OPEN_PROOF_OBLIGATION" for n in nodes)
        text(svg, x, 1141, f"{opened:,} open", 14, RUST, MONO)
        x += math.ceil(len(nodes)/10)*pitch+gap
    path(svg, "M59 1149 H1741", RULE)
    text(svg, 59, 1178, "DAG "+data["dag_revision"][:12]+"   /   claims "+data["revision"][:12]+"   /   TFQM "+data["tfqm"]["revision"][:12],
         14, MUTED, MONO)
    queue = link(svg, "reconstruction_map.html#new-results", "Browse the new native results")
    text(queue, 890, 1178, "Browse new native results →", 16, GREEN, text_anchor="middle")
    files = link(svg, "derivation_files.html", "Search current and earlier paths")
    text(files, 1200, 1178, "Browse DAG files →", 16, GREEN, text_anchor="middle")
    text(svg, 1741, 1178, "36 × 24 in   ·   Select a square to inspect its record.",
         15, MUTED, text_anchor="end")


def new_poster(title, description):
    svg = ET.Element(f"{{{SVG}}}svg", {"width":"36in","height":"24in","viewBox":"0 0 1800 1200",
                                        "role":"img","aria-labelledby":"wall-title wall-desc"})
    element(svg, "title", id="wall-title").text = title
    element(svg, "desc", id="wall-desc").text = description
    element(svg, "style").text = "@media screen { svg:root { width:100vw; height:100vh } }"
    rect(svg, 0, 0, 1800, 1200, PAPER)
    return svg


def build_overview(data, steps):
    svg = new_poster("Genesis to Cosmos · Omega Codex wall map",
                     "Seven rungs, six inputs to the open Lean host question, and the complete linked register with open counts.")
    rect(svg, 0, 0, 1800, 161, INK)
    text(svg, 59, 40, "OMEGA CODEX   /   RECONSTRUCTION ATLAS", 16, "#a7cbbc",
         MONO, letter_spacing="1.7", font_weight="bold")
    text(svg, 54, 112, "Genesis to Cosmos", 72, "#fff9e8", SERIF)
    text(svg, 60, 143, "From the U0 orbit toward a self-hosted checker", 21, "#d9e6d9")
    for x, value, label in [(1030,sum(n["status_detail"] == "OPEN_PROOF_OBLIGATION" for n in data["nodes"].values()),"Native open"),(1283,len(data["nodes"]),"Native nodes"),(1537,len(data["edges"]),"Native edges")]:
        text(svg, x, 91, f"{value:,}", 49, "#fff9e8", SERIF)
        text(svg, x+2, 125, label, 19, "#b9d6ca")
    path(svg, "M648 188 V762", RULE)
    draw_spine(svg, data)
    draw_host_question(svg, data)
    draw_next(svg, data, steps)
    draw_register(svg, data)
    return svg


def write_poster(svg, filename):
    out = ATLAS / filename
    ET.indent(svg)
    ET.ElementTree(svg).write(out, encoding="utf-8", xml_declaration=True)
    # Print at the physical page size. Local HTML deep links belong to the
    # screen edition. Some SVG converters try to load them as SVG fragments.
    svg.remove(svg.find(f"{{{SVG}}}style"))
    for anchor in svg.iter(f"{{{SVG}}}a"):
        anchor.tag = f"{{{SVG}}}g"
        anchor.attrib.clear()
    subprocess.run(["inkscape", "--pipe", "--export-area-page",
                    "--export-filename="+str(out.with_suffix(".pdf"))],
                   input=ET.tostring(svg, encoding="utf-8"), check=True)


def build_succession(data, steps):
    svg = new_poster("When does a step count? · Succession",
                     "Counting with three explicit clauses, a counterexample to each, and the separate terms for acquiring a fresh event.")
    rows = [r for r in steps if r["rung"] == "R3"]
    if {r["dag_id"] for r in rows} != {k for k, g in data["spine"]["assignments"].items() if g == "R3"}:
        raise ValueError("Rebuild the complete R3 walkthrough before printing")
    parts = sum(len(json.loads(row["priced_intermediate_steps"])) for row in rows)
    nodes = data["nodes"]

    def lines(parent, x, y, values, size=19, color=INK):
        for i, line in enumerate(values):
            text(parent, x, y+27*i, line, size, color)

    def node(parent, x, y, label, fill=PAPER):
        element(parent, "circle", cx=x, cy=y, r=20, fill=fill, stroke=INK, stroke_width=2)
        text(parent, x, y+6, label, 17, family=MONO, text_anchor="middle")

    def arrow(parent, x1, y1, x2, y2):
        path(parent, f"M{x1} {y1} L{x2} {y2}", GREEN, 2.5, marker_end="url(#step-arrow)")

    marker = element(element(svg, "defs"), "marker", id="step-arrow", markerWidth=6,
                     markerHeight=6, refX=5, refY=3, orient="auto", viewBox="0 0 6 6")
    element(marker, "path", d="M0 0 L6 3 L0 6 Z", fill=GREEN)
    rect(svg, 0, 0, 1800, 157, INK)
    text(svg, 59, 39, "OMEGA CODEX   /   R3   /   SUCCESSION", 16, "#a7cbbc", MONO, letter_spacing="1.5")
    text(svg, 55, 111, "When does a step count?", 69, "#fff9e8", SERIF)
    text(svg, 60, 141, "Start with the two ends of U0. Follow one supplied step.", 20, "#d9e6d9")
    text(svg, 1738, 94, f"{len(rows)} records  ·  {parts} priced steps", 25, "#fff9e8", SERIF, text_anchor="end")
    text(svg, 1738, 125, "COMPANION TO THE SEVEN-RUNG MAP", 14, "#b9d6ca", MONO, text_anchor="end")
    for x in (615,1181):
        path(svg, f"M{x} 193 V510", RULE)
    x_positions = (60,647,1213)
    panels = [
        ("OWE-203", "Start with the swap", ["The partner exchanges the two ends.",
         "After two swaps the same site returns.", "A third visit can be counted as a visit."]),
        ("DER-500", "Count a supplied step", ["Supply an origin and a step. Iteration",
         "gives the unique origin- and step-preserving",
         "map from the host naturals."]),
        ("DER-500", "Recover the naturals", ["Injectivity and a fresh origin separate counts.",
         "Induction reaches the whole carrier.", "Together they make iteration bijective."]),
    ]
    for index,(x,(key,title,body)) in enumerate(zip(x_positions,panels)):
        a = record(svg,nodes[key])
        text(a,x,212,key,16,GREEN,MONO,font_weight="bold")
        text(a,x,259,title,34,family=SERIF)
        if index == 0:
            node(a,x+120,342,"a"); node(a,x+304,342,"b")
            for shape in (f"M{x+139} 333 Q{x+211} 284 {x+285} 332", f"M{x+286} 352 Q{x+211} 401 {x+139} 352"):
                path(a,shape,GREEN,2.5,marker_end="url(#step-arrow)")
        else:
            labels = ["o","s o","s²o"] if index == 1 else ["0","1","2"]
            for i,label in enumerate(labels):
                px = x+68+123*i
                node(a,px,342,label)
                arrow(a,px+23,342,px+95,342)
            text(a,x+438,350,"…",30,MUTED)
        lines(a,x,425,body)
    rect(svg,0,537,1800,350,"#e5ece3")
    text(svg,59,583,"Drop one clause. What goes wrong?",34,family=SERIF)
    text(svg,1738,581,"Each fixture keeps the other two clauses of DER-500.",18,MUTED,text_anchor="end")
    examples = [
        ("INJECTIVE STEP", "Two counts merge", "0 → 1 ↺",
         ["On the Boolean tail, 0 steps to 1 and 1 stays there.",
          "The origin is fresh and both states are reached.", "Counts one and two now name the same state."]),
        ("FRESH ORIGIN", "The orbit closes", "0 → 1 → 0",
         ["The swap is injective and the origin reaches both",
          "ends. A positive count returns to zero.", "A counted step can undo an earlier one."]),
        ("INDUCTION", "A second chain is missed", "0 → 1 → …       0′ → 1′ → …",
         ["Two disjoint successor chains have an injective",
          "step and a fresh origin on the first chain.", "No iterate from that origin reaches the other."]),
    ]
    for x,(clause,title,scheme,body) in zip(x_positions,examples):
        a=record(svg,nodes["DER-500"])
        text(a,x,634,clause,15,RUST,MONO,font_weight="bold")
        text(a,x,676,title,29,family=SERIF)
        text(a,x,735,scheme,27,GREEN,MONO)
        lines(a,x,786,body,18)
    for x in (615,1181):
        path(svg,f"M{x} 616 V856",RULE)
    bills = [
        ("OWE-07","What produces the next event?",["An order, allocator or active dynamics supplies motion.",
            "A symmetric unary update fixes each anonymous site",
            "when a third site is available for every distinct pair."]),
        ("OWE-250","What carries the history?",["Reflected W-codes construct the counter and histories",
            "without host Nat or List as construction inputs.",
            "The Lean host and the reflected floor are supplied."]),
        ("OWE-251","What makes it executable?",["On a minimal abstract carrier, a computable inverse",
            "on the right of iteration costs decidable equality.",
            "Injectivity and freshness then support recursion."]),
    ]
    for x,(key,title,body) in zip(x_positions,bills):
        a=record(svg,nodes[key])
        text(a,x,942,key+"   /   "+nodes[key]["status_detail"].split("_")[0],15,GREEN,MONO,font_weight="bold")
        text(a,x,988,title,27,family=SERIF)
        lines(a,x,1032,body,18)
    path(svg,"M60 1141 H1740",RULE)
    a=link(svg,"reconstruction_wall.svg","Return to the seven-rung wall map")
    text(a,60,1176,"←  Seven-rung wall map",17,GREEN)
    clock = record(svg,nodes["OWE-3095"])
    text(clock,900,1176,"A worked interval · OWE-3095",17,GREEN,text_anchor="middle")
    text(svg,1740,1176,"36 × 24 in   ·   DAG "+data["dag_revision"][:12]+"   /   claims "+data["revision"][:12],14,MUTED,MONO,text_anchor="end")
    return svg


def build_information(data, steps):
    rows = [r for r in steps if r["rung"] == "R4"]
    if not rows or any(row["record_view"] != "priced walkthrough" for row in rows):
        raise ValueError("Rebuild the complete R4 walkthrough before printing")
    priced = sum(len(json.loads(row["priced_intermediate_steps"])) for row in rows)
    svg = new_poster("What can the report tell you? · Information",
                     "Two states have one report and different targets. Read the price of an exact answer, a bounded error, and a partition learned by asking questions.")
    nodes = data["nodes"]
    rect(svg, 0, 0, 1800, 157, INK)
    text(svg, 59, 40, "OMEGA CODEX   /   R4   /   INFORMATION", 16, "#a7cbbc", MONO, letter_spacing="1.5")
    text(svg, 56, 111, "What can the report tell you?", 64, "#fff9e8", SERIF)
    text(svg, 60, 141, "Two listed states. One shared report. Three ways to ask what survives.", 20, "#d9e6d9")
    text(svg, 1738, 94, f"{len(rows)} records  ·  {priced} priced steps", 25, "#fff9e8", SERIF, text_anchor="end")
    text(svg, 1738, 125, "COMPANION TO THE SEVEN-RUNG MAP", 14, "#b9d6ca", MONO, text_anchor="end")

    text(svg, 60, 215, "What the observer receives", 35, family=SERIF)
    text(svg, 60, 252, "A and B give the same report r. A report-only decoder must give them the same answer.", 22)
    for x, label in [(90, "LISTED STATE"), (370, "REPORT"), (650, "TARGET")]:
        text(svg, x, 310, label, 15, MUTED, MONO)
    for i, (state, target) in enumerate([("A", "2"), ("B", "6")]):
        y = 333 + i * 73
        rect(svg, 62, y, 735, 60, "#e5ece3", rx=6)
        for x, label in [(90, state), (370, "r"), (650, target)]:
            text(svg, x, y+40, label, 32, INK, MONO)
    path(svg, "M866 290 V474", RULE)
    text(svg, 940, 312, "The range hidden in r", 27, family=SERIF)
    for x, n in [(985, 2), (1296, 4), (1607, 6)]:
        text(svg, x, 389, str(n), 34, GREEN if n == 4 else INK, MONO, text_anchor="middle")
        path(svg, f"M{x} 404 v16", INK, 2)
    path(svg, "M985 412 H1607", INK, 2)
    text(svg, 1141, 450, "2 units", 20, MUTED, text_anchor="middle")
    text(svg, 1452, 450, "2 units", 20, MUTED, text_anchor="middle")

    rect(svg, 0, 515, 1800, 273, "#e5ece3")
    tasks = [
        ("DER-11", "Exact answer from r", "Impossible", [
            "The decoder has one output for r.", "It would have to equal both 2 and 6."]),
        ("DER-219", "Smallest worst-case error", "2 units", [
            "Guess 4. Both errors are 2. Any guess", "closer to one end is farther from the other."]),
        ("DER-209", "Extra record for exact recovery", "1 bit", [
            "Send 0 for A and 1 for B. The two possible", "targets need two distinguishable messages."]),
    ]
    for x, (key, title, answer, body) in zip((60, 652, 1220), tasks):
        a = record(svg, nodes[key])
        rect(a, x-10, 539, 517, 228, "transparent", pointer_events="all")
        text(a, x, 559, key, 16, GREEN, MONO, font_weight="bold")
        text(a, x, 607, title, 29, family=SERIF)
        text(a, x, 671, answer, 43, INK, SERIF)
        for i, line in enumerate(body):
            text(a, x, 721+25*i, line, 19)
    for x in (614, 1182):
        path(svg, f"M{x} 550 V757", RULE)

    text(svg, 60, 850, "How many questions recover a partition?", 35, family=SERIF)
    text(svg, 60, 890, "Given three labelled items, ask whether a pair is equal. Count the most questions needed to identify the whole partition.", 20)
    partition_tasks = [
        ("DER-122", "Any partition", "3 questions", [
            "Five partitions are possible. Two yes/no", "answers cover at most four. Test all three pairs."]),
        ("DER-14850", "At most two classes", "2 questions", [
            "Four partitions remain. Ask about AB and AC.", "If both differ, B and C must be equal."]),
        ("DER-171", "Exactly three classes", "0 questions", [
            "Each of the three items must stand alone.", "The promise already fixes the partition."]),
    ]
    for x, (key, title, answer, body) in zip((60, 652, 1220), partition_tasks):
        a = record(svg, nodes[key])
        rect(a, x-10, 913, 517, 204, "transparent", pointer_events="all")
        text(a, x, 946, title, 25, family=SERIF)
        text(a, x, 1002, answer, 36, GREEN, family=SERIF)
        text(a, x, 1042, body[0], 18)
        text(a, x, 1067, body[1], 18)
        text(a, x, 1104, key, 14, MUTED, MONO)
    path(svg, "M60 1140 H1740", RULE)
    a = link(svg, "reconstruction_wall.svg", "Return to the seven-rung wall map")
    text(a, 60, 1176, "←  Seven-rung wall map", 17, GREEN)
    a = record(svg, nodes["OWE-16"])
    text(a, 855, 1176, "Open in R4 · What fixes the scalar embedding? · OWE-16", 17, RUST, text_anchor="middle")
    text(svg, 1740, 1176, "36 × 24 in   ·   DAG "+data["dag_revision"][:12]+"   /   claims "+data["revision"][:12], 14, MUTED, MONO, text_anchor="end")
    return svg


def main():
    data, steps = read_sources()
    write_poster(build_overview(data, steps), "reconstruction_wall.svg")
    write_poster(build_succession(data, steps), "reconstruction_succession_wall.svg")
    write_poster(build_information(data, steps), "reconstruction_information_wall.svg")


if __name__ == "__main__":
    main()
