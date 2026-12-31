# Triangle Rigidity - YouTube Long-Form Video Scene Plan

**Duration Target:** 8-12 minutes
**Style:** 3Blue1Brown-inspired mathematical animation
**Narrative Arc:** Mystery → Investigation → Resolution

---

## Scene 1: Hook (30 seconds)

**File:** `triangle_rigidity.py::SquareVsTriangle`

**Narration:**
"Watch this: A square can wiggle. But a triangle? It's locked. This isn't just engineering intuition—it's fundamental mathematics. And by the end of this video, you'll understand why the triangle is the shape of reality itself."

**Visuals:**
- Side-by-side: Square shearing vs rigid triangle
- DOF = N - 3 equation fading in
- Text: "Why bridges use triangles. Why spacetime is made of them."

---

## Scene 2: The Problem - What IS a Shape? (2 minutes)

**File:** `triangle_atoms.py::CircularDefinition`

**Narration:**
"What is a triangle? The textbook says three points connected by lines. But that definition has a problem—it's circular. Points require space, and space requires points. So where do we start?"

**Visuals:**
- POINT → SPACE → POINT → ??? loop
- Crossed out traditional definition
- Transition to relational view

**File:** `triangle_atoms.py::RelationalFlip`

**Narration:**
"The answer: relationships come first. Instead of points creating edges, edges CREATE points. Nodes are simply WHERE relationships meet."

**Visuals:**
- Edges appear first, then nodes light up at intersections
- Triangle forms from relationships

---

## Scene 3: Degrees of Freedom - The Core Concept (3 minutes)

**File:** `triangle_rigidity.py::DOFExplanation`

**Narration:**
"Here's the key concept: degrees of freedom. How many ways can a shape move or deform internally—not just slide or rotate, but actually change its shape?"

**Visuals:**
- Point in 2D: 2 DOF (x, y)
- Edge with 2 nodes: 4 DOF total, but 2D constraint = 1 internal DOF
- Show edge can only stretch, not bend

**File:** `triangle_rigidity.py::PolygonDOF`

**Narration:**
"For any polygon with N edges, the internal degrees of freedom is N minus 3. A square has 4 edges, so 4 minus 3 equals 1. It can shear. But a triangle? 3 minus 3 equals zero. No internal motion possible."

**Visuals:**
- Formula DOF = N - 3 animating
- Square: 4 - 3 = 1, shows shearing
- Pentagon: 5 - 3 = 2
- Hexagon: 6 - 3 = 3
- Triangle: 3 - 3 = 0, locked

---

## Scene 4: Visual Proof of Triangle Rigidity (3 minutes)

**File:** `triangle_atoms.py::TriangleInequality`

**Narration:**
"Why is the triangle special? Because fixing three edge lengths leaves NO freedom. Given edges of length 3 and 4, the third edge is constrained—it must be between 1 and 7. And once you pick that third edge? The entire shape is determined."

**Visuals:**
- Two edges fixed, third edge sweeping through valid range
- Formula |a - b| < c < a + b
- Show impossible configurations

**File:** `triangle_rigidity.py::ThreeEdgesLockAll`

**Narration:**
"This is profound. Three numbers completely determine a 2D shape. The angles? Computed from edges via the Law of Cosines. The area? Heron's formula, again just from edges."

**Visuals:**
- 3-4-5 triangle appearing
- Angle computation animation
- Area computation animation
- "All information encoded in edge lengths"

---

## Scene 5: Real-World Applications (2 minutes)

**File:** `triangle_rigidity.py::BridgeTruss`

**Narration:**
"Engineers discovered this centuries ago. Every bridge truss, every crane, every geodesic dome—triangles. A square frame would collapse; triangulate it and it stands."

**Visuals:**
- Square frame collapsing
- Same frame triangulated, now rigid
- Real bridge overlay (wireframe)
- Geodesic dome structure

**File:** `triangle_rigidity.py::SpacetimeTriangulation`

**Narration:**
"But here's where it gets cosmic: physicists use this too. Einstein's curved spacetime is impossible to compute exactly. So we discretize it—into triangles. This is Regge calculus, where edge lengths encode the gravitational field."

**Visuals:**
- Curved spacetime surface
- Triangulation overlaid
- "Edge lengths = gravity"
- Regge calculus visualization

---

## Scene 6: The Aha Moment (1 minute)

**File:** `triangle_rigidity.py::MinimalComplete`

**Narration:**
"The triangle is the minimal COMPLETE structure. It's where relationships first close on themselves, creating inside from outside, constraining possibilities into certainty."

**Visuals:**
- Void → 1 node → 2 nodes → triangle emergence
- "First closed loop" highlight
- Circuit diagram

---

## Scene 7: Wrap-up and Tease (1 minute)

**File:** `triangle_rigidity.py::Outro`

**Narration:**
"The triangle isn't in reality. It's the shape OF reality. From bridges to black holes, the triangle is the fundamental building block. Next time: we give this structure a dial. And that dial turns out to run quantum mechanics."

**Visuals:**
- Triangle with all properties summarized
- Dial appearing on triangle (tease for Lesson 2)
- Subscribe CTA
- Lesson 2 thumbnail preview

---

## Technical Notes

### Rendering Commands

```bash
# Preview quality (fast)
manim -pql triangle_rigidity.py SquareVsTriangle

# Production quality (1080p)
manim -pqh triangle_rigidity.py SquareVsTriangle

# All scenes in order
manim -pqh triangle_rigidity.py \
    SquareVsTriangle \
    DOFExplanation \
    PolygonDOF \
    ThreeEdgesLockAll \
    BridgeTruss \
    SpacetimeTriangulation \
    MinimalComplete \
    Outro
```

### FFmpeg Path (Windows)

```bash
export PATH="/c/Users/a343o/AppData/Local/Microsoft/WinGet/Packages/Gyan.FFmpeg_Microsoft.Winget.Source_8wekyb3d8bbwe/ffmpeg-8.0.1-full_build/bin:$PATH"
```

---

## Post-Production Workflow

1. Render all scenes at 1080p
2. Record voiceover matching scene timestamps
3. Sync in DaVinci Resolve / CapCut
4. Add background music (optional)
5. Export final video
6. Upload to YouTube with metadata

---

*Scene plan created 2026-02-01*
