/-!
# A 39-frame Kochen-Specker core in `Int^3`

Source: TFQM at revision 127b1519ded2786543d727ecb666dcdf079c1795, paths
`dag/derivations/independent/fq-gleason-qi3-frame-functions.md` (section 2: the 49
primitive integer rays of `[-2, 2]^3`, 138 orthogonal pairs, 26 internal triples, pairs
completed by their integer cross products) and `lean4/BornGaussianRationalNoColouring.lean`
(`NoColouring.no_zero_one_frame_function`, a 4M-heartbeat linear-arithmetic case split over
all 49 rays and 138 pair bounds, over Mathlib's rationals). Nothing of that proof is
ported. This module is a core-only Lean 4.33 reconstruction with no import: a
deletion-minimal unsatisfiable core of 39 frames on 54 vectors, extracted from the 86 frames
of the source instance by the stdlib check `scripts/check_ks_frame_censuses.py`, and
replayed here as a six-leaf case tree whose every step reads one frame equation.

Layer: structural obstruction over a stated class. The class is every function
`f : V3 → Nat` on `Int^3` that sums to `1` on every frame (three nonzero pairwise orthogonal
integer vectors, `IsFrameFunction`). No such function exists (`no_nat_frame_function`).
A `Nat`-valued frame function takes only the values `0` and `1` on nonzero vectors, so this
is the two-valued (Kochen-Specker) statement. It is stated on vectors, not rays, so no
scale invariance is assumed. The passage to rational rays of `Q^3`, or to `Q(i)^3` with the
Hermitian product (real orthogonal vectors stay orthogonal), is by restriction and clearing
denominators; it is described here and not stated as a Lean theorem.

Content.
* `core_frames_are_frames`, `core_frames_meet_box`, `core_frames_from_box` (decided): each of
  the 39 listed triples is a frame with at least two box rays, and is either three box rays or
  two box rays and the primitive cross product of those two (`primNorm (cross u v)`), which may
  leave the box (18 of the 54 vectors lie outside it).
* `core_unsat`: no `c : V3 → Nat` gives every core frame the sum `1`. The proof splits on
  `c v < 1` or `1 ≤ c v` for four vectors and closes each of the six leaves by unit steps
  (`ks_one_*`, `ks_zero_*`) and one conflict (`ks_two_*`, `ks_none`), each on one frame.
* `no_nat_frame_function`: the obstruction for every frame function, through
  `sat_of_frames`.
* `core_deletion_minimal` (decided): dropping any one of the 39 frames leaves a system with a
  `{0,1}` solution, listed in `coreWitness`.
* The box: `boxRays_length` (49 rays), `box_orthogonal_pairs` (138 pairs),
  `box_triples_complete` (the 26 listed triples are frames of box rays, each listed in
  increasing `boxRays` position, the list has no repeat, and `tripleCount boxRays = 26`; since
  `tripleCount` counts orthogonal triples in increasing position, the list is all of them by
  this count, an argument stated here and not as a Lean theorem), `box_triples_colourable` (those 26 alone have a
  `{0,1}` solution), so the frames through pair completions are needed.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* `box_instance_supplied`: the box `[-2, 2]^3`, the primitive-ray convention and the
  completion of each orthogonal pair by its primitive cross product follow the source; the
  54 core vectors and 39 frames are supplied data, checked here, found by the Python check.
* `nat_valuations`: valuations are `Nat`-valued on integer vectors.

Bound. `core_deletion_minimal` is a minimality statement only with task "refute a `{0,1}`
assignment summing to 1 on every listed frame", comparison class "subsets of the 39 core
frames obtained by deleting one frame", cost "set inclusion". It is not a minimum: no claim
is made that 39 frames or 54 vectors is least among Kochen-Specker sets in `Int^3` (smaller
sets in `R^3`, such as the Conway-Kochen set of 31 rays, are known and not carried).

Not carried: the 4M-heartbeat proof itself, the `Q(i)^3` carrier, rational-valued frame
functions (signed or nonnegative, treated separately), and any statement about
dense ray sets or Gleason-type rigidity.
-/

namespace WitnessedDifference.KochenSpeckerCore

/-- A vector in `Int^3`. -/
structure V3 where
  x : Int
  y : Int
  z : Int
deriving DecidableEq, Repr

/-- Integer dot product. -/
def dot (u v : V3) : Int := u.x * v.x + u.y * v.y + u.z * v.z

/-- Three nonzero, pairwise orthogonal vectors. -/
def IsFrame (u v w : V3) : Prop :=
  u ≠ ⟨0, 0, 0⟩ ∧ v ≠ ⟨0, 0, 0⟩ ∧ w ≠ ⟨0, 0, 0⟩ ∧ dot u v = 0 ∧ dot u w = 0 ∧ dot v w = 0

instance (u v w : V3) : Decidable (IsFrame u v w) := by
  unfold IsFrame; exact inferInstance

/-- A `Nat`-valued frame function on `Int^3`: the sum over every frame is `1`. -/
def IsFrameFunction (f : V3 → Nat) : Prop :=
  ∀ u v w : V3, IsFrame u v w → f u + f v + f w = 1

/-- A frame given by its three vectors. -/
abbrev Frame := V3 × V3 × V3

/-- Boolean frame test. -/
def Frame.ok (t : Frame) : Bool := decide (IsFrame t.1 t.2.1 t.2.2)

/-- A valuation gives every frame of the list the sum `1`. -/
def Sat (c : V3 → Nat) : List Frame → Prop
  | [] => True
  | t :: ts => c t.1 + c t.2.1 + c t.2.2 = 1 ∧ Sat c ts

/-- Boolean version of `Sat`. -/
def satB (c : V3 → Nat) : List Frame → Bool
  | [] => true
  | t :: ts => (c t.1 + c t.2.1 + c t.2.2 == 1) && satB c ts

theorem sat_of_satB (c : V3 → Nat) : ∀ l : List Frame, satB c l = true → Sat c l
  | [], _ => trivial
  | t :: ts, h => by
    simp only [satB, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, sat_of_satB c ts h.2⟩

/-- A frame function satisfies every listed frame that passes `Frame.ok`. -/
theorem sat_of_frames (f : V3 → Nat) (hF : IsFrameFunction f) :
    ∀ l : List Frame, l.all Frame.ok = true → Sat f l
  | [], _ => trivial
  | t :: ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact ⟨hF _ _ _ (of_decide_eq_true h.1), sat_of_frames f hF ts h.2⟩

/-- The `{0,1}` valuation with 1-set `ones`. -/
def indicator (ones : List V3) (v : V3) : Nat := if v ∈ ones then 1 else 0

/-! ## Unit steps on one frame equation -/

theorem ks_one_ab {a b c : Nat} (e : a + b + c = 1) (h : 1 ≤ a) : b < 1 := by omega
theorem ks_one_ac {a b c : Nat} (e : a + b + c = 1) (h : 1 ≤ a) : c < 1 := by omega
theorem ks_one_ba {a b c : Nat} (e : a + b + c = 1) (h : 1 ≤ b) : a < 1 := by omega
theorem ks_one_bc {a b c : Nat} (e : a + b + c = 1) (h : 1 ≤ b) : c < 1 := by omega
theorem ks_one_ca {a b c : Nat} (e : a + b + c = 1) (h : 1 ≤ c) : a < 1 := by omega
theorem ks_one_cb {a b c : Nat} (e : a + b + c = 1) (h : 1 ≤ c) : b < 1 := by omega
theorem ks_zero_a {a b c : Nat} (e : a + b + c = 1) (h1 : b < 1) (h2 : c < 1) : 1 ≤ a := by omega
theorem ks_zero_b {a b c : Nat} (e : a + b + c = 1) (h1 : a < 1) (h2 : c < 1) : 1 ≤ b := by omega
theorem ks_zero_c {a b c : Nat} (e : a + b + c = 1) (h1 : a < 1) (h2 : b < 1) : 1 ≤ c := by omega
theorem ks_two_ab {a b c : Nat} (e : a + b + c = 1) (h1 : 1 ≤ a) (h2 : 1 ≤ b) : False := by omega
theorem ks_two_ac {a b c : Nat} (e : a + b + c = 1) (h1 : 1 ≤ a) (h2 : 1 ≤ c) : False := by omega
theorem ks_two_bc {a b c : Nat} (e : a + b + c = 1) (h1 : 1 ≤ b) (h2 : 1 ≤ c) : False := by omega
theorem ks_none {a b c : Nat} (e : a + b + c = 1) (h1 : a < 1) (h2 : b < 1) (h3 : c < 1) : False := by omega

/-! ## The box `[-2, 2]^3` -/

def coords : List Int := [-2, -1, 0, 1, 2]

/-- Primitive (coordinate gcd `1`) with first nonzero coordinate positive. -/
def isBoxRay (v : V3) : Bool :=
  Nat.gcd (Nat.gcd v.x.natAbs v.y.natAbs) v.z.natAbs == 1 &&
    (0 < v.x || (v.x == 0 && (0 < v.y || (v.y == 0 && 0 < v.z))))

/-- The 49 primitive integer rays in `[-2, 2]^3`, one representative per line. -/
def boxRays : List V3 :=
  (coords.flatMap fun x => coords.flatMap fun y => coords.map fun z => (⟨x, y, z⟩ : V3)).filter
    isBoxRay

/-- Orthogonal pairs `i < j` of a list. -/
def pairCount : List V3 → Nat
  | [] => 0
  | v :: vs => (vs.filter fun w => dot v w == 0).length + pairCount vs

/-- Pairwise orthogonal triples `i < j < k` of a list. -/
def tripleCount : List V3 → Nat
  | [] => 0
  | v :: vs =>
    (pairCount (vs.filter fun w => dot v w == 0)) + tripleCount vs

/-- How many members of a frame are box rays. -/
def Frame.boxCount (t : Frame) : Nat :=
  (if t.1 ∈ boxRays then 1 else 0) + (if t.2.1 ∈ boxRays then 1 else 0) +
    (if t.2.2 ∈ boxRays then 1 else 0)

/-- Primitive representative with positive first nonzero coordinate. -/
def primNorm (v : V3) : V3 :=
  let g : Int := (Nat.gcd (Nat.gcd v.x.natAbs v.y.natAbs) v.z.natAbs : Nat)
  let w : V3 := ⟨v.x / g, v.y / g, v.z / g⟩
  if 0 < w.x || (w.x == 0 && (0 < w.y || (w.y == 0 && 0 < w.z))) then w
  else ⟨-w.x, -w.y, -w.z⟩

/-- Integer cross product. -/
def cross (u v : V3) : V3 :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

/-- Membership in the box. -/
def inBox (v : V3) : Bool := decide (v ∈ boxRays)

/-- Three box rays, or two box rays and the primitive cross product of those two. -/
def Frame.fromBox (t : Frame) : Bool :=
  let a := t.1; let b := t.2.1; let c := t.2.2
  (inBox a && inBox b && inBox c) ||
    (!inBox a && inBox b && inBox c && a == primNorm (cross b c)) ||
    (inBox a && !inBox b && inBox c && b == primNorm (cross a c)) ||
    (inBox a && inBox b && !inBox c && c == primNorm (cross a b))

/-- Position of the first occurrence of `v` in `l` (the length if absent). -/
def pos : List V3 → V3 → Nat
  | [], _ => 0
  | w :: ws, v => if w = v then 0 else pos ws v + 1

/-- The members are listed in strictly increasing `boxRays` position. -/
def Frame.increasing (t : Frame) : Bool :=
  pos boxRays t.1 < pos boxRays t.2.1 && pos boxRays t.2.1 < pos boxRays t.2.2

theorem boxRays_length : boxRays.length = 49 := by decide

theorem box_orthogonal_pairs : pairCount boxRays = 138 := by decide


/-! ## The core: 54 integer vectors and 39 orthogonal frames -/

def r0 : V3 := ⟨0, 0, 1⟩
def r1 : V3 := ⟨0, 1, -2⟩
def r2 : V3 := ⟨0, 1, -1⟩
def r3 : V3 := ⟨0, 1, 0⟩
def r4 : V3 := ⟨0, 1, 1⟩
def r5 : V3 := ⟨0, 1, 2⟩
def r6 : V3 := ⟨0, 2, -1⟩
def r7 : V3 := ⟨0, 2, 1⟩
def r8 : V3 := ⟨1, -2, -1⟩
def r9 : V3 := ⟨1, -2, 1⟩
def r10 : V3 := ⟨1, -2, 2⟩
def r11 : V3 := ⟨1, -1, -2⟩
def r12 : V3 := ⟨1, -1, -1⟩
def r13 : V3 := ⟨1, -1, 0⟩
def r14 : V3 := ⟨1, -1, 1⟩
def r15 : V3 := ⟨1, -1, 2⟩
def r16 : V3 := ⟨1, 0, -2⟩
def r17 : V3 := ⟨1, 0, -1⟩
def r18 : V3 := ⟨1, 0, 0⟩
def r19 : V3 := ⟨1, 0, 1⟩
def r20 : V3 := ⟨1, 0, 2⟩
def r21 : V3 := ⟨1, 1, -2⟩
def r22 : V3 := ⟨1, 1, -1⟩
def r23 : V3 := ⟨1, 1, 0⟩
def r24 : V3 := ⟨1, 1, 1⟩
def r25 : V3 := ⟨1, 1, 2⟩
def r26 : V3 := ⟨1, 2, -1⟩
def r27 : V3 := ⟨1, 2, 1⟩
def r28 : V3 := ⟨2, -1, -2⟩
def r29 : V3 := ⟨2, -1, -1⟩
def r30 : V3 := ⟨2, -1, 1⟩
def r31 : V3 := ⟨2, 0, -1⟩
def r32 : V3 := ⟨2, 0, 1⟩
def r33 : V3 := ⟨2, 1, -1⟩
def r34 : V3 := ⟨2, 1, 1⟩
def r35 : V3 := ⟨2, 2, 1⟩
def r36 : V3 := ⟨5, 2, 1⟩
def r37 : V3 := ⟨5, -2, -1⟩
def r38 : V3 := ⟨4, 1, -1⟩
def r39 : V3 := ⟨5, 2, -1⟩
def r40 : V3 := ⟨5, -2, 1⟩
def r41 : V3 := ⟨5, -1, -2⟩
def r42 : V3 := ⟨5, 2, 4⟩
def r43 : V3 := ⟨5, 1, -2⟩
def r44 : V3 := ⟨5, -1, 2⟩
def r45 : V3 := ⟨1, 5, -2⟩
def r46 : V3 := ⟨1, 1, -4⟩
def r47 : V3 := ⟨1, 5, 2⟩
def r48 : V3 := ⟨2, 5, 1⟩
def r49 : V3 := ⟨2, -5, 1⟩
def r50 : V3 := ⟨2, 5, -1⟩
def r51 : V3 := ⟨2, -5, -1⟩
def r52 : V3 := ⟨1, -5, -2⟩
def r53 : V3 := ⟨1, -5, 2⟩

/-- The 39 frames of the core, each three pairwise orthogonal nonzero vectors. -/
def coreFrames : List Frame :=
  [(r0, r13, r23),
   (r13, r21, r24),
   (r2, r12, r34),
   (r16, r30, r48),
   (r1, r7, r18),
   (r6, r25, r41),
   (r1, r27, r37),
   (r1, r8, r36),
   (r6, r28, r42),
   (r14, r17, r27),
   (r21, r32, r52),
   (r2, r4, r18),
   (r4, r14, r33),
   (r11, r32, r45),
   (r4, r10, r38),
   (r25, r31, r53),
   (r16, r34, r49),
   (r20, r29, r50),
   (r12, r15, r23),
   (r3, r16, r32),
   (r0, r3, r18),
   (r3, r20, r31),
   (r4, r22, r30),
   (r10, r28, r35),
   (r7, r21, r44),
   (r13, r22, r25),
   (r11, r14, r23),
   (r13, r35, r46),
   (r9, r17, r24),
   (r12, r19, r26),
   (r2, r24, r29),
   (r20, r33, r51),
   (r5, r6, r18),
   (r5, r9, r39),
   (r8, r19, r22),
   (r7, r15, r43),
   (r15, r31, r47),
   (r3, r17, r19),
   (r5, r26, r40)]

theorem coreFrames_length : coreFrames.length = 39 := by decide

/-- Every core frame is a frame: nonzero vectors, pairwise orthogonal. -/
theorem core_frames_are_frames : coreFrames.all Frame.ok = true := by decide

/-- Every core frame has at least two members among the 49 box rays. -/
theorem core_frames_meet_box : coreFrames.all (fun t => 2 ≤ t.boxCount) = true := by decide

/-- Every core frame is three box rays, or two box rays and the primitive cross product of
those two, which may leave the box. -/
theorem core_frames_from_box : coreFrames.all Frame.fromBox = true := by decide

/-- No `Nat` valuation gives each of the 39 core frames the sum `1`. -/
theorem core_unsat (c : V3 → Nat) : ¬ Sat c coreFrames := by
  intro H
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, -⟩ := H
  dsimp only at *
  generalize c r0 = a0, c r1 = a1, c r2 = a2, c r3 = a3, c r4 = a4, c r5 = a5, c r6 = a6, c r7 = a7, c r8 = a8, c r9 = a9, c r10 = a10, c r11 = a11, c r12 = a12, c r13 = a13, c r14 = a14, c r15 = a15, c r16 = a16, c r17 = a17, c r18 = a18, c r19 = a19, c r20 = a20, c r21 = a21, c r22 = a22, c r23 = a23, c r24 = a24, c r25 = a25, c r26 = a26, c r27 = a27, c r28 = a28, c r29 = a29, c r30 = a30, c r31 = a31, c r32 = a32, c r33 = a33, c r34 = a34, c r35 = a35, c r36 = a36, c r37 = a37, c r38 = a38, c r39 = a39, c r40 = a40, c r41 = a41, c r42 = a42, c r43 = a43, c r44 = a44, c r45 = a45, c r46 = a46, c r47 = a47, c r48 = a48, c r49 = a49, c r50 = a50, c r51 = a51, c r52 = a52, c r53 = a53 at *
  rcases Nat.lt_or_ge a3 1 with z3 | o3
  · rcases Nat.lt_or_ge a2 1 with z2 | o2
    · rcases Nat.lt_or_ge a0 1 with z0 | o0
      · have o18 := ks_zero_c e20 z0 z3
        have z5 := ks_one_ca e32 o18
        have z6 := ks_one_cb e32 o18
        have z4 := ks_one_cb e11 o18
        have z1 := ks_one_ca e4 o18
        have z7 := ks_one_cb e4 o18
        rcases Nat.lt_or_ge a13 1 with z13 | o13
        · have o23 := ks_zero_c e0 z0 z13
          have z11 := ks_one_ca e26 o23
          have z14 := ks_one_cb e26 o23
          have o33 := ks_zero_c e12 z4 z14
          have z20 := ks_one_ba e31 o33
          have z51 := ks_one_bc e31 o33
          have o31 := ks_zero_c e21 z3 z20
          have z15 := ks_one_ba e36 o31
          have z47 := ks_one_bc e36 o31
          have o43 := ks_zero_c e35 z7 z15
          have z12 := ks_one_ca e18 o23
          have o34 := ks_zero_c e2 z2 z12
          have z16 := ks_one_ba e16 o34
          have z49 := ks_one_bc e16 o34
          have o32 := ks_zero_c e19 z3 z16
          have z45 := ks_one_bc e13 o32
          have z21 := ks_one_ba e10 o32
          have z52 := ks_one_bc e10 o32
          have o44 := ks_zero_c e24 z7 z21
          have o24 := ks_zero_c e1 z13 z21
          have z29 := ks_one_bc e30 o24
          have o50 := ks_zero_c e17 z20 z29
          have z9 := ks_one_ca e28 o24
          have z17 := ks_one_cb e28 o24
          have o19 := ks_zero_c e37 z3 z17
          have z8 := ks_one_ba e34 o19
          have z22 := ks_one_bc e34 o19
          have o25 := ks_zero_c e25 z13 z22
          exact ks_two_ab e15 o25 o31
        · have z35 := ks_one_ab e27 o13
          have z46 := ks_one_ac e27 o13
          have z22 := ks_one_ab e25 o13
          have z25 := ks_one_ac e25 o13
          have o41 := ks_zero_c e5 z6 z25
          have o30 := ks_zero_c e22 z4 z22
          have z16 := ks_one_ba e3 o30
          have z48 := ks_one_bc e3 o30
          have o32 := ks_zero_c e19 z3 z16
          have z11 := ks_one_ba e13 o32
          have z45 := ks_one_bc e13 o32
          have z21 := ks_one_ba e10 o32
          have z52 := ks_one_bc e10 o32
          have o44 := ks_zero_c e24 z7 z21
          have z24 := ks_one_ac e1 o13
          have o29 := ks_zero_c e30 z2 z24
          have z20 := ks_one_ba e17 o29
          have z50 := ks_one_bc e17 o29
          have o31 := ks_zero_c e21 z3 z20
          have z15 := ks_one_ba e36 o31
          have z47 := ks_one_bc e36 o31
          have o43 := ks_zero_c e35 z7 z15
          have z53 := ks_one_bc e15 o31
          have z23 := ks_one_bc e0 o13
          have o14 := ks_zero_b e26 z11 z23
          have z33 := ks_one_bc e12 o14
          have o51 := ks_zero_c e31 z20 z33
          have z17 := ks_one_ab e9 o14
          have z27 := ks_one_ac e9 o14
          have o37 := ks_zero_c e6 z1 z27
          have o19 := ks_zero_c e37 z3 z17
          have z8 := ks_one_ba e34 o19
          have o36 := ks_zero_c e7 z1 z8
          have z12 := ks_one_ba e29 o19
          have z26 := ks_one_bc e29 o19
          have o40 := ks_zero_c e38 z5 z26
          exact ks_none e18 z12 z15 z23
      · have z18 := ks_one_ac e20 o0
        have o4 := ks_zero_b e11 z2 z18
        have z22 := ks_one_ab e22 o4
        have z30 := ks_one_ac e22 o4
        have z10 := ks_one_ab e14 o4
        have z38 := ks_one_ac e14 o4
        have z14 := ks_one_ab e12 o4
        have z33 := ks_one_ac e12 o4
        have z13 := ks_one_ab e0 o0
        have z23 := ks_one_ac e0 o0
        have o11 := ks_zero_a e26 z14 z23
        have z32 := ks_one_ab e13 o11
        have z45 := ks_one_ac e13 o11
        have o16 := ks_zero_b e19 z3 z32
        have z34 := ks_one_ab e16 o16
        have z49 := ks_one_ac e16 o16
        have o12 := ks_zero_b e2 z2 z34
        have z19 := ks_one_ab e29 o12
        have z26 := ks_one_ac e29 o12
        have o17 := ks_zero_b e37 z3 z19
        have z9 := ks_one_ba e28 o17
        have z24 := ks_one_bc e28 o17
        have o29 := ks_zero_c e30 z2 z24
        have z20 := ks_one_ba e17 o29
        have z50 := ks_one_bc e17 o29
        have o51 := ks_zero_c e31 z20 z33
        have o31 := ks_zero_c e21 z3 z20
        have z15 := ks_one_ba e36 o31
        have z47 := ks_one_bc e36 o31
        have z25 := ks_one_ba e15 o31
        have z53 := ks_one_bc e15 o31
        exact ks_none e25 z13 z22 z25
    · have z24 := ks_one_ab e30 o2
      have z29 := ks_one_ac e30 o2
      have z4 := ks_one_ab e11 o2
      have z18 := ks_one_ac e11 o2
      have o0 := ks_zero_a e20 z3 z18
      have z13 := ks_one_ab e0 o0
      have z23 := ks_one_ac e0 o0
      have o21 := ks_zero_b e1 z13 z24
      have z7 := ks_one_ba e24 o21
      have z44 := ks_one_bc e24 o21
      have o1 := ks_zero_a e4 z7 z18
      have z8 := ks_one_ab e7 o1
      have z36 := ks_one_ac e7 o1
      have z27 := ks_one_ab e6 o1
      have z37 := ks_one_ac e6 o1
      have z32 := ks_one_ab e10 o21
      have z52 := ks_one_ac e10 o21
      have o16 := ks_zero_b e19 z3 z32
      have z34 := ks_one_ab e16 o16
      have z49 := ks_one_ac e16 o16
      have z12 := ks_one_ab e2 o2
      have o15 := ks_zero_b e18 z12 z23
      have z31 := ks_one_ab e36 o15
      have z47 := ks_one_ac e36 o15
      have o20 := ks_zero_b e21 z3 z31
      have z33 := ks_one_ab e31 o20
      have z51 := ks_one_ac e31 o20
      have o14 := ks_zero_b e12 z4 z33
      have z11 := ks_one_ba e26 o14
      have o45 := ks_zero_c e13 z11 z32
      have z17 := ks_one_ab e9 o14
      have o19 := ks_zero_c e37 z3 z17
      have z22 := ks_one_bc e34 o19
      have o25 := ks_zero_c e25 z13 z22
      have z53 := ks_one_ac e15 o25
      have z6 := ks_one_ba e5 o25
      have z41 := ks_one_bc e5 o25
      have o5 := ks_zero_a e32 z6 z18
      have z26 := ks_one_ab e38 o5
      have z40 := ks_one_ac e38 o5
      have z9 := ks_one_ab e33 o5
      have z39 := ks_one_ac e33 o5
      exact ks_none e28 z9 z17 z24
  · have z17 := ks_one_ab e37 o3
    have z19 := ks_one_ac e37 o3
    have z20 := ks_one_ab e21 o3
    have z31 := ks_one_ac e21 o3
    have z0 := ks_one_ba e20 o3
    have z18 := ks_one_bc e20 o3
    have z16 := ks_one_ab e19 o3
    have z32 := ks_one_ac e19 o3
    rcases Nat.lt_or_ge a13 1 with z13 | o13
    · have o23 := ks_zero_c e0 z0 z13
      have z11 := ks_one_ca e26 o23
      have z14 := ks_one_cb e26 o23
      have o27 := ks_zero_c e9 z14 z17
      have z1 := ks_one_ba e6 o27
      have z37 := ks_one_bc e6 o27
      have o7 := ks_zero_b e4 z1 z18
      have z15 := ks_one_ab e35 o7
      have z43 := ks_one_ac e35 o7
      have o47 := ks_zero_c e36 z15 z31
      have z12 := ks_one_ca e18 o23
      have o26 := ks_zero_c e29 z12 z19
      have z5 := ks_one_ba e38 o26
      have z40 := ks_one_bc e38 o26
      have o6 := ks_zero_b e32 z5 z18
      have z28 := ks_one_ab e8 o6
      have z42 := ks_one_ac e8 o6
      have z25 := ks_one_ab e5 o6
      have z41 := ks_one_ac e5 o6
      have o22 := ks_zero_b e25 z13 z25
      have z8 := ks_one_ca e34 o22
      have o36 := ks_zero_c e7 z1 z8
      have z4 := ks_one_ba e22 o22
      have z30 := ks_one_bc e22 o22
      have o48 := ks_zero_c e3 z16 z30
      have o33 := ks_zero_c e12 z4 z14
      have z51 := ks_one_bc e31 o33
      have o2 := ks_zero_a e11 z4 z18
      have z24 := ks_one_ab e30 o2
      have z29 := ks_one_ac e30 o2
      have o50 := ks_zero_c e17 z20 z29
      have o9 := ks_zero_a e28 z17 z24
      have z39 := ks_one_bc e33 o9
      have o21 := ks_zero_b e1 z13 z24
      exact ks_two_ab e24 o7 o21
    · have z35 := ks_one_ab e27 o13
      have z46 := ks_one_ac e27 o13
      have z22 := ks_one_ab e25 o13
      have z25 := ks_one_ac e25 o13
      have o53 := ks_zero_c e15 z25 z31
      have o8 := ks_zero_a e34 z19 z22
      have z1 := ks_one_ba e7 o8
      have z36 := ks_one_bc e7 o8
      have o7 := ks_zero_b e4 z1 z18
      have z15 := ks_one_ab e35 o7
      have z43 := ks_one_ac e35 o7
      have o47 := ks_zero_c e36 z15 z31
      have z21 := ks_one_ab e24 o7
      have z44 := ks_one_ac e24 o7
      have o52 := ks_zero_c e10 z21 z32
      have z24 := ks_one_ac e1 o13
      have o9 := ks_zero_a e28 z17 z24
      have z5 := ks_one_ba e33 o9
      have z39 := ks_one_bc e33 o9
      have o6 := ks_zero_b e32 z5 z18
      have z28 := ks_one_ab e8 o6
      have z42 := ks_one_ac e8 o6
      have o10 := ks_zero_a e23 z28 z35
      have z4 := ks_one_ba e14 o10
      have z38 := ks_one_bc e14 o10
      have o30 := ks_zero_c e22 z4 z22
      have z48 := ks_one_bc e3 o30
      have o2 := ks_zero_a e11 z4 z18
      have z29 := ks_one_ac e30 o2
      have o50 := ks_zero_c e17 z20 z29
      have z12 := ks_one_ab e2 o2
      have z34 := ks_one_ac e2 o2
      have o49 := ks_zero_c e16 z16 z34
      have o26 := ks_zero_c e29 z12 z19
      have z40 := ks_one_bc e38 o26
      have o23 := ks_zero_c e18 z12 z15
      have z11 := ks_one_ca e26 o23
      have z14 := ks_one_cb e26 o23
      have o33 := ks_zero_c e12 z4 z14
      have z51 := ks_one_bc e31 o33
      have o27 := ks_zero_c e9 z14 z17
      have z37 := ks_one_bc e6 o27
      have o45 := ks_zero_c e13 z11 z32
      exact ks_two_bc e0 o13 o23

/-- No `Nat`-valued function on `Int^3` sums to `1` on every frame. -/
theorem no_nat_frame_function (f : V3 → Nat) (hF : IsFrameFunction f) : False :=
  core_unsat f (sat_of_frames f hF coreFrames core_frames_are_frames)

/-- For each core frame `k`, the 1-set of a valuation that satisfies every other core frame. -/
def coreWitness : List (List V3) :=
  [[r3, r4, r5, r7, r8, r11, r12, r24, r25, r27, r28, r46, r47, r48, r49, r50, r51, r52],
   [r3, r4, r5, r7, r8, r11, r12, r13, r24, r27, r28, r41, r47, r48, r49, r50, r51, r52, r53],
   [r2, r3, r6, r7, r8, r9, r10, r12, r13, r14, r30, r34, r37, r40, r45, r47, r50, r51, r52, r53],
   [r8, r10, r11, r12, r13, r16, r17, r18, r29, r30, r31, r33, r37, r39, r40, r41, r42, r43, r44, r52],
   [r2, r3, r6, r8, r9, r10, r13, r14, r15, r26, r30, r37, r44, r45, r49, r50, r51, r52, r53],
   [r3, r4, r6, r7, r8, r23, r24, r25, r26, r27, r34, r35, r39, r45, r47, r48, r50, r51, r52],
   [r1, r2, r3, r6, r9, r10, r21, r22, r23, r26, r27, r33, r43, r45, r46, r47, r48, r49, r50, r53],
   [r1, r2, r3, r6, r8, r9, r10, r13, r14, r15, r26, r30, r44, r45, r49, r50, r51, r52, r53],
   [r3, r4, r6, r7, r8, r9, r11, r12, r13, r27, r28, r29, r40, r47, r48, r49, r51, r52, r53],
   [r1, r2, r3, r6, r9, r10, r21, r22, r23, r26, r33, r43, r45, r46, r47, r48, r49, r50, r53],
   [r10, r17, r18, r21, r22, r23, r26, r29, r31, r32, r33, r34, r36, r37, r39, r41, r42, r43, r46, r48],
   [r3, r6, r7, r8, r9, r10, r12, r13, r14, r29, r30, r37, r40, r45, r47, r49, r51, r52, r53],
   [r10, r18, r19, r20, r23, r24, r25, r27, r30, r32, r34, r36, r39, r40, r42, r43, r44, r46, r47],
   [r8, r10, r11, r12, r13, r17, r18, r29, r30, r31, r32, r33, r37, r39, r40, r41, r42, r43, r44, r49],
   [r3, r4, r6, r7, r8, r9, r10, r11, r12, r13, r27, r29, r40, r47, r48, r49, r51, r52, r53],
   [r10, r18, r19, r23, r24, r25, r27, r30, r31, r32, r33, r34, r36, r39, r40, r42, r43, r44, r46, r50],
   [r10, r16, r17, r18, r21, r22, r23, r26, r29, r31, r33, r34, r36, r37, r39, r41, r42, r43, r45, r46],
   [r9, r10, r13, r14, r15, r18, r19, r20, r29, r30, r32, r34, r36, r37, r40, r41, r42, r44, r53],
   [r3, r4, r5, r7, r8, r12, r23, r24, r25, r27, r28, r45, r46, r47, r48, r49, r50, r51, r52],
   [r8, r10, r11, r12, r13, r17, r18, r29, r30, r31, r33, r37, r39, r40, r41, r42, r43, r44, r49, r52],
   [r4, r5, r7, r8, r11, r12, r13, r16, r17, r28, r29, r31, r37, r41, r51, r52],
   [r9, r10, r13, r14, r15, r18, r19, r29, r30, r32, r34, r36, r37, r40, r41, r42, r44, r51, r53],
   [r3, r4, r6, r7, r22, r23, r24, r26, r27, r30, r34, r35, r36, r39, r45, r47, r50, r51, r52, r53],
   [r3, r4, r6, r7, r8, r9, r11, r12, r13, r27, r29, r40, r47, r48, r49, r51, r52, r53],
   [r2, r3, r6, r7, r9, r10, r21, r22, r23, r26, r27, r33, r36, r45, r46, r47, r48, r49, r50, r53],
   [r3, r4, r6, r7, r8, r23, r24, r26, r27, r34, r35, r39, r45, r47, r48, r50, r51, r52, r53],
   [r1, r2, r3, r6, r9, r10, r11, r14, r21, r22, r23, r26, r43, r46, r47, r48, r49, r50, r51, r53],
   [r3, r4, r6, r7, r8, r9, r11, r12, r13, r27, r29, r35, r40, r47, r48, r49, r51, r52, r53],
   [r3, r4, r5, r7, r8, r11, r12, r13, r27, r28, r29, r41, r47, r48, r49, r51, r52, r53],
   [r3, r4, r5, r7, r8, r23, r24, r25, r27, r28, r34, r45, r46, r47, r48, r50, r51, r52],
   [r2, r3, r6, r7, r10, r22, r23, r24, r26, r27, r29, r33, r36, r39, r45, r46, r47, r48, r49, r52, r53],
   [r10, r18, r19, r20, r23, r24, r25, r27, r30, r32, r33, r34, r36, r39, r40, r42, r43, r44, r46, r47],
   [r3, r4, r7, r8, r9, r11, r12, r13, r27, r28, r29, r40, r41, r47, r48, r49, r51, r52, r53],
   [r3, r4, r5, r7, r8, r9, r11, r12, r13, r27, r28, r29, r41, r47, r48, r49, r51, r52, r53],
   [r1, r2, r3, r6, r9, r10, r13, r14, r15, r26, r30, r44, r45, r49, r50, r51, r52, r53],
   [r2, r3, r6, r7, r8, r9, r10, r13, r14, r15, r26, r30, r37, r45, r49, r50, r51, r52, r53],
   [r9, r10, r13, r14, r15, r18, r19, r29, r30, r31, r32, r34, r36, r37, r40, r41, r42, r44, r51],
   [r1, r3, r4, r5, r11, r13, r15, r17, r19, r28, r29, r34, r41, r44, r48, r51, r52, r53],
   [r3, r4, r5, r7, r8, r23, r24, r25, r26, r27, r28, r34, r45, r46, r47, r48, r50, r51, r52]]

/-- Deletion minimality: removing any one frame from the core leaves a system with a
`{0,1}` solution, exhibited by `coreWitness`. -/
theorem core_deletion_minimal :
    ∀ k : Fin 39, satB (indicator (coreWitness.getD k.val [])) (coreFrames.eraseIdx k.val) = true := by
  decide

/-! ## Negative control: the 26 frames inside the box alone are colourable -/

/-- The 26 orthogonal triples of box rays. -/
def boxTriples : List Frame :=
  [(⟨0, 0, 1⟩, ⟨0, 1, 0⟩, ⟨1, 0, 0⟩),
   (⟨0, 0, 1⟩, ⟨1, -2, 0⟩, ⟨2, 1, 0⟩),
   (⟨0, 0, 1⟩, ⟨1, -1, 0⟩, ⟨1, 1, 0⟩),
   (⟨0, 0, 1⟩, ⟨1, 2, 0⟩, ⟨2, -1, 0⟩),
   (⟨0, 1, -2⟩, ⟨0, 2, 1⟩, ⟨1, 0, 0⟩),
   (⟨0, 1, -1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 0⟩),
   (⟨0, 1, -1⟩, ⟨1, -1, -1⟩, ⟨2, 1, 1⟩),
   (⟨0, 1, -1⟩, ⟨1, 1, 1⟩, ⟨2, -1, -1⟩),
   (⟨0, 1, 0⟩, ⟨1, 0, -2⟩, ⟨2, 0, 1⟩),
   (⟨0, 1, 0⟩, ⟨1, 0, -1⟩, ⟨1, 0, 1⟩),
   (⟨0, 1, 0⟩, ⟨1, 0, 2⟩, ⟨2, 0, -1⟩),
   (⟨0, 1, 1⟩, ⟨1, -1, 1⟩, ⟨2, 1, -1⟩),
   (⟨0, 1, 1⟩, ⟨1, 1, -1⟩, ⟨2, -1, 1⟩),
   (⟨0, 1, 2⟩, ⟨0, 2, -1⟩, ⟨1, 0, 0⟩),
   (⟨1, -2, -2⟩, ⟨2, -1, 2⟩, ⟨2, 2, -1⟩),
   (⟨1, -2, -1⟩, ⟨1, 0, 1⟩, ⟨1, 1, -1⟩),
   (⟨1, -2, 1⟩, ⟨1, 0, -1⟩, ⟨1, 1, 1⟩),
   (⟨1, -2, 2⟩, ⟨2, -1, -2⟩, ⟨2, 2, 1⟩),
   (⟨1, -1, -2⟩, ⟨1, -1, 1⟩, ⟨1, 1, 0⟩),
   (⟨1, -1, -1⟩, ⟨1, -1, 2⟩, ⟨1, 1, 0⟩),
   (⟨1, -1, -1⟩, ⟨1, 0, 1⟩, ⟨1, 2, -1⟩),
   (⟨1, -1, 0⟩, ⟨1, 1, -2⟩, ⟨1, 1, 1⟩),
   (⟨1, -1, 0⟩, ⟨1, 1, -1⟩, ⟨1, 1, 2⟩),
   (⟨1, -1, 1⟩, ⟨1, 0, -1⟩, ⟨1, 2, 1⟩),
   (⟨1, 2, -2⟩, ⟨2, -2, -1⟩, ⟨2, 1, 2⟩),
   (⟨1, 2, 2⟩, ⟨2, -2, 1⟩, ⟨2, 1, -2⟩)]
def boxTriplesOnes : List V3 :=
  [⟨0, 0, 1⟩, ⟨0, 1, -2⟩, ⟨0, 1, -1⟩, ⟨0, 1, 2⟩, ⟨1, -2, -2⟩, ⟨1, -2, 1⟩, ⟨1, -2, 2⟩, ⟨1, -1, 1⟩, ⟨1, -1, 2⟩, ⟨1, 0, -2⟩, ⟨1, 0, 1⟩, ⟨1, 0, 2⟩, ⟨1, 1, -2⟩, ⟨1, 1, 2⟩, ⟨1, 2, -2⟩, ⟨1, 2, 2⟩, ⟨2, -1, 1⟩]

/-- The listed triples are frames of box rays in increasing `boxRays` position, with no
repeat, 26 of them, and the box has 26 orthogonal triples in increasing position. -/
theorem box_triples_complete :
    boxTriples.all (fun t => Frame.ok t && t.boxCount == 3 && t.increasing) = true ∧
      boxTriples.Nodup ∧
      boxTriples.length = 26 ∧ tripleCount boxRays = 26 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- The internal triples alone have a `{0,1}` solution: the pair completions are needed. -/
theorem box_triples_colourable : satB (indicator boxTriplesOnes) boxTriples = true := by decide

end WitnessedDifference.KochenSpeckerCore
