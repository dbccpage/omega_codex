import DitaTorus.Algebra

namespace DitaTorus
open Std Lean.Grind
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false

inductive Seed | f0_8 | f8_0 | f16_16 | f0_16 | f8_8 | f16_0
  deriving DecidableEq, Repr
def Seed.exponents : Seed → Nat × Nat
  | .f0_8 => (0,8) | .f8_0 => (8,0) | .f16_16 => (16,16)
  | .f0_16 => (0,16) | .f8_8 => (8,8) | .f16_0 => (16,0)
def Seed.mirror : Seed → Bool | .f0_16 | .f8_8 | .f16_0 => true | _ => false
def Seed.qa (s : Seed) := if s.mirror then 2 else 1

/-- Original, unconjugated F₆ and Y₂⊗Qₐ columns in twelfths of a turn.
    Fourier diagonal exponents in the source use twenty-fourths. -/
def Seed.columnPhase (s : Seed) (col row : Nat) : Nat :=
  let j := row % 3
  let t := row / 3
  let m := col % 3
  let f := 4*j*m
  let d := if j == 0 then 0 else if j == 1 then s.exponents.1 / 2 else s.exponents.2 / 2
  (if col < 3 then f else if col < 6 then f+d+6*t
   else if col < 9 then f+4*s.qa*j*j+3*t else f+4*s.qa*j*j+9*t) % 12

/-- The original index that provides a given column of the representative. -/
def Seed.sourceCol (s : Seed) (j : Nat) : Nat :=
  let shift := match s with | .f0_8 | .f0_16 => 2 | .f8_0 | .f16_0 => 1 | _ => 0
  let k := (j%3 + (if 3 ≤ j && j < 6 then shift else 0)) % 3
  let m := if s.mirror then (3-k)%3 else k
  (if j<3 then 0 else if j<6 then 3 else if (j<9) != s.mirror then 6 else 9) + m

inductive Atom | integer (n : Int) | positiveRoot | negativeRoot
def Atom.box : Atom → Span
  | .integer n => ⟨n,n⟩ | .positiveRoot => ⟨866,867⟩ | .negativeRoot => ⟨-867,-866⟩
def cosAtom (p : Nat) : Atom :=
  match p%12 with
  | 0 => .integer 1000 | 1 | 11 => .positiveRoot | 2 | 10 => .integer 500
  | 3 | 9 => .integer 0 | 4 | 8 => .integer (-500) | 5 | 7 => .negativeRoot
  | _ => .integer (-1000)
def rootBox (p : Nat) : Rect := ⟨(cosAtom p).box,(cosAtom (p+9)).box⟩
def reflectBox (m : Bool) (a : Rect) : Rect := if m then ⟨a.re,a.im.neg⟩ else a
def Rect.pad (a : Rect) : Rect := ⟨a.re.pad,a.im.pad⟩

theorem seed_tables (s : Seed) : ∀ (j : Fin 12), s.sourceCol j < 12 ∧ ∀ (k : Fin 6),
    (reflectBox (!s.mirror) (rootBox (s.columnPhase (s.sourceCol j) k))).pad
      = coeff (phase j k) := by cases s <;> decide +kernel

theorem seed_column_permutation (s : Seed) : (∀ (i j : Fin 12),
    s.sourceCol i = s.sourceCol j → i = j) ∧
    (∀ i : Fin 12, ∃ j : Fin 12, s.sourceCol j = i.val) := by cases s <;> decide +kernel

variable {F : Type} [CommRing F] [LE F] [LT F] [IsLinearOrder F] [LawfulOrderLT F]
  [OrderedRing F] [DecidableEq F]

/-- w is the positive root of 750000, that is 500√3. -/
def Atom.value (w : F) : Atom → F
  | .integer n => (n:F) | .positiveRoot => w | .negativeRoot => -w
def rootValue (w : F) (p : Nat) : Pair F :=
  ⟨(cosAtom p).value w,(cosAtom (p+9)).value w⟩

theorem radical_bounds {w : F} (hw : 0 ≤ w) (h : w*w=((750000:Int):F)) :
    (Span.mk 866 867).Has w := by
  constructor
  · apply le_of_square hw
    rw [← Ring.intCast_mul,h]
    exact castLe (by decide)
  · apply le_of_square (pos_cast _ (by decide))
    rw [← Ring.intCast_mul,h]
    exact castLe (by decide)

theorem atom_has {w : F} (h : (Span.mk 866 867).Has w) (a : Atom) : a.box.Has (a.value w) := by
  cases a with
  | integer => exact ⟨Std.le_refl _,Std.le_refl _⟩
  | positiveRoot => exact h
  | negativeRoot => exact Span.neg_has h

theorem reflect_has (m : Bool) {a : Rect} {z : Pair F} (h : a.Has z) :
    (reflectBox m a).Has (orient m z) := by
  cases m
  · exact h
  · exact ⟨h.1,Span.neg_has h.2⟩

def errorBox : Rect := ⟨⟨-1,1⟩,⟨-1,1⟩⟩

/-- In each Cartesian component, 1000 times the given entry differs from the exact
    scaled center by at most one. The standard basis is fixed. -/
def Neighborhood (s : Seed) (r w : F) (b : Nat → Nat → Pair F) : Prop :=
  ∀ j, j < 12 → ∀ k, k < 6 → ∃ e : Pair F, errorBox.Has e ∧
    (b j k).scale ((1000:Int):F) = ((rootValue w (s.columnPhase j k)).scale r).plus e

def orientedColumn (s : Seed) (b : Nat → Nat → Pair F) (j k : Nat) :=
  orient (!s.mirror) (b (s.sourceCol j) k)

private theorem pad_has {x e : Pair F} {b : Rect} {a : F}
    (hx : b.Has x) (he : errorBox.Has e) (ha : (Span.mk 0 3).Has a) :
    b.pad.Has (x.plus (e.scale a)) := by
  have er : (Span.mk (-3) 3).Has (a*e.re) := Span.times_has ha he.1
  have ei : (Span.mk (-3) 3).Has (a*e.im) := Span.times_has ha he.2
  have br := Span.plus_has hx.1 er
  have bi := Span.plus_has hx.2 ei
  simpa only [Rect.Has,Rect.pad,Span.pad,Span.plus,Pair.plus,Pair.scale,Int.sub_eq_add_neg] using And.intro br bi

theorem scaled_columns {s : Seed} {r w : F} {b : Nat → Nat → Pair F}
    (hr0 : 0 ≤ r) (hr : ((6:Int):F)*(r*r)=1)
    (hw0 : 0 ≤ w) (hw : w*w=((750000:Int):F)) (hn : Neighborhood s r w b) :
    CoefficientBoxes (fun j k => (orientedColumn s b j k).scale (((6000:Int):F)*r)) := by
  let a : F := ((6:Int):F)*r
  have nonneg : 0 ≤ a := nonnegMul (pos_cast 6 (by decide)) hr0
  have ha : (Span.mk 0 3).Has a := by
    constructor
    · simpa only [Ring.intCast_zero] using nonneg
    · apply le_of_square (pos_cast _ (by decide))
      rw [gain_square r hr 6 6 (by decide), ← Ring.intCast_mul]; exact castLe (by decide)
  have har : a*r=1 := by unfold a; rw [Semiring.mul_assoc,hr]
  have hc : a*((1000:Int):F)=((6000:Int):F)*r := by
    unfold a
    rw [Semiring.mul_assoc,CommSemiring.mul_comm r,← Semiring.mul_assoc,← Ring.intCast_mul]
    rfl
  have scales (u v : F) (z : Pair F) : (z.scale v).scale u = z.scale (u*v) := by
    simp only [Pair.scale,Semiring.mul_assoc]
  have oneScale (z : Pair F) : z.scale 1=z := by cases z; simp [Pair.scale,Semiring.one_mul]
  intro j hj k hk
  obtain ⟨valid,table⟩ := seed_tables s ⟨j,hj⟩
  obtain ⟨e,he,eq⟩ := hn _ valid k hk
  let m := !s.mirror
  have he' : errorBox.Has (orient m e) := by
    have hm := reflect_has m he
    have same (flag : Bool) : reflectBox flag errorBox = errorBox := by cases flag <;> rfl
    rwa [same] at hm
  have hv := radical_bounds hw0 hw
  have center : (rootBox (s.columnPhase (s.sourceCol j) k)).Has (rootValue w _) :=
    ⟨atom_has hv _,atom_has hv _⟩
  have actual := congrArg (fun z => (orient m z).scale a) eq
  simp only [orient_scale, orient_plus, Pair.scale_plus, scales, har, oneScale, hc] at actual
  rw [← table ⟨k,hk⟩]
  change (_ : Rect).Has ((orient m (b (s.sourceCol j) k)).scale _)
  rw [actual]
  exact pad_has (reflect_has m center) he' ha
end DitaTorus
