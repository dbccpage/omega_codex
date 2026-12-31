import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.LineBundles
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.CategoryTheory.Preadditive.Basic

noncomputable section

namespace SteinbergForms.Round
open CategoryTheory Matrix Bundles

variable {σ : Type} {𝔅 : Bundles σ}

variable (𝔅) in
structure Cx where
  ι : Type
  [fintype : Fintype ι]
  [dec : DecidableEq ι]
  line : ι → 𝔅.Line
  deg : ι → ℤ
  d : Matrix ι ι 𝔅.R
  one_mem (i) : 1 ∈ 𝔅.Hom (line i) (line i)
  d_mem (i j) : d i j ∈ 𝔅.When (deg i = deg j + 1) (line j) (line i)
  square : d * d = 0

attribute [instance] Cx.fintype Cx.dec
attribute [simp] Cx.square

namespace Cx
variable {F G H X A B C : Cx 𝔅} {m n : ℤ}

@[simp] theorem square_assoc {a : Type} (f : Matrix F.ι a 𝔅.R) : F.d * (F.d * f) = 0 := by simp [← Matrix.mul_assoc]

def maps (F G : Cx 𝔅) (n : ℤ) : AddSubgroup (Matrix G.ι F.ι 𝔅.R) where
  carrier := {f | ∀ i j, f i j ∈ 𝔅.When (G.deg i = F.deg j + n) (F.line j) (G.line i)}
  zero_mem' _ _ := zero_mem _
  add_mem' h k i j := add_mem (h i j) (k i j)
  neg_mem' h i j := neg_mem (h i j)

theorem d_maps (F : Cx 𝔅) : F.d ∈ maps F F 1 := F.d_mem

theorem mul_maps {f g k} (h : g ∈ maps G H n) (l : f ∈ maps F G m) (e : m + n = k := by omega) : g * f ∈ maps F H k := fun i j =>
  sum_mem fun a _ => ⟨𝔅.comp_mem (h i a).1 (l a j).1, fun z => by
    have := (h i a).2 (left_ne_zero_of_mul z); have := (l a j).2 (right_ne_zero_of_mul z); omega⟩

theorem one_maps (F : Cx 𝔅) : 1 ∈ maps F F 0 := fun i j => by
  obtain rfl | n := eq_or_ne i j
  · rw [one_apply_eq]; exact ⟨F.one_mem i, by simp⟩
  · simp [n]

def chains (F G : Cx 𝔅) : AddSubgroup (Matrix G.ι F.ι 𝔅.R) where
  carrier := {f | f ∈ maps F G 0 ∧ G.d * f = f * F.d}
  zero_mem' := by simp
  add_mem' h k := ⟨add_mem h.1 k.1, by rw [Matrix.mul_add, Matrix.add_mul, h.2, k.2]⟩
  neg_mem' h := by simpa using h

instance instCategory : Category.{0} (Cx 𝔅) where
  Hom F G := chains F G
  id F := ⟨1, F.one_maps, by simp⟩
  comp f g := ⟨g.1 * f.1, mul_maps g.2.1 f.2.1, by rw [← Matrix.mul_assoc, g.2.2, Matrix.mul_assoc, f.2.2, Matrix.mul_assoc]⟩
  id_comp _ := Subtype.ext (Matrix.mul_one _)
  comp_id _ := Subtype.ext (Matrix.one_mul _)
  assoc _ _ _ := Subtype.ext (Matrix.mul_assoc ..).symm

instance instPreadditive : Preadditive (Cx 𝔅) where
  homGroup F G := inferInstanceAs (AddCommGroup (chains F G))
  add_comp _ _ _ _ _ _ := Subtype.ext (Matrix.mul_add ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (Matrix.add_mul ..)

@[elab_without_expected_type] def mat (f : F ⟶ G) : Matrix G.ι F.ι 𝔅.R := f.1

def hom (f : Matrix G.ι F.ι 𝔅.R) (h : f ∈ maps F G 0) (e : G.d * f = f * F.d) : F ⟶ G := ⟨f, h, e⟩

theorem mat_maps (f : F ⟶ G) : mat f ∈ maps F G 0 := f.2.1
theorem d_mat (f : F ⟶ G) : G.d * mat f = mat f * F.d := f.2.2

theorem d_mat_assoc {a : Type} (f : F ⟶ G) (g : Matrix F.ι a 𝔅.R) : G.d * (mat f * g) = mat f * (F.d * g) := by
  simp only [← Matrix.mul_assoc, d_mat]

@[ext] theorem hom_ext {f g : F ⟶ G} (h : mat f = mat g) : f = g := Subtype.ext h
@[simp] theorem mat_hom (f : Matrix G.ι F.ι 𝔅.R) (h e) : mat (hom f h e) = f := rfl
@[simp] theorem mat_hom' (f : Matrix G.ι F.ι 𝔅.R) (h : ∀ i j, f i j ∈ 𝔅.When (G.deg i = F.deg j + 0) (F.line j) (G.line i)) (e) : mat (hom f h e) = f := rfl
@[simp] theorem mat_id : mat (𝟙 F) = 1 := rfl
@[simp] theorem mat_comp (f : F ⟶ G) (g : G ⟶ H) : mat (f ≫ g) = mat g * mat f := rfl
@[simp] theorem mat_zero : mat (0 : F ⟶ G) = 0 := rfl
@[simp] theorem mat_add (f g : F ⟶ G) : mat (f + g) = mat f + mat g := rfl
@[simp] theorem mat_neg (f : F ⟶ G) : mat (-f) = -mat f := rfl
@[simp] theorem mat_sub (f g : F ⟶ G) : mat (f - g) = mat f - mat g := rfl

@[simp] theorem mat_sum {a : Type} (s : Finset a) (f : a → (F ⟶ G)) : mat (∑ i ∈ s, f i) = ∑ i ∈ s, mat (f i) :=
  map_sum (AddMonoidHom.mk' mat mat_add) f s

section
variable {R a b c : Type} [Ring R]

theorem rows_add (f f' : Matrix a c R) (g g' : Matrix b c R) : fromRows f g + fromRows f' g' = fromRows (f + f') (g + g') := by ext (i | i) <;> rfl
theorem cols_add (f f' : Matrix c a R) (g g' : Matrix c b R) : fromCols f g + fromCols f' g' = fromCols (f + f') (g + g') := by ext _ (i | i) <;> rfl

end

macro "blocks" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [fromBlocks_multiply, fromBlocks_mul_fromRows, fromCols_mul_fromBlocks, ↓fromCols_mul_fromRows, rows_add, cols_add, Matrix.mul_assoc,
    Matrix.mul_add, Matrix.add_mul, fromRows_ext_iff, fromCols_ext_iff, $l,*])

attribute [simp high] fromCols_mul_fromRows

def null (F G : Cx 𝔅) : AddSubgroup (F ⟶ G) where
  carrier := {f | ∃ h ∈ maps F G (-1), mat f = G.d * h + h * F.d}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨h, m, e⟩ ⟨k, n, p⟩ => ⟨h + k, add_mem m n, by blocks [e, p]; abel⟩
  neg_mem' := fun ⟨h, m, e⟩ => ⟨-h, neg_mem m, by simp [e, add_comm]⟩

abbrev Null (f : F ⟶ G) : Prop := f ∈ null F G

theorem null_comp {f : F ⟶ G} (h : Null f) (g : G ⟶ H) : Null (f ≫ g) :=
  have ⟨h, m, e⟩ := h; ⟨mat g * h, mul_maps (mat_maps g) m, by blocks [e, d_mat_assoc]⟩

theorem comp_null (f : F ⟶ G) {g : G ⟶ H} (h : Null g) : Null (f ≫ g) :=
  have ⟨h, m, e⟩ := h; ⟨h * mat f, mul_maps m (mat_maps f), by blocks [e, d_mat]⟩

structure Exact (f : A ⟶ B) (g : B ⟶ C) : Prop where
  null : Null (f ≫ g)
  lift {X : Cx 𝔅} (v : X ⟶ B) : Null (v ≫ g) → ∃ w, Null (v - w ≫ f)

abbrev shift (F : Cx 𝔅) (n : ℤ) : Cx 𝔅 where
  ι := F.ι
  line := F.line
  deg i := F.deg i - n
  d := -F.d
  one_mem := F.one_mem
  d_mem i j := neg_mem (When.mono (F.d_mem i j) (by omega))
  square := by simp

structure Cocycle (C A : Cx 𝔅) where
  val : Matrix A.ι C.ι 𝔅.R
  mem : val ∈ maps C A 1
  comm : A.d * val = -(val * C.d)

abbrev glue (δ : Cocycle C A) : Cx 𝔅 where
  ι := A.ι ⊕ C.ι
  line := Sum.elim A.line C.line
  deg := Sum.elim A.deg C.deg
  d := fromBlocks A.d δ.val 0 C.d
  one_mem := Sum.rec A.one_mem C.one_mem
  d_mem := by rintro (i | i) (j | j); exacts [A.d_mem i j, δ.mem i j, zero_mem _, C.d_mem i j]
  square := by blocks [δ.comm]

variable {δ : Cocycle C A}

theorem rows_maps {f g} (h : f ∈ maps X A n) (k : g ∈ maps X C n) : fromRows f g ∈ maps X (glue δ) n := Sum.rec h k
theorem cols_maps {f g} (h : f ∈ maps A X n) (k : g ∈ maps C X n) : fromCols f g ∈ maps (glue δ) X n := fun i => Sum.rec (h i) (k i)

theorem exists_rows {f} (h : f ∈ maps X (glue δ) n) : ∃ a ∈ maps X A n, ∃ c ∈ maps X C n, f = fromRows a c :=
  ⟨f.toRows₁, fun i => h (.inl i), f.toRows₂, fun i => h (.inr i), by simp⟩

def inl (δ : Cocycle C A) : A ⟶ glue δ := hom (fromRows 1 0) (rows_maps A.one_maps (zero_mem _)) (by blocks [])
def snd (δ : Cocycle C A) : glue δ ⟶ C := hom (fromCols 0 1) (cols_maps (zero_mem _) C.one_maps) (by blocks [])

@[simp] theorem mat_inl : mat (inl δ) = fromRows 1 0 := rfl
@[simp] theorem mat_snd : mat (snd δ) = fromCols 0 1 := rfl

theorem exact_glue (δ : Cocycle C A) : Exact (inl δ) (snd δ) where
  null := ⟨0, by simp⟩
  lift {X} v := fun ⟨h, m, e⟩ => by
    obtain ⟨a, p, c, -, r⟩ := exists_rows (mat_maps v)
    have k := d_mat v
    obtain rfl : c = C.d * h + h * X.d := by simpa [r] using e
    simp only [r, fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff] at k
    refine ⟨hom (a - δ.val * h) (sub_mem p (mul_maps δ.mem m)) ?_, fromRows 0 h, rows_maps (zero_mem _) m, by blocks [r, sub_eq_add_neg]⟩
    rw [Matrix.sub_mul, ← k.1, Matrix.mul_sub, ← Matrix.mul_assoc, δ.comm]; blocks []; abel

def glueMap {A' C' : Cx 𝔅} {δ' : Cocycle C' A'} (f : A ⟶ A') (g : C ⟶ C') (e : δ'.val * mat g = mat f * δ.val) : glue δ ⟶ glue δ' :=
  hom (fromBlocks (mat f) 0 0 (mat g)) (by rintro (i | i) (j | j); exacts [mat_maps f i j, zero_mem _, zero_mem _, mat_maps g i j]) (by blocks [e, d_mat])

@[simp] theorem mat_glueMap {A' C' : Cx 𝔅} {δ' : Cocycle C' A'} (f : A ⟶ A') (g : C ⟶ C') (e : δ'.val * mat g = mat f * δ.val) :
    mat (glueMap f g e) = fromBlocks (mat f) 0 0 (mat g) := rfl

abbrev split (C A : Cx 𝔅) : Cocycle C A := ⟨0, zero_mem _, by simp⟩
abbrev sum (A C : Cx 𝔅) : Cx 𝔅 := glue (split C A)

def lift (f : X ⟶ A) (g : X ⟶ C) : X ⟶ A.sum C := hom (fromRows (mat f) (mat g)) (rows_maps (mat_maps f) (mat_maps g)) (by blocks [d_mat])
def desc (f : A ⟶ X) (g : C ⟶ X) : A.sum C ⟶ X := hom (fromCols (mat f) (mat g)) (cols_maps (mat_maps f) (mat_maps g)) (by blocks [d_mat])

@[simp] theorem mat_lift (f : X ⟶ A) (g : X ⟶ C) : mat (lift f g) = fromRows (mat f) (mat g) := rfl
@[simp] theorem mat_desc (f : A ⟶ X) (g : C ⟶ X) : mat (desc f g) = fromCols (mat f) (mat g) := rfl

@[simp] theorem lift_desc (f : X ⟶ A) (g : X ⟶ C) (a : A ⟶ F) (b : C ⟶ F) : lift f g ≫ desc a b = f ≫ a + g ≫ b := by ext1; simp
theorem comp_lift (h : F ⟶ X) (f : X ⟶ A) (g : X ⟶ C) : h ≫ lift f g = lift (h ≫ f) (h ≫ g) := by ext1; simp
theorem desc_comp (f : A ⟶ X) (g : C ⟶ X) (h : X ⟶ F) : desc f g ≫ h = desc (f ≫ h) (g ≫ h) := by ext1; simp

@[simps] abbrev fibre (g : F ⟶ G) : Cocycle F (G.shift (-1)) := ⟨mat g, fun i j => When.mono (mat_maps g i j) (by simp), by simp [d_mat]⟩
abbrev fib (g : F ⟶ G) : Cx 𝔅 := glue (fibre g)
abbrev ker (g : F ⟶ G) : fib g ⟶ F := snd _

theorem exact_ker (g : F ⟶ G) : Exact (ker g) g where
  null := ⟨fromCols 1 0, cols_maps (fun i j => When.mono (G.one_maps i j) (by simp)) (zero_mem _), by blocks []⟩
  lift v := fun ⟨h, m, e⟩ => ⟨hom (fromRows h (mat v)) (rows_maps (fun i j => When.mono (m i j) (by dsimp; omega)) (mat_maps v))
    (by rw [mat_comp] at e; blocks [e, d_mat]), 0, by simp⟩

@[simps] abbrev cofibre (f : F ⟶ G) : Cocycle (F.shift 1) G := ⟨mat f, fun i j => When.mono (mat_maps f i j) (by simp), by simp [d_mat]⟩
abbrev cone (f : F ⟶ G) : Cx 𝔅 := glue (cofibre f)
abbrev toMappingCone (f : F ⟶ G) : G ⟶ cone f := inl _

def shiftMap (f : F ⟶ G) (n : ℤ) : F.shift n ⟶ G.shift n := hom (mat f) (fun i j => When.mono (mat_maps f i j) (by simp)) (by simp [d_mat])

@[simp] theorem mat_shiftMap (f : F ⟶ G) : mat (shiftMap f n) = mat f := rfl

theorem exact_cokernel₂ (f : F ⟶ G) : Exact f (toMappingCone f) where
  null := ⟨fromRows 0 1, rows_maps (zero_mem _) fun i j => When.mono (F.one_maps i j) (by dsimp; omega), by blocks []⟩
  lift {X} v := fun ⟨h, m, e⟩ => by
    obtain ⟨a, p, c, q, rfl⟩ := exists_rows m
    obtain ⟨e, k⟩ : mat v = G.d * a + mat f * c + a * X.d ∧ 0 = -(F.d * c) + c * X.d := by revert e; blocks []
    exact ⟨hom c (fun i j => When.mono (q i j) (by dsimp; omega)) (neg_add_eq_zero.1 k.symm), a, p, by simp [e]; abel⟩

theorem exact_snd (f : F ⟶ G) : Exact (snd (cofibre f)) (shiftMap f 1) where
  null := ⟨fromCols 1 0, cols_maps (fun i j => When.mono (G.one_maps i j) (by dsimp; omega)) (zero_mem _), by blocks []⟩
  lift v := fun ⟨h, m, e⟩ => ⟨hom (fromRows h (mat v)) (rows_maps (fun i j => When.mono (m i j) (by dsimp; omega)) (mat_maps v))
    (by rw [mat_comp, mat_shiftMap] at e; blocks [e, ← d_mat v]), 0, by simp⟩

def coneMap {f : F ⟶ G} {g : A ⟶ B} (a : F ⟶ A) (b : G ⟶ B) (e : a ≫ g = f ≫ b) : cone f ⟶ cone g := glueMap b (shiftMap a 1) (congrArg mat e)

@[simp] theorem mat_coneMap {f : F ⟶ G} {g : A ⟶ B} (a : F ⟶ A) (b : G ⟶ B) (e : a ≫ g = f ≫ b) :
    mat (coneMap a b e) = fromBlocks (mat b) 0 0 (mat a) := rfl

structure Like (F G : Cx 𝔅) where
  e : F.ι ≃ G.ι
  s : F.ι → ℤˣ := fun _ => 1
  line (i) : G.line (e i) = F.line i
  deg (i) : G.deg (e i) = F.deg i
  d (i j) : s j • G.d (e i) (e j) = s i • F.d i j

namespace Like
variable (p : Like F G)

def matrix : Matrix G.ι F.ι 𝔅.R := .of fun i j => if i = p.e j then p.s j • 1 else 0

@[simp] theorem mul_matrix {a : Type} (f : Matrix a G.ι 𝔅.R) (i j) : (f * p.matrix) i j = p.s j • f i (p.e j) := by simp [matrix, mul_apply, mul_smul_comm]
@[simp] theorem matrix_mul {a : Type} (f : Matrix F.ι a 𝔅.R) (i j) : (p.matrix * f) (p.e i) j = p.s i • f i j := by simp [matrix, mul_apply]

def map : F ⟶ G := hom p.matrix (fun i j => by
    simp only [matrix, of_apply]; split_ifs with h
    · rw [h, p.line, p.deg]; simpa [Units.smul_def] using zsmul_mem (F.one_maps j j) (p.s j)
    · exact zero_mem _) (by ext i j; obtain ⟨i, rfl⟩ := p.e.surjective i; simp [p.d])

def symm : Like G F where
  e := p.e.symm
  s i := p.s (p.e.symm i)
  line i := by simp [← p.line]
  deg i := by simp [← p.deg]
  d := p.e.surjective.forall₂.2 fun i j => by
    simpa [smul_smul, mul_assoc, mul_left_comm _ (p.s j)] using congrArg ((p.s i * p.s j) • ·) (p.d i j).symm

theorem comm (q : Like A B) (f : F ⟶ A) (g : G ⟶ B) (h : ∀ i j, p.s j • mat g (q.e i) (p.e j) = q.s i • mat f i j) : p.map ≫ g = f ≫ q.map := by
  ext i j; obtain ⟨i, rfl⟩ := q.e.surjective i; simp [map, h]

theorem mat_comp (f : G ⟶ H) (i j) : mat (p.map ≫ f) i j = p.s j • mat f i (p.e j) := p.mul_matrix ..

instance : IsIso p.map := by
  refine ⟨p.symm.map, ?_, ?_⟩ <;> ext i j <;> rw [mat_comp] <;> change _ • ite _ _ _ = _ <;> simp [symm, one_apply, smul_smul]

end Like
end Cx
end SteinbergForms.Round
