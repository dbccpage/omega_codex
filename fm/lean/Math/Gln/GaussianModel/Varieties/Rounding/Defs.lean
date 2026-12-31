import Gln.GaussianModel.Ramanujan.LengthCategory.ModuleLength
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Complex

noncomputable section
namespace GaussianVarieties.Round
open CategoryTheory Limits RamanujanBound Finset
attribute [scoped instance] Abelian.hasFiniteBiproducts

structure Mat (P : Type*) [Category P] where
  {ι κ : Type}
  [rows : Fintype ι]
  [columns : Fintype κ]
  src : ι → P
  tgt : κ → P
  entry (i j) : src i ⟶ tgt j
attribute [instance] Mat.rows Mat.columns

abbrev Ranks (P : Type*) [Category P] := Mat P → ℝ

abbrev Weight (P : Type*) [Category P] := Ranks P →L[ℝ] ℝ

section
variable {P Q C : Type*} [Category P] [Category Q] [Category C]

abbrev Mat.map (m : Mat P) (F : P ⥤ Q) : Mat Q := ⟨fun i => F.obj (m.src i), fun j => F.obj (m.tgt j), fun i j => F.map (m.entry i j)⟩
abbrev Mat.of {X Y : P} (f : X ⟶ Y) : Mat P := ⟨fun _ : Unit => X, fun _ : Unit => Y, fun _ _ => f⟩
abbrev Mat.hom [Preadditive C] [HasFiniteBiproducts C] (m : Mat C) : ⨁ m.src ⟶ ⨁ m.tgt := biproduct.matrix m.entry

def Mat.act {R : Type} [Ring R] (m : Mat (ModuleCat.{0} R)) (c : ∀ i, m.src i) (j) : m.tgt j := ∑ i, m.entry i j (c i)

def ranks [Abelian C] [SemiLength C] (M : P ⥤ C) : Ranks P := fun m => rank (m.map M).hom

open Classical in
def coranks [Preadditive Q] {F G : P ⥤ Q} (u : F ⟶ G) : Ranks Q →L[ℝ] Ranks P := .pi fun m =>
  .proj ⟨Sum.elim (fun j => F.obj (m.tgt j)) (m.map G).src, (m.map G).tgt,
    Sum.rec (fun i => Pi.single (M := fun j => F.obj (m.tgt i) ⟶ G.obj (m.tgt j)) i (u.app _)) (m.map G).entry⟩ - ∑ j, .proj (.of (u.app (m.tgt j)))

def Mat.homology (m : Mat P) : Weight P := ∑ i, .proj (.of (𝟙 (m.src i))) - (2 : ℝ) • .proj m
end

structure Values where
  R : Type
  [ring : Ring R]
  [algebra : Algebra ℚ R]
  [big : BigLength R]
attribute [instance] Values.ring Values.algebra Values.big

abbrev Values.C (v : Values) := (BigLength.finite v.R).FullSubcategory

structure Graded (r : ℕ) where
  Space : Type
  [category : SmallCategory Space]
  [preadditive : Preadditive Space]
  [linear : Linear ℚ Space]
  deg (V W : Space) : ℚ → Submodule ℚ (V ⟶ W)
  comp_mem {U V W a b f g} : f ∈ deg U V a → g ∈ deg V W b → f ≫ g ∈ deg U W (a + b)
  x (m : Fin (r + 1) → ℚ≥0) (V : Space) : V ⟶ V
  x_zero (V) : x 0 V = 𝟙 V
  x_add (m n V) : x (m + n) V = x m V ≫ x n V
  x_mem (m V) : x m V ∈ deg V V (∑ j, (m j : ℚ))
  central (m) {V W} (f : V ⟶ W) : x m V ≫ f = f ≫ x m W
  unit : Space
  retract (V) : 𝟙 V ∈ AddSubgroup.closure {h | ∃ i ∈ deg V unit 0, ∃ p ∈ deg unit V 0, i ≫ p = h}
  narrow (a) : ∀ δ > 0, ∀ f ∈ deg unit unit a, f ∈ AddSubgroup.closure
    {h | ∃ m b, |b| ≤ δ ∧ b + ∑ j, (m j : ℚ≥0) = a ∧ ∃ g ∈ deg unit unit b, g ≫ x m unit = h}
attribute [instance] Graded.category Graded.preadditive Graded.linear

namespace Graded
variable {r : ℕ} (B : Graded r) {σ : Type}

structure Free (tw : σ → ℚ) where
  V : B.Space
  a : σ

variable {B} {tw : σ → ℚ}

theorem cast_mem {V W a b f} (h : f ∈ B.deg V W a) (e : a = b := by simp) : f ∈ B.deg V W b := e ▸ h

instance : SmallCategory (B.Free tw) where
  Hom P Q := B.deg P.V Q.V (tw Q.a - tw P.a)
  id P := ⟨𝟙 _, cast_mem (B.x_zero _ ▸ B.x_mem 0 P.V)⟩
  comp f g := ⟨f.1 ≫ g.1, cast_mem (B.comp_mem f.2 g.2)⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc ..)

instance : Preadditive (B.Free tw) where
  homGroup P Q := inferInstanceAs (AddCommGroup (B.deg P.V Q.V _))
  add_comp _ _ _ _ _ _ := Subtype.ext (Preadditive.add_comp (C := B.Space) ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (Preadditive.comp_add (C := B.Space) ..)

instance : Linear ℚ (B.Free tw) where
  homModule P Q := inferInstanceAs (Module ℚ (B.deg P.V Q.V _))
  smul_comp _ _ _ _ _ _ := Subtype.ext (Linear.smul_comp (C := B.Space) (R := ℚ) ..)
  comp_smul _ _ _ _ _ _ := Subtype.ext (Linear.comp_smul (C := B.Space) (R := ℚ) ..)

def axis (V : B.Space) (j : Fin (r + 1)) (a b : σ) : (⟨V, a⟩ : B.Free tw) ⟶ ⟨V, b⟩ :=
  if h : tw b - tw a = 1 then ⟨B.x (Pi.single j 1) V, cast_mem (B.x_mem ..) (by simp [h, ← NNRat.cast_sum])⟩ else 0

variable (tw) in
abbrev koszul (V : B.Space) (a : Finset (Fin (r + 1)) → σ) : Mat (B.Free tw) :=
  ⟨fun T => ⟨V, a T⟩, fun T => ⟨V, a T⟩, fun T U => ∑ j ∈ U, if U.erase j = T then Koszul.sign j U • axis V j _ _ else 0⟩

variable (B) (w : ℕ)

abbrev Window := B.Free fun a : Fin (w + r + 2) => (a.1 : ℚ)

def size : Weight (B.Window w) := ∑ a, .proj (.of (𝟙 ⟨B.unit, a⟩))

abbrev term {w} (a : Fin (w + 1)) (T : Finset (Fin (r + 1))) : Fin (w + r + 2) := ⟨a + #T, by have := T.card_le_univ; simp at this; omega⟩

def defect : Weight (B.Window w) := ∑ a, (koszul _ B.unit (term a)).homology

structure Kernel where
  X (p : ℕ) : B.Free (fun a : ℚ => a) ⥤ B.Window w
  [additive : ∀ p, (X p).Additive]
  d (p : ℕ) : X (p + 1) ⟶ X p
  d_d (p) : d (p + 1) ≫ d p = 0
attribute [instance] Kernel.additive

abbrev twist (n : ℕ) : B.Window w ⥤ B.Free fun a : ℚ => a where
  obj P := ⟨P.V, n + P.a.1⟩
  map f := ⟨f.1, cast_mem f.2⟩

variable {B w}

def Adds (φ : Weight (B.Window w)) : Prop := ∀ (v v' : Values) (M : B.Window w ⥤ v.C) (N : B.Window w ⥤ v'.C) [M.Additive] [N.Additive],
  B.defect w (ranks M) = 0 → B.defect w (ranks N) = 0 → (∀ P, len (M.obj P) = len (N.obj P)) → ranks M ≤ ranks N → φ (ranks M) = φ (ranks N)

def Kills (π : CatCenter B.Space) (ρ : Ranks (B.Window w)) : Prop := ∀ (P : B.Window w) (f : P ⟶ P), f.1 = π.app P.V → ρ (.of f) = 0

namespace Kernel
variable (L : B.Kernel w)

def smooth (κ : Fin (r + 1) → ℝ) : Ranks (B.Window w) →L[ℝ] Ranks (B.Window w) := ∑ n, κ n • coranks ((B.twist w n).whiskerLeft (L.d 0))

structure Bounded (l N : ℕ) (C : ℝ) : Prop where
  regular (v : Values) (M : B.Window w ⥤ v.C) [M.Additive] (V) (n : ℕ) : ∀ p ≤ l + 1,
    letI d := (koszul _ V fun T => (n + #T : ℚ)).map (L.X p ⋙ M ⋙ ObjectProperty.ι _); ∀ c, d.act c = 0 → ∃ b, d.act b = c
  size (v : Values) (M : B.Window w ⥤ v.C) [M.Additive] : ∀ n ≤ N, ∀ p ≤ l + 1, len (M.obj ((L.X p).obj ⟨B.unit, n⟩)) ≤ C * B.size w (ranks M)
  exact (v : Values) (M : B.Window w ⥤ v.C) [M.Additive] : ∀ n ≤ N, ∀ p < l, len (M.obj ((L.X (p + 1)).obj ⟨B.unit, n⟩)) ≤
    rank (M.map ((L.d p).app ⟨B.unit, n⟩)) + rank (M.map ((L.d (p + 1)).app ⟨B.unit, n⟩)) + C * B.defect w (ranks M)

structure Scalar (π : CatCenter B.Space) : Prop where
  mem (V) : π.app V ∈ B.deg V V 0
  map (p) (P : B.Free fun a : ℚ => a) (f : P ⟶ P) : f.1 = π.app P.V → ((L.X p).map f).1 = π.app _

end Kernel
end Graded
end GaussianVarieties.Round
