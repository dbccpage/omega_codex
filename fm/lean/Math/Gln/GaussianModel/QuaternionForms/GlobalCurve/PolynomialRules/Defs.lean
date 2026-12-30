import Gln.GaussianModel.QuaternionForms.GlobalCurve.Defs

noncomputable section
namespace QuaternionForms.Global
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory MulOpposite
open GaussianFoundations (Flow)
open scoped ENNReal
variable {L B ι M : Type} [CField L] [Ring B] {Z : Flow}

abbrev Poly (B : Type) [Ring B] := ℕ →₀ B

abbrev Poly₂ (B : Type) [Ring B] := ℕ → Poly B

variable (B) in
def width (w : ℕ) : Submodule Bᵐᵒᵖ (Poly B) := Finsupp.supported B Bᵐᵒᵖ (Iio w)

theorem mem_width {w} {v : Poly B} : v ∈ width B w ↔ ∀ n, w ≤ n → v n = 0 := by simp [width, Finsupp.mem_supported']

def box (X Y : Submodule Bᵐᵒᵖ (Poly B)) : Submodule Bᵐᵒᵖ (Poly₂ B) :=
  (⨅ m, (X.map Finsupp.lcoeFun).comap ((Finsupp.lapply m).compLeft ℕ)) ⊓ .pi univ fun _ => Y

theorem mem_box {X Y : Submodule Bᵐᵒᵖ (Poly B)} {d} : d ∈ box X Y ↔ (∀ m, ∃ v ∈ X, ∀ n, v n = d n m) ∧ ∀ n, d n ∈ Y := by
  simp [box, funext_iff]

def toEnt (φ : Poly (Const L)) : Poly (Entire L) := φ.mapRange (entire L).ofConst (map_zero _)

def toField (φ : Poly (Const L)) : Poly L := φ.mapRange (↑) rfl

def ofEnt (v : Poly (Entire L)) : Poly L := v.mapRange (↑) rfl

@[simp] theorem toEnt_apply (φ : Poly (Const L)) (n) : toEnt φ n = (entire L).ofConst (φ n) := rfl
@[simp] theorem toField_apply (φ : Poly (Const L)) (n) : toField φ n = φ n := rfl
@[simp] theorem ofEnt_apply (v : Poly (Entire L)) (n) : ofEnt v n = v n := rfl

def entPart (X : Submodule Lᵐᵒᵖ (Poly L)) : Submodule (Entire L)ᵐᵒᵖ (Poly (Entire L)) where
  carrier := ofEnt ⁻¹' X
  zero_mem' := (congrArg (· ∈ X) (by ext; simp)).mp X.zero_mem
  add_mem' h k := (congrArg (· ∈ X) (by ext; simp)).mp (X.add_mem h k)
  smul_mem' a _ h := (congrArg (· ∈ X) (by ext; simp)).mp (X.smul_mem (op (a.unop : L)) h)

@[simp] theorem mem_entPart {X : Submodule Lᵐᵒᵖ (Poly L)} {v} : v ∈ entPart X ↔ ofEnt v ∈ X := .rfl

def entSpan (D : Submodule (Const L)ᵐᵒᵖ (Poly₂ (Const L))) : Submodule (Entire L)ᵐᵒᵖ (Poly₂ (Entire L)) :=
  .span _ {v | ∃ d ∈ D, ∀ n, v n = toEnt (d n)}

def Nearly [AddCommGroup M] [Module (Entire L)ᵐᵒᵖ M] (ε : ℝ) (X Y : Submodule (Entire L)ᵐᵒᵖ M) : Prop :=
  ∃ (v : M) (q : Const L), ‖q‖ ≤ ε ∧ X ≤ Y ⊔ .span _ {op ((entire L).ofConst q) • v}

structure Kernels (α : Translations L Z) where
  frame : Frame
  K : Profile Z → Submodule Lᵐᵒᵖ (Poly L)
  saturated (P) : Saturated (K P)
  smul_mem {P v} {g : 𝔖} : g • frame = frame → v ∈ K P → g • v ∈ K P
  mul_mem {P v} {a : L} : a ⫫ frame → v ∈ K P → a • v ∈ K P
  corank (P) (w : ℕ) : Rk (width L w) (K P) = .ofReal (min w P.mass)
  sup (P Q) : K (P ⊔ Q) = K P ⊓ K Q
  shift_mem {P} {v : Poly L} (τ : Z) : v ∈ K P → v.mapRange (α τ) (map_zero _) ∈ K (P.shift τ)
  tame : CSubring L
  inverse_tame {a : L} : a ∈ tame → Ring.inverse a ∈ tame
  dense_tame : Dense (tame : Set L)
  swap : 𝔖
  swap_swap : swap * swap = 1
  apart : frame ⫫ swap • frame

namespace Kernels
variable {α : Translations L Z} (T : Kernels α)

def K' (P : Profile Z) : Submodule Lᵐᵒᵖ (Poly L) where
  carrier := {v | T.swap • v ∈ T.K P}
  zero_mem' := by simp
  add_mem' h k := by simpa using add_mem h k
  smul_mem' a _ h := (congrArg (· ∈ T.K P) (by ext; simp)).mp ((T.K P).smul_mem (op (T.swap • a.unop)) h)

theorem mem_K' {P v} : v ∈ T.K' P ↔ T.swap • v ∈ T.K P := .rfl

def Vanishes (v : Poly L) : Prop := ∀ ε > 0, ∀ᶠ β : Profile Z in Profile.thin 1, Rk (Lᵐᵒᵖ ∙ v) (T.K β) ≤ .ofReal (ε * β.mass)

def Takes (a : L) (φ ψ : Poly (Const L)) : Prop := T.Vanishes (toField ψ - a • toField φ)

def dom (a : L) : Submodule (Const L)ᵐᵒᵖ (Poly (Const L)) := .span _ {φ | ∃ ψ, T.Takes a φ ψ}

def sections (J : Submodule (Entire L)ᵐᵒᵖ (Poly (Entire L))) : Submodule (Const L)ᵐᵒᵖ (Poly₂ (Const L)) :=
  .span _ {d | ∃ (m : ℕ) (v : Fin m → Poly (Entire L)) (φ : Fin m → Poly (Const L)), (∀ i, v i ∈ J) ∧
    (∀ i n, (v i n : L) ∈ T.tame ∧ v i n ⫫ T.frame) ∧ ∀ n, T.Vanishes (toField (d n) - ∑ i, (v i n : L) • toField (φ i))}

def lat (P : Profile Z) (w : ℕ) : Submodule (Entire L)ᵐᵒᵖ (Poly (Entire L)) := entPart (T.K' P ⊓ width L w)

def D (P : Profile Z) (w : ℕ) : Submodule (Const L)ᵐᵒᵖ (Poly₂ (Const L)) := T.sections (T.lat P w)

def colength (w : ℕ) (J : Submodule (Entire L)ᵐᵒᵖ (Poly (Entire L))) : ℝ≥0∞ := Rk (box (width (Const L) w) ⊤) (T.sections J)

def _root_.QuaternionForms.Global.Kills (X : Submodule Lᵐᵒᵖ (Poly L)) (w : ℕ) (j : ℕ → L) : Prop :=
  ∀ v ∈ X, v ∈ width L w → ∑ n ∈ .range w, j n * v n = 0

def entries (β P : Profile Z) : Set (Two L) :=
  {f | ∃ (w : ℕ) (j : ℕ → Entire L) (v : Poly (Entire L)), Kills (T.K β) w (j ·) ∧ v ∈ entPart (T.K P ⊓ width L w) ∧
    f = ∑ n ∈ .range w, Two.x L (j n) * Two.y L (v n)}

def ideal (P : Profile Z) : RIdeal (Two L) :=
  hull (Two.base L) (.span _ {h | ∃ (β P' : Profile Z) (r : Two L) (g : 𝔖), β.FitsInside P P' ∧ ∃ f ∈ T.entries β P', h = r * g • f})

end Kernels

structure Rules (α : Translations L Z) (κ : Measure Z) extends T : Kernels α where
  finite {a : L} : a ∈ tame → a ⫫ frame → Rk ⊤ (T.dom a) ≠ ∞
  hidden {m n : ℕ} {a : Fin m → Entire L} {b : Fin n → L} : (∀ i, (a i : L) ∈ tame) → (∀ i, b i ∈ tame) → a ⫫ frame → b ⫫ frame → a ⫫ b →
    Rk ⊤ ((⨅ i, T.dom (a i)) ⊔ ⨅ i, T.dom (b i)) = 0
  symmetric {P Q : Profile Z} {w w' : ℕ} {d d' : Poly₂ (Const L)} : Q ⋐ P → d ∈ T.D P w → (∀ n, d n ∈ width _ w') →
    (∀ m n, d' m n = swap • d n m) → Rk ((Const L)ᵐᵒᵖ ∙ d') (T.D Q.adj w') = 0
  triangle {B C P : Profile Z} {w w' : ℕ} {d j} {v : Poly L} : B.FitsInside C P → d ∈ T.D P w → (∀ n, d n ∈ width _ w') →
    Kills (K C.adj) w' j → j ⫫ swap • frame → (∀ n, v n = ∑ m ∈ .range w', j m * d n m) → v ∈ T.K' B
  binomial {A B C P : Profile Z} {w : ℕ} {v ε} : B.FitsInside C P → v ∈ box (T.lat P w) (entPart (K A)) → 0 < ε →
    Nearly ε (.span _ {v}) (entSpan (T.D B w) ⊔ box ⊤ (entPart (K (A + C))))
  linear {P : Profile Z} {a : L} {m : ℕ} {φ ψ : Fin m → Poly (Const L)} {x : Fin m → L} : a ∈ tame → a ⫫ frame →
    (∀ i, T.Takes a (φ i) (ψ i)) → ∑ i, op (x i) • toField (φ i) ∈ K P → ∑ i, op (x i) • toField (ψ i) ∈ K P
  thin {a : L} {ε : ℝ} : a ∈ tame → a ⫫ frame → 0 < ε → ∀ᶠ β : Profile Z in Profile.thin 1,
    Rk (.span Lᵐᵒᵖ {v | ∃ φ ψ, T.Takes a φ ψ ∧ v = toField ψ - a • toField φ}) (K β) ≤ .ofReal (ε * β.mass)
  wide (P : Profile Z) {ε} : 0 < ε → ∃ w, ∀ w', Nearly ε (width (Entire L) w') (width _ w ⊔ entPart (K P))
  sylvester (P : Profile Z) {ε} : 0 < ε → ∃ (β P' : Profile Z) (w n : ℕ) (u : Poly (Entire L)) (q : Const L),
    β.FitsInside P P' ∧ n * β.mass = 1 ∧ 0 < w ∧ ‖q‖ ≤ β.mass ∧ u ∈ T.lat P' w ∧ (u, q) ⫫ frame ∧
      ∀ w', Nearly (β.mass * (P.mass + ε)) (box (width _ w) (width _ w')) (entSpan (T.D β w) ⊔ box (.span _ {op ((entire L).ofConst q) • u}) ⊤)
  crossing_of (crt : ∀ P (z : RankType (Entire L)), (∀ f ∈ T.ideal P, z.rank ((Var.id L).pair (.id L) f) = 0) → z ∈ α.periodic (tsupport P))
    {B₀ B₁ C₀ C₁ : Profile Z} : B₀ ⋐ B₁ → C₀ ⋐ C₁ → Disjoint (tsupport B₁) (tsupport C₁) → ∃ B ∈ Icc B₀ B₁, ∃ C ∈ Icc C₀ C₁,
    (∀ w, ∀ P ∈ ({B, C} : Set _), ∃ u : ℕ → Poly (Entire L), (∀ l n, (u l n : L) ∈ tame) ∧ .span _ (range u) = T.lat P w) ∧
    (∀ᶠ w in atTop, T.colength w (T.lat B w ⊔ T.lat C w) ≤ ∫⁻ σ, .ofReal (B.adj.conv C σ) ∂κ) ∧
      ∀ b : Entire L, (b : L) ∈ tame → (∀ z ∈ α.periodic (tsupport (B.adj.conv C)), z.rank b < 1) →
        ∀ r < ∫⁻ σ, .ofReal (B.adj.conv C σ) ∂κ, ∃ n, ∀ c, IsPow b n c → c ⫫ frame → c ⫫ swap • frame →
          ∀ᶠ w in atTop, r < T.colength w (T.lat B w ⊔ T.lat C w ⊔ .span _ ((Finsupp.single · c) '' Iio w))

end QuaternionForms.Global
