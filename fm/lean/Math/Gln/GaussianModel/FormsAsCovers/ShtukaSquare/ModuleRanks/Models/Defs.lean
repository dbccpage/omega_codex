import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Mixed
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Geometry

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations.Laurent QuaternionForms Filter Grand Grand.Variety FormsAsCovers.Blur.True
variable {K F₁ E F 𝔻 : Type} [OpField K] [OpField F₁] [OpField E] [OpField F] [Consts K F₁] [AddCommGroup 𝔻] {d : ℕ}

namespace Models

variable (K) in
def constantOfNorm (ω : ℝ) : K := Classical.epsilon fun q => ‖q‖ = ω

variable (K) in
def cut (ω : ℝ) (A : Set F₁) : Set F₁ := tens A {emb K F₁ (constantOfNorm K ω)}

variable (K) in
def Near (ω : ℕ → ℝ) (r : ℝ) (A B : ℕ → Set F₁) : Prop := ∀ η > 0, ∀ᶠ m in late, Close K (η * ω m) (r + η) (A m) (B m)

structure IsFrame (ω : ℕ → ℝ) (r : ℝ) (A : ℕ → Set F₁) (P : ℕ → F₁) (e : ℕ → K) : Prop where
  idem (m : ℕ) : e m * e m = e m
  fix (m : ℕ) : P m * emb K F₁ (e m) = P m
  rank : ‖UltraPower.mk late e‖ = r
  share : ∀ᶠ m in late, ‖P m‖ ≤ ω m
  le : Near K ω 0 ({P ·}) A
  ge : Near K ω 0 A ({P ·})

def Null (x : E →ₒ F) (ω : ℕ → ℝ) (z : ℕ → F) : Prop := ∀ η > 0, ∀ᶠ m in late, ∃ c : E, ‖c‖ ≤ η ∧ ‖z m - z m * x c‖ ≤ η * ω m

def Carries (x : E →ₒ F) (ω : ℕ → ℝ) (P P' : ℕ → F) (e : ℕ → E) (f : UltraPower F late) (ζ : UltraPower E late) : Prop :=
  od (UltraPower.mk late e) * ζ = ζ ∧ ∃ z c, .mk late z = f ∧ .mk late c = ζ ∧ Null x ω fun m => ev (z m) * od (P m) - od (P' m) * x (c m)

variable (K F₁ E F) in
structure Base where
  y : F₁ →ₒ F
  x : E →ₒ F
  k : K →ₒ E
  comm (a : K) : y (emb K F₁ a) = x (k a)
  le (V : Set F₁) : V.Finite → ∀ Λ > 0, excess K Λ V ∅ ≤ letI : Consts E F := ⟨x⟩; excess E Λ (y '' V) ∅

variable (K F₁) in
abbrev Base.self : Base K F₁ K F₁ := ⟨.id _, emb K F₁, .id _, fun _ => rfl, fun V _ _ _ => (congrArg (excess K _ · ∅) (Set.image_id V)).ge⟩

def level (X : Tower K F₁ late Unit d) (ν : ℝ) (j : ℕ → ℕ) (m : ℕ) : ℝ := ν / X.v / X.κ (j m)

def Frames (X : Tower K F₁ late Unit d) (ν : ℝ) (τ : ℚ) (j : ℕ → ℕ) (P : ℚ → ℕ → F₁) (e : ℚ → ℕ → K) : Prop :=
  ∀ t ≤ τ, IsFrame (level X ν j) (ν * max (t : ℝ) 0 ^ d) (fun m => cut K (level X ν j m) (X.pad (fun _ => t) (j m))) (P t) (e t)

structure Comes (X : Tower K F₁ late Unit d) (B : Base K F₁ E F) (p : 𝔻 → ℚ) (ν : ℝ) (τ : ℚ) (𝓢 : Graded 𝔻 (UltraPower F late))
    (Φ : 𝔻 → 𝔻 → UltraPower F late → UltraPower E late) : Prop where
  pos : 0 < ν
  zero {a b f} : f ∈ 𝓢.sec (b - a) → τ < p a ∨ τ < p b → Φ a b f = 0
  frames : ∀ᶠ j in fast, ∃ P e, Frames X ν τ j P e ∧ ∀ ⦃a b f⦄, f ∈ 𝓢.sec (b - a) → p a ≤ τ → p b ≤ τ →
    Carries B.x (level X ν j) (B.y <| P (p a) ·) (B.y <| P (p b) ·) (B.k <| e (p b) ·) f (Φ a b f)

end Models
open Models

def value (X : Polarised K Unit d) : consts X.Lim ≃+* UltraPower K late :=
  (RingEquiv.ofBijective (emb (UltraPower K late) X.Lim).toRingHom.rangeRestrict
    ⟨fun _ _ e => (emb (UltraPower K late) X.Lim).isometry.injective (congrArg Subtype.val e), RingHom.rangeRestrict_surjective _⟩).symm

structure IsModel (X : Polarised K Unit d) (ν : ℝ) (τ : ℚ) (𝓡 : Graded ℚ X.Lim) (π : ℚ → ℚ → X.Lim → consts X.Lim) : Prop where
  le : 𝓡 ≤ sections X.Lim
  comes : Comes X.tower (.self K X.F) id ν τ 𝓡 fun a b s => value X (π a b s)

def Conjugates {R R' : Type} [Sections R] (𝔞 : Set (𝔻 × R')) (k : 𝔻 → (consts R)ˣ) (π π' : 𝔻 → 𝔻 → R' → R) : Prop :=
  ∀ ⦃a b s⦄, (b - a, s) ∈ 𝔞 → od (k b).1.1 * π a b s = π' a b s * od (k a).1.1

abbrev first (y : Bool) (D : ℚ × ℚ) : ℚ := cond y D.1 D.2

abbrev second (y : Bool) (D : ℚ × ℚ) : ℚ := cond y D.2 D.1

abbrev both (y : Bool) (a b : ℚ) : ℚ × ℚ := cond y (a, b) (b, a)

def push {R R' Ω : Type} (y : Bool) (Φ : ℚ × ℚ → ℚ × ℚ → R' → R) (D : ℚ × ℚ) (𝔞 : Set ((ℚ × ℚ) × (Ω → R'))) : Set (ℚ × (Ω → R)) :=
  (fun p => (second y p.1, fun ω => Φ (D - p.1) D (p.2 ω))) '' 𝔞

abbrev SubquotientModule₂.free {R R' Λ W : Type} [Sections R] [Ring Λ] [AddCommGroup W] [Module Λ W] (const : consts R →+* Module.End Λ W) (π : 𝔻 → 𝔻 → R' → consts R) :
    SubquotientModule₂ 𝔻 R' Λ := ⟨W, fun a b s => const (π a b s), ⊤, ⊥⟩

end FormsAsCovers.Blur.ModuleRanks
