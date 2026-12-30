import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.GenericFibreSheaves
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.SheafRelations
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.Defs

noncomputable section
namespace FormsAsCovers.Summit.Robustness
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin unshared HasConsts)
open QuaternionForms (Gauge consts)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

structure Row (R : Type) (k : ℕ) (Ω : Type) where
  src : Option (Fin k)
  deg : ℚ
  q : Ω → Fin k → R

structure Formal (R : Type) (k : ℕ) where
  {Ω : Type}
  [fin : Fintype Ω]
  e : ℚ
  (gen rel : Set (Row R k Ω))

attribute [instance] Formal.fin
variable {R Λ Ω Ω' : Type} [Sections R] [Ring Λ] {k : ℕ}

def coeffs (M : Presentation R Λ k) (r : Fin k) : Submodule Λ (Fin k → M.W) := ⨆ (c : consts R) (_ : Lies unshared c.1), (M.rel r).map ((M.const c).compLeft _)

namespace Row
variable (x : Row R k Ω)

abbrev along (φ : R → R) : Row R k Ω := ⟨x.src, x.deg, fun ω i => φ (x.q ω i)⟩

abbrev mul [Fintype Ω] (a : ℚ) (u : Ω' → Ω → R) : Row R k Ω' := ⟨x.src, a + x.deg, fun ω' i => ∑ ω, u ω' ω * x.q ω i⟩

abbrev inl : Row R k (Ω ⊕ Ω') := ⟨x.src, x.deg, Sum.elim x.q 0⟩
abbrev inr : Row R k (Ω' ⊕ Ω) := ⟨x.src, x.deg, Sum.elim 0 x.q⟩

def span (M : Presentation R Λ k) (π : ℚ → ℚ → R → consts R) (t : ℚ) : Submodule Λ (Ω → M.W) :=
  (x.src.elim ⊤ (coeffs M)).map (.pi fun ω => lin M.const fun i => π (t - x.deg) t (od (x.q ω i)))
end Row

namespace Formal
variable (P P' : Formal R k)

def image (M : Presentation R Λ k) (a : ℚ) (θ : R) : Formal R k :=
  ⟨-a, {⟨none, a, fun _ _ => θ⟩}, range fun r => ⟨some r, M.deg r, fun _ : Unit => M.q r⟩⟩

abbrev presentationModule (M : Presentation R Λ k) (π : ℚ → ℚ → R → consts R) : SubquotientModule₂ ℚ R Λ :=
  ⟨P.Ω → M.W, fun a b s => (M.const (π (a - P.e) (b - P.e) (ev s))).compLeft P.Ω, fun t => ⨆ x ∈ P.gen, x.span M π (t - P.e), fun t => ⨆ x ∈ P.rel, x.span M π (t - P.e)⟩

noncomputable def rest (M : Presentation R Λ k) (G : Gauge Λ) (A : Submodule Λ M.W) (π : ℚ → ℚ → R → consts R) (t : ℚ) : ℝ≥0∞ :=
  G ((P.presentationModule M π).top t) ((P.presentationModule M π).bot t ⊔ ⨆ x ∈ P.gen, (Submodule.pi univ fun _ => A).map (.pi fun ω => lin M.const fun i => π (t - P.e - x.deg) (t - P.e) (od (x.q ω i))))

structure IsCore (C : Set (Row R k P.Ω)) : Prop where
  e : P.e = 0
  src : ∀ x ∈ P.gen, x.src = none
  le : C ⊆ P.rel
  const : ∀ x ∈ P.gen ∪ C, x.deg = 0 ∧ ∀ ω i, x.q ω i ∈ consts R

def HasCore (M : Presentation R Λ k) (G : Gauge Λ) (π : ℚ → ℚ → R → consts R) (τ : ℚ) (x : Submodule Λ M.W → ℝ≥0∞) : Prop :=
  ∃ C, P.IsCore C ∧ ∀ A : Submodule Λ M.W, (∀ c, ∀ ξ ∈ A, M.const c ξ ∈ A) → ∀ t ≤ τ, (mk P.e P.gen C).rest M G A π t ≤ x A

abbrev along (φ : R → R) : Formal R k := ⟨P.e, (·.along φ) '' P.gen, (·.along φ) '' P.rel⟩
abbrev twist (e : ℚ) : Formal R k := ⟨P.e + e, P.gen, P.rel⟩

abbrev prod : Formal R k := ⟨P.e, (Row.inl (Ω' := P'.Ω)) '' P.gen ∪ Row.inr '' P'.gen, Row.inl '' P.rel ∪ Row.inr '' P'.rel⟩

abbrev cut (a : ℚ) (θ : R) : Formal R k := ⟨P.e, P.gen, P.rel ∪ (fun x : Row R k P.Ω => ⟨x.src, a + x.deg, fun ω i => θ * x.q ω i⟩) '' P.gen⟩

structure Fits (𝓡 : Graded ℚ R) (w : ℚ) : Prop where
  finite : (P.gen ∪ P.rel).Finite
  row {x} : x ∈ P.gen ∪ P.rel → 0 ≤ x.deg ∧ ∀ ω i, x.q ω i ∈ 𝓡.sec x.deg
  low {x} : x ∈ P.gen → P.e + x.deg ∈ Icc 0 w

structure Arrow (𝓡 : Graded ℚ R) where
  u : P'.Ω → P.Ω → R
  le : P'.e ≤ P.e
  mem (ω' ω) : u ω' ω ∈ 𝓡.sec (P.e - P'.e)
  gen : (·.mul (P.e - P'.e) u) '' P.gen ⊆ P'.gen
  rel : (·.mul (P.e - P'.e) u) '' P.rel ⊆ P'.rel

variable {P P'} in
abbrev Arrow.coker {𝓡} (f : P.Arrow P' 𝓡) : Formal R k := ⟨P'.e, P'.gen, P'.rel ∪ (·.mul (P.e - P'.e) f.u) '' P.gen⟩
end Formal

section
variable {K : Type} [OpField K] {d : ℕ} {X : Polarised K Unit d}

variable (X) in
structure ScaledLengthModel where
  {ν : ℝ}
  {τ : ℚ}
  {𝓡 : Graded ℚ X.Lim}
  {π : ℚ → ℚ → X.Lim → consts X.Lim}
  is : IsModel X ν τ 𝓡 π
  full : HasConsts 𝓡

variable (X) in
def scaledLengthModels : Filter (ScaledLengthModel X) := (sections X.Lim).large.comap ScaledLengthModel.𝓡 ⊓ atTop.comap ScaledLengthModel.τ

variable (M : Presentation X.Lim Λ k) (G : Gauge Λ) (𝓓 : Finset ℚ) (w : ℚ)

def Formal.len (P : Formal X.Lim k) (t : ℚ) : ℝ := limsup (fun μ => ((P.presentationModule M μ.π).len G t).toReal / μ.ν) (scaledLengthModels X)

abbrev Formal.mass (P : Formal X.Lim k) : ℝ := ∑ t ∈ 𝓓, P.len M G t

structure IsBracket (σ : Bool → Formal X.Lim k → ℝ) : Prop where
  ext {Ω : Type} [Fintype Ω] {e} {A B C : Set (Row X.Lim k Ω)} : (Formal.mk e (A ∪ B) C).Fits (sections _) w → ∀ i, σ i ⟨e, A ∪ B, C⟩ ≤ σ i ⟨e, A, B ∪ C⟩ + σ i ⟨e, B, C⟩
  prod {P P' : Formal X.Lim k} : P.Fits (sections _) w → P'.Fits (sections _) w → P.e = P'.e → ∀ i, σ i (P.prod P') = σ i P + σ i P'
  near {P P' : Formal X.Lim k} (f : P.Arrow P' (sections _)) : P.Fits (sections _) w → P'.Fits (sections _) w → ∀ i,
    σ i P' ≤ σ i P + (P.mass M G 𝓓 - P'.mass M G 𝓓 + 2 * f.coker.mass M G 𝓓)
  quot {P P' : Formal X.Lim k} (f : P.Arrow P' (sections _)) : P.Fits (sections _) w → P'.Fits (sections _) w → (∀ t, f.coker.len M G t = 0) → ∀ i,
    σ i P ≤ σ i P' + (P.mass M G 𝓓 - P'.mass M G 𝓓)
end

variable (R Λ k) in
structure Joint where
  W : Type
  [group : AddCommGroup W]
  [module : Module Λ W]
  const : consts R →+* Module.End Λ W
  deg : Fin k → ℚ
  q : Bool → Fin k → Fin k → R
  mem (j : Bool) (r i : Fin k) : q j r i ∈ Blur.sec R (deg r)
  rel : Fin k → Submodule Λ (Fin k → W)

attribute [instance] Joint.group Joint.module

abbrev Joint.side (J : Joint R Λ k) (j : Bool) : Presentation R Λ k := ⟨J.W, J.const, J.deg, J.q j, J.mem j, J.rel⟩

structure Linked {V : Type} [AddCommGroup V] [Module Λ V] (G : Gauge Λ) (act : ℚ → ℚ → R → Module.End Λ V) (Z : Bool → ℚ → Submodule Λ V) (Rel : ℚ → Submodule Λ V)
    (δ : ℝ≥0∞) (p : Letter R) : Prop where
  defect : G ((Rel p.src).map (act p.src p.tgt p.val)) (Rel p.tgt ⊔ Z true p.tgt ⊓ Z false p.tgt) ≤ δ
  total (j : Bool) : G (act p.src p.src 1).range (Rel p.src ⊔ Z j p.src) ≤ δ
  single (j : Bool) : G (Rel p.tgt ⊓ Z j p.tgt) (Z (!j) p.tgt) ≤ δ

def Joint.Links {K : Type} [OpField K] {d : ℕ} {X : Polarised K Unit d} (J : Joint X.Lim Λ k) (G : Gauge Λ) (F : Set (Letter X.Lim)) (ν δ : ℝ) : Prop :=
  ∃ (μ : ScaledLengthModel X) (n : ℕ) (r : ℚ → Fin k) (z : ℚ → Fin k → consts X.Lim), (n + 1) * μ.ν = ν ∧ (∀ j r i, J.q j r i ∈ μ.𝓡.sec (J.deg r)) ∧
    (∀ t i, Lies (range fun s => TestsBoundedBy.even (TestsBoundedBy.even s))ᶜ (z t i).1 ∧ μ.π t t 1 * z t i = z t i) ∧ ∀ p ∈ F, p ∈ μ.𝓡.letters ∧ p.src ≤ μ.τ ∧ p.tgt ≤ μ.τ ∧
      Linked G (fun a b s => J.const (μ.π a b (ev s))) (fun j => Layer.rel J.const μ.π J.deg (J.q j) (coeffs (J.side true)))
        (fun t => (coeffs (J.side true) (r t)).map (lin J.const (z t))) (.ofReal (μ.ν * δ)) p

def IsTaut {K : Type} [OpField K] {d : ℕ} {X : Polarised K Unit d} (M : Presentation X.Lim Λ k) (G : Gauge Λ) (𝓓 : Finset ℚ) (w : ℚ) (σ : Formal X.Lim k → ℝ) : Prop :=
  ∀ ⦃P P' : Formal X.Lim k⦄ (f : P.Arrow P' (sections _)), P.Fits (sections _) w → P'.Fits (sections _) w → |σ P - σ P'| ≤ P.mass M G 𝓓 - P'.mass M G 𝓓 + 2 * f.coker.mass M G 𝓓

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] (c : Setup L n)

abbrev interior (M : Presentation c.R Λ k) (a : ℚ) : Formal c.R k := .image M a (c.Θ a)

structure HasSmallDefect (σ : Bool → Formal c.R k → ℝ) (β : Set c.𝔾) (u : ℚ) (ε : ℝ) (P : Formal c.R k) : Prop where
  regular : σ true P + σ false P ≤ ε
  move (i : Bool) : ∀ g ∈ β, ∀ e ∈ Icc 0 u, σ i ((P.along (c.act g)).twist e) ≤ σ i P + ε

structure IsSlow (G : Gauge Λ) (w : ℚ) (m : ℝ≥0) (η : ℝ) (M : Presentation c.R Λ k) : Prop where
  size : G (⊤ : Submodule Λ M.W) ⊥ ≤ m
  deg (r : Fin k) : M.deg r ∈ Icc 0 w
  fixed : M.IsFixed (range c.Q.pair.fam) c.Θ η

structure IsInner (M : Presentation c.R Λ k) (G : Gauge Λ) (K : ℝ) (w τ a : ℚ) (P : Formal c.R k) : Prop where
  even : ∀ t ∈ Icc w τ, P.len M G t ≤ 1 ∧ ∀ t' ∈ Icc w τ, P.len M G t ≤ P.len M G t' + K * |(t - t' : ℝ)| + w
  edge : ∀ t ∈ Icc w τ, (P.cut a (c.Θ a)).len M G t ≤ w

def InteriorSmoothing : Prop := ∃ (A : ℕ) (C : ℝ), ∀ ⦃𝓓 : Finset ℚ⦄ ⦃τ u : ℚ⦄ ⦃ε : ℝ⦄ ⦃β : Set c.𝔾⦄ (K : ℝ), 𝓓.Nonempty → (∀ t ∈ 𝓓, t ∈ Ioo 0 τ) → 0 < u → 0 < ε → β ∈ 𝓝 1 →
  ∃ w > 0, ∀ᶠ v in 𝓝[>] (0 : ℚ), ∃ (m : ℝ≥0) (𝒢 : Finset ℚ), (∀ g ∈ 𝒢, g ∈ Icc 0 u) ∧ ∀ δ₁ > (0 : ℝ),
  ∃ F ⊆ (sections c.R).letters, F.Finite ∧ (∀ p ∈ F, p.src ∈ Ioc 0 τ ∧ p.tgt ∈ Ioc 0 (τ - v)) ∧ ∃ 𝓤 : Finset ℚ, (∀ T ∈ 𝓤, T ∈ Icc w τ) ∧
  ∃ δ > (0 : ℝ), ∃ ν > (0 : ℚ), ∃ r > (0 : ℝ), ∀ m₀ k, ∃ η > 0, ∀ a ∈ Icc 0 v,
  ∀ ⦃Λ : Type⦄ [Ring Λ] (G : Gauge Λ) (J : Joint c.R Λ (k + 1)), letI M := J.side
    (∀ j, IsSlow c G w m₀ η (M j) ∧ IsInner c (M j) G K w τ (A * v) (interior c (M j) a)) → ∃ T ∈ 𝓤, ∃ P : Bool → Formal c.R (k + 1),
    (∀ j, (P j).Fits (sections _) u ∧ ∀ σ, IsBracket (M j) G 𝓓 u σ → HasSmallDefect c σ β u ε (interior c (M j) a) →
      ∀ i, σ i (P j) ≤ r * (σ i (interior c (M j) a) + C * ε)) ∧
    (J.Links G (F ∪ (fun p => ⟨p.tgt, p.tgt + a, c.Θ a⟩) '' F) ν δ → ∀ σ, IsTaut (M true) G 𝓓 u σ → |σ (P true) - σ (P false)| ≤ r * δ₁) ∧
    ∀ᶠ μ in scaledLengthModels c.M.X, ∀ j, (P j).HasCore (M j) G μ.π τ (fun A => r.toNNReal * m * (interior c (M j) a).rest (M j) G A μ.π T) ∧
      ((P j).presentationModule (M j) μ.π).Thick μ.𝓡 G c.Y 𝒢 ((μ.ν * r).toNNReal * m) ∧ ∀ A : Submodule Λ J.W, (∀ x, ∀ ξ ∈ A, J.const x ξ ∈ A) → ∀ t ≤ τ,
      (P j).rest (M j) G A μ.π t ≤ r.toNNReal * m * (interior c (M j) a).rest (M j) G A μ.π T

end FormsAsCovers.Summit.Robustness
