import Gln.GaussianModel.RankTwo.Points.Defs

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Points
variable {Ω k k' K : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Tensor k'] [Tensor K] [ValuedField K] (S : GenericSurface Ω)

def IsBox (z ε : ℝ) (V : Sys Ω) : Prop := ∃ B, Height.IsBox S.height B (fun _ => z) ε ε ∧ ∏ i, B i = V

structure IsPad (t : Finset (Sys Ω × ℝ)) (z ε : ℝ) (V : Sys Ω) (κ : ℝ) : Prop where
  box : IsBox S z ε V
  pos : 0 < κ
  hull : ∀ p ∈ t, p.1.Over S.const ⊤ → 0 ≤ p.2 → |(V * p.1).hull S.const (p.2 * κ) / κ - S.hull p.1 (fun _ => z) p.2| ≤ ε

structure Shape where
  sites : Set Site
  countable : sites.Countable
  base : ℕ → S.const.lin.Sub Unit
  kernel : ℕ → Ω.Sub Unit
  off (n) : On sitesᶜ (base n) ∧ On sitesᶜ (kernel n)
  err : ℕ → ℝ

variable {S} in
def Shape.sys (s : Shape S) (n : ℕ) : Sys Ω := Maass.sys (S.const.incl (s.base n)) (s.kernel n)

variable (k) in
structure Presented extends Shape S where
  source : k.Sub Unit
  on_source : On sites source
  unit : ℝ
  pos : 0 < unit
  rel : ℕ → k.Sub Unit

variable {S}

namespace Presented
variable (Y : Presented k S) (f : SitedFieldEmbedding S.const.lin k)

def map (x : Galois.Point k k') : Presented k' S := { Y with source := x Y.source, on_source := x.on Y.on_source, rel n := x (Y.rel n) }

def HasDegree (d : ℝ) : Prop := ∀ z ≥ 1, ∀ t, ∀ ε > 0, ∃ n κ, IsPad S t z ε (Y.sys n) κ ∧ Y.err n ≤ ε * (Y.sys n).rank ∧
  exc (Y.source ⊓ f (Y.base n)) (Y.rel n) ≤ Y.unit * (Y.sys n).rank * ((z + d) ^ 2 + ε)

structure Meaning where
  Takes {ι : Type} [Finite ι] : k.Sub ι → Ω.Sub ι → ℝ → Prop
  off {ι : Type} [Finite ι] {J : k.Sub ι} {A δ} : Takes J A δ → On Y.sitesᶜ A
  le {ι : Type} [Finite ι] {J : k.Sub ι} {A δ} : Takes J A δ → J ≤ Y.source.pow ι
  nonneg {ι : Type} [Finite ι] {J : k.Sub ι} {A δ} : Takes J A δ → 0 ≤ δ
  rel (n) : Takes (Y.rel n) (Y.kernel n) (Y.err n)
  const {ι : Type} [Finite ι] {C : S.const.lin.Sub ι} : On Y.sitesᶜ C → Takes (Y.source.pow ι ⊓ f C) (S.const.incl C) 0
  mono {ι : Type} [Finite ι] {J J' : k.Sub ι} {A B δ δ'} : Takes J A δ → J' ≤ J → On Y.sitesᶜ B → δ + exc A B ≤ δ' → Takes J' B δ'
  sup {ι : Type} [Finite ι] {J J' : k.Sub ι} {A δ δ'} : Takes J A δ → Takes J' A δ' → Takes (J ⊔ J') A (δ + δ')
  inf {ι : Type} [Finite ι] {J : k.Sub ι} {A B δ δ'} : Takes J A δ → Takes J B δ' → Takes J (A ⊓ B) (δ + δ')
  map {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) {J A δ} : Takes J A δ → Takes (J.map m) (A.map m) δ
  comap {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) {J A δ} : Takes J A δ → Takes (Y.source.pow ι ⊓ J.comap m) (A.comap m) δ
  perm {ι : Type} [Finite ι] {J : k.Sub ι} {A δ g} : Takes J A δ → (∀ s ∈ Y.sites, g s = s) → Takes (perm g J) (perm g A) δ
  mul {J : k.Sub Unit} {A B δ} {T : Set Site} : Takes J A δ → Y.sites ⊆ T → On T J → On T A → On Tᶜ B → Takes J (A ⊔ B) (δ * (1 - rk B))

variable {Y f}

def Meaning.Spans (M : Y.Meaning f) (s : Multiset Member) (ρ Λ m : ℝ) : Prop := ∃ (T : Set Site) (A U : _), T.Countable ∧ Disjoint Y.sites T ∧
  On T A ∧ On T U ∧ Maass.sys ⊤ A = S.prod s ∧ rk U ≤ ρ * (1 - rk A) ∧
  ∀ (T' : Set Site) (B : Ω.Sub Unit) (G J : k.Sub Unit) (δ : ℝ), Disjoint (Y.sites ∪ T) T' → On T' B → On T' G → M.Takes J (A ⊔ B) δ →
    Y.unit * (m * (1 - rk A) * exc (Fun.const k G) (Fun.map f (S.toFun B)) - Λ * δ) ≤ exc (Y.source ⊓ U ⊓ G) J

def Meaning.Generates (M : Y.Meaning f) : Prop := ∀ ε > 0, ∃ᶠ z in atTop, ∃ s ρ, IsBox S z ε (S.prod s) ∧ M.Spans s ρ (z ^ 2) ((1 - ε) * z ^ 2)

def Meaning.HasHull (M : Y.Meaning f) (μ ν : ℝ) : Prop :=
  ∀ ε > 0, ∃ᶠ z in atTop, ∃ s, IsBox S z ε (S.prod s) ∧ M.Spans s (z ^ 2 / μ) (z ^ 2) ((ν / μ - ε) * z ^ 2)

variable (Y f) in
def Sound : Prop := ∃ M : Y.Meaning f, M.Generates

end Presented

variable {f : SitedFieldEmbedding S.const.lin K}

def late : Filter (ℝ × ℝ) := (𝓝[>] 0).curry atTop

def blocksOf (p : ℝ × ℝ) (a b : ℝ) : Multiset Member := blocks p.1 p.2 ⌊a / p.1⌋₊ ⌊b / p.1⌋₊

structure Presented.Fibre (Y : Presented K S) (f : SitedFieldEmbedding S.const.lin K) extends Y.Meaning f where
  sites : Set Site
  countable : sites.Countable
  subset : Y.sites ⊆ sites
  source : K.Sub Unit
  basis : K.Sub (Unit ⊕ Unit)
  on_basis : On sites basis
  iso : GraphIso basis ⊥ Y.source ⊥ source

namespace Presented.Fibre
variable {Y : Presented K S} (M : Y.Fibre f) (Q : Quadrics S f)

def Fills (T : Set Site) (C : K.Res.Sub Unit) (A : Ω.Sub Unit) (Λ : ℝ) (m : Lattices.Lat → ℝ) (ε : ℝ) : Prop :=
  ∀ (U : Set Lattices.Lat) (N N' J : K.Sub Unit) (R) (B : Ω.Sub Unit) (a b : Q.P → K.Sub Unit) (G D : K.Res.Sub Unit) (δ : ℝ) (T' : Set Site),
    MeasurableSet U → T'.Countable → Disjoint T T' → On T' R → On T' B → (∀ z, On (T \ M.sites) (a z)) → (∀ z, On T' (b z)) → On T' G → On M.sitesᶜ D →
    GraphIso R ⊥ N ⊥ N' → Q.Values Q.w (fnOver S f A) a → Q.Values Q.w (fnOver S f B) b → G ≤ red N' → D ≤ red N' → M.Takes J (A ⊔ B) δ →
    letI r := exc (Fun.const K N) (fnOver S f B)
    letI w := Q.w.restrict (Q.plane ⁻¹' U)
    Y.unit * ((1 - rk A) * (r * ((∫ x in U, m x) - ε) - Λ * w fun z => r - exc G (red (R.relImage (b z)))) -
      Λ * (δ + w fun z => exc D (red (a z) ⊔ red (R.relImage (b z))))) ≤ exc (C ⊓ G) (red (R.relImage (M.basis.relImage J)) ⊔ red M.source ⊓ D)

def HasDim (s : Multiset Member) (Λ : ℝ) (m : Lattices.Lat → ℝ) (ε : ℝ) : Prop :=
  ∃ T A, T.Countable ∧ Disjoint M.sites T ∧ On T A ∧ Maass.sys ⊤ A = S.prod s ∧ M.Fills Q (M.sites ∪ T) (red M.source) A Λ m ε

def HasDegrees (α β : Lattices.Lat → ℝ) (e : ℝ) : Prop := ∃ Λ, ∀ᶠ a in atTop, ∀ᶠ p in late,
  M.HasDim Q 0 Λ (α * β) e ∧ M.HasDim Q (blocksOf p a 0) (a * Λ) (a * β ·) (a * e) ∧ M.HasDim Q (blocksOf p 0 a) (a * Λ) (a * α ·) (a * e) ∧
    M.HasDim Q (blocksOf p a a) (a ^ 2 * Λ) (fun _ => a ^ 2) (a ^ 2 * e)

def HasSides (U : Set Lattices.Lat) (α β ε : ℝ) : Prop := ∀ᶠ a in atTop, ∀ᶠ p in late, ∃ (T T' : Set Site) (A A' : Ω.Sub Unit) (Γ Γ' : K.Res.Sub Unit),
  T.Countable ∧ T'.Countable ∧ Disjoint M.sites T ∧ Disjoint (M.sites ∪ T) T' ∧ On T A ∧ On T Γ ∧ On T' A' ∧ On T' Γ' ∧
  Maass.sys ⊤ A = S.prod (blocksOf p a 0) ∧ Maass.sys ⊤ A' = S.prod (blocksOf p 0 a) ∧ rk Γ ≤ a / α * (1 - rk A) ∧ rk Γ' ≤ a / β * (1 - rk A') ∧
  M.Fills Q (M.sites ∪ T ∪ T') (red M.source ⊓ Γ ⊓ Γ') (A ⊔ A') (a ^ 2) (U.indicator fun _ => a ^ 2) (a ^ 2 * ε)

def HasType (s : ℝ × ℝ) (U : Set Lattices.Lat) (ε : ℝ) : Prop := ∃ V, MeasurableSet V ∧ MeasureTheory.volume.real (symmDiff V U) ≤ ε ∧
  M.HasSides Q V (s.1 / (1 + ε)) (2 * s.2 / (1 + ε)) ε ∧ M.HasSides Q Vᶜ (2 * s.1 / (1 + ε)) (s.2 / (1 + ε)) ε

end Presented.Fibre
end RankTwoForms.Descent
