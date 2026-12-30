import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.RowPresentation

noncomputable section
namespace FormsAsCovers.Summit.Robustness
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open QuaternionForms (Gauge consts)
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Variety (ev od late emb)
open scoped ENNReal NNReal

variable {R Λ : Type} [Sections R] [Ring Λ] {k l : ℕ}

abbrev copies (n : ℕ) (N : SubquotientModule₂ ℚ R Λ) : SubquotientModule₂ ℚ R Λ :=
  ⟨Fin n → N.V, fun a b s => (N.act a b s).compLeft _, fun t => .pi univ fun _ => N.top t, fun t => .pi univ fun _ => N.bot t⟩

variable (R Λ) in
structure Ambient where
  V : Type
  [group : AddCommGroup V]
  [module : Module Λ V]
  act : R →+* Module.End Λ V
  Γ : ℚ → Submodule Λ V
  maps ⦃a b : ℚ⦄ ⦃s : R⦄ : s ∈ (sections R).sec (b - a) → ∀ ξ ∈ Γ a, act s ξ ∈ Γ b

attribute [instance] Ambient.group Ambient.module

namespace Ambient
variable (A : Ambient R Λ) (G : Gauge Λ) (Y : Space R)

abbrev submoduleFamilyModule (Z : ℚ → Submodule Λ A.V) : SubquotientModule₂ ℚ R Λ := ⟨A.V, fun _ _ s => A.act s, Z, ⊥⟩

abbrev im (s : R) (X : Submodule Λ A.V) : Submodule Λ A.V := X.map (A.act s)

def row {ι : Type} [Fintype ι] (q : ι → R) : (ι → A.V) →ₗ[Λ] A.V := ∑ i, A.act (q i) ∘ₗ .proj i

structure IsThick (𝒢 : Finset ℚ) (m : ℝ≥0) (Z : ℚ → Submodule Λ A.V) : Prop where
  thick : (A.submoduleFamilyModule Z).Thick (sections R) G Y 𝒢 m
  le : Z ≤ A.Γ

structure IsFree (m : ℝ≥0) : Prop where
  thick : (A.submoduleFamilyModule A.Γ).Thick (sections R) G Y {0} m
  len (t : ℚ) : m * Y.G (Y.Γ t) ⊥ ≤ G (A.Γ t) ⊥

def IsShort (m : ℝ≥0) : Prop := ∃ r ≤ m, A.IsFree G Y r

variable {A G Y} in
theorem IsShort.thick {m} : A.IsShort G Y m → (A.submoduleFamilyModule A.Γ).Thick (sections R) G Y {0} m | ⟨_, l, h⟩ => ⟨h.1.1, fun _ _ _ _ t k => (h.1.le t k).trans (by gcongr)⟩

end Ambient

abbrev shared (s : R) : R := ev (od (ev (ev s)))

def aside : Set Site := (even '' (range even ∪ odd '' (even '' range even)))ᶜ

variable (R) in
structure ProportionalRows (l : ℕ) where
  σ : R
  (q p : Fin l → R)

variable (R) in
structure Scheme (k l : ℕ) where
  (ω w : ℚ)
  eqs : Stencil R k
  row : ProportionalRows R l
  {l' : ℕ}
  lifts : ℚ → ProportionalRows R l'
  few : Finset R
  e : ℚ

namespace Scheme
variable (X : Scheme R k l) (A : Ambient R Λ) (π : ℚ → ℚ → R → consts R)

abbrev top (t : ℚ) : Submodule Λ A.V := A.im (π t t 1) (A.Γ X.ω)

abbrev rels (t : ℚ) : Submodule Λ A.V := X.eqs.rels (A.submoduleFamilyModule A.Γ) π X.ω t

def gens : Submodule Λ A.V := ⨆ s ∈ X.few, A.im (shared s) (A.Γ X.e)

def values {l} (t : ProportionalRows R l) (Z : Submodule Λ A.V) : Submodule Λ (Fin l → A.V) :=
  ((Submodule.pi univ fun _ => A.Γ (X.ω - X.w)) ⊓ Z.comap (A.row fun i => shared (t.p i))).map ((A.act (shared t.σ)).compLeft _)

def rows (T : ℚ) (Z : ℚ → Submodule Λ A.V) (t : ℚ) : Submodule Λ A.V :=
  A.im (π t t 1) (Z X.ω) ⊔ (X.values A X.row (Z (T + X.ω))).map (A.row fun i => π (t - (T + X.w)) t (od (X.row.q i)))

def lift (c : R) (Z : ℚ → Submodule Λ A.V) (t : ℚ) : Submodule Λ A.V :=
  (X.values A (X.lifts t) (Z t)).map (A.row fun i => π (X.ω - 2 * X.w) t (od ((X.lifts t).q i)) * c)

end Scheme

variable (R) in
structure Chart (j : ℕ) where
  E : Fin (j + 1) → Fin (j + 1) → R
  units : Hall.IsUnits E
  const (i i' : Fin (j + 1)) : E i i' ∈ consts R ∧ Lies aside (E i i')
  L : ℚ → R
  lies (t : ℚ) : Lies aside (L t)
  corner (t : ℚ) : E 0 0 * L t = L t
  e : ℚ
  (den num : Letter R → R)
  mem (p : Letter R) : den p ∈ (sections R).sec e ∧ num p ∈ (sections R).sec (p.tgt - p.src + e)

def Chart.Commutes {j} (C : Chart R j) (p : Letter R) : Prop := ∀ a b, Commute (C.E a b) (C.den p) ∧ Commute (C.E a b) (C.num p)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] (c : Blur.ModuleRanks.Setup L n) {j : ℕ}

abbrev origin (t : ℚ) : c.R := UltraPower.diag late (c.M.x (t • c.γ 0))

structure IsRatio (η : ℝ) (D w : ℚ) (a σ q : c.R) : Prop where
  den : σ ∈ (sections c.R).sec w
  num : q ∈ (sections c.R).sec (D + w)
  near : ‖origin c D * a * σ - q‖ ≤ η

structure Scheme.IsSlow (X : Scheme c.R k l) (T b w : ℚ) (η : ℝ) : Prop where
  pos : 0 < X.w
  lt : X.w < X.ω
  le : X.ω ≤ w
  deg (r : Fin k) : X.eqs.deg r ∈ Icc 0 b ∧ 0 ≤ X.eqs.deg' r
  den : X.row.σ ∈ (sections c.R).sec X.w ∧ ∀ t, (X.lifts t).σ ∈ (sections c.R).sec X.w
  few : 0 < X.e ∧ ∀ s ∈ X.few, s ∈ (sections c.R).sec (X.ω - X.e)
  mem (i : Fin l) : X.row.q i ∈ (sections c.R).sec (T + X.w) ∧ X.row.p i ∈ (sections c.R).sec (T + X.w)
  lifts (t : ℚ) (i : Fin X.l') : (X.lifts t).q i ∈ (sections c.R).sec (t - (X.ω - 2 * X.w)) ∧ (X.lifts t).p i ∈ (sections c.R).sec (t - (X.ω - X.w))
  eqs (r : Fin k) : ∃ w : ℚ, 0 ≤ w ∧ w ≤ η ∧ ∃ σ ∈ sec c.R w, IsUnit σ ∧ ∀ i, ∃ a ∈ range c.Q.pair.fam, ‖c.Θ (X.eqs.deg r - w) * ev a * od σ - X.eqs.q r i‖ ≤ η
  row : ∃ w : ℚ, 0 ≤ w ∧ w ≤ η ∧ ∃ σ ∈ sec c.R w, IsUnit σ ∧ ∀ i, ∃ a ∈ range c.Q.pair.fam, ‖c.Θ ((T + X.w : ℚ) - w) * ev a * od σ - X.row.q i‖ ≤ η

section
variable (X : Scheme c.R k l) (C : Chart c.R j) (A : Ambient c.R Λ) (G : Gauge Λ) (𝓡 : Graded ℚ c.R) (π : ℚ → ℚ → c.R → consts c.R)
  (T : ℚ) (m : ℝ≥0) (δ : ℝ≥0∞)

structure Mimics (t : ℚ) : Prop where
  source : C.L t * π t t 1 = C.L t
  sub {Z} : Z ≤ A.Γ → X.rels A π t ⊔ X.rows A π T Z t ≤ X.top A π t
  into {Z} : A.IsThick G c.Y {0, T} m Z → G (A.im (C.L t) (Z X.ω)) (A.im (C.E 0 0) (Z t)) ≤ δ
  onto {Z} : A.IsThick G c.Y {0} m Z → G (A.im (C.E 0 0) (Z t)) (A.im (C.L t) (Z X.ω)) ≤ δ
  rels : G (A.im (C.L t) (X.rels A π t)) ⊥ ≤ δ
  gens : G (X.top A π t) (A.im (π t t 1) (X.gens A) ⊔ X.rels A π t) ≤ δ
  ker : G (X.top A π t ⊓ (A.act (C.L t)).ker) (X.rels A π t) ≤ δ
  rows {Z} : A.IsThick G c.Y {0, T} m Z → G (A.im (C.L t) (X.rows A π T Z t)) (A.im (C.E 0 0) (Z t)) ≤ δ ∧ G (A.im (C.E 0 0) (Z t)) (A.im (C.L t) (X.rows A π T Z t)) ≤ δ

def Keeps (η : ℝ) (a : c.R) (t t' : ℚ) : Prop := ∀ ⦃w w' : ℚ⦄ ⦃σ q σ' q' : c.R⦄, IsRatio c η (t' - t) w a σ q → IsRatio c η (t' - t) w' a σ' q' → Commute σ' a → w' ≤ 1 →
  ev σ ∈ 𝓡.sec w → ev q ∈ 𝓡.sec (t' - t + w) →
  G (A.im (ev (ev σ') * C.L t' * π (t - w) t' (ev q) - ev (ev q') * C.L t * π (t - w) t (ev σ)) (A.Γ X.ω)) ⊥ ≤ δ

structure Matches (𝓓 : Finset ℚ) (a t : ℚ) : Prop where
  into : G (A.im (C.L (t + a) * π t (t + a) (c.Θ a)) (A.Γ X.ω)) (A.im (C.E 0 0 * c.Θ a) (A.Γ t)) ≤ δ
  onto : G (A.im (C.E 0 0 * c.Θ a) (A.Γ t)) (A.im (C.L (t + a) * π t (t + a) (c.Θ a)) (A.Γ X.ω)) ≤ δ
  rels : X.rels A π t ≤ (X.rels A π (t + a)).comap (A.act (π t (t + a) (c.Θ a)))
  ker {Z} : t ∈ 𝓓 → A.IsThick G c.Y {0, T} m Z →
    letI U := A.im (C.L t) (X.top A π t ⊓ (X.rels A π (t + a) ⊔ X.rows A π T Z (t + a)).comap (A.act (π t (t + a) (c.Θ a))))
    letI U' := A.im (C.E 0 0) (A.Γ t ⊓ (Z (t + a)).comap (A.act (c.Θ a))); G U U' ≤ δ ∧ G U' U ≤ δ

structure Lifts (𝓓 : Finset ℚ) (F : Set (Letter c.R)) (Rel : ℚ → Submodule Λ A.V) : Prop where
  near {t} : t ∈ 𝓓 → letI U := A.im (C.L t) (X.lift A π (C.E 0 0) Rel t); G U (A.im (C.E 0 0) (Rel t)) ≤ δ ∧ G (A.im (C.E 0 0) (Rel t)) U ≤ δ
  defect {p} : p ∈ F → G (A.im (π p.src p.tgt (ev p.val)) (X.lift A π (C.E 0 0) Rel p.src)) (X.lift A π (C.E 0 0) Rel p.tgt ⊔ X.rels A π p.tgt) ≤
    G (A.im (C.num p) (A.Γ (p.src - C.e) ⊓ (Rel p.src).comap (A.act (C.den p)))) (Rel p.tgt) / (j + 1) + δ

end

def Presents : Prop := ∀ (m : ℝ≥0) ⦃𝓓 𝓑 : Finset ℚ⦄ ⦃T b w τ : ℚ⦄ ⦃δ v : ℝ⦄, T ∈ Icc 0 τ → ↑𝓓 ⊆ Icc w τ → (∀ a ∈ 𝓑, 0 ≤ a) → 0 < b → 0 < w → 0 < δ → 0 < v →
  ∃ K : ℝ≥0, ∃ η₀ > 0, ∀ 𝓐 : Finset (Op (Sht (matrices L) n)), ∃ k l l' N : ℕ, 0 < N ∧ ∀ η > 0, ∃ X : Scheme c.R k l, X.IsSlow c T b w η ∧ X.l' = l' ∧
  ∀ F ⊆ (sections c.R).letters, F.Finite → (∀ p ∈ F, p.src ∈ 𝓓 ∧ p.tgt ∈ 𝓓) → ∀ᶠ μ in scaledLengthModels c.M.X, ∀ j : ℕ, (j + 1) * μ.ν = N * v → ∃ C : Chart c.R j, (C.e ∈ Ioo 0 w ∧ ∀ p ∈ F, 1 - w ≤ ‖C.den p‖ ∧ C.Commutes p) ∧
  ∀ ⦃Λ : Type⦄ [Ring Λ] (G : Gauge Λ) (A : Ambient c.R Λ), A.IsShort G c.Y m → letI δ := ENNReal.ofReal δ / (j + 1)
    N * G (X.gens A) ⊥ ≤ K ∧ (∀ t ∈ Icc w τ, Mimics c X C A G μ.π T m δ t ∧ ∀ a ∈ 𝓑, t + a ≤ τ → Matches c X C A G μ.π T m δ 𝓓 a t) ∧
    (∀ a₀ ∈ 𝓐, ∀ a : c.R, ‖a - show c.R from c.Q.pair.fam a₀‖ ≤ η₀ → ∀ t ∈ Icc w τ, ∀ t' ∈ Icc w τ, Keeps c X C A G μ.𝓡 μ.π δ η₀ a t t') ∧
    ∀ Rel ≤ A.Γ, (∀ t a b, A.im (C.E a b) (Rel t) ≤ Rel t) → Lifts c X C A G μ.π δ 𝓓 F Rel

end FormsAsCovers.Summit.Robustness
