import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.FlowToScaleOne
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Statement
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.ArbitrarySquare

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply unshared HasConsts moveConsts berth relationSites spare)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

variable {R R₂ Λ Ω : Type} [Sections R] [OpField R₂] [Ring Λ] {k : ℕ}

section
variable (y : R → R₂) (Φ : ℚ × ℚ → ℚ × ℚ → R₂ → R) (T : ℚ)

abbrev boxRow (x : Row R k Ω) (p : (ℚ × ℚ) × R₂) : Row R k Ω :=
  ⟨x.src, p.1.1, fun ω i => moveHom paritySiteEmbedding (moveHom berth (Φ ((0, T) - ((0, x.deg) + p.1)) (0, T) (moveHom relationSites (y (x.q ω i)) * p.2)))⟩

def boxed (A : Set (Row R k Ω)) (𝔞 : Set ((ℚ × ℚ) × R₂)) : Set (Row R k Ω) := image2 (boxRow y Φ T) A 𝔞

abbrev productSubquotient (𝔞 𝔟 : Set ((ℚ × ℚ) × R₂)) (P : Formal R k) : Formal R k :=
  ⟨0, boxed y Φ (T - P.e) P.gen 𝔞, boxed y Φ (T - P.e) P.rel {(0, 1)} ∪ boxed y Φ (T - P.e) P.gen 𝔟⟩

abbrev smear (𝔟 : Set ((ℚ × ℚ) × R₂)) (P : Formal R k) : Formal R k := productSubquotient y Φ T {(0, 1)} 𝔟 P

end

def IsFlat (M : Presentation R Λ k) (U : Submodule Λ (Ω → M.W)) : Prop := ∃ (ι : Type) (_ : Fintype ι) (src : ι → Option (Fin k)) (z : ι → Ω → Fin k → consts R),
  U = ⨆ i, ((src i).elim ⊤ (coeffs M)).map (.pi fun ω => lin M.const (z i ω))

section
variable {K : Type} [OpField K] {d : ℕ} {X : Polarised K Unit d} (M : Presentation X.Lim Λ k) (G : Gauge Λ)

structure IsWeak (𝓓 : Finset ℚ) (w : ℚ) (ρ : Formal X.Lim k → ℝ) : Prop where
  nonneg {P : Formal X.Lim k} : P.Fits (sections _) w → 0 ≤ ρ P
  le {P : Formal X.Lim k} : P.Fits (sections _) w → ρ P ≤ 2 * P.mass M G 𝓓
  ext {Ω : Type} [Fintype Ω] {e} {A B C : Set (Row X.Lim k Ω)} : (Formal.mk e (A ∪ B) C).Fits (sections _) w → ρ ⟨e, A ∪ B, C⟩ ≤ ρ ⟨e, A, B ∪ C⟩ + ρ ⟨e, B, C⟩
  prod {P P' : Formal X.Lim k} : P.Fits (sections _) w → P'.Fits (sections _) w → P.e = P'.e → ρ (P.prod P') = ρ P + ρ P'
  onto {P P' : Formal X.Lim k} (f : P.Arrow P' (sections _)) : P.Fits (sections _) w → P'.Fits (sections _) w → P'.gen ⊆ (·.mul (P.e - P'.e) f.u) '' P.gen → ρ P' ≤ ρ P
  within {Ω : Type} [Fintype Ω] {e} {A C A' C' : Set (Row X.Lim k Ω)} : (Formal.mk e A C).Fits (sections _) w → (Formal.mk e A' C').Fits (sections _) w →
    Within M A (A' ∪ C') → Within M A' (A ∪ C') → Within M C C' → ρ ⟨e, A', C'⟩ ≤ ρ ⟨e, A, C⟩

structure Joined {V : Type} [AddCommGroup V] [Module Λ V] (act : ℚ → ℚ → X.Lim → Module.End Λ V) (U : ℚ → Submodule Λ V) (Z : Bool → ℚ → Submodule Λ V)
    (Rel : ℚ → Submodule Λ V) (δ : ℝ≥0∞) (p : Letter X.Lim) : Prop where
  defect : G ((Rel p.src).map (act p.src p.tgt p.val)) (Rel p.tgt ⊔ Z true p.tgt ⊓ Z false p.tgt) ≤ δ
  total (j : Bool) : G (U p.src) (Rel p.src ⊔ Z j p.src) ≤ δ
  single (j : Bool) : G (Rel p.tgt ⊓ Z j p.tgt) (Z (!j) p.tgt) ≤ δ

def AreAlike (A : Set (Row X.Lim k Ω)) (C : Bool → Set (Row X.Lim k Ω)) (F : Set (Letter X.Lim)) (ν δ : ℝ) : Prop :=
  ∃ (μ : ScaledLengthModel X) (Rel : ℚ → Submodule Λ (Ω → M.W)), μ.ν = ν ∧ (∀ j, ∀ x ∈ A ∪ C j, x.In μ.𝓡) ∧ (∀ t, IsFlat M (Rel t) ∧ Rel t ≤ spans M μ.π A t) ∧
    ∀ p ∈ F, p ∈ μ.𝓡.letters ∧ p.src ≤ μ.τ ∧ p.tgt ≤ μ.τ ∧
      Joined G (fun a b s => entrywise Ω M (μ.π a b (ev s))) (spans M μ.π A) (fun j => spans M μ.π (C j)) Rel (.ofReal (ν * δ)) p

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] (c : Blur.ModuleRanks.Setup L n)

structure AreSquareEquations (𝔞 : Set ((ℚ × ℚ) × c.square.R)) : Prop where
  finite : 𝔞.Finite
  mem {p} : p ∈ 𝔞 → p ∈ c.square.graded.all ∧ 0 ≤ p.1.1 ∧ Lies (range spare)ᶜ p.2

structure IsFirst (M : Presentation c.R Λ k) (G : Gauge Λ) (β : Set c.𝔾) (𝓓 𝓔 : Finset ℚ) (a u : ℚ) (r m ε S : ℝ) (P : Formal c.R k) : Prop where
  fits : P.Fits (sections _) 0
  src : ∀ x ∈ P.gen, x.src = none
  lower : ∃ e ∈ Icc 0 u, ∀ t ∈ 𝓓, r * ((interior c M a).len M G (t + e) - ε * S) ≤ P.len M G t
  upper : ∀ t ∈ 𝓓, P.len M G t ≤ r * (2 * S)
  below : ∃ e ∈ 𝓔, ∀ ρ, IsWeak M G 𝓓 u ρ → ∀ μ, (∀ g ∈ β, ρ (((interior c M a).along (c.act g)).twist e) ≤ μ) → ρ P ≤ r * (μ + ε * S)
  thick : ∀ᶠ μ in scaledLengthModels c.M.X, (P.presentationModule M μ.π).Thick μ.𝓡 G c.Y {0} (μ.ν * (r * m)).toNNReal

def FirstSmoothing : Prop := ∀ᶠ A : ℕ in atTop, ∀ ⦃𝓓 : Finset ℚ⦄ ⦃τ u : ℚ⦄ ⦃ε : ℝ⦄ ⦃β : Set c.𝔾⦄, 𝓓.Nonempty → (∀ t ∈ 𝓓, t ∈ Ioo 0 τ) → 0 < u → 0 < ε → β ∈ 𝓝 1 →
  ∃ w > (0 : ℚ), ∀ᶠ v in 𝓝[>] (0 : ℚ), ∃ m > (0 : ℝ), ∀ s > (0 : ℚ), ∀ F₂ ⊆ (sections c.R).letters, F₂.Finite → (∀ p ∈ F₂, 0 < p.tgt) → ∀ δ₂ > (0 : ℝ), ∀ ν₀ > (0 : ℝ),
  ∃ F ⊆ (sections c.R).letters, F.Finite ∧ (∀ p ∈ F, p.src ∈ Ioc 0 ((τ - v) * s) ∧ p.tgt ∈ Ioc 0 ((τ - v) * s)) ∧ ∃ δ > (0 : ℝ), ∃ ν > (0 : ℚ), ν ≤ ν₀ ∧ ∃ r > (0 : ℝ),
  ∀ a ∈ Icc 0 (v * s), ∃ 𝓔 : Finset ℚ, (∀ e ∈ 𝓔, e ∈ Icc 0 (u * s)) ∧ ∀ m₀ k, ∃ η > 0, ∀ ⦃Λ : Type⦄ [Ring Λ] (G : Gauge Λ) (J : Joint c.R Λ (k + 1)),
    (∀ j, IsSlow c G (w * s) m₀ η (J.side j)) → (∀ j, IsCapped c G (J.side j) a (A * v * s) (w * s) (τ * s) w (s ^ (2 * frank n - 2))) →
    ∃ (Ω : Type) (_ : Fintype Ω) (B : Set (Row c.R (k + 1) Ω)) (C : Bool → _),
      (∀ j, IsFirst c (J.side j) G β (𝓓.image (· * s)) 𝓔 a (u * s) r m ε (s ^ (2 * frank n - 2)) ⟨0, B, C j⟩) ∧
      (J.MixesInside G a (c.Θ a) F ν δ → AreAlike (J.side true) G B C F₂ ν (r * δ₂))

abbrev translate (M : Presentation c.R Λ k) (g : c.𝔾) : Presentation c.R Λ k :=
  ⟨M.W, M.const, M.deg, fun r i => c.act g (M.q r i), fun r i => (c.act_mem g).2 (M.mem r i), M.rel⟩

def GradesMoved : Prop := ∀ᶠ A : ℕ in atTop, ∃ β₀ ∈ 𝓝 (1 : c.𝔾), ∀ ε > (0 : ℝ), ∃ k₀ ≥ (1 : ℚ), ∀ k₁ ≥ (0 : ℚ), ∃ e > (0 : ℝ), ∀ β ∈ 𝓝 (1 : c.𝔾), ∀ᶠ κ : c.Cell in c.small, ∀ᶠ b : ℚ in atTop,
  ∀ 𝓓 : Finset ℚ, 𝓓.Nonempty → (∀ t ∈ 𝓓, t ∈ Icc (k₀ * b) (k₁ * b)) → ∀ ν > 0, ∀ τ ≥ 3 * k₁ * b, ∀ S > (0 : ℝ), ∀ m k, ∀ T ∈ Icc (5 * b) (6 * b), ∀ z ∈ Icc 0 (b / 2), ∀ᶠ η in 𝓝 0,
  ∀ {a v}, a ∈ Icc 0 v → A * v ≤ b / 2 → ∀ {Λ : Type} [Ring Λ] {G} {M : Presentation c.R Λ (k + 1)} {lo}, IsSlow c G (b / 2) m η M → lo ≤ b / 2 →
  IsCapped c G M a (A * v) lo ((k₁ + 7) * b) e S → ∀ g₀ ∈ β₀, ∀ᶠ l in atTop, ∀ᶠ F in atTop, ∀ᶠ 𝓢 in c.square.graded.large, ∀ Φ, IsDirect c.Q c.mem false ν τ 𝓢 Φ →
    ∀ u ≥ 7 * b, ∀ σ, IsBracket M G 𝓓 u σ → ∀ j μ, (∀ g ∈ β, rank M G 𝓓 (σ j) (((interior c M a).along (c.act (g * g₀))).twist (2 * ((T - z) / 5) + a + z)) ≤ μ) →
      ∑ i, rank M G 𝓓 (σ j) ((Formal.blur (onX c) Φ (translate c M g₀) a (c.act g₀ (c.Θ a)) (T - z) (finiteEquations (Layer.mult c.square (c.square.rels (κ.𝓒.coset l i))) F)).twist z) ≤
        κ.ρ * ν / c.square.vol * ((1 + ε) * μ + 𝓓.card * (3 * ε * S))

def HasNearSpanningEquations : Prop := ∀ (U : Set (Diagonal.Label n)) (𝓓 : Finset ℚ) (T : ℚ), (∀ t ∈ 𝓓, 0 < t) → 0 < T → ∀ Δ > (0 : ℝ≥0∞), ∀ ε > (0 : ℝ), ∃ 𝔣, AreSquareEquations c 𝔣 ∧
  (∀ t ∈ 𝓓, letI I := Fixed.mult c.square (c.square.eqs c.square.graded U) (t, T); letI I' := Fixed.mult c.square 𝔣 (t, T); c.square.G I I' ≤ Δ ∧ c.square.G I' I ≤ Δ) ∧
  ∃ F ⊆ (sections c.R).letters, F.Finite ∧ (∀ p ∈ F, 0 < p.tgt) ∧ ∃ N : ℕ, ∀ᶠ τ in atTop, ∀ ⦃Λ Ω : Type⦄ [Ring Λ] [Fintype Ω] ⦃k⦄ ⦃G : Gauge Λ⦄ ⦃M : Presentation c.R Λ (k + 1)⦄
    ⦃B : Set (Row c.R (k + 1) Ω)⦄ ⦃C ν δ⦄, G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞ → (∀ j, (Formal.mk 0 B (C j)).Fits (sections _) 0) → 0 ≤ δ → AreAlike M G B C F ν δ →
    ∀ᶠ 𝓢 in c.square.graded.large, ∀ Φ, IsDirect c.Q c.mem false ν τ 𝓢 Φ → ∀ u ≥ 0, ∀ σ, IsTaut M G 𝓓 u σ →
      |σ (smear (onX c) Φ T 𝔣 ⟨0, B, C true⟩) - σ (smear (onX c) Φ T 𝔣 ⟨0, B, C false⟩)| ≤ ν * (ε * ∑ j, (Formal.mk 0 B (C j)).len M G T + N * δ)

end FormsAsCovers.Summit.Robustness.Second
