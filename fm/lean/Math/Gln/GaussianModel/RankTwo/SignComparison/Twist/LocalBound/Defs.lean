import Gln.GaussianModel.RankTwo.SignComparison.Twist.Width.CastelnuovoFrames
import Gln.GaussianModel.RankTwo.Descent.Sides.Defs

noncomputable section
namespace RankTwoForms.Same.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Points Descent Heights Heights.Complete ValuedField Filter Topology
variable {K : Lin} [Tensor K] [ValuedField K]

section
variable {P : Type}

def mulHull (X : Space K P) (Y : K.Mod Unit) (v : Weight P) (e : P → ℝ) (M : Samp K P) (Λ : ℝ) : ℝ :=
  sInf {h | ∃ (N A : _) (_ : HasLim A) (T : Set Site), sampledSystem₂ N A = M ∧ On T N ∧ (∀ z, On T (A z)) ∧ Disjoint X.sites T ∧ Lies Tᶜ Y ∧
    h = v.lenHull Λ (Y * lat N) (vanish (X.lat * lat N) (fun z => X.kernel z ⊔ A z) e)}

def pairHull (y : Frame K P × Frame K P) (Y : K.Mod Unit) (v : Weight P) (e : P → ℝ) (M : Samp K P) (x Λ : ℝ) : ℝ :=
  mulHull y.1.toSpace Y v e (M * y.2.toSample₂) (Λ * y.2.κ) / (y.2.κ * (y.1.rank * (x * y.2.rank)))

end

variable {Ω : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Sample S f) {𝓢 : Component.Surface K Q.P}
  (𝓕 : Frames 𝓢) (l : ℝ → ℝ → Filter (Samp K Q.P × ℝ))

variable (𝓢) in
def HasSide (M : Samp K Q.P) (x : ℝ) (U : Set Lattices.Lat) (A : ℝ) (p : ℝ × ℝ) (α ε : ℝ) : Prop :=
  letI v := 𝓢.w.restrict (𝓢.plane ⁻¹' U)
  ∃ e, e * v.mass ≤ ε ∧ (M.map red).HasCut v ((Q.plain (blocksOf p A 0)).map red) (α / A * 2 ^ ⌊A / p.1⌋₊) x e

variable (𝓢) in
structure Sided (M : Samp K Q.P) (x : ℝ) (U : Set Lattices.Lat) (A : ℝ) (p : ℝ × ℝ) (ε : ℝ) : Prop where
  pos : 0 < x
  rank (z) : M.rank z = x
  steady (s) : (M * Q.plain s).Steady 𝓢.w
  inside : HasSide Q 𝓢 M x U A p (1 - ε) ε
  outside : HasSide Q 𝓢 M x Uᶜ A p ((1 - ε) * 2) ε

def HasWidths : Prop := ∀ ⦃τ : Kind⦄ ⦃U : Set Lattices.Lat⦄ ⦃μ Λ₀ ε : ℝ⦄, τ.Valid → τ.k = τ.b → MeasurableSet U → 0 < μ → (∀ Λ ∈ U, τ.m Λ < μ) → 0 < Λ₀ → 0 < ε →
  ∃ Λ > 0, ∀ᶠ A in atTop, ∀ᶠ p in whole A, ∀ᶠ θ in 𝓝[>] 0, ∃ η > 0, ∀ᶠ y in after 𝓕 (l τ.a τ.b), ∀ Y ≤ y.1.lat, y.1.defect 𝓢 τ.m τ.k Y ≤ η →
    letI v := 𝓢.w.restrict (𝓢.plane ⁻¹' U); letI m z := τ.m (𝓢.plane z) + θ
    v.lenHull (Λ₀ * y.1.κ) Y (y.1.vanish m) / (y.1.κ * y.1.rank) ≤ μ / A * pairHull y Y v m (Q.plain (blocksOf p A 0)) ((1 / 2) ^ ⌊A / p.1⌋₊) (A * Λ) + ε * θ

def HasLocal : Prop := ∀ ⦃τ : Kind⦄ ⦃ι : Type⦄ [Fintype ι] ⦃U : ι → Set Lattices.Lat⦄ ⦃c : ι → ℝ⦄ ⦃Λ₀ ε : ℝ⦄, τ.Valid → τ.k = τ.b →
  (∀ i, MeasurableSet (U i)) → (∀ i, 0 ≤ c i) → (∀ Λ, τ.m Λ < ∑ i, c i * (2 - (U i).indicator 1 Λ)) → 0 < Λ₀ → 0 < ε →
  ∃ Λ > 0, ∀ᶠ e in 𝓝[>] 0, ∀ᶠ A in atTop, ∀ᶠ p in whole A, ∀ (M : ι → Samp K Q.P) (x : ι → ℝ),
    (∀ i, Sided Q 𝓢 (M i) (x i) (U i) A p e) →
    ∀ δ > 0, ∃ s, Member.total s ≤ δ ∧ ∀ᶠ θ in 𝓝[>] 0, ∃ η > 0, ∀ᶠ y in after 𝓕 (l τ.a τ.b), ∀ Y ≤ y.1.lat, y.1.defect 𝓢 τ.m τ.k Y ≤ η →
      letI m z := τ.m (𝓢.plane z) + θ
      (1 + ∑ i, c i) * (𝓢.w.lenHull (Λ₀ * y.1.κ) Y (y.1.vanish m) / (y.1.κ * y.1.rank)) ≤
        ∑ i, c i * pairHull y Y 𝓢.w m (M i * Q.plain s) (x i * (1 / 2) ^ s.card) Λ + ε * θ

end RankTwoForms.Same.Twist
