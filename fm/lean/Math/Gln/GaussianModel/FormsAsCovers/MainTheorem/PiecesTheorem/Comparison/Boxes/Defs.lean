import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.SquareFunctions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.UnitsOnBand.BoxQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.UnitsOnBand.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.CompatibleEquations

noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Filter Powers FormsAsCovers.Near
open GaussianFoundations.Integers (Realisation)
open Grand (Arith thetaCode HasField Fld InvertibleMatrixClass)
open Grand.Volume (Exact ofMap)
open OpHom (ofFEmb)
open scoped Grand.Volume

variable {L L₂ Ω : Lin} [World L] [Arith L] [World L₂] [Sheaves L₂] [Places L₂] [Tensor Ω] [Complete Ω] [Products Ω] {F : CoverField L} [Closed.IsCover F] {𝓣 : F.Two}
  {S : Set (Op F.lin)} {R : Realisation (absolute L) L₂} {k : SubField Ω} [Exact k] {σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω} (H : ContainsCurveConstants R k σ) {G : Type} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {z : Zone (Weil L) G} (ρ : (H.banded z).ring →+* Op Ω) {Y : GaussianFoundations.Flow} {M : Integers.Cover (thetaCode L) Y} {n : ℕ} [HasField n]

variable (F σ) in
abbrev turned : SitedFieldEmbedding F.Sq Ω := σ.comp ((Closed.toClosure F).comp F.swap)

def ContainsCurveConstants.Kills (x : ℕ → InvertibleMatrixClass F.Sq) : Prop := ∀ γ > 0, ∀ᶠ i in atTop, ∃ a, Grand.matrixClass a = x i ∧ ∃ q g h : (H.banded z).ring,
  ofFEmb (turned F σ) (ofMap a.1) * g = h ∧ q * g - h = 1 ∧ ‖ρ h‖ ≤ γ

def ContainsCurveConstants.Balances (B : Diagonal.Base 𝓣 S) (μ : ℝ) : Prop := ∀ N > (0 : ℚ), ∀ v ∈ Set.Ioo (0 : ℝ) 1, ∀ η > 0, ∀ᶠ i in atTop, ∀ e x : (H.banded z).ring,
  letI τ := ofFEmb ((turned F σ).comp (F.flows 0 (Real.log (N / Diagonal.scale L)))); letI a := ‖B.O₂.cells.p i‖ / (μ / N)
  e.1 = τ (B.O₂.e i) → H.doubled.plane.B x.1.graph → τ (Grand.Variety.emb _ _ (B.O₂.V v)) * x = x → ‖e.1 * x.1‖ + a * ‖x.1‖ - a * (v + η) ≤ ‖ρ (e * x)‖

variable (M) in
def restriction : Onto (Weil L) Y := (exists_restriction (M := M) (absolute L) (CoverField.of M).le_closure).choose

theorem act_restriction (u) {ι : Type} [Finite ι] {X : L.Sub ι} : M.field X → (absolute L).act u X = M.act (restriction M u) X :=
  (exists_restriction (M := M) (absolute L) (CoverField.of M).le_closure).choose_spec u X

def lifted (Γ : LanglandsGroupTheory.Labels M (Fld n)) (ψ : FormsAsCovers.Close.flow Γ → ℝ) : Weil L → ℝ := FormsAsCovers.Period.Fast.extendedProfile Γ ψ ∘ restriction M

variable (z) in
structure ContainsCurveConstants.BandEquationsMatch (B : Diagonal.Base 𝓣 S) (Γ : LanglandsGroupTheory.Labels M (Fld n)) (s : Set ((FormsAsCovers.Close.flow Γ → ℝ) × (ℕ → InvertibleMatrixClass F.Sq))) (c : ℝ) : Prop where
  box ⦃ψ⦄ (m : ℕ) (φ : C(z.Space, ℝ)) : FormsAsCovers.Period.Profile ψ → 0 < ∫ y, ψ y → c • lifted Γ ψ ≤ (m + 1 : ℝ) • z.ψ → (∀ u, c * lifted Γ ψ u.1 = (m + 1) * z.ψ u.1 * φ u) →
    ∃ N : (H.banded z).Rep Ω, N.IsBox m φ ∧ H.Balances N.ρ B (Diagonal.scale L * ∫ y, ψ y) ∧ ∀ x ∈ s, ψ ≤ x.1 → H.Kills N.ρ x.2
  deep ⦃ψ x⦄ (m : ℕ) : FormsAsCovers.Period.Profile ψ → 0 < ∫ y, ψ y → (m + 1 : ℝ) • z.ψ ≤ c • lifted Γ ψ → x ∈ s → ψ ≤ x.1 → H.Kills ((H.banded z).box m).ρ x.2
  le : c ≤ 6

variable (L n) in
def IsTied : LieCover.BandEquationCondition L n := fun _ M Γ s => ∃ (𝓣 : (CoverField.of M).Two) (S : _) (B : Diagonal.Base 𝓣 S), (∀ x, Yoneda.Fixes B x) ∧
  ∀ ⦃L₂ : Lin⦄ [World L₂] [Sheaves L₂] [Places L₂] (R : Realisation (absolute L) L₂), ∃ c, ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] [Products Ω] ⦃k : SubField Ω⦄ [Exact k] ⦃σ⦄
    (H : ContainsCurveConstants R k σ), 0 < c ∧ ∀ ⦃G : Type⦄ [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (z : Zone (Weil L) G), H.BandEquationsMatch z B Γ s c

end FormsAsCovers.Summit.Prime
