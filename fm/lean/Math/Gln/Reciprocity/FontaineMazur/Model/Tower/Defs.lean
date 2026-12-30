import Gln.Reciprocity.FontaineMazur.Model.Places
import Gln.Reciprocity.FontaineMazur.Model.Defs
import Gln.AutomorphicForms.EigenvalueOneQuarter.Model.ProfileLaw

noncomputable section

open NumberField IsDedekindDomain Filter Topology ProfileModel ValuedModule
open scoped Nat

namespace FontaineMazurTheory.Model

structure Extension {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (f : K →+* L)
    (X : AdelicModel K) (Y : AdelicModel L) extends X.M.Reduction f Y.M where
  app_infComap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : X.M.Sub ι) (t : Matrix κ ι K) T,
    app (S.infComap t T) = (app S).infComap (t.map f) (app T)
  app_mapSup : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : X.M.Sub ι) (t : Matrix κ ι K) T,
    app (S.mapSup t T) = (app S).mapSup (t.map f) (app T)
  isEquivariant : toReduction.IsEquivariant X.action Y.action
  app_step : ∀ p, app (X.step p) = Y.step p
  definable : ∀ {ι : Type} [Fintype ι], ∀ S ∈ X.definableSubspaces ι, app S ∈ Y.definableSubspaces ι
  le_boxDeg : ∀ {ι : Type} [Fintype ι], ∀ S ∈ X.definableSubspaces ι,
    X.degree.boxDeg 1 S ≤ Y.degree.boxDeg 1 (app S)
  volume_eq : ∀ 𝔭 {ι : Type} [Fintype ι] (a : ι → ℝ) (S : X.M.Sub ι),
    |𝔭.normalizedLogNorm * volume (X.lattices 𝔭).toIntegralStructure a S -
      ∑ 𝔓 ∈ above f 𝔭, 𝔓.normalizedLogNorm *
        volume (Y.lattices 𝔓).toIntegralStructure (ram f 𝔓 * a ·) (app S)| ≤
      2 * Fintype.card ι * 𝔭.normalizedLogNorm

structure FieldTower where
  F : ℕ → Type
  [field : ∀ k, Field (F k)]
  [numberField : ∀ k, NumberField (F k)]
  emb : ∀ k, F k →+* AlgebraicClosure ℚ
  eventually_mem : ∀ {K : Type} [Field K] [NumberField K] (σ : K →+* AlgebraicClosure ℚ),
    ∀ᶠ k in atTop, ∃ τ : K →+* F k, (emb k).comp τ = σ

attribute [instance] FieldTower.field FieldTower.numberField

namespace FieldTower

variable (T : FieldTower)

abbrev Weights := ∀ k, HeightOneSpectrum (𝓞 (T.F k)) → ℝ

def total (a : T.Weights) (k : ℕ) : ℝ :=
  (∑ 𝔭 ∈ primeSupport (k ! : 𝓞 (T.F k)), 𝔭.normalizedLogNorm * a k 𝔭) / 2 ^ k

open Classical in
structure Depths where
  Λ : DepthSpace
  places : Places Λ
  Rep : T.Weights → Λ → Prop
  exists_rep : ∀ δ, ∃ a, Rep a δ
  rep_add : ∀ {a δ b η}, Rep a δ → Rep b η → Rep (a + b) (δ + η)
  rep_smul : ∀ {a δ} (c : ℝ), Rep a δ → Rep (c • a) (c • δ)
  rep_inf : ∀ {a δ b η}, Rep a δ → Rep b η → Rep (a ⊓ b) (δ ⊓ η)
  tendsto_size : ∀ {a δ}, Rep a δ → Tendsto (T.total a) (hyperfilter ℕ) (𝓝 (size δ))
  rep_field : ∀ {K : Type} [Field K] [NumberField K] (σ : K →+* AlgebraicClosure ℚ) (𝔭),
    ∃ a, Rep a (places.field σ 𝔭) ∧ ∀ k (τ : K →+* T.F k), (T.emb k).comp τ = σ →
      ∀ 𝔓, a k 𝔓 = if below τ 𝔓 = 𝔭 then (ram τ 𝔓 * 2 ^ k : ℝ) else 0

end FieldTower

structure Tower extends FieldTower, toFieldTower.Depths where
  model : ∀ k, AdelicModel (F k)
  isGood : ∀ k, IsGood (model k)
  exists_model : ∀ {K : Type} [Field K] [NumberField K] (σ : K →+* AlgebraicClosure ℚ),
    ∃ X : AdelicModel K, IsGood X ∧
      ∀ᶠ k in atTop, ∃ τ : K →+* F k, (emb k).comp τ = σ ∧ Nonempty (Extension τ X (model k))

end FontaineMazurTheory.Model
