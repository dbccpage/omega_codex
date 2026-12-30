import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Cover.FarBands
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.NearBandThetas

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Global NumberField Fibres Filter
open RamanujanBound.Statement (IsCuspForm HasSatake)
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair IsGauss base)
open GaussianFoundations.Ideles (Place DegOne pnorm)

variable {P : Type} [Divisors P] {n N : ℕ} (d : ℕ) [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [NeZero d] [IsGauss (Fld n)]
  {pr : P → Pair n} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {α : Place (Fld n) → Fin (frank n) → ℂ} {f : Lattices n N → ℝ}
  {S : Finset (Place (Fld n))} {Y : GaussianFoundations.Flow} {Fr : DegOne (Fld n) → Y} (G : Summit.Cover.Graphs (n := base n) Fr fun p => (pr p).det)

theorem cover_nodes {θ : Y → ℝ} {b : ℝ} (early : Summit.Cover.Early b θ) (h : Infinity.True.IsFamily pr) (rank : 2 ≤ frank n) (tame : Cusp.IsTame N φ) (cusp : IsCuspForm φ)
    (good : ∀ 𝔭 ∉ S, ↑N ∉ 𝔭.asIdeal ∧ HasSatake 𝔭 φ (α 𝔭) ∧ ∀ i, ‖α 𝔭 i‖ = 1) (pos : ∀ v, Y.pos (Fr v) = Real.log (pnorm v.1))
    (re : Close.Spreads Fr (fun v => (∑ i, α v i).re) 0) (im : Close.Spreads Fr (fun v => (∑ i, α v i).im) 0)
    (w : Cusp.IsWeight f) (near : ∀ z, f z ≠ 0 → |spot z| ≤ 1 / 5) {γ : ℝ → ℂ} (lip : LocallyLipschitz γ) {r : ℝ} (narrow : r ≤ 1 / 20) (supp : ∀ t, γ t ≠ 0 → |t| ≤ r) :
    ∃ H, IsConvex H ∧ ∀ R ≥ (1 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ κ > (0 : ℝ), ∀ ⦃s η V W D⦄, OnBand pr η W → 0 ≤ η → V ≤ W → IsConvex (-V) → Disjoint s S →
      IsFarBandMeetingOverPrimes G s θ L (r + η) V D → ∀ᶠ T in theories P d, R • T.H - H ∈ T.Nef → ∀ a ∈ Set.Ioc (0 : ℝ) 1, T.Dom a (fastPencil pr) →
        ∀ ⦃χ u M⦄, T.IsTest (fun _ => True) 1 χ → (∀ Z, HasParts T Z χ) → Glues pr T s (profileNearTestProduct pr φ f · (fun t => κ * γ (t + L)) T χ) u → T.LiesOn V M →
          |T.res D u M| ≤ ε * (κ * Real.exp ((frank n - 1) / 2 * L)) * a * T.mass M :=
  HasNodes.res_le d G (Summit.Cover.Graphs.hasNodes (n := base n) (G := G) (fixed := fun p => (pr p).det_fixed) early) early.continuous h rank tame cusp good pos re im w near lip narrow supp

end FormsAsCovers.Summit.Near
