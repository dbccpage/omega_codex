import Gln.Motives.AbelianVarieties.Model.Places
import Gln.Motives.AbelianVarieties.Shtukas.Model.FreeSpace
import Gln.GaussianModel.FiniteCovers.Algebraicity.NeutralBundle.EmbeddingsHeights
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology Model
open GaussianFoundations (Lin Sheaves Places PrimeDivisors On Bdl)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.Motives (Aut Loc redAt)
open GaussianFoundations.Integers (PrimePlace placesOver)
open FiniteCoverTheory.DivisibilityMarkings.Host (IsEmb IsProd)

def Model.depths (Δ : ℝ) : Ultrafilter ℝ := if 0 < Δ then pure Δ else .of (𝓝[>] 0)

theorem Model.depths_le {Δ : ℝ} (h : Δ ≤ 0) : ↑(depths Δ) ≤ 𝓝[>] (0 : ℝ) := by
  rw [depths, ite_eq_right h.not_gt]; exact Ultrafilter.of_le _

theorem Model.depths_pos (Δ : ℝ) : ∀ᶠ d in depths Δ, (0 : ℝ) < d := by
  by_cases h : 0 < Δ
  · simp [depths, h]
  · exact depths_le (not_lt.1 h) self_mem_nhdsWithin

namespace ModelOverPrimes
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

variable (D) in
def redTo (x : PrimePlace L) (Δ : ℝ) : GaussianFoundations.Flag.Map (L.Sub Unit) ((Loc x.2 (Δ * D.ord x.1 x.2)).Sub Unit) := .ofSpec (redAt x.2 (Δ * D.ord x.1 x.2))

theorem redTo_apply (x : PrimePlace L) (Δ : ℝ) (X : L.Sub Unit) : redTo D x Δ X = redAt x.2 (Δ * D.ord x.1 x.2) X := rfl

variable (D) in
theorem grade_redTo (x : PrimePlace L) (Δ : ℝ) : GaussianFoundations.Flag.Map.IsSpec (redTo D x Δ) := GaussianFoundations.Flag.Map.isSpec_ofSpec _

namespace Site
variable {S : Sites D} (ω : Site S) {Δ : ℝ}

def expr (Δ : ℝ) (p : Formula (L.Sub Unit)) : (Loc ω.v (Δ * ω.ord)).Sub Unit := p.eval (redTo D ω.x Δ)

def share (Δ : ℝ) (p : Formula (L.Sub Unit)) : ℝ := limUnder (depths Δ) fun d => GaussianFoundations.rk (ω.expr d p)

theorem tendsto_share (Δ : ℝ) (p) : Tendsto (fun d => GaussianFoundations.rk (ω.expr d p)) (depths Δ) (𝓝 (ω.share Δ p)) := by
  obtain ⟨x, -, h⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds' ((depths Δ).map fun d => GaussianFoundations.rk (ω.expr d p))
    (Eventually.of_forall (f := (depths Δ : Filter ℝ)) fun d => ⟨GaussianFoundations.rk_nonneg _, (GaussianFoundations.Flag.rk_le_top _).trans_eq FiniteCoverTheory.DivisibilityMarkings.Av.NeutralBundleDegrees.total_eq⟩)
  exact tendsto_nhds_limUnder ⟨x, h⟩

theorem share_of_pos (h : 0 < Δ) (p) : ω.share Δ p = GaussianFoundations.rk (ω.expr Δ p) :=
  tendsto_nhds_unique (ω.tendsto_share Δ p) (by rw [depths, ite_eq_left h]; exact tendsto_pure_nhds _ _)

theorem tendsto_share' (Δ : ℝ) (p) : Tendsto (fun d => ω.share d p) (depths Δ) (𝓝 (ω.share Δ p)) :=
  (ω.tendsto_share Δ p).congr' ((depths_pos Δ).mono fun _ h => (ω.share_of_pos h p).symm)

def shares (Δ : ℝ) : Shares (L.Sub Unit) where
  ν := ω.share Δ
  mono {p q} b := le_of_tendsto_of_tendsto' (ω.tendsto_share Δ p) (ω.tendsto_share Δ q) fun d =>
    FiniteCoverTheory.DivisibilityMarkings.Av.NeutralBundleDegrees.len_le_len (b _ _ (redTo D ω.x d).monotone)
  add p q := tendsto_nhds_unique ((ω.tendsto_share Δ _).add (ω.tendsto_share Δ _))
    (((ω.tendsto_share Δ p).add (ω.tendsto_share Δ q)).congr fun d => (FiniteCoverTheory.DivisibilityMarkings.Av.NeutralBundleDegrees.len_modular (ω.expr d p) (ω.expr d q)).symm)
  var X := tendsto_nhds_unique (ω.tendsto_share Δ _)
    (tendsto_const_nhds.congr fun d => (((grade_redTo D ω.x d).scales.rk_eq X).trans (one_mul _)).symm)

abbrev Red (Δ : ℝ) : Type := (ω.shares Δ).Lat

abbrev red (Δ : ℝ) : GaussianFoundations.Flag.Map (L.Sub Unit) (ω.Red Δ) := (ω.shares Δ).sub

theorem grade_red (Δ : ℝ) : GaussianFoundations.Flag.Map.IsSpec (ω.red Δ) := Shares.grade _

theorem len_eval_red (Δ : ℝ) (p : Formula (L.Sub Unit)) : GaussianFoundations.rk (p.eval (ω.red Δ)) = ω.share Δ p := Shares.len_eval _ p

theorem exists_toLoc (h : 0 < Δ) : ∃ e : GaussianFoundations.Flag.Map (ω.Red Δ) ((Loc ω.v (Δ * ω.ord)).Sub Unit), GaussianFoundations.Flag.Map.IsEmb e ∧ ∀ X, e (ω.red Δ X) = redTo D ω.x Δ X :=
  (ω.shares Δ).exists_lift (redTo D ω.x Δ).monotone (redTo D ω.x Δ).top fun p => (ω.share_of_pos h p).symm

end Site
end ModelOverPrimes

open MeasureTheory ModelOverPrimes in
class Layers {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (S : Sites D) : Prop where
  tendsto (ω : Site S) {Δ : ℝ} (p) : Δ ≤ 0 → Tendsto (fun d => ω.share d p) (𝓝[>] 0) (𝓝 (ω.share Δ p))
  measurable (p) : Measurable fun x : Site S × ℝ => x.1.share x.2 p
  antitone (ω : Site S) (X Y) : Antitone fun Δ => ω.share Δ (.inf (.var X) (.var Y))
  neutral (ω : Site S) (Δ) {X Y} : extendedHeight X = 0 → extendedHeight Y = 0 → ω.share Δ (.inf (.var X) (.var Y)) = GaussianFoundations.rk (X ⊓ Y)
  liouville (X Y) {Δ : Site S → ℝ} : Measurable Δ →
    ∫⁻ ω, .ofReal (Δ ω * (ω.share (Δ ω) (.inf (.var X) (.var Y)) - GaussianFoundations.rk (X ⊓ Y))) ≤ extendedHeight X + extendedHeight Y
  emb {φ : GaussianFoundations.Flag.Map (L.Sub Unit) (L.Sub Unit)} (ω : Site S) (Δ p) : IsEmb φ → ω.share Δ (rename φ p) = ω.share Δ p
  indep {φ ψ : GaussianFoundations.Flag.Map (L.Sub Unit) (L.Sub Unit)} (ω : Site S) (Δ X q) : IsProd φ ψ →
    ω.share Δ (.inf (.var (φ X)) (rename ψ q)) = GaussianFoundations.rk X * ω.share Δ q
  exact_zero {φ ψ : GaussianFoundations.Flag.Map (L.Sub Unit) (L.Sub Unit)} (ω : Site S) {Δ : ℝ} (p q) : IsProd φ ψ → Δ ≤ 0 →
    ω.share Δ (.inf (rename φ p) (rename ψ q)) = ω.share Δ p * ω.share Δ q
  exact_limit {I : Type} (𝒰 : Ultrafilter I) (ω : I → Site S) (Δ : I → ℝ)
      {φ ψ : I → GaussianFoundations.Flag.Map (L.Sub Unit) (L.Sub Unit)} (p q : Formula (I → L.Sub Unit)) :
    (∀ i, IsProd (φ i) (ψ i)) → ∀ ε > 0, ∀ᶠ c in 𝓝[>] 0, ∀ᶠ i in 𝒰,
      |(ω i).share (c * Δ i) (.inf (rename (fun X => φ i (X i)) p) (rename (fun Y => ψ i (Y i)) q)) -
        (ω i).share (c * Δ i) (rename (· i) p) * (ω i).share (c * Δ i) (rename (· i) q)| ≤ ε

end ShtukaTheory
