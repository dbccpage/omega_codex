import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Densities.RoundTestDensities
import Gln.GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Duality.DualPlaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.BaseChains

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Grand.GradedComplexes Filter Topology Products Products.Rough Prime.Yoneda Finset
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat)
open Transport (Dom IsAmple)
open Grand (HasField Chain)

variable {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld n))] [Graph.IsGauss (Grand.Fld n)] [Graph.RankOne n] {P P₀ : Type} [Divisors P] [Divisors P₀]
  {c : P → Chain n} {c₀ : P₀ → Chain n} {ℓ : (P₀ → ℝ) →ₗ[ℝ] P → ℝ} (h : Follows c₀ c ℓ) (cv : ∀ ⦃u⦄, IsConvex u → IsConvex (ℓ u)) (chains : Graph.IsChains c₀) {U ψ : ℝ → ℝ} {σ : ℝ}

include h cv in
theorem isPlain_pull (above : IsAbove c₀ c ℓ) {W V} (k : Finer.IsPlain c₀ W V) : Finer.IsPlain c W (ℓ V) := by
  have on {u} : (FormsAsCovers.Period.total P₀).ConvexOn {p | Graph.IsFinite (c₀ p)} u → (FormsAsCovers.Period.total P).ConvexOn {p | Graph.IsFinite (c p)} (ℓ u) := fun ⟨v, m, e⟩ => ⟨ℓ v, cv m, fun p f => by
    obtain ⟨q, a, b⟩ | ⟨-, b⟩ := h p <;> simp only [b]; exact e (show Graph.IsFinite (c₀ q) from a ▸ f)⟩
  obtain ⟨L, dom, flat⟩ := k.dom
  exact ⟨k.1, k.2, above.nonneg k.3, fun p z => .trans ((above.le (k.eq · · |>.le) p z).antisymm (above.le (k.eq · · |>.ge) p z)) (congrFun (above.band W) p),
    ⟨on k.flat.1, map_neg ℓ V ▸ on k.flat.2⟩, ℓ L, ⟨map_add ℓ .. ▸ cv dom.1, map_sub ℓ .. ▸ cv dom.2⟩, map_neg ℓ L ▸ on flat⟩

abbrev pullbackPlainBands (above : IsAbove c₀ c ℓ) : HasPlainBands c :=
  ⟨(ℓ <| plain c₀ ·), fun s p ⟨_, k⟩ => isPlain_pull h cv above (HasPlainBands.spec s p (exists_isPlain chains s k.compact p))⟩

include chains in
theorem IsRoof.isPlain [HasPlainBands c₀] (k : IsRoof U σ) : Finer.IsPlain c₀ (fun s => (64 * (2 + 1) : ℕ) * FormsAsCovers.Cover.GraphMeasures.turn n U s) (roofBand 2 U c₀) :=
  have s : ContDiff ℝ (⊤ : ℕ∞) fun s => (64 * (2 + 1) : ℕ) * FormsAsCovers.Cover.GraphMeasures.turn n U s := by have := k.smooth; unfold FormsAsCovers.Cover.GraphMeasures.turn; fun_prop
  have p (s) : 0 ≤ (64 * (2 + 1) : ℕ) * FormsAsCovers.Cover.GraphMeasures.turn n U s := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (k.nonneg _))
  HasPlainBands.spec s p (exists_isPlain chains s (.mul_left (f := fun _ => _) (.mul_left (f := fun s => Grand.fdeg n * Real.exp s) (k.compact.comp_homeomorph (.neg ℝ)))) p)

include chains in
theorem IsRoof.exists_le [HasPlainBands c₀] (k : IsRoof U σ) (cont : Continuous ψ) (compact : HasCompactSupport ψ) (nonneg : 0 ≤ ψ) (pos : ∀ t ∈ tsupport U, 0 < ψ (-t)) :
    ∃ C, ∀ p, (c₀ p).z = 0 → roofBand 2 U c₀ p ≤ C * Graph.band (c₀ p) ψ := by
  have plain := k.isPlain chains
  have sum {p} {ψ : ℝ → ℝ} (a : Continuous ψ) (b : HasCompactSupport ψ) : Summable fun s => Graph.graph (c₀ p) s * ψ s := by apply FormsAsCovers.Boundary.Long.Mirror.summable_graph_mul <;> first | assumption | exact chains.fixed p
  obtain ⟨C, top⟩ := k.compact.isCompact.bddAbove_image ((plain.1.comp continuous_neg).continuousOn.div (cont.comp continuous_neg).continuousOn (pos · · |>.ne'))
  refine ⟨|C|, fun p z => (plain.eq p z).trans_le ((Summable.tsum_le_tsum (fun s => (mul_le_mul_of_nonneg_left ?_ (Graph.graph_nonneg ..)).trans_eq
    (mul_left_comm ..)) (sum plain.1 plain.2) ((sum cont compact).mul_left _)).trans_eq tsum_mul_left)⟩
  by_cases m : -s ∈ tsupport U
  · simpa using (div_le_iff₀ (pos _ m)).1 ((top ⟨_, m, rfl⟩).trans (le_abs_self C))
  simpa [FormsAsCovers.Cover.GraphMeasures.turn, image_eq_zero_of_notMem_tsupport m] using mul_nonneg (abs_nonneg C) (nonneg s)

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
