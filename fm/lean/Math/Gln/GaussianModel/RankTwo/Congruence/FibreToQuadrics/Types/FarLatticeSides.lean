import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.NearBlocks
import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.MultiplicitySpread.LatticeDegreeBound

noncomputable section
namespace RankTwoForms.Congruence
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points ValuedField Filter Topology MeasureTheory Leaf
open RankTwoForms.Lattices (G)
open RankTwoForms.Descent (plain late blocksOf)

section
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {M : K.Mod Unit} {A : P → K.Sub Unit} {W : Samp K P} {Λ Λ' r r' κ κ' θ x x' : ℝ}

theorem HasHull.rescale (h : HasHull w Λ r κ M A W θ x) (b : M ≲ ball 0) (price : Λ * κ ≤ Λ' * κ') (le : x' * (κ' * r') ≤ x * (κ * r))
    (p : 0 < θ := by positivity) (l : 0 ≤ Λ * κ := by positivity) (q : 0 < κ * r := by positivity) (q' : 0 < κ' * r' := by positivity) :
    HasHull w Λ' r' κ' M A W θ x' := fun I _ S m a i e =>
  (le_div_iff₀ q').2 (le.trans (((le_div_iff₀ q).1 (h I S m a i e)).trans (w.hullAt_mono le_rfl price _ _ p b l)))

theorem hasHull_one (h : x ≤ unitHull w r κ M A θ Λ) : HasHull w Λ r κ M A 1 θ x := fun I _ _ _ _ _ e => by
  obtain ⟨g, -, e⟩ := sample_eq_iff.1 (e.trans Samp.one_def).symm
  simp only [top_inf_eq, Lax.map_bot] at e
  simpa [← e]

end

namespace Count.Primes
variable {I : Type} {τ : I → Scale} {F K : I → Lin} [∀ i, Tensor (F i)] [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {𝒜 : ∀ i, Leaf.Line (τ i) (F i)}
  {𝓛 : ∀ i, Leaf (𝒜 i)} {l : Filter I} {n₁ ν : ℝ} (S : Primes K 𝓛 l n₁ ν) (v : ∀ i, G × Pt → Member → (K i).Sub Unit) (X : ∀ i, Marked (𝓛 i))
  (M : ∀ i, Bool → (K i).Mod Unit) (κ r : I → ℝ)

def HasDim (s : Multiset Member) (Λ : ℝ) (m : Lattices.Lat → ℝ) (e : ℝ) : Prop := ∀ U, MeasurableSet U → ∀ θ > 0, ∀ᶠ i in l,
  HasHull (S.part i U) Λ (r i / 2 ^ s.card) (κ i) (M i true) (S.tube X i) (plain (v i) s) θ ((∫ x in U, m x) - e)

structure IsTyped (ψ : Lattices.Lat → ℝ) (δ : ℝ) : Prop where
  δ_mem : δ ∈ Set.Ioc 0 (1 / 4)
  ν_mem : ν ∈ Set.Icc (1 - δ) 1
  κ_pos (i) : 0 < κ i
  r_pos (i) : 0 < r i
  measurable : Measurable ψ
  abs_le (x) : |ψ x| ≤ 1
  bounded (i) : M i true ≲ ball 0
  rk_le : ∀ᶠ i in l, rk (span (M i true)) ≤ κ i * r i
  blocks : S.HasBlocks v
  absorbs : S.Absorbs v (fun i j => sampledSystem₂ (span (M i j)) (S.tube X i)) κ r
  far : ∃ s, ∃ B ≥ 0, ∃ t ∈ Set.Icc (1 - 2 * δ) 1,
    S.IsFar X r (ν ^ 2 * κ ·) M s (fun i g => -(t / ν * (n₁ + ν)) * ψ (Rows.neighbour (S.T i).V.p g)) B δ

variable {S v X M κ r} {ψ : Lattices.Lat → ℝ} {δ : ℝ} (h : S.IsTyped v X M κ r ψ δ) (n0 : 0 < n₁)
include h n0

theorem IsTyped.degrees [Counting] : ∃ Λ ≥ 0, ∀ᶠ a in atTop, ∀ᶠ p in late,
    S.HasDim v X M κ r 0 Λ ((1 - ψ ·) * (1 + ψ ·)) (11 * δ) ∧ S.HasDim v X M κ r (blocksOf p a 0) (a * Λ) (fun x => a * (1 + ψ x)) (a * (11 * δ)) ∧
      S.HasDim v X M κ r (blocksOf p 0 a) (a * Λ) (fun x => a * (1 - ψ x)) (a * (11 * δ)) ∧
      S.HasDim v X M κ r (blocksOf p a a) (a ^ 2 * Λ) (fun _ => a ^ 2) (a ^ 2 * (11 * δ)) := by
  obtain ⟨⟨δ0, δ1⟩, ⟨lo, hi⟩, κ0, r0, m, b, bdd, -, blocks, -, s, B, B0, t, ⟨t0, t1⟩, far⟩ := h
  have ν0 : 0 < ν := by linarith
  obtain ⟨Λ, Λ1, θ, θ0, η, η0, count⟩ := Counting.out n0 ν0 B0 δ0
  refine ⟨Λ, by positivity, (eventually_gt_atTop 0).mono fun a a0 => ?_⟩
  filter_upwards [blocks.row a0 θ0 η0, blocks.column a0 η0] with p ⟨V, row, is⟩ ⟨C, col, is'⟩
  simp only [HasDim, ← forall_and, ← eventually_and]
  intro U mU e e0
  filter_upwards [count far row col mU e e0, is.samp, is'.samp] with i ⟨area, row, col, both⟩ eV eC
  have := κ0 i; have := r0 i
  have int : Integrable ψ (volume.restrict U) := .of_bound m.aestronglyMeasurable 1 (.of_forall b)
  have d : ((S.T i).above U fun g => -(t / ν * (n₁ + ν)) * ψ (Rows.neighbour (S.T i).V.p g)) / (n₁ + ν) = -(t / ν * ∫ x in U, ψ x) := by
    rw [Weight.const_mul, Weight.restrict_apply, ← integral_indicator mU, ← Rows.mean_neighbour (S.T i).le (S.T i).V.p _ (m.indicator mU) (.indicator U ⟨1, b⟩)]
    field_simp; rfl
  simp only [d, ← eV, ← eC, ← plain_add, blocksOf_add, is.degree, is.rank, is'.degree, is'.rank] at row col both
  have u1 : volume.real U ≤ 1 := measureReal_le_one
  have u0 : 0 ≤ volume.real U := measureReal_nonneg
  have I1 : |∫ x in U, ψ x| ≤ 1 := (norm_integral_le_of_norm_le_const (f := ψ) (.of_forall b)).trans (by simp)
  have side {y : ℝ} (l : y ≤ 1) : volume.real U + y - 11 * δ ≤ ν * (volume.real U + t / ν * y - (6 * δ + δ)) := by
    field_simp; nlinarith
  have ν2 : ν ^ 2 ≤ 1 := pow_le_one₀ ν0.le hi
  have square : volume.real U - 11 * δ ≤ ν ^ 2 * (volume.real U - (6 * δ + δ)) := by nlinarith [sq_nonneg (1 - ν)]
  refine ⟨(hasHull_one area).rescale (bdd i) (by grw [ν2, ← Λ1]; simp) ?_, col.rescale (bdd i) (by field_simp; exact hi) ?_,
    row.rescale (bdd i) (by field_simp; exact hi) ?_, both.rescale (bdd i) (le_of_eq (by field_simp)) ?_⟩
  · have : ∫ x in U, ((1 - ψ ·) * (1 + ψ ·)) x ≤ ∫ _ in U, (1 : ℝ) := integral_mono_of_nonneg
      (.of_forall fun x => by have := _root_.abs_le.1 (b x); dsimp; nlinarith) (by simp) (.of_forall fun x => by dsimp; nlinarith [sq_nonneg (ψ x)])
    grw [this, setIntegral_const, smul_eq_mul, mul_one, square]; simp; linarith
  · grw [integral_const_mul, integral_add (by simp) int, setIntegral_const, smul_eq_mul, mul_one, ← mul_sub, side (le_of_abs_le I1)]
    apply le_of_eq; field_simp; ring
  · grw [integral_const_mul, integral_sub (by simp) int, setIntegral_const, smul_eq_mul, mul_one, ← mul_sub, sub_eq_add_neg (volume.real U),
      side ((neg_le_abs _).trans I1)]
    apply le_of_eq; field_simp
  · rw [setIntegral_const, smul_eq_mul, ← blocksOf_add, Multiset.card_add, pow_add]; field_simp; linarith

theorem IsTyped.spread [Column.ColumnsHalf] (Λ : ℝ) : ∀ᶠ a in atTop, ∀ᶠ p in late, ∃ D ∈ Set.Icc (a ^ 2) ((1 + 11 * δ) * a ^ 2), ∃ Λ' ≥ Λ, ∀ᶠ i in l,
    Spread.Boxed (S.w i) (M i true) (S.tube X i) (plain (v i) (blocksOf p a a)) (r i) (κ i) D (1 / 2 ^ (blocksOf p a a).card) Λ' (11 * δ) := by
  obtain ⟨⟨δ0, δ1⟩, ⟨lo, hi⟩, κ0, r0, -, -, bdd, rank, blocks, absorbs, s, B, B0, t, -, far⟩ := h
  have ν0 : 0 < ν := by linarith
  have e0 : 0 < 11 * δ := by positivity
  have ν2 : ν ^ 2 ≤ 1 := pow_le_one₀ ν0.le hi
  have ν2' : 1 - 2 * δ ≤ ν ^ 2 := by nlinarith [sq_nonneg (1 - ν)]
  obtain ⟨η, cuts, η0⟩ := ((Spread.eventually_hasCuts n0 ν0 B0 (abs_nonneg Λ) e0).and self_mem_nhdsWithin).exists
  obtain ⟨θ, cuts, θ0⟩ := (cuts.and (Ioc_mem_nhdsGT one_pos)).exists
  filter_upwards [eventually_gt_atTop 0, absorbs.box e0 (show 0 ≤ |Λ| / ν ^ 2 by positivity)] with a a0 box
  filter_upwards [blocks.row a0 θ0 η0, blocks.column a0 η0, box] with p ⟨V, row, is⟩ ⟨C, col, is'⟩ box
  refine ⟨a / ν * (a / ν), ⟨by field_simp; exact ν2, by field_simp; nlinarith⟩, _, le_abs_self Λ, ?_⟩
  obtain ⟨_, rebased⟩ := col.rebased
  filter_upwards [cuts far row col, is.samp, is'.samp, box, rank, far.types 1 (by simp), far.flat true 1 one_pos δ δ0, row.sized, rebased]
    with i cuts eV eC box rank ⟨⟨_, _, _, sized, _⟩, _, _, _⟩ flat ⟨W, eW, sW⟩ rebased
  have := κ0 i; have := r0 i
  have α : V.rank * C.rank = 1 / 2 ^ (blocksOf p a a).card := by rw [is.rank, is'.rank, ← blocksOf_add p a a, Multiset.card_add]; ring
  have eq : sampledSystem₂ ⊤ (V.kernel i) * sampledSystem₂ ⊤ (C.kernel i) = plain (v i) (blocksOf p a a) := by rw [← eV, ← eC, ← plain_add, blocksOf_add]
  refine ⟨⟨r0 i, κ0 i, by positivity, by positivity⟩, bdd i, (hasRank_tube sized).le.sub (Samp.isSub_sampled_of_le le_top),
    eq ▸ α ▸ (eW ▸ hasRank_tube sW).mul (hasRank_rebased rebased), rank.trans (le_mul_of_one_le_left (by positivity) (by linarith)), ?_, ?_,
    by rwa [eq, α, is.degree, is'.degree] at cuts⟩
  · refine le_trans ?_ (flat.trans ((S.w i).hullAt_mono le_rfl (mul_le_of_le_one_left (κ0 i).le ν2) _ _ one_pos (bdd i)))
    rw [Bool.cond_true]; field_simp; nlinarith
  · exact (Samp.hull_mono _ _ (le_of_eq (by field_simp))).trans ((box true).trans (by field_simp; exact ν2))

end Count.Primes
end RankTwoForms.Congruence
