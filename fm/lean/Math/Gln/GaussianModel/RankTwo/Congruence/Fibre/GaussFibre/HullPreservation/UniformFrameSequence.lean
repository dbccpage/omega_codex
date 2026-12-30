import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.HullPreservation.UpperBounds
import Gln.GaussianModel.RankTwo.Congruence.Fibre.LeadingTerms.UpperBounds

namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology MeasureTheory Points Heights.Complete TopologicalSpace Keeps
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Component.Surface K Q.P} {𝓕 : Frames 𝓢}

theorem Keeps.exists_sets {ι α : Type*} [Countable ι] (l : ℕ → Filter α) (p : ι → ℕ → α → Prop) :
    ∃ T : ℕ → α → Prop, (∀ k, ∀ᶠ x in l k, T k x) ∧ ∀ i, ∀ᶠ k in atTop, (∀ᶠ x in l k, p i k x) → ∀ x, T k x → p i k x := by
  obtain ⟨e, inj⟩ := Countable.exists_injective_nat ι
  refine ⟨fun k x => ∀ i ∈ e ⁻¹' .Iic k, (∀ᶠ x in l k, p i k x) → p i k x, fun k => ?_, fun i => (eventually_ge_atTop (e i)).mono fun k m h x t => t i m h⟩
  exact ((Set.finite_Iic k).preimage inj.injOn).eventually_all.2 fun i _ => eventually_imp_distrib_left.2 id

theorem Keeps.rank_fibre_le {P} {X : Frame K P} (x : X.Valid) {N} (c : Fibre.Chart N) (l : N ≤ X.lat) (M z) : (c.fibre X.kernel M).rank z ≤ X.rank := by
  have := x.hasLim
  grw [Chart.fibre, Samp.rank_sampledSystem, c.leads_le, c.excess_kernel, l, span_lat, x.rank_eq]

theorem Keeps.isFar_kinds {φ} (𝒦 : Kinds φ) (t : Descent.IsType φ) (b : ∀ Λ, |φ Λ| ≤ 1 / 4) {k} (l : 2 * 𝒦.C k ≤ 𝒦.r k) :
    Keeps.IsFar (𝒦.r k) (𝒦.C k) (𝒦.n k) (𝒦.level k) := by
  refine ⟨l, 𝒦.n_mem k, fun Λ => ?_, ?_⟩
  · have := 𝒦.near k Λ
    grw [← 𝒦.one_le k] at this
    linarith [abs_sub_abs_le_abs_sub (𝒦.level k Λ) (φ Λ), b Λ, 𝒦.le_C k]
  have := norm_integral_le_of_norm_le_const (μ := volume) (f := fun Λ => 𝒦.level k Λ - φ Λ) (.of_forall (𝒦.near k))
  simpa [integral_sub (𝒦.level k).integrable_of_isFiniteMeasure (.of_bound t.measurable.aestronglyMeasurable _ (.of_forall b)), t.mean] using this

theorem Keeps.pad_turn (t σ s) : Keeps.pad (Q.turn t) σ s = Keeps.pad Q σ (s.map (· * nearTurn t)) := by
  rw [pad_eq, pad_eq, Sample.plain_twist]
  simp only [Multiset.map_map, Function.comp, Symmetry.act_member, mul_assoc, Member.comm_of_g (u := nearTurn t) rfl (.of 1 σ)]

theorem Padded.absorbs [Heights.Complete.Counted 𝓢] (h : ∀ t, Padded (Q.turn t) 𝓕) (g : Q.IsGeneric 𝓢.g) : Fibre.Absorbs Q 𝓕 := by
  refine ⟨(√·), Real.tendsto_sqrt_atTop, fun φ type bdd 𝒦 slow => ?_⟩
  replace slow (d) (p : 0 < d) : ∀ᶠ k in atTop, 𝒦.C k ≤ 𝒦.r k * d := by
    filter_upwards [slow, ((Real.tendsto_sqrt_atTop.comp 𝒦.tendsto_r).atTop_mul_const p).eventually_ge_atTop 1] with k a (b : 1 ≤ √(𝒦.r k) * d)
    linear_combination a + √(𝒦.r k) * b + d * Real.mul_self_sqrt (zero_le_one.trans (𝒦.one_le k))
  have far := (slow _ one_half_pos).mono fun k l => isFar_kinds 𝒦 type bdd (k := k) (by linarith)
  obtain ⟨T, mem, all⟩ := exists_sets (fun k => (𝓝[>] 0).curry (𝓕.frames (𝒦.kind k).a (𝒦.kind k).b)) fun ((u, L, q, j) : Multiset ℕ × ℕ × ℚ × ℕ) k y =>
    ∀ M N (c : Fibre.Chart N), Fibre.Between 𝓢 y.2 (𝒦.kind k).m (𝒦.kind k).k 0 y.1 M → M ≤ N → N ≤ y.2.lat →
      (c.fibre y.2.kernel M * Keeps.pad Q (𝒦.r k ^ 2) (u.map (denseSeq _))).hull 𝓢.g (L * (𝒦.r k ^ 2 * y.2.κ)) ≤ (j * 𝒦.n k ^ 2 + q) * (𝒦.r k ^ 2 * y.2.κ * y.2.rank)
  choose ℓ pos mem using fun k => ((eventually_mem_nhdsWithin).and (eventually_curry_iff.1 (mem k))).exists
  refine ⟨ℓ, fun k => {X | T k (ℓ k, X)}, fun k => ⟨pos k, mem k⟩, fun X M N c x good => ⟨fun Λ _ η η0 => ?_, fun turn {η Λ} η0 l => ?_⟩⟩
  · obtain ⟨d, d0, d1⟩ := exists_rat_btwn (lt_min η0 one_pos)
    rw [lt_min_iff] at d1
    filter_upwards [far, good, all (0, ⌈Λ⌉₊, d, 1), slow (d / 32) (by positivity)] with k far ⟨t, m, i, j⟩ all slow
    have H := all (by simpa [Keeps.FibreHullBound] using far.late 𝓕 d0 d1.2.le (by linarith) ⌈Λ⌉₊.cast_nonneg) _ t _ _ (c k) m i j
    have := (x k).κ_pos; have := (x k).rank_pos
    grw [Nat.le_ceil Λ, ← d1.1]; simpa using H
  filter_upwards [eventually_frame_upper_bound_blocksOf (h turn) (half_pos η0) (by positivity : 0 ≤ Λ + 1), tendsto_inv_nhdsGT_zero.eventually_ge_atTop 1] with γ H g1 a ga b gb
  filter_upwards [H a ga b gb] with p H s s0 s1
  have ab := one_le_mul_of_one_le_of_one_le (g1.trans ga) (g1.trans gb)
  obtain ⟨y, y0, H⟩ := H s s0 s1
  generalize Descent.blocksOf p 0 a + s = v at H ⊢
  obtain ⟨q, lo, hi⟩ := exists_rat_btwn (show (1 + η / 2) * (a * b) / 2 ^ v.card < (1 + η) * (a * b) / 2 ^ v.card by gcongr; linarith)
  obtain ⟨L, L0, L1⟩ : ∃ L : ℕ, Λ * (a * b) ≤ L ∧ L < Λ * (a * b) + 1 := ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  obtain ⟨e, e0, small⟩ := exists_pos_mul_lt (lt_min (sub_pos.2 lo) (sub_pos.2 hi)) L
  rw [lt_min_iff] at small
  obtain ⟨u, below, above⟩ := exists_below g (v.map (· * nearTurn turn)) e0
  simp only [← pad_turn] at below above
  filter_upwards [(far.and <| good.and <| (all (u, L, q, 0)).and <| (slow y y0).and (𝒦.tendsto_r.eventually H)).prod_mk above]
  intro ⟨k, t⟩ ⟨⟨far, ⟨mem, m, i, j⟩, all, slow, H⟩, above⟩
  dsimp only at *
  have := 𝒦.one_le k; have := (x k).κ_pos; have r := (x k).rank_pos
  replace all := all ?_ _ mem _ _ (c k) m i j
  · refine (Samp.hull_mono _ _ (by rw [← mul_assoc]; gcongr)).trans
      ((above (𝒦.r k ^ 2) (by positivity) _ _ (L * (𝒦.r k ^ 2 * (X k).κ)) (rank_fibre_le (x k) (c k) j (M k)) r.le (by positivity)).trans ?_)
    linear_combination all + 𝒦.r k ^ 2 * (X k).κ * (X k).rank * small.2
  filter_upwards [H _ _ _ far slow L ⟨L.cast_nonneg, by linarith⟩, (eventually_valid.prod_inr _).filter_mono curry_le_prod] with y H x M N c m i j
  have := x.κ_pos; have r := x.rank_pos
  linear_combination H M N c m i j + 𝒦.r k ^ 2 * y.2.κ * y.2.rank * small.1 +
    below (𝒦.r k ^ 2) _ _ (L * (𝒦.r k ^ 2 * y.2.κ)) (rank_fibre_le x c j M) r.le (by positivity)

end RankTwoForms.Congruence.Fibre
