import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.Filtration
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.CoveringDimension

noncomputable section
namespace FormsAsCovers.Blur.Diagonal.Cells.Action
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Image Square
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝔎 H : Type} [Group 𝔎] [Group H] {S : Square L n} {P : Gens S.R → Prop}

structure Counts {ℒ : Type} [Preorder ℒ] [OrderBot ℒ] {𝓒 : Cells n 𝔎 ℒ} (a : 𝓒.Action S H) (P : Gens S.R → Prop) (C : ℝ) (b : ℚ) (𝓓 : Set ℚ) (r₁ r₂ : ℝ) : Prop where
  pos : 0 < b
  main : ∃ u > (0 : ℚ), ∃ r ∈ Set.Ico 0 r₂, (∀ t ∈ 𝓓, 5 * b ≤ t ∧ C * u < t - 2 * b) ∧ ∀ l, 𝓒.index l * S.colength (𝓒.set l) (2 * b + u, 5 * b) ≤ .ofReal (r * u ^ S.d)
  near : ∃ u > (0 : ℚ), C * u < b ∧ ∀ N : ℕ, ∃ ε > 0, ∀ U : 𝓒.E → Set (Label n), (∀ x, U x ∈ 𝓝 x.1) → ∀ δ > 0,
    ∃ (J : Type) (_ : Fintype J) (_ : LinearOrder J) (𝔪 : J → Gens S.R) (x : J → 𝓒.E), (∀ j, P (𝔪 j)) ∧ a.levels.IsChain 𝔪 (b, b) ∧
      ∀ t ∈ 𝓓, ∀ l (F : J → Gens S.R), (∀ j, F j ⊆ 𝓒.near' S (U (x j)) δ ε (3 * b, 2 * b) l ∧ (F j).encard ≤ N) →
        𝓒.index l * ∑ j, S.space₂.excess ((𝔪 j).mul (F j)) (.after 𝔪 j ∪ S.rels (𝓒.set l)) (t, 4 * b + u) ≤ .ofReal (r₁ * u ^ S.d)

theorem exists_counts (pure : S.IsPure) (built : S.Builds P) (C : ℝ) {c : ℝ} (pc : 0 < c) : ∃ Λ₀ : ℚ, ∀ Λ₁ : ℚ, ∀ᶠ κ in 𝓝 (1 : ℝ),
    ∀ {ℒ : Type} [Preorder ℒ] [OrderBot ℒ] {𝓒 : Cells n 𝔎 ℒ} (a : 𝓒.Action S H) {K ρ C₀}, 𝓒.E.Nonempty → 0 < ρ → 𝓒.IsSmall S C₀ → S.IsSharp K (𝓒.set ⊥) ρ κ →
      S.HasThinLayers K (𝓒.set ⊥) → ∀ᶠ b in atTop, a.Counts P C b (Set.Icc (Λ₀ * b) (Λ₁ * b)) (ρ * c) (ρ * (1 + c)) := by
  obtain ⟨k, pk, big⟩ := ((eventually_gt_atTop (0 : ℚ)).and ((tendsto_ratCast_atTop_iff.2 tendsto_id).eventually_gt_atTop C)).exists
  obtain ⟨x, px, long⟩ := ((eventually_gt_atTop (0 : ℚ)).and
    (((((tendsto_ratCast_atTop_iff.2 tendsto_id).const_div_atTop (7 : ℝ)).const_add 1).pow S.d).eventually_lt_const (u := 1 + c) (by simpa))).exists
  have pk' : (0 : ℝ) < k := by positivity
  have px' : (0 : ℝ) < x := by positivity
  dsimp at big long
  refine ⟨k * x + 5, fun Λ => ?_⟩
  obtain ⟨θ, pθ, lθ, main, error⟩ : ∃ θ > (0 : ℝ), θ ≤ 1 ∧ (1 + θ) ^ (S.d + 1) * (1 + 7 / x) ^ S.d < 1 + c ∧ ((1 + θ) ^ (S.d + 1) - (1 - θ) ^ (S.d + 1)) * ((Λ + 4) * k + 1) ^ S.d ≤ c :=
    ((eventually_le_nhds one_pos).and (((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa)).and ((Continuous.tendsto (by fun_prop) _).eventually_le_const (by simpa)))).exists_gt
  filter_upwards [eventually_gt_nhds one_pos, (tendsto_inv₀ one_ne_zero).eventually_le_const (u := 1 + θ) (by simpa), eventually_ge_nhds (sub_lt_self 1 pθ)]
    with κ pκ up down ℒ _ _ 𝓒 a K ρ C₀ ne pρ small sharp thin
  obtain ⟨D₁, layers⟩ := a.exists_layers' pure small sharp pρ pθ pκ up built thin lθ down
  obtain ⟨D₂, total⟩ := eventually_atTop.1 (a.eventually_total pure small sharp pρ pθ pκ up)
  obtain ⟨N₀, dim⟩ := hasColours 𝓒.isCompact ne
  have large := (tendsto_ratCast_atTop_iff (R := ℝ) |>.2 tendsto_id).eventually_ge_atTop
  filter_upwards [eventually_gt_atTop 0, large D₁.1, large D₁.2, large D₂.1, large D₂.2] with b pb l₁ l₂ l₃ l₄
  dsimp at l₁ l₂ l₃ l₄
  have pb' : (0 : ℝ) < b := by positivity
  have low {t} (m : t ∈ Set.Icc ((k * x + 5) * b) (Λ * b)) : (k * x + 5 : ℝ) * b ≤ t ∧ (t : ℝ) ≤ Λ * b := by exact_mod_cast m
  have pos := mul_pos (mul_pos pk' px') pb'
  refine ⟨pb, ⟨x * b, by positivity, _, ⟨by positivity, mul_lt_mul_of_pos_left main pρ⟩, fun t m => ⟨by nlinarith [m.1, mul_pos (mul_pos pk px) pb], ?_⟩, fun l =>
    (total _ ⟨by push_cast; nlinarith, by dsimp; linarith⟩ l).trans_eq (congrArg _ ?_)⟩, b / k, by positivity, ?_, fun N => (layers N₀ N).imp fun ε h => ⟨h.1, fun U nhds δ pδ => ?_⟩⟩
  · push_cast; nlinarith [(low m).1, mul_pos px' pb']
  · simp only [mul_assoc, ← mul_pow]; congr 3; push_cast; field_simp; ring
  · rw [Rat.cast_div, ← mul_div_assoc, div_lt_iff₀ pk']; nlinarith
  obtain ⟨I, V, _, col, sub⟩ := dim U nhds
  choose y sub using sub
  obtain ⟨J, _, _, 𝔪, piece, made, chain, few⟩ := h.2 col δ pδ
  refine ⟨J, ‹_›, ‹_›, 𝔪, (y <| piece ·), made, ⟨chain.1, chain.2, fun j p m => ⟨(chain.deg j p m).1, (chain.deg j p m).2.trans ⟨l₁, l₂⟩⟩⟩, fun t m l F f => ?_⟩
  have pu := div_pos pb' pk'; obtain ⟨t₁, t₂⟩ := low m
  push_cast
  refine (few _ ⟨by dsimp; linarith, by dsimp; linarith⟩ (3 * b, 2 * b) ⟨by dsimp; positivity, by dsimp; positivity⟩ l F fun j =>
    ⟨(f j).1.trans (Set.image_mono fun _ m => ⟨m.1, m.2.1, m.2.2.subset (𝓒.box_mono subset_rfl (sub _))⟩), (f j).2⟩).trans (ENNReal.ofReal_le_ofReal ?_)
  have : 0 ≤ (1 + θ) ^ (S.d + 1) - (1 - θ) ^ (S.d + 1) := sub_nonneg.2 (pow_le_pow_left₀ (by linarith) (by linarith) _)
  grw [← error]; simp only [mul_assoc, ← mul_pow]
  gcongr; · linarith
  rw [add_mul, mul_assoc, mul_div_cancel₀ _ pk'.ne']; linarith

end FormsAsCovers.Blur.Diagonal.Cells.Action
