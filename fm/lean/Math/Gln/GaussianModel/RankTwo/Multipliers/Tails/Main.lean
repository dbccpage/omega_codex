import Gln.GaussianModel.RankTwo.Multipliers.Tails.FatPoint
import Gln.GaussianModel.RankTwo.Multipliers.Tails.Block.Main
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Generic.Main

namespace RankTwoForms
open GaussianFoundations Maass Varieties Filter Topology Tails

theorem Tails.countable_closure {α : Type*} [Monoid α] {s : Set α} (h : s.Countable) : (Submonoid.closure s : Set α).Countable := by
  have := h.to_subtype
  have : Countable (FreeMonoid s) := inferInstanceAs (Countable (List s))
  rw [Submonoid.closure_eq_mrange]
  exact Set.countable_range _

variable {K : Ground} (O : Origin K)

def Origin.HasTails (B : Ball) (δ C : ℝ) : Prop := ∀ (u : ℕ → ℕ) (f : Fin 2 → _) (E b), (∀ k, (K.scaled u).Box (f k) (Pi.single k 1)) → (K.scaled u).Box E b →
  (∀ k, b k < 1) → ∃ s : Set _, s.Countable ∧ (∀ X ∈ s, (K.scaled u).Line X) ∧ ∀ T : MovingFatPoint₂ O B u, (∀ X ∈ s, T.Line X) → ∀ (m : Fin 2 → ℕ) (x : ℝ) (i), 1 ≤ x →
    (∀ k, m k ≤ x) → (K.scaled u).upper (T.jets (E * (f 0 ^ m 0 * f 1 ^ m 1))) i (m i + δ * x) ≤ C * √x

theorem Origin.eventually_hasTails {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ E in atTop, ∃ C : ℕ, ∀ᶠ β in 𝓝[>] 0, ∀ p {L} (e : K.Hom L), (O.map e).HasTails ⟨E, β, p⟩ δ (β⁻¹ ^ C) := by
  obtain ⟨ε, e0, small, le⟩ : ∃ ε > 0, 2000 * ε ≤ 1 ∧ 90 * ε ≤ δ := ⟨min δ 1 / 2000, by positivity, by linarith [min_le_right δ 1], by linarith [min_le_left δ 1]⟩
  obtain ⟨M, -, block⟩ := exists_block O e0
  obtain ⟨B, block⟩ := eventually_atTop.1 (block.and O.eventually_small)
  filter_upwards [eventually_ge_atTop B.members] with E sub
  obtain ⟨C, mass⟩ := O.exists_le_weight E
  refine ⟨C + 1, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT B.pos, tendsto_inv_nhdsGT_zero.eventually_ge_atTop (1 : ℝ),
    tendsto_inv_nhdsGT_zero.eventually_ge_atTop ((1000 * phaseConst ε (max M 3)) ^ 3 * (‖(K.S.cls (O.prod E)).1‖ + 3) ^ 3)]
    with β ⟨_, radius⟩ one large p L e u f X b axis box lt
  obtain ⟨block, ball⟩ := block ⟨E, β, p⟩ ⟨sub, radius⟩
  by_cases top : Tendsto u (hyperfilter ℕ) atTop
  swap; exact ⟨∅, by simp, by simp, fun T => (top T.top).elim⟩
  choose w t Z G H line block m rigid using block L e u top
  choose s count boxes supplies using fun a => ((block a).mono (le_max_left M 3)).exists_supplies axis
  let 𝓛 := Submonoid.closure (insert X (⋃ a, insert (Z a) (s a)))
  have mem (a) : insert (Z a) (s a) ⊆ 𝓛 := fun _ h => Submonoid.subset_closure (.inr (Set.mem_iUnion.2 ⟨a, h⟩))
  have lines (Y) (h : Y ∈ 𝓛) : (L.scaled u).Line Y := by
    induction h using Submonoid.closure_induction with
    | one => exact .one
    | mul _ _ _ _ x y => exact x.mul y
    | mem Y h =>
      obtain rfl | h := h
      · exact box.line
      obtain ⟨a, rfl | h⟩ := Set.mem_iUnion.1 h
      exacts [line a, (boxes a _ h).choose_spec.line]
  refine ⟨𝓛, countable_closure ((Set.countable_iUnion fun a => (count a).insert _).insert _), lines, fun T serves d x i x1 l => ?_⟩
  have ready : T.points.Ready 𝓛 f ε (max M 3) := ⟨e0, small, le_max_right .., fun X h => (serves X h).good,
    fun a => ⟨_, _, Z a ^ m a, _, _, supplies a _ fun _ h => mem a (.inr h), rigid a T (serves _ (mem a (.inl rfl))), pow_mem (mem a (.inl rfl)) _⟩⟩
  have within : Within (L.scaled u) 𝓛 f (d ·) _ := ⟨X, Submonoid.subset_closure (.inl rfl), b, d, box, lt, fun _ => le_rfl, rfl⟩
  refine ((ready.good _ (ready.mem within)).rational.upper_anti i (by positivity) (by nlinarith)).trans <|
    (ready.upper_le (K := (‖(K.S.cls (O.prod E)).1‖ + 3) ^ 3 * β⁻¹ ^ C) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [norm_nonneg (K.S.cls (O.prod E)).1]))
      (one_le_pow₀ one)) (fun y y1 Y h => ?_) x1 (fun k => ⟨(d k).cast_nonneg, l k⟩) within).trans (by grw [pow_succ' β⁻¹, ← mul_assoc, large])
  obtain ⟨c, box, le⟩ := h.box axis
  grw [MovingFatPoint₂.points_jets, (serves _ (ready.mem h)).deg_le_sq box y1 le i, ball.proper.weight_map e, ← mass _ ball rfl]
  simp [Origin.prod_map, Balls.cls_map e (O.fixed_prod _), div_eq_mul_inv]

end RankTwoForms
