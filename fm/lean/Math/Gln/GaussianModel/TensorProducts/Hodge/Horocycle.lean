import Gln.GaussianModel.TensorProducts.Hodge.Annihilation
import Gln.GaussianModel.TensorProducts.Cycles.Vanishing

noncomputable section
namespace GaussianTensorProducts.Hodge
open Grand Grand.𝔸 Grand.Limit Real Filter Theory

variable {I P ι : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R B M e α : ι → ℝ} {𝒯 : Theory R P} {m N : ℕ} {x x' E E' : ι → P → ℝ} {ρ : ℝ}
  {F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ} {β : ∀ k, GaussianFoundations.Ideles.Place ℚ → Fin (n k) → ℂ}

theorem test_change {c : ι → P → Chain m} {W} (a : 𝒯.Weighs c B α x E W) (b : 𝒯.Weighs c B α x' E' W) (v : 𝒯.Vertical fun i p => min (x' i p - x i p) 0) :
    𝒯.Null fun i => test m (fun p => weight (W i) (c i p)) (x' i) (E' i) - test m (fun p => weight (W i) (c i p)) (x i) (E i) := by
  have same (i p) (mem : p ∈ 𝒯.good i) (ne : weight (W i) (c i p) ≠ 0) : x' i p = x i p ∧ E' i p = E i p := by
    obtain ⟨σ, l, s⟩ := a.mem_tube mem ne
    simp [a.eq i p mem σ l s, b.eq i p mem σ l s]
  have g := a.isCut.good
  have first := b.label.test_congr (S := fun _ => .univ) a.label g g (.congr .zero (by simp)) (.of_tame .one (by simp))
    (fun i p mem _ => (eq_or_ne (weight (W i) (c i p)) 0).imp (by simp +contextual) fun ne => ⟨rfl, rfl, (same i p mem ne).2⟩) m
  have cong {C} (l : 𝒯.Lives (fun i => {p | weight (W i) (c i p) ≠ 0}) C) : 𝒯.Cong C (fun i => dv (x' i)) fun i => dv (x i) :=
    ⟨.dv b.isCut.good, .dv g, ((l.mul (.signed (b.isCut.good.sub g) v)).null fun i p mem h => h.2 (sub_eq_zero.2 (same i p mem h.1).1)).congr (by simp [divisor_sub₂])⟩
  obtain ⟨Q, bQ, size⟩ := b.label.bounded
  have c₁ := cong (.of_tame b.label.tame (by simp +contextual))
  have c₂ := cong ((Lives.divisorCondition (b.label.good b.slim.good (.const 1) fun i p m => by simp [abs_of_nonneg (b.slim.nonneg i p m)]) <|
    .trans (.of_le_mul bQ fun i p m => by
      obtain z | pos := (b.slim.nonneg i p m).eq_or_lt'
      · simp [z]
      simpa [abs_of_pos pos, pos] using size i p m pos) b.slim.vertical).mono fun _ _ _ => left_ne_zero_of_mul)
  refine ((first.add (c₁.theta (c₁.sub (.refl (.dv b.slim.good))) m).null).add (c₂.rest (c₂.sub (.refl (.dv b.slim.good))) m).null).congr fun i => ?_
  unfold test; ring

theorem good_after [NeZero m] {c : P → Chain m} {Q} (h : 𝒯.IsCut (fun _ => c) Q x) (w : Width R e) (l : ∀ i, big (R i) * e i + 1 ≤ Q i) :
    𝒯.Good fun i p => after (c p) (x i p) (e i) :=
  (((Actual.unit (fun i => h.chains.unit i _) (w.size h.chains)).good.sub (h.good_before (w.isBoundedTestFamily_bell l))).const_mul (w.inv.pow m)).congr
    fun _ _ _ => by rw [inv_pow]; rfl

abbrev discarded (Q : ι → ℝ) (i : ι) : Set P := {p | ∃ q : ℕ, q.Prime ∧ q ≤ Q i ∧ 0 < zp q p}

theorem vanishes {k : I} (v : IsVector N (β k) (F k)) (r : 0 < ρ) (r' : ρ ≤ 1 / 10) (bα : Bounded R fun i => exp |α i|) (bB : Bounded R B)
    (we : Width R e) (wM : Width R M) : ∀ᶠ Q in wide R, ∀ {𝒯 : Theory R P} {y x E}, (∀ i, e i ≤ M i) → (∀ i, 𝒯.good i ⊆ placesOver {q | ¬q ∣ 6 * N}) →
      𝒯.Ready (fun _ => chain k) Q y → (𝒯.Weighs (fun _ => chain k) B α x E fun i => cuspWeight (F k) (factorCutoff ρ) (R i) (α i)) →
      (∀ i, ∀ p ∈ 𝒯.good i, x i p ≤ y i p) → (𝒯.Slim fun i => strip ρ (α i)) →
        letI U i p := min (strip ρ (α i) p / 2) (after (chain k p) (y i p) (e i) - after (chain k p) (y i p) (M i))
        𝒯.Slim U ∧ 𝒯.NullOff (discarded Q) fun i => cut (U i) * test (n k) (cuspLabel F ρ (R i) (α i) k) (x i) (E i) := by
  have := Factors.neZero P k
  have r8 : ρ ≤ 1 / 8 := by linarith
  have V := (v.cuspidal contDiff_factorCutoff (factorCutoff_short r r8) bα).vanishes (P := P) bB we wM
  filter_upwards [V, exists_ends (P := P) (n k) bB, wide_ge ((Bounded.self.big.mul we.bounded).add (.const 1)),
    wide_ge ((Bounded.self.big.mul wM.bounded).add (.const 1))] with Q V ends l₁ l₂ 𝒯 y x E l g ready w le slim
  obtain ⟨u, E', su, ends⟩ := ends 𝒯 _ y α ready
  obtain ⟨K, -, one, tidy⟩ := ready.isCut.clean
  have pos (i) := inv_pos.2 (one_pos.trans_le (one i))
  have o := obeying g k
  have s := (under r r8 slim).slim.min_good ((good_after ready.isCut we l₁).sub (good_after ready.isCut wM l₂))
    fun i p m => sub_nonneg.2 (Tidy.after_anti (tidy i p m) (o.z m) (pos i) (we.pos i) (l i))
  refine ⟨s, (V 𝒯 y _ E' _ _ ready ⟨ends, w.weights, w.height⟩ (su.vertical.congr (by simp)) (under r r8 slim) (centred r r') (mem_levels g v.level_ne k) s
    (fun _ _ _ => min_le_left ..) ⟨_, .zero, fun i p m _ => ?_⟩).congr_null
      (((test_change w ⟨ends, w.weights, w.height⟩ (su.vertical.of_le fun i p m => ?_)).mul_left (.cut s)).congr fun _ => mul_sub ..)⟩
  · have t : Tidy _ _ _ := tidy i p m
    have z := sub_le_self (y i p) (su.nonneg i p m)
    rw [zero_mul, add_zero]
    exact min_le_of_right_le (t.horo_anti (o.z m) (pos i) (we.pos i) (l i) z)
  have a := le i p m; have b := su.nonneg i p m
  clear * - a b; grind

end GaussianTensorProducts.Hodge
