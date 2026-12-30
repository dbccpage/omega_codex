import Gln.GaussianModel.SteinbergForms.Descent.Shadows.StabilityConditions
import Gln.GaussianModel.SteinbergForms.Descent.Shadows.FactorAbsorption
import Gln.GaussianModel.SteinbergForms.Descent.Shadows.NarrowRanks

noncomputable section
namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass SteinbergRankThree.Picard.Slices Real Finset Weight Shadow Filter Topology MeasureTheory

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] [Complete Ω'] [IsRich Ω'] {I I' : Type} [DecidableEq I] [Fintype I]
  [DecidableEq I'] [Fintype I'] {w w' : Weight I} {G G' : Cx Ω (Finset I)} {P : Class Ω} {Z : Set Site} {ε : ℝ} {J S₀ : Finset I}

theorem Shadow.Nice.integrable {C : CoinSiteAssignment Ω I} (s : w.IsStable) (g : G.In C.cls) : Integrable (C.rank w · G) := by
  simpa only [C.conditions_h (P := ⊤) _ s fun n S => ⟨g n S, trivial⟩] using ((C.conditions fun _ => .top).σ w).integrable_h (cl _ G)

namespace CoinSiteAssignment
variable (C : CoinSiteAssignment Ω I) (s : w.IsStable) (s' : w'.IsStable) (z : ∀ S, ¬S ⊆ J → (w S).1 = 0) (z' : ∀ S, ¬Disjoint S J → (w' S).1 = 0) (e : 0 < ε)

def tails (w : Weight I) (ψ : ℝ) (G : Cx Ω (Finset I)) : ℝ := (∫ θ in Set.Ioi ψ, C.rank w θ G) + ∫ θ in Set.Iio (ψ - π), C.rank w θ G

include s s' z z' e

theorem exists_sum_mul : ∃ M : ℕ, ∀ G G', C.Factors G G' J → ∀ ψ θ (F : Finset ℤ),
    ∑ n ∈ F, |C.rank (w.mul w' J) (θ + n * π) (G'.mul G) - C.mass w G * C.rank w' (θ + n * π - ψ) G'| ≤ (ε * C.mass w G + M * C.tails w ψ G) * C.size G' := by
  by_contra! h
  choose G G' f ψ θ F h using h
  have m₀ (i) : 0 ≤ C.mass w (G i) := div_nonneg (integral_nonneg (rank_nonneg s (f i).left)) two_pos.le
  have d₀ (i) : 0 ≤ C.tails w (ψ i) (G i) := add_nonneg (integral_nonneg (rank_nonneg s (f i).left)) (integral_nonneg (rank_nonneg s (f i).left))
  choose t l h using fun i => ((tendsto_id.mul_const (C.size (G' i))).eventually_lt_const (h i)).exists_gt
  have t₀ (i) : 0 < t i := lt_of_le_of_lt (by have := m₀ i; have := d₀ i; positivity) (l i)
  have m₁ (i) : (t i)⁻¹ * C.mass w (G i) ∈ Set.Icc 0 ε⁻¹ :=
    ⟨mul_nonneg (inv_pos.2 (t₀ i)).le (m₀ i), by have := t₀ i; field_simp; linarith [l i, mul_nonneg i.cast_nonneg (d₀ i)]⟩
  have d₁ : Tendsto (fun i => (t i)⁻¹ * C.tails w (ψ i) (G i)) atTop (𝓝 0) := squeeze_zero' (.of_forall fun i => mul_nonneg (inv_pos.2 (t₀ i)).le (d₀ i))
    ((eventually_gt_atTop 0).mono fun i _ => by have := t₀ i; field_simp; linarith [l i, mul_nonneg e.le (m₀ i)]) tendsto_inv_atTop_nhds_zero_nat
  obtain ⟨M, b⟩ := Finite.exists_le (w' · |>.1)
  choose E v so o lt vol small win tab fin using fun i : ℕ => Nice.exists_absorb s s' z z' b (f i) (θ i) i.succ_pos
    (lt_min (half_pos (sub_pos.2 (h i))) (mul_pos (t₀ i) (i.one_div_pos_of_nat (α := ℝ))))
  have key (B) {δ} (p : 0 < δ) : ∀ᶠ i : ℕ in atTop, ∀ r ∈ Set.Icc 0 B, ∀ x (a : ℤ → ℝ) (F : Finset ℤ),
      ∑ n ∈ F, |a n - r * C.rank w (x + n * π) (G i)| ≤ t i * (1 / (i + 1)) →
        ∑ n ∈ F, |(t i)⁻¹ * a n - r * ((t i)⁻¹ * C.mass w (G i)) * bump (ψ i - x - n * π)| ≤ δ := by
    obtain ⟨η, q, u⟩ := exists_pos_mul_lt p (B * ε⁻¹)
    obtain ⟨N, H⟩ := Bump.exists_near ((C.conditions fun _ => .top).σ w) q
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.add (((d₁.const_mul N).const_add (η * ε⁻¹)).abs.const_mul B)).eventually_le_const (u := δ)
      (by simp [abs_of_pos, q, e]; linarith)] with i k r ⟨r₀, r₁⟩ x a F y
    have g : (G i).In (C.within ⊤) := fun n S => ⟨(f i).left n S, trivial⟩
    have H := H (ψ i) (cl _ (G i)) x F
    simp only [Angle.dev, Angles.above, Angles.below, C.conditions_h _ s g, C.conditions_mass _ s g, ← sub_sub] at H
    have := t₀ i
    calc _ ≤ ∑ n ∈ F, (t i)⁻¹ * (|a n - r * C.rank w (x + n * π) (G i)| + r * |C.rank w (x + n * π) (G i) - C.mass w (G i) * bump (ψ i - x - n * π)|) :=
          sum_le_sum fun n _ => by
            conv_rhs => rw [← abs_of_pos (inv_pos.2 this)]; enter [2, 2]; rw [← abs_of_nonneg r₀, ← abs_mul]
            grw [← abs_add_le, ← abs_mul]; exact le_of_eq (congrArg _ (by ring))
      _ ≤ _ := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum]
        grw [y, H, ← k, ← r₁, ← le_abs_self, ← (m₁ i).2]; apply le_of_eq; unfold tails; field
  have N := tendsto_natCast_atTop_atTop (R := ℝ)
  have W (R : ℝ) := (N.eventually_ge_atTop |R|).mono fun i r j (w : (E i).Window j R) =>
    win i j |R| ⟨abs_nonneg R, by grw [r]; simp⟩ fun l => by grw [w l, ← le_abs_self]
  have A : Approx (fun _ => C) (fun i => w'.turn ((t i)⁻¹ * C.mass w (G i)) (ψ i)) θ E (fun i => .mk _ (inv_pos.2 (t₀ i)).le) Jᶜ 0 ∅ := by
    refine ⟨fun _ => rfl, fun i => s'.turn _ (m₁ i).1, ⟨ε⁻¹ * M, fun i S => mul_le_mul (m₁ i).2 (b S) (Nice.weight_nonneg s' S) (by positivity)⟩, ⟨id, so⟩,
      ⟨fun l => tendsto_atTop_mono (fun i => by have := lt i; simp [vol]; omega) N,
        squeeze_zero_norm small (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)), fun R => (W R).mono fun _ h j w => (h j w).1, fun R => ?_⟩,
      ⟨0, by simp [Datum.Window]⟩, by simp, fun S δ p => (key ((w' S).1 / C.unit S) p).mono fun i k F => ?_⟩
    · have W := W R
      generalize M / C.unit Jᶜ * (2 * |R| + 1) ^ Fintype.card I = B at W
      refine ⟨B * ε⁻¹ * 1 + 1, fun δ p => ?_⟩
      filter_upwards [W, key B (lt_min p one_pos)] with i x k j w
      obtain ⟨r, m, x, H⟩ := (x j w).2
      replace k (F) := k r m x _ F ((H F).trans (min_le_right ..))
      simp only [Nice.bump_sub, le_min_iff] at k
      refine ⟨⌊(ψ i - x) / π⌋, ?_, fun F n => le_trans (sum_le_sum fun d m => by simp [(ne_of_mem_of_not_mem m n).symm, le_abs_self, -abs_mul]) (k F).1⟩
      have := (k {⌊(ψ i - x) / π⌋}).2
      rw [sum_singleton, ite_eq_left rfl] at this
      have B₀ := m.1.trans m.2
      rw [NNReal.coe_mk]; linarith [le_of_abs_le this, mul_le_mul (mul_le_mul m.2 (m₁ i).2 (m₁ i).1 B₀) (abs_sin_le_one (ψ i - x)) (abs_nonneg _) (by positivity)]
    · convert k _ ⟨div_nonneg (Nice.weight_nonneg s' S) (C.unit_pos S).le, le_rfl⟩ _ _ F ((tab i S F).trans (min_le_right ..)) using 4
      all_goals first | rfl | (simp only [table, Weight.turn]; ring_nf)
  obtain ⟨i, k⟩ := (A.uniform one_pos).exists
  have k := k (G' i) (fun n S => ⟨(f i).right n S, o i n S⟩) (F i)
  simp only [Nice.rank_turn s' (f i).right (m₁ i).1, NNReal.coe_mk, mul_assoc, ← mul_sub, abs_mul, ← mul_sum, abs_of_pos (inv_pos.2 (t₀ i)),
    inv_mul_le_iff₀ (t₀ i), Pi.zero_apply] at k
  have a := (fin i (F i)).trans (min_le_left ..)
  have b := (F i).sum_le_sum fun n _ => dist_triangle_left (C.rank (w.mul w' J) (θ i + n * π) ((G' i).mul (G i)))
    (C.mass w (G i) * C.rank w' (θ i + n * π - ψ i) (G' i)) ((E i).h Jᶜ 0 ∅ n (G' i))
  have h := h i
  simp only [Real.dist_eq, sum_add_distrib, id] at a b h; linarith

theorem exists_integral_mul : ∃ M ≥ 0, ∀ G G', C.Factors G G' J → ∀ ψ,
    ∫ θ, |C.rank (w.mul w' J) θ (G'.mul G) - C.mass w G * C.rank w' (θ - ψ) G'| ≤ (ε * C.mass w G + M * C.tails w ψ G) * C.size G' := by
  obtain ⟨M, h⟩ := C.exists_sum_mul s s' z z' (div_pos e pi_pos)
  exact ⟨π * M, by positivity, fun G G' f ψ => (Bump.integral_le ((Nice.integrable (s.mul J s') (f.right.mul f.left)).sub
    (((Nice.integrable s' f.right).comp_sub_right ψ).const_mul _)).abs (h G G' f ψ)).trans_eq (by field)⟩

theorem exists_tails_mul : ∃ M ≥ 0, ∀ G G', C.Factors G G' J →
    C.tails (w.mul w' J) 0 (G'.mul G) ≤ C.mass w G * C.tails w' 0 G' + (ε * C.mass w G + M * C.tails w 0 G) * C.size G' := by
  obtain ⟨M, p, h⟩ := C.exists_integral_mul s s' z z' (half_pos e)
  refine ⟨2 * M, by positivity, fun G G' f => ?_⟩
  have a := Nice.integrable (s.mul J s') (f.right.mul f.left)
  have b := (Nice.integrable s' f.right).const_mul (C.mass w G)
  have h := h G G' f 0
  simp only [sub_zero] at h
  have k (U : Set ℝ) := ((integral_mono (a.sub b).integrableOn (a.sub b).abs.integrableOn fun _ => le_abs_self _).trans
    (setIntegral_le_integral (s := U) (a.sub b).abs (.of_forall fun _ => abs_nonneg _))).trans h
  simp only [Pi.sub_apply, integral_sub a.integrableOn b.integrableOn, integral_const_mul] at k
  have := k (.Ioi 0); have := k (.Iio (0 - π))
  unfold tails at *; linarith

end CoinSiteAssignment
end SteinbergForms.Descent
