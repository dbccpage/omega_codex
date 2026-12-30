import Gln.GaussianModel.SteinbergForms.Deformation.Generic.NearlyGenericPoints
import Gln.GaussianModel.SteinbergForms.Deformation.Chow.GridConditions
import Gln.GaussianModel.SteinbergForms.Deformation.Chow.ThickCell

noncomputable section

namespace SteinbergForms.Definite.Wang.Coordinates

open Filter Topology GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half MeasureTheory Function SteinbergForms.Deform
open SteinbergRankThree (AdicField Bop)

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {α : Type} [Fintype α] [DecidableEq α]

theorem chow (c : ℕ) : ∃ C : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ W ∈ Set.Icc 1 (ε ^ C)⁻¹, ∀ B : Bounds, B.C ≤ c → ∃ δ > 0, ∃ V ∈ 𝓝 (1 : Gd),
    ∀ r : Width, r.Pos →
    ∀ (X₁ X₂ : Deformation (Option (Option α)) K 6 B r), (∀ g u : G, u.1 ∈ unseen → X₂.fibre (g * u) = X₂.fibre g) →
    ∀ A : Lam.Framing K, A.w = W • r → ∀ Y : α → K.Sub Unit, (∀ a, On A.source.sitesᶜ (Y a)) → ∃ S ≤ A.source.space, ∀ z ∈ region Hs₂ 0,
    ∀ g c₁ c₂, Generic X₁ X₂ Y δ g z → (X₁.fibre g 1 z).Computes c₁ → (X₂.fibre g 1 z).Computes c₂ → c₂.Fills Y (c₁.span Y) → ε ≤ c₁.mass → ε ≤ c₂.mass →
      (c₁.reading Y ⊥ - ε) * rk A.source.space ≤ rk S ∧ ∀ Z ⊆ V, MeasurableSet Z → ∀ η ∈ Set.Ioc 0 (ε ^ C),
        exc S (A.source.sub (Lam.cellKer A.label.toCuts (Lam.place (G.toGc g) z) (Z ×ˢ Set.Iic (η • r))) ⊔ c₂.span Y) ≤
          ε * (Lam.cellUnit A.label.toCuts * (volume.real Z * 𝔾.vol (η • r))) := by
  have lim (c : ℝ) : ∀ᶠ ε in 𝓝[>] 0, c * ε ≤ 1 := nhdsWithin_le_nhds (((continuous_const_mul c).tendsto' 0 0 (mul_zero _)).eventually_le_const one_pos)
  refine ⟨8, ?_⟩
  filter_upwards [self_mem_nhdsWithin, lim 8, lim (Lam.peakDeg m * (c + 1)), lim (32 * c), lim ((8 * m + 1) ^ (2 * m) * m.factorial ^ 2 * 56),
    nhdsWithin_le_nhds (((by fun_prop : Continuous fun ε : ℝ => (6 * m + 3 : ℕ) * (1 + ε ^ 2) ^ (6 * m + 2) * ε).tendsto' 0 0 (by simp)).eventually_le_const
      (u := 1 / 8) (by simp))] with ε (ε0 : 0 < ε) e₁ e₂ e₃ e₄ e₅
  have μ0 := polar.pos
  refine ⟨Lam.peakDeg m * ((c + 1) / ε ^ 7), ⟨one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 μ0)
    ((one_le_div (by positivity)).2 ((pow_le_one₀ ε0.le (by linarith only [e₁])).trans (by simp))), by field_simp; linarith⟩, fun B big => ?_⟩
  replace big : (B.C : ℝ) ≤ c := mod_cast big
  have C1 := B.one_le
  have pow (k l : ℕ) (h : l = k + 1 := by rfl) : 8 * ε ^ l ≤ ε ^ k ∧ 0 < ε ^ l := ⟨by grw [h, pow_succ', ← mul_assoc, e₁, one_mul], by positivity⟩
  have δ0 := (pow 4 5).2
  have δ1 : ε ^ 5 ≤ 1 := pow_le_one₀ ε0.le (by linarith only [e₁])
  have δ2 : (ε ^ 5) ^ 2 ≤ ε ^ 5 := pow_le_of_le_one δ0.le δ1 two_ne_zero
  obtain ⟨C, nhd, near, cpt⟩ := local_compact_nhds (B.near_mem δ0)
  refine ⟨(ε ^ 5) ^ 2 / 12, by positivity, (fun u => (LeafGroup.toTranslationGroup (G.toGc u))⁻¹) '' C, by
    simpa using ((isOpenMap_inv _).comp (LeafGroup.isOpenEmbedding_groupInclusion.isOpenMap.comp G.isOpenQuotientMap_toGc.isOpenMap)).image_mem_nhds nhd, ?_⟩
  intro r p X₁ X₂ fix A w Y off
  by_cases h : ∃ z ∈ region Hs₂ 0, ∃ g c₁ c₂,
    Generic X₁ X₂ Y ((ε ^ 5) ^ 2 / 12) g z ∧ (X₁.fibre g 1 z).Computes c₁ ∧ (X₂.fibre g 1 z).Computes c₂ ∧ c₂.Fills Y (c₁.span Y) ∧ ε ≤ c₁.mass
  swap; · exact ⟨_, le_rfl, fun z hz g c₁ c₂ a b c d e => (h ⟨z, hz, g, c₁, c₂, a, b, c, d, e⟩).elim⟩
  obtain ⟨z₀, hz₀, g₀, c₀, _, G₀, a₀, b₀, f₀, m₀⟩ := h
  have o₀ := ε0.trans_le m₀
  obtain ⟨r₀, r₁⟩ := reading_bot_mem_Icc (Y := Y) o₀
  have loss : 2 * ε ^ 5 / c₀.mass ≤ ε / 4 := by grw [← m₀, div_le_iff₀ ε0]; linarith only [pow 2 3, pow 3 4, pow 4 5]
  have off' : ∀ b, On A.source.sitesᶜ (Fibre.marks Y b) := by rintro (_ | _ | b) <;> simp [Fibre.marks, off]
  obtain ⟨S, hS, few, V, hV, bd⟩ := exists_bounded (ρ := 1 + ε ^ 2) (b := c₀.reading Y ⊥ - ε / 4) X₂ A (some none) fix off' p (by positivity) (w.trans (mul_smul ..))
    (lt_add_of_pos_right _ (pow 1 2).2) δ0 (by linarith only [r₁, ε0]) fun g h => (G₀.fill p hz₀ ⟨δ0, δ1⟩ a₀ b₀ f₀ o₀ g h).mono fun _ h m =>
      (h m).imp fun _ => .imp_left (sub_le_sub_left loss _).trans
  refine ⟨S, hS, fun z hz g c₁ c₂ G a b _ m₁ m₂ => ⟨?_, fun Z sub hZ η ⟨η0, η1⟩ => ?_⟩⟩
  · have o := ε0.trans_le m₁
    have x := G₀.left.gain_le (t := 1 - c₀.reading Y ⊥) G.left p hz₀ hz (by simp [r₀, r₁])
    rw [a.gain_top o, a.share_eq, a₀.gain_top o₀, a₀.share_eq] at x
    have y : c₁.reading Y ⊥ ≤ c₀.reading Y ⊥ + ε / 4 := le_of_mul_le_mul_left
      (by linarith only [x, δ2, pow 2 3, pow 3 4, pow 4 5, mul_le_mul_of_nonneg_left m₁ ε0.le]) o
    have u := (le_abs_self _).trans (abs_pow_sub_pow_le (1 + ε ^ 2) 1 (6 * m + 3))
    rw [abs_of_nonneg (by simp [sq_nonneg]), abs_of_nonneg (by positivity), abs_one, max_eq_left (by simp [sq_nonneg]), one_pow, Nat.add_succ_sub_one] at u
    replace u : (1 + ε ^ 2) ^ (6 * m + 3) ≤ 1 + ε / 8 := by linear_combination u + ε * e₅
    have v : (1 - (c₀.reading Y ⊥ - ε / 4)) * (1 + ε ^ 2) ^ (6 * m + 3) ≤ 1 - c₁.reading Y ⊥ + ε :=
      (mul_le_mul_of_nonneg_left u (by linarith only [r₁, ε0])).trans (by linarith only [y, pow 1 2, mul_nonneg r₀ ε0.le])
    have := rk_nonneg A.source.space
    grw [v, excess_of_ge₂ hS] at few; linarith only [few]
  obtain ⟨β, bd, β1, thin⟩ := (bd.and ((show ∀ᶠ β : ℝ in _, _ from Ioo_mem_nhdsGT one_pos).and
    (eventually_all.2 fun j => nhdsWithin_le_nhds (eventually_le_nhds (mul_pos η0 (p j)))))).exists
  obtain ⟨P, o, n, i, range⟩ := Bop.exists_proj_off A.source.countable (Theta.Config.on_span (c := c₂) off)
  obtain ⟨s₀, s₁⟩ := b.share_eq ▸ G.right.share_mem p hz
  have W1 : (1 + ε ^ 2)⁻¹ * (B.C / ((c + 1) / ε ^ 7)) ∈ Set.Icc 0 (ε ^ 5) := ⟨by positivity, by
    grw [inv_le_one_of_one_le₀ (by simp [sq_nonneg]), big.trans (lt_add_one _).le, div_div_cancel₀ (by positivity)]; linarith only [pow 5 6, pow 6 7]⟩
  have tg : Target A (Fibre.marks Y) (some none) (c₂.span Y) (X₂.least (update (Fibre.marks Y) (some none) ⊥) + ε ^ 5) ((1 + ε ^ 2)⁻¹ * X₂.share (some none))
      (ε ^ 3 / 8) (ε ^ 2 / 4) (X₂.fibre g 1 z) (1 - P) := by
    have pos := ε0.trans_le (m₂.trans s₁)
    refine ⟨b.holds le_rfl, off', .compl ⟨o, n, i⟩, by rwa [sub_sub_cancel], (G.right 0).2.trans_lt (add_lt_add_of_le_of_lt le_rfl (by linarith only [δ0, δ2])),
      ⟨by positivity, by linarith only [pow 0 1, pow 1 2]⟩, by positivity, by positivity, ?_⟩
    grw [b.share_eq, show (1 + ε ^ 2)⁻¹ ≤ 1 - ε ^ 2 / 2 by rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith only [pow 2 3, pow 3 4]]
    linarith only [s₀, δ2, pow 3 4, pow 4 5, mul_le_mul_of_nonneg_left s₁ (sq_nonneg ε), mul_le_mul_of_nonneg_left m₂ (sq_nonneg ε)]
  refine (bd.excess_cell_le₂ (T := η • r) tg hS β1 δ0 (by linarith only [δ0, W1.1]) p (fun j => ⟨thin j, ?_⟩) hz hV rfl cpt near hZ sub).trans ?_
  · have := p j
    grw [Pi.smul_apply, smul_eq_mul, η1]; grw [← big] at e₃; field_simp; linarith only [e₃]
  have := A.label.unit_pos; have := Lam.haarRatio_pos; have := 𝔾.vol_nonneg (w := η • r) fun j => (mul_pos η0 (p j)).le
  grw [W1.2, Lam.cellUnit]
  refine le_of_eq_of_le ?_ (mul_le_of_le_one_left (by positivity) e₄)
  field_simp; ring

end SteinbergForms.Definite.Wang.Coordinates
