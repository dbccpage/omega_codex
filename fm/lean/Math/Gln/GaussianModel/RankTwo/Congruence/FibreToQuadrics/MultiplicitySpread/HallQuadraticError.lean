import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.MultiplicitySpread.Entropy
import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.MultiplicitySpread.GradedLattice

noncomputable section
namespace RankTwoForms.Congruence.Spread
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter RankTwoForms.Congruence.Count

section
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {M F G : K.Mod Unit} {A I : P → K.Sub Unit} {θ Λ α : ℝ} {R : Set Site}

theorem lenShare_eq (b : M ≲ ball 0) (p : 0 ≤ θ) (l : F ≤ M) (v : M ≲ F) (ge : twist θ F ≤ G) (le : G ≤ F) : w.lenShare (vanish F A fun _ => θ) G =
    (w fun z => len M (F ⊔ sub (A z))) + θ * w.share A (span M) - w fun z => len M (G ⊔ sub (A z)) := by
  rw [← (isColength_mean b w A).twist θ F]
  simp [len_chain _ ge (le.trans l), Weight.lenShare, vanish]

theorem lenHull_box_le [HasLim I] (b : F ≲ ball 0) (p : 0 ≤ θ) (q : 0 ≤ Λ) (rank : (sampledSystem₂ ⊤ I).HasRank w α) (f : Lies Rᶜ F) (a : ∀ z, On Rᶜ (A z)) (i : ∀ z, On R (I z))
    (g : Between R (twist θ F) F G) (J) : w.lenHull Λ F (vanish F (fun z => A z ⊔ I z) fun _ => θ) ≤
      len F (G ⊔ sub J) + Λ * (α * w.lenShare (vanish F A fun _ => θ) G + θ * w.share (fun z => A z ⊔ I z) J) := by
  obtain ⟨ge, le, o⟩ := g
  have : F ≲ G := ⟨_, ge⟩
  grw [w.lenHull_le_inf Λ F _ (G ⊔ sub J), inf_comm, sup_inf_assoc_of_le _ le, w.lenShare_sup_le _ G _]
  gcongr _ + _ * (?_ + ?_)
  · rw [Weight.lenShare, Weight.lenShare, ← mean_rank_mul rank (bdd_len G _)]
    refine (congrArg w (funext fun z => ?_)).le
    have := a z; have := i z
    rw [vanish, Hom.map_sup, ← sup_assoc, len_sup_sub G (twist θ F ⊔ sub (A z)) (I z), Samp.rank_sampledSystem]; simp [vanish, excess_of_ge₂]
  · rw [Weight.share, ← w.const_mul]
    refine w.mono (fun z => ?_) (bdd_len ..)
    grw [vanish, len_le_of_sub_le (Y := sub J ⊓ F) (C := A z ⊔ I z) p (le_sup_of_le_left ((twist θ).mono inf_le_right)) le_sup_right]
    gcongr; simp

end

theorem exists_hallConditionAtDepths {e ε μ : ℝ} {ℓ : ℕ} (e0 : 0 < e) (e1 : e ≤ 1 / 30) (deep : 1 ≤ 2 ^ ℓ * e) (hμ : μ ∈ Set.Icc (1 / 2) 2) (hε : ε ∈ Set.Icc 0 1)
    (big : 1000 * e * (ℓ + 1) ≤ ε * |1 - μ|) : ∃ Θ ≥ 0, ∀ᶠ Λ in atTop, ∀ {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} [w.IsMean]
      {M : K.Mod Unit} {A I r κ D α} {T R : Set Site}, Boxed w M A (sampledSystem₂ ⊤ I) r κ D α Λ e → T.Countable → R.Countable → Disjoint T R → Lies T M →
      (∀ z, On T (A z)) → (∀ z, On R (I z)) → ∃ J, On (T ∪ R) J ∧ w.share (fun z => A z ⊔ I z) J ≤ 2 * (r * α) / Λ ∧
        exc (span M) J ≤ (1 + e) * (κ * D * (r * α)) ∧ HallConditionAtDepths R M J (D * α / μ) ((min μ 1 - ε - e) * (κ * r)) (Θ * (κ * r)) := by
  obtain ⟨k, k0, b, hb, N, N0, grid⟩ := exists_grid e0 e1 deep hμ hε big
  obtain ⟨N', long, Θ, Θ1, depth⟩ := exists_depth k0 hb.1 N
  have μ0 : 0 < μ := by linarith [hμ.1]
  replace N0 := N0.trans_le long
  refine ⟨Θ, by positivity, ?_⟩
  filter_upwards [depth, eventually_ge_atTop (2 * N' : ℝ), eventually_gt_atTop 0]
    with Λ depth large Λ0 K _ _ P w _ M A I r κ D α T R ⟨⟨r0, κ0, D0, α0⟩, bd, rank, box, small, flat, hull, cuts⟩ cT cR dj om oa oi
  have := HasLim.of_on cT oa; have := HasLim.of_on cR oi
  have oi' z := On.compl (oi z) dj
  have oa' z := On.compl (oa z) dj.symm
  have prod := sampledSystem_mul (show On T (span M) by sites) oa (Class.top _) oi'
  have rank₁ : w.share A (span M) ≤ r := by simpa using rank.mean_le
  have rank₂ : w.share (fun z => A z ⊔ I z) (span M) ≤ r * α := by simpa [prod] using (rank.mul box.le).mean_le
  rw [prod, inf_top_eq, Samp.hull_sampled _ _ _] at hull
  have min := w.isMinimiser (Λ * (κ * D)) (span M) fun z => A z ⊔ I z
  have oj := w.on_minimiser (S := T ∪ R) (N := span M) (Λ * (κ * D)) (by sites) fun z => Class.sup _ (On.inl (oa z)) (On.inr (oi z))
  generalize (w.minimiser (Λ * (κ * D)) (span M) fun z => A z ⊔ I z) = J at min oj
  have corank := min.corank_le_hull.trans hull
  have share : w.share (fun z => A z ⊔ I z) J ≤ 2 * (r * α) / Λ := le_of_mul_le_mul_left (by
    grw [min.mul_share_le, hull, show 1 + e ≤ 2 by linarith]; apply le_of_eq; field_simp) (by positivity : 0 < Λ * (κ * D))
  let V : Volumes M e μ := {
    source := (isColength bd ⊥).mul (κ * r)⁻¹, box := (isColength bd J).mul (μ / (κ * D * (r * α))), target := (isColength_mean bd w A).mul r⁻¹
    modular := fun F G l v => by
      have : M ≲ F ∧ M ≲ G := ⟨v.trans (by within), v.trans (by within)⟩
      simp only [Lax.map_bot, sup_bot_eq, ← mul_add, len_modular_right l G (by within [this.1, this.2])]
    sc_le := by grw [excess_of_ge₂ bot_le, rk_bot, sub_zero, small]; apply le_of_eq; field_simp
    sρ_le := by grw [corank]; apply le_of_eq; field_simp
    auxiliaryValue_le := by grw [rank₁, inv_mul_cancel₀ r0.ne']
    flat := fun {θ G} θ1 ge le => by
      have := w.lenHull_le κ (vanish M A fun _ => θ) le ⟨_, ge⟩
      grw [← w.mul_hullAt θ, ← w.hullAt_mono θ1 le_rfl M A, ← flat, lenShare_eq bd (by positivity) le_rfl (by within) ge le, (isColength_mean bd w A).zero] at this
      simp only [Lax.map_bot, sup_bot_eq]
      linear_combination (norm := (apply le_of_eq; field_simp; ring)) this / (κ * r), .. }
  refine ⟨J, oj, share, corank, fun H H0 F le ge o => ?_⟩
  have key := V.mul_sub_le_functional_add_for_cost (Θ := Θ) (Lies.compl om dj.symm) hb (by linarith) hμ hε.1 (fun F le v o => ?_) H0 ⟨ge, le, o⟩
  · have v := V.target.anti le ⟨_, ge⟩
    have c := len_chain J ge le
    rw [len_target M J H0] at c
    grw [Volumes.cost, ← v, V.target.zero, V.auxiliaryValue_le] at key
    simp only [V, Lax.map_bot, sup_bot_eq] at key
    linear_combination (norm := (apply le_of_eq; field_simp; ring)) κ * r * key + c / (D * α / μ)
  have sp : span F = span M := (span.mono le).antisymm v.span_le
  have bf : F ≲ ball 0 := by within
  obtain ⟨S, off, cS, o'⟩ := Lies.exists_countable o
  rw [← sp] at rank rank₁ rank₂
  obtain ⟨θ, hθ, ent⟩ := depth bf r0 κ0 rank rank₂ (cS.union cT) (Lies.inl o') (fun z => On.inr (oa z)) fun G l u g =>
    cuts G (l.trans le) (v.trans u) I _ g (fun z => On.inr (oa z)) (fun z => by sites [oi z]) rfl
  have θ0 := one_pos.trans_le hθ.1
  have best {x} (p : 0 < x) : ∃ G, Between R (twist θ F) F G ∧ θ * unitHull w r κ F A θ x = V.c G - V.c F + x * V.share θ F G := by
    have m := w.isLenMinimiser (x * κ) F (vanish F A fun _ => θ)
    refine ⟨_, ⟨m.twist_le, m.le, Lies.mono (w.lies_lenMinimiser _ (cS.union cT) (Lies.inl o') fun z => Lies.vanish (Lies.inl o') (On.inr (oa z))) (by sites)⟩, ?_⟩
    simp only [V, Volumes.share]
    rw [unitHull, Weight.hullAt, ← m.eq, lenShare_eq bd θ0.le le v m.twist_le m.le, len_chain ⊥ m.le le (v.trans m.within)]
    simp only [Lax.map_bot, sup_bot_eq]; field_simp; ring
  refine ⟨θ, hθ, fun full improves => ent.not_gt (grid N' long _ _ (isHull bf r0 κ0 θ0 rank₁) (isHull bf (by positivity) (by positivity) θ0 rank₂)
    (fun x p => ?_) ?_ fun x l => ?_)⟩
  · grw [unitHull, w.hullAt_le_hull θ _ F A, Weight.hull_le_rk, sp, small, mul_div_cancel_right₀ _ (by positivity)]; linarith
  · obtain ⟨G, g, eq⟩ := best e0
    exact le_of_mul_le_mul_left (eq ▸ full G g) θ0
  have x0 := hb.1.trans_le l
  obtain ⟨G, g, eq⟩ := best x0
  obtain ⟨G', g', lt⟩ := improves x l G g
  have up := lenHull_box_le (Λ := x / μ * (κ * D)) bf θ0.le (by positivity) box o oa' oi g' J
  grw [share, ← large, lenShare_eq bd θ0.le le v g'.ge g'.le] at up
  rw [← eq] at lt
  simp only [V, Volumes.share, len_chain J g'.le le (v.trans ⟨_, g'.ge⟩)] at lt
  rw [Short, unitHull, Weight.hullAt]
  generalize w.lenHull _ F _ = y at up ⊢
  linear_combination (norm := (apply le_of_eq; field_simp; ring)) lt / θ + up * (μ / θ / (κ * D * (r * α)))

end RankTwoForms.Congruence.Spread
