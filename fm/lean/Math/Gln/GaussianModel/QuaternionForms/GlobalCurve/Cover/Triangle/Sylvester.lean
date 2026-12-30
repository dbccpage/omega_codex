import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.Foundations.Motives.Crossings.Twist

noncomputable section
namespace QuaternionForms.Global.Export.Triangle
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Graphs GaussianFoundations.Crossings GaussianFoundations.Cross Filter Topology MeasureTheory
open Places (val)
variable {Λ : Lin} [World Λ] {Z : GaussianFoundations.Flow} {c : Curve Λ Z} {A β χ : Z → ℝ} {X Y : Λ.Sub Unit} {J : Λ.Place → ℝ} {F H : Rules.Factor c.square}

theorem ae_clean (i : Integrable J) (p : 0 ≤ᵐ[volume] J) {r} (l : exc X Y ≤ r) (h : r * ∫ v, J v ≤ excMod J X Y) :
    ∀ᵐ v, 0 < J v → r ≤ exc (val v X) (val v Y) := by
  have le v a : excessAtDepth X Y v a ≤ r := (excessAt_le_excess ..).trans l
  have m : (fun v => excessUpToDepth X Y v (J v)) ≤ᵐ[volume] fun v => r * J v := p.mono fun v (p : 0 ≤ J v) => by
    dsimp only; grw [excessUpToDepth_le_mul X Y v p, le, mul_comm]
  filter_upwards [ae_excAt_zero X Y, (integral_eq_iff_of_ae_le (integrable_excessUpToDepth X Y i) (i.const_mul r) m).1
    ((integral_mono_ae (integrable_excessUpToDepth X Y i) (i.const_mul r) m).antisymm (by rwa [integral_const_mul]))] with v z e p
  by_contra! n
  obtain ⟨b, lt, q⟩ := ((((continuousWithinAt_excessAtDepth X Y v 0).mono Set.Ioi_subset_Ici_self).eventually_lt_const (z ▸ n)).and (Ioo_mem_nhdsGT p)).exists
  have := intervalIntegral.integral_mono (μ := volume) q.2.le (monotone_excAt X Y v).intervalIntegrable intervalIntegrable_const (le v)
  rw [← excTo_sub X Y v q.1.le q.2.le, intervalIntegral.integral_const, smul_eq_mul] at this
  nlinarith [excessUpToDepth_le_mul X Y v q.1.le, q.1]

theorem clean_graph {y : c.Point} (x : y.Dom X) (x' : y.Dom Y) {v} (p : 0 < y.graph χ v) : Clean X Y v := by
  have u := y.pure_offset (S := .univ) (v := v) (not_not.1 fun n => p.ne' (by simp [Curve.Point.graph, y.unit_eq_zero (v := v) n]))
  have d : dist (val v X) (val v Y) = dist X Y := by
    rw [u.val_eq x, u.val_eq x', y.dist_val v (y.dom_tr _ x) (y.dom_tr _ x'), PartialRankEmbedding.dist_eq _ (y.alg x) (y.alg x')]
  simp only [dist_eq_two_mul_excess, Spec.rk_eq] at d
  exact le_trans (by linarith) (excess_val_le_excessAt ..)

theorem span_generic (H : Rules.Factor c.square) (a : c.square.Fin A) (p : IsProfile χ) (m : mass A + mass χ < H.width) (j : c.Regular J) :
    ∀ᶠ y in c.square.generic, ∀ᵐ v, 0 < J v →
      H.width * rk (val v (H.K A) ⊓ val v (c.square.val y (H.K χ))) ≤ H.width - mass A - mass χ := by
  let J' : c.square.Div := ⟨J, j⟩
  have w := H.width_pos
  have a0 := mass_nonneg a.profile; have p0 := mass_nonneg p
  have rv y : 1 - rk (H.van (c.square.graph y χ)) = mass χ / H.width := by
    have := H.rk_van (c.square.graph y χ); rw [c.square.degree_graph y p, max_eq_left (by linarith)] at this
    field_simp; linarith
  have key (n : ℕ) : ∀ᶠ y in c.square.generic,
      mass χ * (∫ v, J v) ≤ H.width * excMod J (H.K A) (H.van (c.square.graph y χ)) + 1 / (n + 1) := by
    obtain ⟨G, d, l, e⟩ := ((wide_disjoint H.countable).and ((wide_gt (c.square.degree J' + mass (Z.adj A))).and
      ((tendsto_h1_adj (w := H.width - mass χ) a (by linarith)).eventually_le_const (Nat.one_div_pos_of_nat (n := n))))).exists
    have r : G.width * exc (G.K (Z.adj A)) (G.van J') = c.square.degree J' := by
      have h₁ := G.rk_van_K J' a.adj.profile le_rfl; have h₂ := G.rk_K a.adj.profile
      rw [max_eq_left (by linarith [c.square.degree_nonneg J'])] at h₁ h₂
      rw [G.T_width, inf_top_eq, inf_comm] at h₁; rw [excess_eq_rank_sub_rank_inf₂]; linarith
    filter_upwards [c.square.eventually_dom (G.alg_K (Z.adj A)), c.square.eventually_dom (c.square.const_alg (G.const_van J'))] with y x x'
    have h₁ := H.length_le_excess (G.reg_K _) (G.bundle_kernel_of_finite a.adj) (by member) (G.const_van J') (by member) (c.square.graph y χ)
    have h₂ : _ ≤ excMod J _ _ := G.excess_le_length (H.reg_K _) (H.bundle_kernel_of_finite a) (by member) (H.const_van (c.square.graph y χ)) (by member) 0 J'
    have h₃ : c.square.len (c.square.graph y χ) (G.K (Z.adj A)) (G.van J') = exc (G.K (Z.adj A)) (G.van J') * c.square.degree (c.square.graph y χ) :=
      excMod_of_clean (Constants.Regular.nonneg (c.square.graph y χ).2) (.of_forall fun v q => clean_graph x x' (c.square_graph y p ▸ q))
    rw [h₃, c.square.degree_graph y p, ← Factor.symm d a.1, sup_comm] at h₁
    rw [G.van_zero, inf_top_eq, zero_add] at h₂
    have g := G.width_pos
    change _ = ∫ v, J v at r
    linear_combination G.width * h₁ + H.width * h₂ + e - mass χ * r
  filter_upwards [eventually_countable_forall.2 key, H.val_K] with y key e
  have := ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat.const_add _) key
  filter_upwards [ae_clean (X := H.K A) (Y := H.van (c.square.graph y χ)) j.integrable j.nonneg (r := mass χ / H.width)
    (by grw [exc, ← rv y, rk_le_one]) (by rw [div_mul_eq_mul_div, div_le_iff₀' w]; simpa using this)] with v h q
  have h := h q
  rw [div_le_iff₀' w, excess_eq_rank_sub_rank_inf₂, Spec.rk_eq] at h
  rw [(e χ p).2]; linarith [rk_K_eq H a.profile (by linarith)]

theorem excess_inf_le_mul {Ω : Lin} [Tensor Ω] {D N V U : Ω.Sub Unit} (i : Indep N U) (j : Indep V U) (l : D ≤ V ⊔ U) :
    exc (D ⊓ N) U ≤ rk (N ⊓ V) * (1 - rk U) := by
  have e := inf_sup_pow i j; have r := exc_pow_eq_rk_mul_one_sub (i.inf_left j)
  rw [Lin.Sub.pow_unit] at e r
  rw [← r, exc, exc]; gcongr 2; rw [e]; order

theorem ae_rk_le (d : Disjoint H.sites F.sites) (a : c.square.Fin A) (b : IsOpenProfile β) (e : mass A + mass β = H.width) (wi : Within χ β)
    (m : mass χ < mass β) (j : c.Regular J) :
    ∀ᵐ v, 0 < J v → rk (val v (F.Γ (H.K β)) ⊓ val v (H.K A)) ≤ 2 * ((mass β - mass χ) / H.width) := by
  obtain ⟨δ, q, lead⟩ := Factor.leading_shift c.square wi.adj b.adj
  obtain ⟨α, t, small⟩ := ((c.square.eventually_diagonal q).and (c.square.eventually_mass_le F.width_pos)).exists
  have f := F.width_pos; have p := t.mass_pos
  have r0 : 0 ≤ (mass β - mass χ) / H.width := div_nonneg (by linarith) H.width_pos.le
  have key (n : ℕ) : ∃ ψ, IsProfile ψ ∧ mass ψ = n * mass α ∧ ∀ᶠ y in c.square.generic, ∀ᵐ v, 0 < J v →
      exc (val v (F.Γ (H.K β)) ⊓ val v (H.K A)) (val v (c.square.val y (F.K ψ))) ≤ n * (mass α / F.width) * ((mass β - mass χ) / H.width) := by
    induction n with
    | zero => exact ⟨0, .zero, by simp [mass], by simp [(excess_eq_zero₂ (α := Lin.Sub _ _)).2 le_top]⟩
    | succ n ih =>
      obtain ⟨ψ, pψ, mψ, ih⟩ := ih
      obtain ⟨u, z⟩ := exists_shift_disjoint t.1.1 pψ
      have pα := t.1.1.shift u; have pχ := wi.1.shift u
      have le : F.Γ (H.K β) ≤ H.K (Z.shift u χ) ⊔ F.K (Z.shift u α) := by
        simpa [Factor.symm d b, sup_comm] using lead d.symm 1 (t.1.shift u) .zero .zero
      refine ⟨_, pψ.sup pα, by simpa [z, mψ, add_mul, show mass (0 : Z → ℝ) = 0 by simp [mass]] using mass_sup_add_inf pψ pα, ?_⟩
      filter_upwards [ih, span_generic H a pχ (by simpa [← e]) j, F.val_K, H.val_K, c.square.val_const (F.const_Γ (H.K β)),
        c.square.eventually_dom (c.square.const_alg (F.const_Γ (H.K β)))] with y ih gen vF vH vD dD
      filter_upwards [ih, gen] with v ih gen q
      have le := (c.square.val y).mono dD (Class.sup _ (vH _ pχ).1 (vF _ pα).1) le
      have ih := ih q; have gen := (le_div_iff₀' H.width_pos).2 (gen q)
      rw [vD, PHom.map_sup _ (vH _ pχ).1 (vF _ pα).1] at le
      rw [F.K_sup pψ pα, PHom.map_inf _ (vF _ pψ).1 (vF _ pα).1]
      simp only [(vF _ pψ).2, (vF _ pα).2, (vH _ pχ).2] at le ih gen ⊢
      have r : 1 - rk (F.van (c.square.graph y (Z.shift u α))) = mass α / F.width := by
        have := F.rk_van (c.square.graph y (Z.shift u α)); rw [c.square.degree_graph y pα, mass_shift, max_eq_left (by linarith)] at this
        field_simp; linarith
      have o := Places.on_val v (F.on_van (c.square.graph y (Z.shift u α)))
      grw [Places.val_inf v (F.neutral_van _) (F.neutral_van _), excess_inf_le₂, ih, excess_inf_le_mul (On.indep (Places.on_val v (H.on_K A)) o d)
        (On.indep (Places.on_val v (H.on_van _)) o d) (((val v).mono le).trans (Places.val_sup v (H.neutral_van _) (F.neutral_van _)).le), Spec.rk_eq, r, gen]
      rw [mass_shift, show H.width - mass A = mass β by linarith]; push_cast; linarith
  obtain ⟨ψ, pψ, mψ, h⟩ := key ⌈F.width / mass α⌉₊
  obtain ⟨y, h⟩ := h.exists
  have z := F.K_inf_T_eq_bot pψ le_rfl (mψ ▸ (div_le_iff₀ p).1 (Nat.le_ceil _))
  rw [F.T_width, inf_top_eq] at z
  filter_upwards [h] with v h q
  refine le_trans (by simpa [z] using h q) (mul_le_mul_of_nonneg_right (a := _) (b := ⌈F.width / mass α⌉₊ * (mass α / F.width)) ?_ r0)
  grw [Nat.ceil_lt_add_one (by positivity)]; field_simp; linarith

theorem exc_val_eq_rk_of_mass_add_eq_width (d : Disjoint H.sites F.sites) (a : c.square.Fin A) (b : IsOpenProfile β) (p : 0 < mass β) (e : mass A + mass β = H.width) (v) :
    exc (val v (F.Γ (H.K β))) (val v (H.K A)) = rk (F.Γ (H.K β)) := by
  have gen : exc (F.Γ (H.K β)) (H.K A) = rk (F.Γ (H.K β)) := by
    have h := H.rk_Γ_K (F.K (Z.adj β)) a.profile le_rfl
    rw [H.T_width, inf_top_eq, ← Factor.symm d b, show H.width - mass A = comass (Z.adj β) by simp [← e], F.h0_K_comass b.adj] at h
    rw [excess_eq_rank_sub_rank_inf₂, (mul_eq_zero.1 h).resolve_left H.width_pos.ne', sub_zero]
  have clean {J} (j : c.Regular J) : ∀ᵐ v, 0 < J v → Clean (F.Γ (H.K β)) (H.K A) v := by
    have (n : ℕ) : ∀ᵐ v, 0 < J v → rk (val v (F.Γ (H.K β)) ⊓ val v (H.K A)) ≤ 2 * (1 / (n + 1) / H.width) := by
      obtain ⟨χ, wi, m, -⟩ := b.exists_within (Nat.one_div_pos_of_nat (n := n))
      have l := mass_mono wi.1 b.profile (wi.le b)
      obtain ⟨t, m, q⟩ := ((((continuous_mul_const (mass χ)).continuousWithinAt (s := .Iio 1) (x := 1)).eventually_const_lt
        (m.trans_eq (one_mul _).symm)).and (Ioo_mem_nhdsLT one_pos)).exists
      have e' : mass (t • χ) = t * mass χ := integral_const_mul ..
      filter_upwards [ae_rk_le d a b e (χ := t • χ) ⟨wi.1.smul q.1.le, wi.2.const_smul t, fun σ h =>
        (mul_le_of_le_one_left (wi.1.1 σ) q.2.le).trans_lt (wi.3 σ (tsupport_smul_subset_right (fun _ => t) χ h))⟩ (by nlinarith [q.1, q.2]) j] with v h z
      have := H.width_pos
      grw [h z]; gcongr; linarith
    filter_upwards [ae_all_iff.2 this] with v h q
    have := ge_of_tendsto' ((tendsto_one_div_add_atTop_nhds_zero_nat.div_const _).const_mul _) (h · q)
    rw [zero_div, mul_zero] at this
    exact le_trans (by rw [gen, excess_eq_rank_sub_rank_inf₂, Spec.rk_eq]; linarith) (excess_val_le_excessAt ..)
  have x : (c.Reg ⊓ Bdl) (F.Γ (H.K β)) := ⟨c.square.const_reg (F.const_Γ _), (F.neutral_Γ _).1⟩
  have z v : Clean (F.Γ (H.K β)) ⊥ v := .symm (.of_le bot_le)
  have h := excAt_of_excMod c (Y := H.K A) x ⟨H.reg_K A, H.bundle_kernel_of_finite a⟩ x (Class.bot _) one_pos one_pos (by simp [gen]) fun J j => by
    rw [excMod_of_clean j.nonneg (clean j), excMod_of_clean j.nonneg (.of_forall fun v _ => z v), gen, excess_bot₂]
  refine congrFun (Measure.eq_of_ae_eq (μ := volume) ?_ (Places.continuous_exc_val_val _ _) continuous_const) v
  filter_upwards [ae_excAt_zero (F.Γ (H.K β)) (H.K A)] with v e
  simpa [e, (z v).excessAtDepth_eq_of_clean] using h v 0

end QuaternionForms.Global.Export.Triangle
