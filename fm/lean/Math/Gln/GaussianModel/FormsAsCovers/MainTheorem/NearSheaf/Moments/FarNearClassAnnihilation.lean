import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Moments.SecondMoment
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Cover.Existence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.FibreValues

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space NumberField Fibres Filter Topology Finset
open Real (exp)
open RamanujanBound.Statement (IsCuspForm HasSatake)
open FormsAsCovers.Near.Copy (whole)
open Grand (HasField Fld frank fdeg)
open Grand.Limit (Divisors units IsConvex)
open FormsAsCovers.Graph (Pair graph step IsGauss base)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Tests.Cusp (weight IsTame)
open GaussianFoundations.Ideles (Place DegOne pnorm)
open FormsAsCovers.Summit.Cover (Early)

variable {P : Type} [Divisors P] {n N : ℕ} (d : ℕ) [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [NeZero d] [IsGauss (Fld n)] {pr : P → Pair n}
  {bad s : Finset (Place (Fld n))} {𝔭 : Place (Fld n)} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {α : Place (Fld n) → Fin (frank n) → ℂ} {ψ ρ : ℝ → ℝ} {η r ℓ L t : ℝ}
  {V : P → ℝ} {p : P} {f : Lattices n N → ℝ} {Y : GaussianFoundations.Flow} {Fr : DegOne (Fld n) → Y} (G : Summit.Cover.Graphs (n := base n) Fr fun p => (pr p).det) {θ : Y → ℝ}
  (R : NestedBandPair (n := base n) (fun p => (pr p).det) bad)

set_option linter.unusedSectionVars false

theorem IsBefore.graph_eq (h : IsBefore pr s (L - ℓ) V) (two : 2 ≤ ℓ) (m : 𝔭 ∈ s) (v : 0 < V p) (q : 0 < leg pr 𝔭 p) (near : |t - -L| ≤ 1 / 4)
    (ne : graph (pr p).det t ≠ 0) : graph (pr p).det t = leg pr 𝔭 p := by
  have : leg pr 𝔭 p < exp (-t) * leg' pr 𝔭 p := lt_of_le_of_lt (by
    rw [← mul_assoc, ← Real.exp_add]; exact le_mul_of_one_le_left q.le (Real.one_le_exp (by linarith [le_of_abs_le near]))) (mul_lt_mul_of_pos_left (h 𝔭 m p v q) (Real.exp_pos _))
  exact ((graph_mass 𝔭 ne).resolve_right this.ne').trans (min_eq_left this.le)

theorem exists_band_le_mul_sum_leg (two : 2 ≤ ℓ) (cont : Continuous ψ) (near : ∀ t, ψ t ≠ 0 → |t| ≤ 1 / 4) : ∃ M > 0, ∀ ⦃s L V⦄, IsBefore pr s (L - ℓ) V →
    ∀ 𝔭 ∈ s, ∀ p, 0 < V p → 0 < leg pr 𝔭 p → Graph.band (pr p).det (ψ <| · + L) ≤ M * ∑ 𝔭 ∈ s, leg pr 𝔭 p := by
  obtain ⟨M, pos, le⟩ := ((isCompact_closedBall (0 : ℝ) (1 / 4)).image cont).isBounded.exists_pos_norm_le
  refine ⟨M, pos, fun s L V h 𝔭 m p v q => ?_⟩
  rw [sum_legs_eq m q]
  by_cases! z : ∀ t, graph (pr p).det t * ψ (t + L) = 0
  · exact ((tsum_congr z).trans tsum_zero).trans_le (by positivity)
  obtain ⟨t, ne⟩ := z
  rw [mul_ne_zero_iff] at ne
  have l t (ne : ψ (t + L) ≠ 0) : |t - -L| ≤ 1 / 4 := sub_neg_eq_add t L ▸ near _ ne
  rw [band_eq_graph_mul l ne.1 (l t ne.2), h.graph_eq two m v q (l t ne.2) ne.1, mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_abs_le (le _ ⟨_, mem_closedBall_zero_iff.2 (near _ ne.2), rfl⟩)) q.le

theorem eventually_blend (h : IsFamily pr) (early : Early (1 - ℓ) θ) (two : 2 ≤ ℓ) (small : η ≤ 1 / 30) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Θ, Early (1 - ℓ) Θ ∧ ∀ᶠ L in atTop,
    ∀ ⦃s V u⦄, OnBand pr η (V ⊔ 0) → (∀ 𝔭 ∈ s, 𝔭 ∉ bad) → (∀ 𝔭 (j : ℕ), |j * step 𝔭 - L| ≤ η + η → 𝔭 ∈ s) → IsBefore pr s (L - ℓ) V → u ∈ units P →
      (∀ p, Graph.IsFinite (pr p).det → G.order p (Y.shift (Y.real L) θ) = u p) → ∃ D, IsFarBandMeetingOverPrimes G s Θ L (η + η) V D ∧ (∀ p, D p ≤ 1 * ∑ 𝔭 ∈ s, leg pr 𝔭 p) ∧
        ∀ 𝔭 ∈ s, ∀ p t, 0 < V p → 0 < leg pr 𝔭 p → |t - -L| ≤ 1 / 4 → graph (pr p).det t ≠ 0 → blend (R.V L) (R.W L) (exp L • ε • u) p = ε * exp L / 2 * R.ψ (t + L) * D p := by
  obtain ⟨k, hk, ek⟩ : ∃ k > 0, fdeg n * exp 1 = k := ⟨_, mul_pos (Nat.cast_pos.2 Module.finrank_pos) (Real.exp_pos 1), rfl⟩
  let β x := exp (x + 1) * R.β (-x)
  have smooth : ContDiff ℝ (⊤ : ℕ∞) β := by have := R.smooth.2; fun_prop
  have zero x (l : 1 ≤ |x|) : β x = 0 := mul_eq_zero_of_right _ (not_imp_comm.1 R.wide (by rw [abs_neg]; linarith))
  have wide t (ne : R.β t ≠ 0) : |t| ≤ 1 / 4 := by linarith [R.wide ne]
  obtain ⟨M, hM, le⟩ := exists_band_le_mul_sum_leg (pr := pr) two R.smooth.2.continuous wide
  filter_upwards [self_mem_nhdsWithin, (tendsto_inv_nhdsGT_zero.atTop_div_const hk).eventually (isFarBand_truncated_theta G early two)] with ε (hε : 0 < ε) clipped
  refine ⟨_, early_add early ((early_plain Y smooth.continuous zero).mono (by linarith)) (ε⁻¹ / k), ?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually_ge_atTop (2 * M / ε)] with L large s V u band out all before unit order
  have legs : 0 ≤ ∑ 𝔭 ∈ s, leg pr 𝔭 := sum_nonneg fun _ _ => leg_nonneg
  obtain ⟨W, div, pos, below, same⟩ : ∃ W ∈ (whole P).Div, 0 ≤ W ∧ (∀ p, W p ≤ M * ∑ 𝔭 ∈ s, leg pr 𝔭 p) ∧ ∀ 𝔭 ∈ s, ∀ p, 0 < V p → 0 < leg pr 𝔭 p → W p = R.W L p :=
    ⟨R.W L ⊓ M • ∑ 𝔭 ∈ s, leg pr 𝔭, inf_div (R.div L).2 (Submodule.smul_mem _ _ (sum_mem fun 𝔭 _ => (isInside_leg h 𝔭).div)),
      le_inf ((R.le L).1.trans (R.le L).2) (smul_nonneg hM.le legs), by simp, fun 𝔭 m p v q => min_eq_left <| by
        simpa only [(R.eq L (out 𝔭 m) q (finite_of_special (before.special_pos m v q))).2, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] using le before 𝔭 m p v q⟩
  have eq {𝔭} (m : 𝔭 ∈ s) {p} v q := R.eq L (p := p) (out 𝔭 m) q (finite_of_special (before.special_pos m v q))
  have plain : IsFarBandMeetingOverPrimes G s (β ∘ Y.pos) L (η + η) V ((k / exp L) • W) := isFarBandMeetingOverPrimes_plain G h smooth zero (Submodule.smul_mem _ _ div) (smul_nonneg (by positivity) pos)
    ⟨k / exp L * M, by positivity, fun p _ => by grw [mul_assoc, ← below]; rfl⟩ all fun 𝔭 m p v q => by
      rw [Pi.smul_apply, same 𝔭 m p v q, (eq m v q).2, smul_eq_mul, Graph.band, ← tsum_mul_left]
      refine tsum_congr fun t => ?_
      simp only [β, ← ek, show -(-t - L) = t + L by ring, Real.exp_add, Real.exp_sub, Real.exp_neg]; field_simp
  have scale : clip W (exp L • ε • u) = (ε * exp L) • ((u + (ε⁻¹ / k) • (k / exp L) • W) ⊓ (2 * (ε⁻¹ / k)) • (k / exp L) • W ⊔ 0) := funext fun p => by
    simp only [clip, Pi.smul_apply, Pi.sup_apply, Pi.inf_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul]
    rw [mul_max_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity), mul_zero]
    congr 2 <;> field_simp
  refine ⟨_, clipped band le_sup_left before smooth.continuous (fun x => mul_nonneg (Real.exp_pos _).le (R.nonneg.2 (-x))) zero (fun x l => ?_) plain unit order,
    fun p => le_of_mul_le_mul_left ((congrFun scale p).ge.trans ((clip_le_two_smul pos p).trans ?_)) (by positivity), fun 𝔭 m p t v q near ne => ?_⟩
  · simp only [β, R.one (t := -x) (by rw [abs_neg]; linarith), mul_one]; exact Real.one_le_exp (by linarith [neg_le_of_abs_le l])
  · have : 0 ≤ ∑ 𝔭 ∈ s, leg pr 𝔭 p := sum_nonneg fun _ _ => leg_nonneg p
    grw [Pi.smul_apply, smul_eq_mul, below, ← large]; exact le_of_eq (by field_simp)
  have narrow t (ne : R.ψ t ≠ 0) : |t| ≤ 1 / 10 := by linarith [R.narrow ne, R.small]
  have e : clip (R.W L) (exp L • ε • u) p = clip W (exp L • ε • u) p := by simp only [clip, Pi.smul_apply, Pi.sup_apply, Pi.inf_apply, Pi.add_apply, same 𝔭 m p v q]
  rw [blend, Pi.div_apply, Pi.mul_apply, e, scale, Pi.smul_apply, Pi.smul_apply, (eq m v q).1, (eq m v q).2, smul_eq_mul, smul_eq_mul,
    band_eq_graph_mul (fun t z => by rw [sub_neg_eq_add]; linarith [narrow _ z]) ne near, band_eq_graph_mul (fun t z => sub_neg_eq_add t L ▸ wide _ z) ne near]
  obtain z | z := eq_or_ne (R.ψ (t + L)) 0
  · simp only [z, mul_zero, zero_mul, zero_div]
  · rw [R.one (narrow _ z)]; field_simp

theorem limit_test {Z U : P → ℝ} {ζ Φ Ψ m} (h : Computes d U Z ζ Φ) (valid : ζ.IsValid m) (a : IsLocal Z d Φ) (b : IsLocal Z d Ψ) (z : Z ∈ (whole P).Div) (div : U ∈ (whole P).Div)
    (pos : 0 ≤ U) : ∀ᶠ T in theories P d, ∀ ⦃c χ t⦄, T.IsTest (T.LiesOn Z) c χ → IsLimit U ζ T χ t →
      (∃ c, T.IsTest (T.LiesOn Z) c t) ∧ T.Additive (T.LiesOn Z) (Ψ T (Φ T χ)) ∧ ∀ M, T.LiesOn Z M → Ψ T t M = T.op (.X U) (Ψ T (Φ T χ)) M := by
  filter_upwards [h.limit valid a isLocal_id z div pos le_sup_left, a.bound, b.bound, b.congr z, (b.comp a z).act] with T limit ⟨_, x⟩ ⟨_, y⟩ congr act c χ t k near
  replace limit := limit k (fun _ _ => rfl) near
  have test := x ((thick_liesOn Z).exists_op k (.X U)).choose_spec
  exact ⟨⟨_, isTest_congr test limit⟩, (y (x k)).1, fun M m => (congr (isTest_congr test limit) test (fun M m _ => limit M m) M m m).trans (act k _ M m)⟩

set_option maxHeartbeats 600000 in
theorem first_moment (h : IsFamily pr) (early : Early (1 - ℓ) θ) (two : 2 ≤ ℓ) (three : 3 ≤ frank n) (tame : IsTame N φ) (cusp : IsCuspForm φ)
    (good : ∀ 𝔭 ∉ bad, ↑N ∉ 𝔭.asIdeal ∧ HasSatake 𝔭 φ (α 𝔭) ∧ ∀ i, ‖α 𝔭 i‖ = 1) (pos : ∀ v, Y.pos (Fr v) = Real.log (pnorm v.1))
    (re : Close.Spreads Fr (fun v => (∑ i, α v i).re) 0) (im : Close.Spreads Fr (fun v => (∑ i, α v i).im) 0) (w : IsCentral f) (a : ℂ)
    (bell : IsBell η ψ) {ψ'} (bell' : IsBell η ψ') (cut : IsBell (2 * η) ρ) (small : η ≤ 1 / 30) (narrow : R.η ≤ η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ H, IsConvex H ∧ ∀ K ≥ (1 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ L in atTop, Avoids bad (2 * η) L → ∀ ⦃V₀ V B U u ζ ξ⦄,
      IsStrip pr bad ψ 0 V₀ → IsInner pr V₀ V → IsConvex (-V) → (∀ 𝔭 (j : ℕ), |j * step 𝔭 - L| ≤ 2 * η → IsBefore pr {𝔭} (L - ℓ) V) →
      IsStrip pr bad ψ' (-L) B → R.V L ≤ B ⊔ 0 → u ∈ units P → (∀ p, Graph.IsFinite (pr p).det → G.order p (Y.shift (Y.real L) θ) = u p) →
      U ∈ (whole P).Div → 0 ≤ U → Extends pr U ζ f 0 → Extends pr B ξ (weightOf N (a • φ) (cutoffAt n ρ L)) (-L) →
        ∀ᶠ T in theories P d, K • T.H - H ∈ T.Nef → ∀ x ∈ Set.Ioc (0 : ℝ) 1, T.Dom x (fastPencil pr) → ∀ y > 0, T.Dom y U →
          ∀ ⦃χ t M⦄, T.IsTest (fun _ => True) 1 χ → (∀ Z, HasParts T Z χ) → IsLimit U ζ T χ t → T.LiesOn V M → ∃ v, |v| ≤ δ * exp L * x * y * T.mass M ∧
            Tendsto (fun j => T.op (ξ.poly (blend (R.V L) (R.W L) (exp L • ε • u)) j) t M) atTop (𝓝 v) := by
  have rank : 2 ≤ frank n := by omega
  obtain ⟨C, hC, le⟩ := exists_band_le_mul_sum_leg (pr := pr) two R.smooth.1.continuous fun t ne => by linarith [R.narrow ne]
  obtain ⟨e, price⟩ := price_exists_degreeNormBound_eq_pow (Cox.const d 0)
  filter_upwards [self_mem_nhdsWithin, eventually_blend G R h early two small] with ε (hε : 0 < ε) ⟨Θ, early, dominatedTests⟩
  obtain ⟨H, convex, bound⟩ := cover_nodes d G early h rank tame cusp good pos re im w.1 w.2 (r := η)
    (FormsAsCovers.Near.Cross.lipschitz_turn ((R.smooth.1.mul cut.smooth).of_le (m := 1) (by simp)).locallyLipschitz a) (by linarith)
    fun t ne => (R.narrow (left_ne_zero_of_mul (Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul ne)))).trans narrow
  refine ⟨H, convex, fun K one δ hδ => ?_⟩
  filter_upwards [bound K one (2 * δ / ε / (2 * 1) ^ e) (by positivity), dominatedTests, eventually_gt_atTop 1]
    with L bound dominatedTests long avoids V₀ V B U u ζ ξ strip inner concave before far sub unit order dU nU first second
  obtain ⟨s, j, period, all⟩ := exists_window n (r := η + η) (L := L) (by linarith)
  simp only [← two_mul] at period
  have out 𝔭 (m : 𝔭 ∈ s) : 𝔭 ∉ bad := fun k => (avoids 𝔭 k _).not_ge (abs_sub_comm L _ ▸ period 𝔭 m)
  replace before : IsBefore pr s (L - ℓ) V := fun 𝔭 m => before 𝔭 _ (period 𝔭 m) 𝔭 (mem_singleton_self _)
  have band := inner.posPart.onBand le_sup_right strip bell (by linarith)
  obtain ⟨E, flat, under, eq⟩ := dominatedTests band out all before unit order
  have div := blend_div (R.div L).1 (R.div L).2 ((units P).smul_mem (exp L) ((units P).smul_mem ε unit)) (R.le L).1 (R.le L).2
  have nonneg := blend_nonneg (u := exp L • ε • u) (R.le L).1 ((R.le L).1.trans (R.le L).2)
  have top := blend_le (u := exp L • ε • u) (R.le L).1 ((R.le L).1.trans (R.le L).2)
  generalize blend (R.V L) (R.W L) (exp L • ε • u) = D at eq div nonneg top ⊢
  obtain ⟨c, meet⟩ := (inner.posPart.meet le_sup_right strip bell (by linarith) h far bell' (by linarith) long div nonneg one_pos
    (fun p q => (one_mul (B p)).symm ▸ (le_max_iff.1 (top.trans sub p)).resolve_right q.not_ge) all).exists
  have below p (v : 0 < V p) : D p ≤ C * ∑ 𝔭 ∈ s, leg pr 𝔭 p := by
    by_cases! k : ∃ 𝔭 ∈ s, 0 < leg pr 𝔭 p
    · obtain ⟨𝔭, m, q⟩ := k
      exact (top p).trans ((R.eq L (out 𝔭 m) q (finite_of_special (before.special_pos m v q))).1.trans_le (le before 𝔭 m p v q))
    have := meet.le p
    rw [Pi.smul_apply, Finset.sum_apply, sum_eq_zero (f := (special pr · p)) fun 𝔭 m => le_antisymm (min_le_of_left_le (k 𝔭 m)) (special_nonneg p), smul_zero] at this
    exact ((min_le_iff.1 this).resolve_left (lt_max_of_lt_left v).not_ge).trans (mul_nonneg hC.le (sum_nonneg fun _ _ => leg_nonneg p))
  rw [weightOf_far] at second
  have sp 𝔭 (m : 𝔭 ∈ s) := isSpecial h rank (good 𝔭 (out 𝔭 m)).1
  have valid {W ζ F σ} (e : Extends (N := N) pr W ζ F σ) := (e.exists_sum (isNode_special h (Classical.arbitrary _))).1
  have short {a γ} (lip : LocallyLipschitz γ) (l : ∀ t, γ t ≠ 0 → ρ t ≠ 0) : IsShort (weight N φ (farCutoff n a γ L)) (-L) :=
    isShort_weight tame (lipschitz_far lip) fun t ne => by rw [sub_neg_eq_add]; linarith [cut.near (l _ (farCutoff_ne ne))]
  have g := short (a := a) cut.lipschitz fun _ => id
  have g' := short (a := (ε * exp L / 2 : ℝ) * a) ((R.smooth.1.mul cut.smooth).of_le (m := 1) (by simp)).locallyLipschitz fun _ => right_ne_zero_of_mul
  replace bound := bound (ε * exp L / 2 * exp (-((frank n - 1) / 2 * L))) (by positivity) band bell.radius le_sup_left concave (disjoint_left.2 out) flat
  generalize eγ : farCutoff n ((ε * exp L / 2 : ℝ) * a) (fun x => R.ψ x * ρ x) L = γ at g'
  rw [show (fun t => (ε * exp L / 2 * exp (-((frank n - 1) / 2 * L)) : ℝ) * (a * (R.ψ (t + L) * ρ (t + L) : ℝ))) = γ from
    eγ ▸ funext fun t => by rw [farCutoff, Complex.ofReal_mul _ (exp _)]; ring] at bound
  have move : (fun t => ε * exp L / 2 * R.ψ (t + L)) ∘ spot * weight N φ (farCutoff n a ρ L) = weight (n := n) N φ γ := eγ ▸ funext fun z =>
    (Complex.re_ofReal_mul ..).symm.trans (congrArg _ (by simp only [farCutoff, Function.comp_apply]; push_cast; ring))
  have part := isPart_inf h div nonneg hC.le
  have part' := isPart_inf h flat.div flat.nonneg zero_le_one
  have profile 𝔭 (m : 𝔭 ∈ s) := res_profile (d := d) (ψ := fun t => ε * exp L / 2 * R.ψ (t + L)) h three (good 𝔭 (out 𝔭 m)).1 g
    (by have := R.smooth.1.of_le (m := 1) (by simp); fun_prop) inner.div (part 𝔭).1 (part 𝔭).2 (part 𝔭).3 (band.below 𝔭) (part' 𝔭) fun p t v q l ne => by
      rw [inf_leg (below p v) m q, inf_leg (under p) m q, before.graph_eq two m v q l ne]
      exact ⟨eq 𝔭 m p t v q l ne, by simpa only [sum_legs_eq m q, one_mul] using under p⟩
  rw [move] at profile
  filter_upwards [bound, eventually_true, eventually_theories_of_rich (exists_glues h s), eventually_theories_of_rich (degree_eq (valid second) div nonneg),
    meet.tendsto (valid second) (fun 𝔭 m => computes three second (sp 𝔭 m) g) (top.trans sub), s.eventually_all.2 profile,
    s.eventually_all.2 fun 𝔭 m => limit_test d (computes three first (sp 𝔭 m) w.isShort) (valid first) ((sp 𝔭 m).isLocal w.isShort) ((sp 𝔭 m).isLocal g') (sp 𝔭 m).1.div dU nU,
    s.eventually_all.2 fun 𝔭 m => ((sp 𝔭 m).isLocal g).bound, eventually_theories_of_rich (band.res_glued h inner.div le_sup_left div nonneg hC.le below),
    eventually_theories_of_rich (band.res_glued h inner.div le_sup_left flat.div flat.nonneg zero_le_one fun p _ => under p), eventually_theories_of_rich (eventually_div flat.div),
    s.eventually_all.2 fun 𝔭 _ => eventually_theories_of_rich (((band.isLeg h (G.areFibres 𝔭)).mono inner.div le_sup_left).meetOn.and (eventually_div (part' 𝔭).div))]
    with T bound real glue degree lim profile limit tests glued glued' dE meets nef x hx fast y hy dom χ t M k parts near on
  replace limit 𝔭 m := limit 𝔭 m (k.mono fun _ _ => trivial) near
  obtain ⟨v, gv⟩ := glue _ fun 𝔭 m => ((tests 𝔭 m).choose_spec (limit 𝔭 m).1.choose_spec).1
  obtain ⟨z, gz⟩ := glue (profileNearTestProduct pr φ f · γ T χ) fun 𝔭 m => (limit 𝔭 m).2.1
  refine ⟨_, ?_, (lim (near.1.mono (by simp)) (limit · · |>.1) gv M (on.mono fun _ _ => le_max_left ..)).congr (degree thick_top near.1 trivial)⟩
  have lies {𝔭} m X (a : T.LiesOn V X) (b : T.LiesOn _ X) := (meets 𝔭 m).1 X a (b.of_isBelow (part' 𝔭).below)
  have test : T.IsTest (T.LiesOn V) _ (T.res E z) := ⟨fun _ _ _ e p q r => by
    rw [glued' gz p, glued' gz q, glued' gz r, ← sum_add_distrib]
    exact sum_congr rfl fun 𝔭 m => (thick_liesOn V).additive_res ⟨(meets 𝔭 m).2, (part' 𝔭).2⟩ ((limit 𝔭 m).2.1.mono fun X a => lies m X a.1 a.2) e p q r,
    by have := hx.1; positivity, fun on => bound nef x hx fast k parts gz on⟩
  rw [glued gv on, sum_congr rfl fun 𝔭 m => (profile 𝔭 m (limit 𝔭 m).1.choose_spec on).trans
      ((thick_liesOn V).res_congr ⟨(meets 𝔭 m).2, (part' 𝔭).2⟩ (fun X a b => (limit 𝔭 m).2.2 X (lies m X a b)) on),
    ← glued' (u := T.op (.X U) z) ⟨(thick_liesOn _).additive_op gz.1 _, fun m => (thick_liesOn _).op_congr (fun _ => gz.eq m) _⟩ on, res_op ⟨dE, flat.nonneg⟩]
  have := ((thick_liesOn V).isTest_smul test le_rfl (inv_mul_cancel₀ hy.ne' ▸ dom.smul (abs_of_pos (inv_pos.2 hy)).le) y).le on
  rw [smul_inv_smul₀ hy.ne', abs_of_pos hy, price T (by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := real; rfl), Real.exp_neg] at this
  exact this.trans_eq (by field_simp)

end FormsAsCovers.Summit.Near
