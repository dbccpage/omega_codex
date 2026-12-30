import Gln.GaussianModel.RankTwo.Multipliers.Nagata.BallMass
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Nagata.ConditionCount
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Nagata.SchwarzLemma

namespace RankTwoForms.Nagata
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Varieties

variable {K L : Ground} {O : Origin₃ K} {B : Ball} {u : ℕ → ℕ} {F G X : ℕ → Sys (Fun K.k)} {s t e w ρ : ℝ} {m l : ℕ}

variable (h : O.Small B) (z : Centre K L) (top : Tendsto u 𝒩 atTop) (l0 : 0 < l)
include h top l0

theorem Counts.le_hull₃ {X P Λ} (c : Counts u w ρ X P) (x : (fam L u).Over X) (thin : l * O.degree B < w) (p : 0 ≤ Λ) : letI 𝓕 := fam L u
    min (𝓕.vol (𝓕.cls P + (l : ℝ) • 𝓕.cls fun n => (O.ham z B (u n)).sub)) Λ ≤ 𝓕.hull (X * fun n => (O.ham z B (l * u n)).sub) Λ + ρ := by
  have ti := (h.proper.hasTerms_sub z top).smul l
  have cont {f g : (fam L u).Cl → (fam L u).Cl} (a : Continuous f) (b : Continuous g) : Continuous fun η => (fam L u).dot (f η) (g η) := continuous_dot.comp (a.prodMk b)
  have closed : IsClosed {η | (fam L u).dot (fam L u).rulings η < w → min ((fam L u).vol ((fam L u).cls P + η)) Λ ≤ (fam L u).hull (X * fun n => (O.ham z B (l * u n)).sub) Λ + ρ} := by
    simp only [vol_eq_dot]
    exact isClosed_imp (isOpen_lt (cont continuous_const continuous_id) continuous_const)
      (isClosed_le (((cont (by fun_prop) (by fun_prop)).div_const 2).min continuous_const) continuous_const)
  refine closed.closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_) (by simpa [HasTerms.rulings.dot_eq top ti, Origin₃.rest, Origin₃.degree, h.divisor_fst, -map_smul, mul_add] using thin)
  have near : ∀ᶠ β in 𝓝 (O.rest z B), letI d := (l : ℝ) • O.rest z B - (l : ℝ) • β; Surf.dot (1, 0) d ^ 2 - Surf.dot d d < ε ^ 2 :=
    ContinuousAt.eventually_lt (Continuous.continuousAt (by fun_prop)) continuousAt_const (by simpa using pow_pos e 2)
  obtain ⟨δ, d, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 near
  obtain ⟨W, r, f, -, close, cover⟩ := h.proper.exists_covers z d
  have q := tendsto_quot top (tendsto_ratio top l) r
  refine ⟨(fam L u).cls fun n => W ^ (l * u n / r), fun d => ?_, lt_of_pow_lt_pow_left₀ 2 e.le ?_⟩
  · linarith [(abs_le.1 (c f q d p)).1, (Covers.mul_left (𝓕 := fam L u) (cover _ (tendsto_thick top l0)) x).hull_le
      (x.mul (h.proper.over_sub z (tendsto_thick top l0))) (x.mul (f.converges_pow top q).1.over) p]
  · have t := ti.sub (.pow top f q)
    rw [dist_eq_norm, length_sq, HasTerms.rulings.dot_eq top t, t.dot_eq top t, div_eq_mul_inv, mul_smul]
    exact near (mem_closedBall_iff_norm.2 close)

theorem eventually_colength_ball_le_weight {P} (x : (fam K u).Tame X) (r : (fam K u).Rational P) (c : Counts u w ρ (up z.toHom X) (up z.toHom P)) (thin : l * O.degree B < w) (ρ0 : 0 < ρ) :
    ∀ᶠ T : (fam K u).Pad in (fam K u).late .univ, ∀ (N A : ℕ → (Fun L.k).Sub Unit) (b : ∀ n, O.Copy z B (l * u n)), (∀ n, sys (N n) (A n) = up z.toHom (T.sys * X) n) →
      (∀ n, On (b n).sitesᶜ (N n) ∧ On (b n).sitesᶜ (A n)) → ∃ p : ℕ → ℝ, (∀ n, 0 ≤ p n) ∧
        Tendsto (fun n => ((b n).within (N n) (A n) ((b n).relations (N n) (A n) (p n))).share) 𝒩 (𝓝 0) ∧
        ∀ᶠ n in 𝒩, colength ((b n).sections (N n) (A n) (p n)) ≤ (O.weight B * l ^ 2 + 5 * ρ) * T.κ n := by
  obtain ⟨s, x⟩ := x
  have y := x.mul ((O.fixed_prod B.members).converges_pow top (tendsto_ratio top l)).1.normLe
  have ux := over_up z.toHom x.1.over
  have tv := hasTerms_whole₃ (O := O) (B := B) z top
  let v := (fam L u).vol ((fam L u).cls (up z.toHom P) + (l : ℝ) • (fam L u).cls fun n => (O.ham z B (u n)).whole)
  have v0 : 0 ≤ v := have n := Nef.add (𝓕 := fam L u) (.cls _) (.smul l.cast_nonneg (.cls _)); (volume_nonneg n).trans_eq (volume_eq_vol n)
  have hi : (fam K u).dim (X * fun n => O.prod B.members ^ (l * u n)) ≤ v + ρ := ciSup_le fun Λ => by
    have e : (fun n => (Fun.map z.emb).sysMap (O.prod B.members) ^ (l * u n)) = (fun n => (O.ham z B (u n)).whole) ^ l := by ext; simp [pow_mul']
    have := c (fixed_map z.toHom (O.fixed_prod B.members)) (tendsto_ratio top l) (by
      rw [e, cls_pow (rational_whole₃ z top), map_smul, HasTerms.rulings.dot_eq top tv]; simpa [Origin₃.degree] using thin) Λ.cast_nonneg
    rw [← hull_up z.toHom y.1.over Λ.cast_nonneg, map_mul, ← whole_eq₃ (u := (l * u ·))]
    simp only [Origin₃.whole_hamming₄]
    grw [sub_le_iff_le_add'.1 (abs_le.1 this).2, min_le_left, e, cls_pow (rational_whole₃ z top)]
  have mass : (fam L u).vol ((fam L u).cls (up z.toHom P) + (l : ℝ) • (fam L u).cls fun n => (O.ham z B (u n)).sub) = v - O.weight B * l ^ 2 := by
    obtain ⟨Y, y, a, b⟩ := exists_converges r
    have t := (HasTerms.up z.toHom y).add (tv.smul l)
    rw [((incl_up z.toHom b).cls_le (over_up _ y.1.over) (rational_up _ r)).antisymm ((incl_up z.toHom a).cls_le (over_up _ r.over) (rational_up _ y.1))] at t
    have te := hasTerms_divisor₃ h z top
    have o := t.dot top te
    simp only [← map_smul z.cl, ← map_add z.cl, (h.isGeneric z).orthogonal, tendsto_const_nhds_iff] at o
    have (ξ e : (fam L u).Cl) : (fam L u).vol (ξ - (l : ℝ) • e) = (fam L u).vol ξ - l * (fam L u).dot ξ e + l ^ 2 * (fam L u).dot e e / 2 := by
      simp only [vol_eq_dot, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, dot_comm e ξ]; ring
    refine (congrArg _ ?_).trans ((this _ _).trans (by rw [← o, te.dot_eq top te, h.dot_divisor]; ring))
    module
  have lo := c.le_hull₃ h z top l0 ux thin v0
  rw [mass, min_eq_left (sub_le_self _ (by have := h.weight_pos; positivity))] at lo
  have oi := h.proper.over_sub (k := u) z (tendsto_thick top l0)
  filter_upwards [y.upperLe.late ρ0, eventually_isPad_up z.toHom] with T late pad N A b eq off
  have o : (fam L u).Over fun n => sys (N n) (A n) := funext eq ▸ over_up _ (T.over.mul x.1.over)
  have few (j : ℕ) : ∀ᶠ n in 𝒩, (sys (N n) (A n) * (O.ham z B (l * u n)).whole).hull L.S.V.const (j * T.κ n) ≤ (v + 3 * ρ) * T.κ n := by
    refine (Stable.eventually_hull_le (over_up z.toHom (T.over.mul y.1.over)) T.κ_pos j.cast_nonneg (c := v + 3 * ρ) ?_).mono fun n h => by simpa [eq, up_apply, mul_assoc] using! h
    linarith [late j j.cast_nonneg, hullIn_up z.toHom (T.over.mul y.1.over) T.κ_pos j.cast_nonneg]
  obtain ⟨k, t, few⟩ := (slow_tendsto.and (slow_of_eventually (.of_forall few))).exists
  replace t := (tendsto_natCast_atTop_atTop (R := ℝ)).comp t
  have p0 (n) := mul_nonneg (k n).cast_nonneg (T.κ_pos n).le
  refine ⟨_, p0, squeeze_zero' (.of_forall fun _ => SubsystemClass.share_nonneg _) ?_ (t.const_div_atTop (v + 3 * ρ)), Origin₃.Copy.eventually_colength b h (tendsto_thick top l0) o off p0 T.κ_pos v0
    (((t.eventually_ge_atTop v).mono fun n l => mul_le_mul_of_nonneg_right l (T.κ_pos n).le).and few) ?_⟩
  · filter_upwards [o, few, t.eventually_gt_atTop 0] with n o few p
    exact (le_div_iff₀' p).2 (le_of_mul_le_mul_right ((mul_right_comm ..).trans_le (((b n).share_relations o (off n) (p0 n)).trans few)) (T.κ_pos n))
  · grw [funext eq, map_mul, mul_assoc, ← pad.hull_le (ux.mul oi) v0]
    linarith

end RankTwoForms.Nagata
