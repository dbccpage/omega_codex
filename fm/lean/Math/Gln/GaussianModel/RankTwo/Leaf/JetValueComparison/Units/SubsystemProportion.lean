import Gln.GaussianModel.RankTwo.Leaf.JetValueComparison.OrderHeightBoundShort
import Gln.GaussianModel.RankTwo.Leaf.Heights.GeneralConstants
import Gln.GaussianModel.MaassForms.RichFields.CompleteLattice

noncomputable section
namespace RankTwoForms.Leaf.JetValueComparison
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset ValuedField MeasureTheory

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {H : Heights 𝓕}
  {V : Place 𝓕 K} (O : Origin V) {A : Pt → F.Sub ι} {U Y : F.Sub ι} {o o' : ℝ} {θ : Angle} {ψ : Angle → ℝ}

def share (A : Pt → F.Sub ι) (Y : F.Sub ι) : ℝ := (rank fun z => Y ⊔ A z) - rank A

theorem tendsto_share (f : 𝓕.Fn A) (Y) : Tendsto (fun z => exc Y (A z)) generic (𝓝 (share A Y)) := (Functions.Fn.const Y).tendsto_excess₂ f

theorem exists_generating [Complete F] [IsRich F] (f : 𝓕.Fn A) : ∃ C, rk C ≤ 2 * target A ∧ (rank fun z => C ⊔ A z) = Nat.card ι := by
  let t (C) := target fun z => C ⊔ A z
  have g (C) := (Functions.Fn.const C).sup f
  have pos (C) : 0 ≤ t C := sub_nonneg.2 (g C).rank_le_card
  have this (C : F.Sub ι) : ∃ D, C ≤ D ∧ rk D ≤ rk C + t C ∧ t D ≤ t C / 2 := by
    obtain e | p := (pos C).eq_or_lt
    · exact ⟨C, by simp [← e]⟩
    obtain ⟨D, r, h⟩ := (g C).exists_compl (half_pos p)
    have := le_of_tendsto (((g C).tendsto.const_add (rk D)).sub (g (D ⊔ C)).tendsto)
      (h.mono fun z h => le_of_eq_of_le (by rw [sup_assoc]; linarith [rk_sup_add_inf D (C ⊔ A z)]) h)
    refine ⟨D ⊔ C, le_sup_right, ?_, ?_⟩ <;> simp only [t, target] at this ⊢ <;> linarith [rk_sup_add_inf D C, rk_nonneg (D ⊓ C)]
  choose D l r h using this
  have m : Monotone (D^[·] ⊥) := monotone_nat_of_le_succ fun n => by simp only [Function.iterate_succ_apply', l]
  have b (n) : rk (D^[n] ⊥) + 2 * t (D^[n] ⊥) ≤ 2 * target A ∧ t (D^[n] ⊥) ≤ 2⁻¹ ^ n * target A := by
    induction n with
    | zero => simp [t]
    | succ n ih => rw [Function.iterate_succ_apply', pow_succ]; constructor <;> linarith [r (D^[n] ⊥), h (D^[n] ⊥)]
  refine ⟨⨆ n, D^[n] ⊥, le_of_tendsto' ((continuous_rk.tendsto _).comp (tendsto_iSup_of_monotone m)) fun n => ?_, (g _).rank_le_card.antisymm (sub_nonpos.1 ?_)⟩
  · exact le_trans (by simpa using pos _) (b n).1
  refine ge_of_tendsto' (by simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) two_inv_lt_one).mul_const (target A)) fun n => ?_
  exact le_trans (sub_le_sub le_rfl ((g _).rank_mono (g _) fun _ => sup_le_sup_right (le_iSup (D^[·] ⊥) n) _)) (b n).2

theorem short_mono_order (l : o ≤ o') : O.short A Y o θ ≤ O.short A Y o' θ := (grows O A Y o θ).le (grows ..) (.of_forall fun _ _ _ _ => by dsimp; gcongr)

theorem continuous_short_along (f : 𝓕.Fn A) (c : Continuous ψ) (p : ∀ θ, 0 ≤ ψ θ) (Y) : Continuous fun θ => O.short A Y (ψ θ) θ :=
  continuous_iff_continuousAt.2 fun θ => by
  refine ((continuous_short O f (p θ) Y).tendsto θ).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun φ => ?_) (by simpa using (tendsto_iff_dist_tendsto_zero.1 (c.tendsto θ)).mul_const (Nat.card ι : ℝ)))
  have h {a b} (l : a ≤ b) : dist (O.short A Y b φ) (O.short A Y a φ) ≤ dist b a * Nat.card ι := by
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 l), abs_of_nonneg (sub_nonneg.2 (short_mono_order O l))]; exact sub_le_iff_le_add'.2 (short_le_short O l)
  obtain l | l := le_total (ψ θ) (ψ φ) <;> simpa only [dist_comm] using h l

theorem short_le_share (f : 𝓕.Fn A) (p : 0 < o) (l : o ≤ o') : O.short A Y o' θ ≤ O.short A Y o θ + (o' - o) * share A Y :=
  (grows O A Y o' θ).le ((grows ..).add (.of_tendsto (((tendsto_share f Y).comp (tendsto_point O θ)).const_mul _))) <| .of_forall fun z t q _ => by
    have := p.trans_le l
    have h := mul_sub_test_le (f := .fst + .snd) (X := (V.emb Y).prod (V.emb (A z))) (mul_le_mul_of_nonneg_right l q.le)
    simp only [sup_comm (ball _), Function.comp]
    rw [← mul_excMod .., ← mul_excMod .., excMod_eq_test .., excMod_eq_test .., ← V.emb.excess_hom_eq, exc, Lin.Sub.sup_eq_map]; linarith

theorem le_mean_short_pair (j : V.Jensen H) (f : 𝓕.Fn A) (p : 0 < o) (p' : 0 < o') (Y)
    (u : ∀ t > 0, ∀ z, V.abs z.2 = V.radius t → lat (V.emb U) ≤ ball (o * t) ⊔ sub (V.emb (A z))) :
    o * share A U + o' * share A Y ≤ H.ht A + mean (O.short A Y (o' + o)) := by
  refine le_of_forall_sub_le fun η e => ge_of_tendsto ((tendsto_integral O f (add_pos p' p).le Y).const_add _) (O.le ?_)
  have tight {c} (q : 0 < c) (Y) := (tendsto_natCast_atTop_atTop.const_mul_atTop q).eventually (V.tight_length f (O.over 0) Y (div_pos e (add_pos p p')))
  filter_upwards [tight p U, tight p' Y, eventually_gt_atTop 0] with t a b q
  have q : (0 : ℝ) < t := mod_cast q
  have k := jensen_levels O j f (ball ((o' + o) * t)) (lat (V.emb Y) ⊔ twist (o' * t) (lat (V.emb U)) ⊔ ball ((o' + o) * t)) t
  have e (P θ) : V.exponent A P (ball ((o' + o) * t)) (lat (V.emb Y) ⊔ twist (o' * t) (lat (V.emb U)) ⊔ ball ((o' + o) * t)) θ =
      V.length A P (lat (V.emb Y) ⊔ twist (o' * t) (lat (V.emb U))) (ball ((o' + o) * t)) θ := by
    simp only [V.exponent_of_le A P le_sup_right, Place.length]; congr! 2; exact len_sup_of_le le_sup_left
  have high (θ) : V.length A (O.point t) (lat (V.emb Y) ⊔ twist (o' * t) (lat (V.emb U))) (ball ((o' + o) * t)) θ =
      V.length A (O.point t) (lat (V.emb Y)) (ball ((o' + o) * t)) θ :=
    ultrafilterLimitMean_congr <| (Tendsto.eventually (O.over t) (V.eventually_abs_eq 0 t)).mono fun z h =>
      len_sup_of_le (((twist _).mono (u t q (z + (θ, 0)) (by simpa using h))).trans (by simp [add_mul]))
  have low (θ) := (add_le_add (b θ) (a θ)).trans <| le_of_tendsto_of_tendsto' ((V.tendsto_length ..).add (V.tendsto_length ..))
    (V.tendsto_length A (O.point 0) (lat (V.emb Y) ⊔ twist (o' * t) (lat (V.emb U))) (ball ((o' + o) * t)) θ) fun z => by
      rw [len_sup_eq .., ← len_twist (o' * t) (lat (V.emb U)) (ball _ ⊔ _)]
      refine add_le_add (len_mono_right _ (sup_le (le_sup_of_le_left (by simp [twist_lat])) ?_)) (by simp [add_mul])
      gcongr; linarith
  have := integral_mono (integrable_const _) (integrable (V.continuous_length f (O.over 0).generic _ _)) low
  simp only [e, high] at k
  simp only [integral_const, probReal_univ, one_smul] at this
  refine le_of_mul_le_mul_right ((le_of_eq_of_le ?_ (this.trans k)).trans_eq (by field_simp)) q
  unfold share; field_simp; ring

theorem mul_share_le (j : V.Jensen H) (f : 𝓕.Fn A) (p : 0 < o) (c : Continuous ψ) (q : ∀ θ, 0 < ψ θ) (Y)
    (u : ∀ t > 0, ∀ z, V.abs z.2 = V.radius t → lat (V.emb U) ≤ ball (o * t) ⊔ sub (V.emb (A z))) :
    ((∫ θ, ψ θ) - o) * share A Y ≤ H.ht A - o * share A U + ∫ θ, O.short A Y (ψ θ) θ := by
  obtain ⟨m, b⟩ := (isCompact_range c).bddAbove
  have p' := (q 0).trans_le (b ⟨_, rfl⟩)
  have h := le_mean_short_pair O j f p p' Y u
  have c₁ := continuous_short O f (add_pos p' p).le Y
  have c₂ := continuous_short_along O f c (fun θ => (q θ).le) Y
  have k := integral_mono (integrable c₁) (integrable (c₂.add (by fun_prop))) fun θ =>
    short_le_share O (θ := θ) f (q θ) (le_add_of_le_of_nonneg (b ⟨_, rfl⟩) p.le)
  rw [← mean_eq c₁, Pi.add_def, integral_add (integrable c₂) integrable, integral_mul_const, integral_sub integrable integrable] at k
  simp at k; linarith

end RankTwoForms.Leaf.JetValueComparison
