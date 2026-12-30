import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Lines.WindowFilling.SmallRowDegree
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Lines.WindowFilling.ConstantOnRows
import Gln.GaussianModel.RankTwo.Points.RandomPoints.FixedRatioExcess
import Gln.GaussianModel.RankTwo.Points.Line.BlockRank
import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.Main

noncomputable section
namespace RankTwoForms.Congruence.Fibre.Lines
open GaussianFoundations GaussianFoundations.Galois Maass Planes ValuedField Filter Finset Points Points.Blocks
variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}

theorem Thin.excMod_pow (F : Far W) (Y : Rules W) (m) (j : ℕ) {θ : ℝ} (p : 0 < θ) (z z') :
    excMod θ ((plainMember F Y m ^ j).kernel z) ((plainMember F Y m ^ j).kernel z') ≤ j * distMod θ (F.value Y z m) (F.value Y z' m) := by
  obtain ⟨g, c, o⟩ := exists_copies (Fin j) Set.countable_empty Y.countable Set.countable_empty (by simp)
  have av : Avoids g _ _ := ⟨c.pairwise, o⟩
  have o z : On Y.sites (F.value Y z m) := F.on_member ..
  have : HasLim fun z => powKer g (F.value Y z m) := by unfold powKer; infer_instance
  obtain ⟨f, -, e⟩ := Samp.exists_perm ⊤ fun z => powKer g (F.value Y z m)
  rw [← av.sampledSystem_top_pow o, card_fin] at e
  simp only [plainMember, e, excMod_perm, top_inf_eq]; grw [Congruence.Rows.Block.excMod_powKer av (o z) (o z') p, card_fin, excMod_le_distMod _ _ p.le]

theorem typical_fills (R : S.Realises Y) : ∀ᶠ F : Points.Far W in typicalFar W, ∀ [F.Principal] [Countable F.I] f (r m : ℕ) (η C : ℝ), 0 < r → 0 < m → 0 < η →
    ∀ᶠ s : ℝ × ℝ in Grid.smallSkew, ∀ j : ℕ, r ≤ j * s.1 → j * s.1 ≤ C → Fills F ((F.sample R f).plain (.replicate j (skew s.1 s.2).mirror)) (1 / 2 ^ j) r m η := by
  filter_upwards [Blocks.typical_fills R.unitDegree (limitEx_rate Y) (Grid.levels W) true, Thin.typical_deep Y] with F column deep _ _ f r m η C pr pm q
  wlog small : η ≤ 1 generalizing η
  · filter_upwards [this 1 one_pos le_rfl] with s _ j _ _ B _ _
    refine .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun M _ => .of_forall fun _ => ?_
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans (mul_nonneg M.cast_nonneg (Weight.nonneg _ fun _ => exc_nonneg ..))
  have one : (1 : ℝ) ≤ r := mod_cast pr
  obtain c | c := le_or_gt C 0; exact .of_forall fun _ _ _ _ => by linarith
  obtain ⟨η, p, rfl⟩ : ∃ x > 0, η = 21 * x := ⟨η / 21, by positivity, by ring⟩
  obtain ⟨J, h⟩ := eventually_atTop.1 (column (η / C) (by positivity))
  replace h j l := (h j l).mono fun _ h δ d l => h δ d l 0
  simp only [Member.turn_zero] at h
  obtain ⟨ε, e, few⟩ := exists_pos_mul_lt one_pos (J : ℝ)
  filter_upwards [Grid.eventually_smallSkew (fun j => h _ (le_max_left J j)) C, Grid.smallSkew_mem e, deep (3 * (C / η)) (by positivity)
    (fun δ => η / 4 ^ (C / δ)) fun δ d => ⟨by positivity, by fun_prop (disch := positivity)⟩,
    eventually_bind.2 (.of_forall fun _ => (eventually_ge_atTop (C / η)).prod_inr _)] with ⟨δ, ρ⟩ h ⟨d, lt⟩ deep (late : _ ≤ ρ) j low high
  dsimp only at h d lt deep low high ⊢
  have pos := (div_pos c p).trans_le late
  replace h := h j high; rw [max_eq_right (Nat.cast_le.1 (le_of_mul_le_mul_right (by grw [← low, ← one, lt, few]) d))] at h
  have row := F.algebraic_plain F.typicalPt R f (.replicate j (skew δ ρ).mirror)
  rw [show (F.sample R f).plain (.replicate j (skew δ ρ).mirror) = plainMember F Y.toRules (skew δ ρ).mirror ^ j by
    rw [Sample.plain, Multiset.map_replicate, Multiset.prod_replicate]; rfl] at row ⊢
  refine Thin.fills_of (a := C / η / ρ) pr pm (by positivity) p (by linarith) (by positivity) ((div_le_one pos).2 late) (fun z => ?_) (row.mono le_rfl ?_)
    (h η (by grw [high, div_mul_cancel₀ _ c.ne'])) low ?_
  · rw [Samp.rank_pow, plainMember, Samp.rank_sampledSystem, ← one_div_pow]; norm_num [exc, Far.value]
  · simp [Member.degree, Member.of_zero (div_pos d pos)]; field_simp; exact high
  have o : 0 < 3 * (C / η / ρ) := by positivity
  refine le_trans ((F.lattice.prod (F.slope.prod (F.slope.prod F.slope))).mono (fun a => Thin.excMod_pow F Y.toRules (skew δ ρ).mirror j o
    (F.point a.1 a.2.1 a.2.2.1) (F.point a.1 a.2.1 a.2.2.2)) (by simp only [excMod_eq_excess _ _ o]; fun_prop) (.mul (.const _) (F.bdd_distMod o)) :) ?_
  grw [Weight.const_mul, ← F.rowGap_eq, ← mul_div_assoc 3, deep, ← (le_div_iff₀ d).2 high, Real.rpow_natCast]
  · field_simp; norm_cast; grw [show 4 = 2 * 2 from rfl, mul_pow]; exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  norm_num

end RankTwoForms.Congruence.Fibre.Lines
