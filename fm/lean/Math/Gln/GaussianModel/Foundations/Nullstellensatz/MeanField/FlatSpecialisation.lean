import Gln.GaussianModel.Foundations.Nullstellensatz.MeanField.LargeNumbers
import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.Limit
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Defs
import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.ClosedSystems

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open _root_.GaussianFoundations.Flag Galois MeasureTheory Set Filter Topology Equiv Real Shadow

namespace Mean
variable {K : Lin} [Tensor K] [Complete K] {a b : ℝ} {P : Spins} {E : Extension K} {ρ : RankOneConstantFlag E.Ω}

theorem exchangeable_shadow (s : IsState (P.sites {0}) ρ) (a0 : 0 < a) (l : a ≤ b) (k : ρ.LawSupportedIn (Icc a b)) (m : ℕ) :
    P.Exchangeable a b (m + 1) (shadowOver E.j (P.statePower ρ (m + 1))) := by
  have x := P.isState_statePower s; have y := P.lawSupportedIn_statePower k a0.le; have b0 := a0.trans_le l
  have z m : IsState (P.sites (Iio m)) (shadowOver E.j (P.statePower ρ m)) :=
    ⟨shadowOver_on _ (y m) (x m).on, (x m).bounded.imp fun _ => lawSupportedIn_shadowOver _, (mean_shadowOver _ (y m)).trans (x m).mean⟩
  refine ⟨z _, ⟨_, pow_pos a0 _, (lawSupportedIn_shadowOver _ (y _)).mono Icc_subset_Ici_self⟩,
    fun g => by rw [← shadowOver_perm _ (y _)]; exact congrArg _ (P.shuffle_statePower s g), m, by omega, _, by convert z m; grind, ?_⟩
  have w : IsWeight (P.statePower ρ m) := (x m).bounded
  have c := lawSupportedIn_Icc_iff.1 (k.map (.ofEmb (P.copy m)))
  rw [← shadowOver_smul _ (y m) a0.le, ← shadowOver_smul _ (y m) b0.le]
  refine ⟨shadowOver_mono _ (w.smul a).choose_spec (y _) ?_, shadowOver_mono _ (y _) (w.smul b).choose_spec ?_⟩ <;> rw [← times_const w ‹_›]
  · refine times_mono w (.const a0.le) w (.map s.bounded _) le_rfl (le_def.2 fun t => ?_)
    rw [const_apply]; split_ifs with h; exacts [c.1.ge.trans (Flag.antitone _ h), bot_le]
  · refine times_mono w (.map s.bounded _) w (.const b0.le) le_rfl (le_def.2 fun t => ?_)
    rw [const_apply]; split_ifs with h; exacts [le_top, (c.2 t (not_le.1 h)).le]

theorem exists_special (H : DeFinettiForSubspaces) (rich : Rich K) (s : IsState (P.sites {0}) ρ) (a0 : 0 < a) (k : ρ.LawSupportedIn (Icc a b)) :
    ∃ (E' : Extension K) (ρ' : RankOneConstantFlag E'.Ω), FlatExt E'.j ∧ IsState (P.sites {0}) ρ' ∧ ρ'.LawSupportedIn (Icc 0 b) ∧ entropy ρ ≤ entropy ρ' ∧
      ∀ d C, P.IsTest d C → energy P d C E.j ρ ≤ energy P d C E'.j ρ' := by
  have l : a ≤ b := by simpa using k.mean_mem.1.trans k.mean_mem.2
  have y := P.lawSupportedIn_statePower k a0.le
  have u := Ultrafilter.of_le (atTop : Filter ℕ)
  obtain ⟨M, -, -, ⟨h, lh, th⟩, p, r, i, bd, lr⟩ := H K rich P a b (fun m => shadowOver E.j (P.statePower ρ m)) _ a0 l u
    (u ((eventually_gt_atTop 0).mono fun | m + 1, _ => exchangeable_shadow s a0 l k m))
  have spec t d C (c : P.IsTest d C) := le_energy M s (fun d C c => let ⟨_, l, t⟩ := p d C c
    le_trans (ge_of_tendsto t (u ((eventually_ge_atTop d).mono fun m l =>
      (P.pair_statePower s (c.img E.j) l).ge.trans (pair_le_shadowOver E.j (y m) C)))) l) c t
  have ent (E' : Extension K) ρ' (s' : IsState (P.sites {0}) ρ') (l : ∀ d C, P.IsTest d C → energy P d C E.j ρ ≤ energy P d C E'.j ρ') : entropy ρ' ≤ h := by
    refine ge_of_tendsto th (u ((eventually_gt_atTop 0).mono fun m m0 => (le_div_iff₀ (by simpa)).2 ?_))
    have z := lawSupportedIn_shadowOver E.j (y m); have x := P.isState_statePower s m; have x' := P.isState_statePower s' m
    have h₁ := l m _ (isTest_comp ⟨fun t => P.on_compl (shadowOver_on E.j (y m) x.on t), _, _, z⟩ (score_log_max (pow_pos a0 m)))
    have h₂ := gibbs_log (pow_pos a0 m) (z.map (.ofEmb E'.j.toEmb)) x'.bounded.choose_spec x'.mean
    rw [energy, pair_shadowOver_comp _ (y m), pair_log (pow_pos a0 m) z, energy, img, Flag.map_comp] at h₁
    rw [(Map.isEmb_ofEmb _).mean, mean_shadowOver _ (y m), x.mean, log_one, P.entropy_statePower s'] at h₂
    linarith
  obtain ⟨t, l⟩ := exists_le_integral i
  exact ⟨_, M.ρ t, M.flat t, M.state t, (bd t).mono (Icc_subset_Icc_right (l.trans lr)),
    (ent E ρ s (by simp)).trans (eq_of_le_integral M M.continuous_entropy (fun t => ent _ _ (M.state t) (spec t)) lh t).ge, spec t⟩

theorem tendsto_energy {I : Type} {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, Tensor (L i)] [∀ i, Complete (L i)] {Ω : Lin} [Tensor Ω] [Complete Ω]
    {Λ : SitedUltraproduct 𝒰 L Ω} [Λ.Termwise] {y v} (h : Λ.FlagLim y v) (j : ∀ i, SitedFieldEmbedding K (L i)) (w : ∀ i, IsWeight (y i)) {d C} (c : P.IsTest d C) :
    Tendsto (fun i => energy P d C (j i) (y i)) 𝒰 (𝓝 (energy P d C (Λ.into j) v)) :=
  let ⟨_, _, k⟩ := c.bounded; (h.statePower P w d).pair (Λ.flagLim_into j k)

end Mean

open Mean in
theorem theorem63_of [FlatTheory] (H : DeFinettiForSubspaces) : ExistsFlatSpecialisation := by
  intro K _ _ rich P E ρ s
  have icc {b} (h : ρ.LawSupportedIn (Iic b)) : ρ.LawSupportedIn (Icc 0 b) := (IsWeight.ae s.bounded).and h
  have one b (h : ρ.LawSupportedIn (Iic b)) : 1 ≤ b := by simpa [s.mean] using (icc h).mean_mem.2
  obtain ⟨b, k, least⟩ : ∃ b, IsLeast {b | ρ.LawSupportedIn (Iic b)} b := ⟨sInf {b | ρ.LawSupportedIn (Iic b)}, lawSupportedIn_Iic_iff.2 fun t l =>
    let ⟨_, k, l⟩ := exists_lt_of_csInf_lt (s.bounded.imp fun _ h => h.mono Icc_subset_Iic_self) l; lawSupportedIn_Iic_iff.1 k t l, fun _ => csInf_le ⟨1, one⟩⟩
  obtain ⟨a, -, m, z⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one (α := ℝ))
  have p n := (Score.add (a n)).comp (.mul (sub_nonneg.2 (m n).2.le))
  have bd n : (ρ.comp _ (p n)).LawSupportedIn (Icc (a n) b) := (icc k).comp _ measurableSet_Icc fun x h => by
    constructor <;> nlinarith [(m n).1, (m n).2, h.1, h.2, one b k]
  have st n : IsState (P.sites {0}) (ρ.comp _ (p n)) := ⟨In.comp s.on (isLat_class (On _)) _, ⟨b, (bd n).mono (Icc_subset_Icc_left (m n).1.le)⟩, by
    rw [mean_comp, integral_add (by fun_prop) (by fun_prop), integral_const_mul, ← mean, s.mean]; simp⟩
  choose F y f sy b' ent en using fun n => exists_special H rich (st n) (m n).1 (bd n)
  obtain ⟨Ω, _, _, Λ, _⟩ := exists_fUltra (.of atTop) fun n => (F n).Ω
  obtain ⟨Ω', _, _, Λ', _⟩ := exists_fUltra (.of atTop) fun _ : ℕ => E.Ω
  obtain ⟨v, h⟩ := Λ.exists_flagLim (P.countable_sites _) (fun n => (sy n).on) b'
  obtain ⟨w, h'⟩ := Λ'.exists_flagLim (P.countable_sites _) (fun n => (st n).on) fun n => (bd n).mono (Icc_subset_Icc_left (m n).1.le)
  obtain rfl : w = img Λ'.diagonal.toEmb ρ := dist_eq_zero.1 <| tendsto_nhds_unique (h'.dist (Λ'.flagLim_into _ (icc k))) <| by
    have e : img (SitedFieldEmbedding.id E.Ω).toEmb ρ = ρ := rfl
    simp only [e, dist_comp, fun n x => show (1 - a n) * x + a n - x = a n * (1 - x) by ring, abs_mul, integral_const_mul]
    simpa using (z.abs.mul_const _).mono_left (Ultrafilter.of_le _)
  obtain ⟨G, σ, x, q, same, sx, bx, ex, px⟩ := Constants.exists_state rich (Λ.into fun n => (F n).j) (h.isState sy)
  refine ⟨G, x, ⟨.of_comp σ (q ▸ FlatTheory.ultra Λ f), same⟩, sx, fun c l => (bx _ _ (h.lawSupportedIn_limit (.of_forall b'))).mono fun x h => h.2.trans (least l),
    le_trans (by simp [entropy, (Map.isEmb_ofEmb _).law]) ((le_of_tendsto_of_tendsto' h'.entropy h.entropy ent).trans ex), fun d C c => le_trans ?_ (px d C)⟩
  refine le_trans ?_ (le_of_tendsto_of_tendsto' (tendsto_energy h' (fun _ => E.j) (fun n => (st n).bounded) c)
    (tendsto_energy h _ (fun n => (sy n).bounded) c) (en · d C c))
  rw [energy, ← P.img_statePower s.bounded]
  exact ((Map.isEmb_ofEmb Λ'.diagonal.toEmb).pair _ (img E.j.toEmb C)).ge

end GaussianFoundations.Nullstellensatz
