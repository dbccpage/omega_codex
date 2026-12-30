import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.Limit
import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.FieldOfPoint
import Gln.GaussianModel.Foundations.Nullstellensatz.Constants.Specialisation

noncomputable section
namespace GaussianFoundations.Nullstellensatz.DeFinettiTheory
open Galois Filter Topology GaussianFoundations.Flag Finset MeasureTheory

variable {K : Lin} [Tensor K] {P : Spins} {a b : ℝ} {a0 : 0 < a} {ab : a ≤ b}

structure Balanced (ν : Law (Model (shape P a0 ab) K)) : Prop where
  mean (o) : ν.mean (fun M => (M.y o).mean) = 1
  key (j) : 0 ≤ ν.mean (key j)

namespace Balanced
variable {ν : Law (Model (shape P a0 ab) K)} (h : Balanced ν)
include h

theorem zero (t) : (ν.p t).y (some 0) = const 1 := by
  have l (M : Model (shape P a0 ab) K) : M.y (some 0) ≤ const 1 := fun t => by
    dsimp only; rw [const_apply]; split_ifs with l; exacts [le_top, ((lawSupportedIn_Icc_iff.1 (M.modelLawSupportedInIcc _)).2 t (by simpa using l)).le]
  exact eq_of_le_of_mean_le (l _) (le_trans (by simp)
    (ν.eq_of_le (Rising.mean (.var (some 0))).1 (fun t => by simpa using mean_mono (l (ν.p t))) (h.mean _).ge t).ge)

theorem one_le (j) : Continuous (fun M : Model (shape P a0 ab) K => DeFinettiTheory.key j M + (M.y (some (j + 1))).mean) ∧
    1 ≤ ν.mean fun M => DeFinettiTheory.key j M + (M.y (some (j + 1))).mean :=
  have c := (Rising.mean (P := shape P a0 ab) (K := K) (.var (some (j + 1)))).1
  ⟨(rising_key j).1.add c, (le_add_of_nonneg_of_le (h.key j) (h.mean _).ge).trans (integral_add (ν.integrable (rising_key j).1) (ν.integrable c)).ge⟩

theorem isModule (t) : (ν.p t).norm.IsModule := by
  have m t : ((ν.p t).y (some 1)).mean = 1 :=
    ν.eq_of_le (Rising.mean (.var (some 1))).1 (fun t => by simpa using (ν.p t).thin ⊤ (Class.top _)) (h.mean _).ge t
  have c := (Rising.pair (P := shape P a0 ab) (K := K) (.var (some 1)) (.copy (P.move (.swap 0 1)) (.var (some 1)))).1
  refine Model.isModule_norm _ (m t) (ν.eq_of_le c (fun t => ?_)
    ((h.one_le 1).2.trans (integral_mono (ν.integrable (h.one_le 1).1) (ν.integrable c) fun t => ?_)) t).ge
  · refine ((integrates_pair ..).le (integrates_mean _) fun s => ?_).trans (m t).le
    simpa [m t] using (ν.p t).thin _ (P.on_compl (P.on_copy ((ν.p t).on_one s) 1))
  have p := (ν.p t).pos (some 1)
  have p' := p.map (.ofEmb (P.copy 1))
  have g := ((p.times p').gibbs ((ν.p t).pos (some 2))).1
  have e : img (perm (P.move (.swap 1 1))) ((ν.p t).y (some 1)) = (ν.p t).y (some 1) := Flag.ext fun _ => by simp [← Equiv.Perm.one_def]
  rw [mean_times p.isWeight p'.isWeight] at g
  simp only [DeFinettiTheory.key, sum_range_succ, sum_range_zero, h.zero, entropy_one, e, FlagTerm.eval, Nat.cast_one, Nat.reduceAdd]
  linarith [p.cross_add_le p' ((ν.p t).y (some 2))]

end Balanced

theorem exists_same [Complete K] (rich : Rich K) {N : Lin} [Sited N] {i : SitedFieldEmbedding K N} {y : RankOneConstantFlag N} (f : FlatExt i) (o : ∀ t, On (P.sites {0}) (y t))
    (h : ∃ (E : Extension K) (τ : SitedFieldEmbedding E.Ω N) (ρ : RankOneConstantFlag E.Ω), τ.comp E.j = i ∧ img τ.toEmb ρ = y) :
    ∃ (E : Extension K) (τ : SitedFieldEmbedding E.Ω N) (ρ : RankOneConstantFlag E.Ω), τ.comp E.j = i ∧ img τ.toEmb ρ = y ∧ ((∃ Θ, ∀ X : K.Sub Unit, turn Θ X = P.copy 1 X) → E.IsFlat) := by
  obtain ⟨E, τ, ρ, rfl, rfl⟩ := h
  refine (em _).symm.elim (fun h => ⟨E, τ, ρ, rfl, rfl, (absurd · h)⟩) fun ⟨Θ, h⟩ => ?_
  obtain ⟨F, σ, e, flat, m⟩ := Constants.exists_exact rich (.of_comp τ f) h
  obtain ⟨ρ, rfl⟩ := Shadow.exists_img (C := ρ) σ.toEmb fun t => σ.range_apply.1 (m _ (τ.on_iff.1 (o t)))
  exact ⟨F, τ.comp σ, ρ, congrArg τ.comp e, rfl, fun _ => flat⟩

theorem theorem61 : DeFinettiForSubspaces := by
  intro K _ _ rich P a b σ 𝒰 a0 ab top h
  have b0 := a0.trans_le ab
  obtain ⟨ν, mean, k, ent, pr⟩ := exists_limit_law rich a0 ab top h
  have B : Balanced ν := ⟨mean, k⟩
  obtain ⟨μ, pt, le⟩ := ν.exists_points rich B.isModule
  have C : Balanced μ := ⟨fun o => le_antisymm (le_trans (by simpa [Law.mean, integral_neg] using le _ (.neg_mean (.var o)) fun _ => rfl) (mean o).le)
    ((mean o).ge.trans (le _ (.mean (.var o)) fun _ => rfl)), fun j => (k j).trans (le _ (rising_key j) fun _ => rfl)⟩
  choose E τ ρ i y same using fun t => exists_same rich (μ.p t).flat (μ.p t).on_one (pt t).2.exists_field
  have emb t := Map.isEmb_ofEmb (ι := Unit) (τ t).toEmb
  have law t : (ρ t).law = ((μ.p t).y (some 1)).law := y t ▸ ((emb t).law _).symm
  have sc t {S} (s : ((μ.p t).y (some 1)).LawSupportedIn S) : (ρ t).LawSupportedIn S := by rwa [LawSupportedIn, law]
  have pos t : Pos (ρ t) := ⟨_, Shape.pos _ _, _, sc t (Model.modelLawSupportedInIcc ..)⟩
  have st t : IsState (P.sites {0}) (ρ t) := ⟨fun s => (τ t).on_iff.1 (by simpa only [← y] using! (μ.p t).on_one s), (pos t).isWeight,
    by rw [← (emb t).mean]; exact (congrArg _ (y t)).trans (pt t).1.mean⟩
  have pow d t : (μ.p t).y (some d) = img (τ t).toEmb (P.statePower (ρ t) d) := by
    induction d generalizing t with
    | zero => simp [C.zero]
    | succ j ih =>
      obtain rfl | j0 := j.eq_zero_or_pos
      · rw [P.statePower_one (pos t).isWeight, y]
      have j1 : (1 : ℝ) ≤ j := by simpa
      let f (M : Model (shape P a0 ab) K) := key j M + j * (M.y (some (j + 1))).mean
      have r := (Rising.mean (P := shape P a0 ab) (K := K) (.var (some (j + 1)))).mul j.cast_nonneg
      have g t := (((pos t).statePower P (j + 1)).map (.ofEmb (τ t).toEmb)).gibbs ((μ.p t).pos (some (j + 1)))
      simp only [(emb _).mean, (P.isState_statePower (st _) _).mean] at g
      have l t : f (μ.p t) ≤ j * (entropy ((μ.p t).y (some (j + 1))) + cross ((μ.p t).y (some (j + 1))) (img (τ t).toEmb (P.statePower (ρ t) (j + 1))) +
          ((μ.p t).y (some (j + 1))).mean) := by
        simp only [f, key, C.zero, entropy_one, ih]; linarith [sum_cross_le P (st t) (pos t) (τ t) ((μ.p t).y (some (j + 1))) j0]
      have := μ.eq_of_le (f := f) (a := j) ((rising_key j).add r).1 (fun t => by nlinarith [l t, (g t).1])
        ((le_add_of_nonneg_of_le (C.key j) (by rw [integral_const_mul]; exact le_mul_of_one_le_right j.cast_nonneg (C.mean _).ge)).trans
          (integral_add (μ.integrable (rising_key j).1) (μ.integrable r.1)).ge) t
      exact (g t).2 (by nlinarith [l t])
  have e₁ t : entropy (ρ t) = entropy ((μ.p t).y (some 1)) := by rw [entropy, law, entropy]
  have e₂ t d (C : RankOneConstantFlag K) : pair (P.statePower (ρ t) d) (img (E t).j.toEmb C) = pair ((μ.p t).y (some d)) (img (μ.p t).i.toEmb C) := by
    rw [← (emb t).pair, pow, ← i]; rfl
  refine ⟨⟨μ.T, μ.μ, E, ρ, fun t => FlatTheory.of_comp (τ t) (i t ▸ (μ.p t).flat), st, ((Rising.entropy _).1.comp μ.continuous).congr fun t => (e₁ t).symm,
    fun {d C} h => ((Rising.pair (.var (some d)) (.const C h.bounded)).1.comp μ.continuous).congr fun t => (e₂ t d C).symm⟩, fun h t => same t h, fun t => sc t ?_, ⟨_, ?_, ent⟩,
    fun d C h => (pr d C h).imp fun c => .imp_left fun l => ?_, fun t => b * ((μ.p t).y none).mean, (μ.integrable (Rising.mean (.var none)).1).const_mul b,
    fun t => sc t ((pt t).2.lawSupportedIn_Icc_mul_mean (by simp) b0), ?_⟩
  · refine lawSupportedIn_Icc_iff.2 ⟨?_, by simpa using (lawSupportedIn_Icc_iff.1 ((μ.p t).modelLawSupportedInIcc (some 1))).2⟩
    simpa [C.zero, const_apply, Flag.smul_apply _ (div_pos b0 a0)] using (μ.p t).rel (.inl ⟨rfl, rfl, rfl⟩) 1
  · simpa [Law.mean, B.zero, entropy_one, e₁] using le _ (.entropy (some 1)) fun _ => rfl
  · simp only [e₂]; exact l.trans (le _ (.pair (.var (some d)) (.const C h.bounded)) fun _ => rfl)
  · rw [integral_const_mul]; exact mul_le_of_le_one_right b0.le (C.mean none).le

end GaussianFoundations.Nullstellensatz.DeFinettiTheory
