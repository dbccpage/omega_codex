import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.Defs
import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.Limit
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs

noncomputable section
namespace RankTwoForms.Algebraicity₂.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass GaussianFoundations.Flag Set MeasureTheory

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y z : GaussianFoundations.Flag α} {a b c a' b' : ℝ}

theorem meanOn_mono (l : y ≤ z) (Z) : y.meanOn Z ≤ z.meanOn Z :=
  (integrates_meanOn ..).le (integrates_meanOn ..) fun t => sub_le_sub_right (rk_mono (inf_le_inf_right _ (l t))) _

theorem meanOn_smul (h : 0 ≤ c) (Z) : (c • y).meanOn Z = c * y.meanOn Z := by simp only [← pair_ind, pair_smul_left _ _ h]

theorem meanOn_shift (Z) : (y.shift c).meanOn Z = y.meanOn Z + c * rk Z := by simp only [← pair_ind, pair_shift_left, mean_ind]

theorem meanOn_eq_integral (h : y.LawSupportedIn (Icc 0 b)) (b0 : 0 ≤ b) (Z) : y.meanOn Z = ∫ t in (0)..b, rk (y t ⊓ Z) := by
  rw [intervalIntegral.integral_of_le b0]
  refine ((integrates_meanOn y Z).on measurableSet_Ioc fun t => ?_).2.symm
  obtain l | l := le_or_gt t 0
  · simp [IsWeight.eq_top ⟨b, h⟩ l, l]
  obtain k | k := le_or_gt t b
  · simp [l, k]
  · simp [(lawSupportedIn_Icc_iff.1 h).2 t k, l.not_ge, k.not_ge]

theorem eq_bot_or_exists_mem_Icc_le (h : y.LawSupportedIn (Icc a b)) (l : a ≤ b) (t) : y t = ⊥ ∨ ∃ s ∈ Icc a b, t ≤ s ∧ y t ≤ y s := by
  obtain k | k := le_total t a
  · exact .inr ⟨a, by simpa, k, by simp [(lawSupportedIn_Icc_iff.1 h).1]⟩
  · exact (lt_or_ge b t).imp ((lawSupportedIn_Icc_iff.1 h).2 t) fun l => ⟨t, ⟨k, l⟩, le_rfl, le_rfl⟩

theorem lawSupportedIn_comp₂ (h : y.LawSupportedIn (Icc a b)) {φ} (s : Score φ) : (y.comp φ s).LawSupportedIn (Icc (φ a) (φ b)) := by
  rw [LawSupportedIn, law_comp]
  exact (ae_map_iff s.mono.measurable.aemeasurable measurableSet_Icc).2 (Filter.Eventually.mono h fun _ m => ⟨s.mono m.1, s.mono m.2⟩)

theorem lawSupportedIn_shift (h : y.LawSupportedIn (Icc a b)) (c) : (y.shift c).LawSupportedIn (Icc (a + c) (b + c)) := lawSupportedIn_comp₂ h (.add c)

theorem lawSupportedIn_smul (h : y.LawSupportedIn (Icc a b)) (c0 : 0 ≤ c) : (c • y).LawSupportedIn (Icc (c * a) (c * b)) := y.smul_eq c0 ▸ lawSupportedIn_comp₂ h (.mul c0)

theorem lawSupportedIn_add₃ [CompleteSpace α] (h : y.LawSupportedIn (Icc a b)) (k : z.LawSupportedIn (Icc a' b')) : (y + z).LawSupportedIn (Icc (a + a') (b + b')) := by
  rw [lawSupportedIn_Icc_iff] at *
  refine ⟨by simpa [h.1, k.1] using inf_le_add y z (le_refl (a + a')), fun t l => ?_⟩
  have := add_le_sup y z (a := (t + b - b') / 2) (b := (t + b' - b) / 2) (c := t) (by linarith)
  rwa [h.2 _ (by linarith), k.2 _ (by linarith), sup_bot_eq, le_bot_iff] at this

instance instContinuousAddFlag_gaussianModel [CompleteSpace α] : ContinuousAdd (GaussianFoundations.Flag α) := ⟨(LipschitzWith.of_dist_le_mul (K := 2) fun p q => by
  have := dist_add_le p.2 q.2 q.1; rw [add_comm p.2, add_comm q.2] at this
  have a : dist p.1 q.1 ≤ dist p q := le_max_left ..
  have b : dist p.2 q.2 ≤ dist p q := le_max_right ..
  push_cast; linarith [dist_add_le p.1 q.1 p.2, dist_triangle (p.1 + p.2) (q.1 + p.2) (q.1 + q.2)]).continuous⟩

end

variable {K L : Lin} [Tensor K] [Tensor L] [Complete K] [Complete L] {ι : Type} [Finite ι] {P : Spins} {x : RankOneConstantFlag L} {a b c : ℝ}

theorem img_add (φ : Emb L K) (y z : GaussianFoundations.Flag (L.Sub ι)) : img φ (y + z) = img φ y + img φ z := (Map.isEmb_ofEmb φ).map_add y z

theorem img_copySum (j : SitedFieldEmbedding L K) (d) : img j.toEmb (copySum P x d) = copySum P (img j.toEmb x) d := by
  induction d with
  | zero => simp [copySum]
  | succ d ih => rw [copySum, img_add, ih, copySum]; congr 1; ext; simp

theorem copySum_smul (c0 : 0 ≤ c) (d) : copySum P (c • x) d = c • copySum P x d := by
  induction d <;> simp [copySum, Flag.smul_add, *]

theorem lawSupportedIn_copySum (h : x.LawSupportedIn (Icc 0 1)) (d : ℕ) : (copySum P x d).LawSupportedIn (Icc 0 d) := by
  induction d with
  | zero => exact lawSupportedIn_Icc_iff.2 (by simp +contextual [copySum, Flag.zero_apply, not_le_of_gt])
  | succ d ih => simpa [copySum] using lawSupportedIn_add₃ ih (h.map (.ofEmb (P.copy d)))

theorem on_copySum (o : ∀ t, On (P.sites {0}) (x t)) (d) : ∀ t, On (P.sites (Iio d)) (copySum P x d t) := by
  induction d with
  | zero => exact (isLat_class _).zero
  | succ d ih => exact In.add (fun t => P.on_mono (ih t)) (fun t => P.on_mono (P.on_copy (o t) d)) (isLat_class _) (On.closed _ _)

end RankTwoForms.Algebraicity₂.DeFinettiTheory
