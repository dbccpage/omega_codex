import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.FiltrationWindows
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.SmallDegreeSubsheaf.Main
noncomputable section
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds
open GaussianFoundations Flag Sheaf Fintype
open Maass.HardSubspace₂ (moved)
open scoped UpperHalfPlane symmDiff
variable {K : Lin} [Ranked K] [Scalars K] [Complete K] {τ : Bool → ℍ} {A : Type} [Fintype A] [Nonempty A] {b Λ D : ℕ}
  {ω : A → Matrix (Fin b) (Fin b) ℤ} (π : Placing K τ ω Λ D) {y : GaussianFoundations.Flag (K.Sub A)} {a z : ℝ}

omit [Nonempty A] in
theorem share_snd (E : Type) [Fintype E] [Nonempty E] (S : Set A) : share (Prod.snd ⁻¹' S : Set (E × A)) = share S := by
  simp [share, ← Set.univ_prod, mul_div_mul_left]

namespace Placing

def toMap : Flag.Map (K.Sub A) (Subsheaf K (Fin b ⊕ Fin b) (π.E × A)) :=
  .ofScale π.place π.place.mono (eq_of_le_of_rk_le le_top (by simp [π.rk_place])) _ π.rk_place

structure MeanPreservingPlacing (z : ℝ) (y : GaussianFoundations.Flag (K.Sub A)) where
  P : GaussianFoundations.Flag (Subsheaf K (Fin b ⊕ Fin b) (π.E × A))
  cools : Cools π.V (z • 1) (y.map π.toMap) P
  old : y.LawSupportedIn (.Icc 0 1)
  new : P.LawSupportedIn (.Icc 0 1)
  mean : P.mean = (y.map π.toMap).mean

omit [Nonempty A] in
theorem exists_meanPreservingPlacing (p : 0 < z) (s : y.LawSupportedIn (.Icc 0 1)) : Nonempty (π.MeanPreservingPlacing z y) :=
  have ⟨P, h, t, m⟩ := exists_cools (V := π.V) (Z := z • 1) (fun _ => Matrix.PosDef.one.smul p)
    (fun i => by simpa [Cls.deg, ← mul_add, p.ne'] using (π.spells i).deg_one) (s.map π.toMap)
  ⟨P, h, s, t, m⟩

namespace MeanPreservingPlacing
variable {π} (c : π.MeanPreservingPlacing z y)

def lag (a : ℝ) (S : Set A) : ℝ := GaussianMixingBounds.lag a c.P (c.P.map (signMap (Prod.snd ⁻¹' S))) / card (π.E × A)

def mixed (a : ℝ) (S : Set A) : ℝ := meanOverlap c.P a (Prod.snd ⁻¹' S)

omit [Nonempty A] in
theorem mixed_eq (a S) : c.mixed a S = (c.lag 0 S - c.lag a S) / a := by rw [mixed, meanOverlap, sub_div]; rfl

theorem meanSignExcess_le_div_card (p : 0 ≤ a) (S) : c.lag a S ≤ GaussianMixingBounds.lag a y (y.map (signMap S)) / card A := by
  have l := c.cools.meanExcess_le_of_mean_eq (c.cools.map_signs (Prod.snd ⁻¹' S)) (c.old.map _) ((c.old.map _).map _) (by simp only [(isEmb_signMap _).mean, c.mean]) p
  grw [lag, l, (integrates_meanExcess ..).le ((integrates_meanExcess a y (y.map (signMap S))).mul (card π.E)) fun t => ?_]
  · simp [mul_div_mul_left]
  change exc (π.place _) ((π.place _).map _) ≤ _ * exc _ ((y t).map _)
  grw [← π.place_signs, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← π.place.mono.map_inf_le, π.rk_place, π.rk_place, mul_sub]

omit [Nonempty A] in
theorem isWidth : IsWidth (c.lag 0) := by
  have i (S : Set A) := integrates_width (Prod.snd ⁻¹' S) c.P
  refine ⟨?_, fun S => ?_, fun S T => ?_⟩ <;> simp only [lag, ← add_div]
  · rw [(i ∅).unique .zero fun t => excess_eq_zero₂.2 fun x m => mem_map_signs.2 (by simpa), zero_div]
  · rw [(i Sᶜ).unique (i S) fun t => Halved.width_compl (halved _) ..]
  · gcongr 1; exact ((i _).add (i _)).le ((i _).add (i _)) fun t => Halved.width_submodular (halved _) ..

theorem mixed_nonneg (p : 0 < a) (S) : 0 ≤ c.mixed a S := c.cools.meanOverlap_nonneg (c.old.map _) c.new p _

theorem mixed_le (p : 0 < a) (S T) : c.mixed a S ≤ c.mixed a T + share (S ∆ T) :=
  share_snd π.E (S ∆ T) ▸ c.cools.meanOverlap_le (c.old.map _) c.new p ..

theorem mixed_eq_zero (p : 0 < a) {S} (h : c.lag 0 S = 0) : c.mixed a S = 0 := by
  refine (c.mixed_nonneg p S).antisymm' ?_
  rw [mixed_eq, h, zero_sub, neg_div, neg_nonpos, lag, GaussianMixingBounds.lag]; positivity

theorem lag_zero_le_add_share_mul (p : 0 < a) (S) : c.lag 0 S ≤ c.lag a S + share S * a := by
  have := c.mixed_le p S ∅
  rw [c.mixed_eq_zero p c.isWidth.empty, mixed_eq, div_le_iff₀ p, show S ∆ ∅ = S from symmDiff_bot S] at this; linarith

theorem lag_zero_le_share (S) : c.lag 0 S ≤ share S := by
  grw [c.lag_zero_le_add_share_mul one_pos, c.meanSignExcess_le_div_card zero_le_one, (integrates_meanExcess ..).unique .zero fun t => excess_eq_zero₂.2 ?_]
  · simp
  obtain l | l := le_or_gt t 0
  · exact le_top.trans ((lawSupportedIn_Icc_iff.1 (c.old.map (signMap S))).1 ▸ Flag.antitone _ l)
  · simp [(lawSupportedIn_Icc_iff.1 c.old).2 (t + 1) (by linarith)]

theorem meanSignExcess_le_sq_div (p : 0 < a) (S) : c.lag a S ≤ d2 y (y.map (signMap S)) ^ 2 / card A / (4 * a) := by
  grw [c.meanSignExcess_le_div_card p.le, GaussianMixingBounds.meanExcess_le_sq_div p, div_right_comm]

theorem lag_zero_sq_le (S) : c.lag 0 S ^ 2 ≤ d2 y (y.map (signMap S)) ^ 2 / card A * share S := by
  obtain e | p := (show 0 ≤ c.lag 0 S by rw [lag, GaussianMixingBounds.lag]; positivity).eq_or_lt
  · rw [← e, zero_pow two_ne_zero, share]; positivity
  have q := p.trans_le (c.lag_zero_le_share S)
  have r : 0 < c.lag 0 S / (2 * share S) := by positivity
  have h := c.lag_zero_le_add_share_mul r S
  grw [c.meanSignExcess_le_sq_div r] at h
  generalize d2 y (y.map (signMap S)) ^ 2 / card A = d at h
  field_simp at h; linarith

theorem div_card_le_lag_zero_add {η δ v H : ℝ} (i : Integrates (fun t => moved (y t) π.g) v) (l : v ≤ η ^ 2) (p : 0 < η) (q : 0 < δ) (z0 : 0 < z)
    (h : z * (D * (Λ ^ 2 + b) * √b) ≤ H) (S) : GaussianMixingBounds.lag 0 y (y.map (signMap S)) / card A ≤ c.lag 0 S + (D * η ^ 2 + 4 * H * η / δ + 2 * δ) := by
  have H0 : 0 ≤ H := le_trans (by positivity) h
  have d := c.cools.dist_le c.mean (((integrates_unit.mul η).add (i.mul η⁻¹)).mul (H * card (π.E × A))) (fun t => ⟨π.algebraic _, by
    have m0 : 0 ≤ moved (y t) π.g := div_nonneg (exc_nonneg ..) (by positivity)
    by_cases m : t ∈ Set.Ioc 0 1
    · have e (M : Cls (Fin b ⊕ Fin b)) : M.deg (z • 1) = z * M.deg 1 := by simp [Cls.deg, mul_add]
      rw [Set.indicator_of_mem m, Pi.one_apply, e]; grw [← h]
      exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (π.le_deg (y t) p) z0.le)
    have s := lawSupportedIn_Icc_iff.1 (c.old.map π.toMap)
    rw [Set.indicator_of_notMem m]
    refine (neg_nonpos.2 (by positivity)).trans_eq ?_
    obtain k | k := le_or_gt t 0
    · rw [top_unique (s.1.ge.trans (Flag.antitone _ k)), deg_top c.cools.flat]
    · rw [s.2 t (by simpa [k] using m), deg_bot]⟩) q
  have w := (((integrates_width S y).sub (i.mul (D * card A))).mul (card π.E)).le (integrates_width _ (y.map π.toMap)) fun t => π.le_width (y t) S
  grw [lag_map_le_add_dist (isEmb_signMap _) (y.map π.toMap) c.P, d, l] at w
  simp only [lag, card_prod, Nat.cast_mul] at w ⊢
  linear_combination (norm := (apply le_of_eq; field)) (card π.E * card A : ℝ)⁻¹ * w
