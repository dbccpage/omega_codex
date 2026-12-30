import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Entropy

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open _root_.GaussianFoundations.Flag Galois Shadow Equiv Set Real

variable {K L : Lin} [Sited K] [Sited L] {T T' U : Set Site} {J : Type*} {F F' : Finset J} {w a b : J → ℝ} {C : J → RankOneConstantFlag K} {Λ : ℝ}

def gibbs (T : Set Site) (F : Finset J) (w : J → ℝ) (C : J → RankOneConstantFlag K) : RankOneConstantFlag K := boltzmannNormalizedExp (ofMix T F w C)

def gain (F : Finset J) (w : J → ℝ) (C : J → RankOneConstantFlag K) (ρ : RankOneConstantFlag K) : ℝ := entropy ρ + ∑ j ∈ F, w j * pair ρ (C j)

theorem gain_img (φ : Emb K L) (ρ : RankOneConstantFlag K) : gain F w (fun j => img φ (C j)) (img φ ρ) = gain F w C ρ := by
  simp only [gain, entropy, (Map.isEmb_ofEmb φ).pair, (Map.isEmb_ofEmb φ).law]

variable [Complete K] [Complete L]

namespace Terms
variable (h : Terms F w C a b)
include h

theorem isShadow (T : Set Site) : IsShadow (On T ·) (mix F w C) (ofMix T F w C) := h.supermodular.isShadowOf (isLat_class _) (On.closed T _)

theorem bounded (T : Set Site) : (ofMix T F w C).LawSupportedIn (Icc (∑ j ∈ F, w j * a j) (∑ j ∈ F, w j * b j)) :=
  (h.isShadow T).lawSupportedIn_of_supermodular (isLat_class _) h.supermodular

theorem lawSupportedIn_gibbs (T : Set Site) (l : ∑ j ∈ F, w j * (b j - a j) ≤ Λ) : (gibbs T F w C).LawSupportedIn (Icc (exp (-Λ)) (exp Λ)) :=
  (lawSupportedIn_normalizedExp (by simp) (h.bounded T)).mono (by simp only [mul_sub, Finset.sum_sub_distrib] at l; gcongr)

theorem isState (T : Set Site) : IsState T (gibbs T F w C) :=
  ⟨in_boltzmannNormalizedExp (h.isShadow T).mem (isLat_class _), ⟨_, (h.lawSupportedIn_gibbs T le_rfl).mono (Icc_subset_Icc_left (exp_pos _).le)⟩,
    mean_boltzmannNormalizedExp (h.bounded T)⟩

theorem isState_of_on (o : ∀ j ∈ F, ∀ t, On U (C j t)) (l : T ∩ U ⊆ T') : IsState T' (gibbs T F w C) :=
  { h.isState T with «on» := in_boltzmannNormalizedExp (P := (On T' ·)) (fun t => On.mono ((ofMix_spec h o).2 t) l) (isLat_class _) }

theorem gibbs_img (j : SitedFieldEmbedding K L) (T : Set Site) : gibbs T F w (fun i => img j.toEmb (C i)) = img j.toEmb (gibbs T F w C) := by
  rw [gibbs, ofMix_img j h]; exact boltzmannNormalizedExp_map (Map.isEmb_ofEmb _).1

theorem gain_gibbs (T : Set Site) : gain F w C (gibbs T F w C) = logMeanExp (ofMix T F w C) := by
  have s := h.isShadow T
  rw [gain, gibbs, boltzmannNormalizedExp, s.integral_eq (integrates_mix ..) (in_comp (P := fun Z => mix F w C Z = (ofMix T F w C).meanOn Z) s.eq (by simp [mix]) (by simp [s.mean]) _),
    Flag.pair_comm]
  exact entropy_boltzmannNormalizedExp (h.bounded T)

theorem gain_le {ρ : RankOneConstantFlag K} (o : ∀ j ∈ F, ∀ t, On U (C j t)) (r : IsState T' ρ) (l : T' ∩ U ⊆ T) :
    gain F w C ρ ≤ gain F w C (gibbs T F w C) - dist ρ (gibbs T F w C) ^ 2 / 2 := by
  obtain ⟨_, k⟩ := r.bounded
  rw [h.gain_gibbs, gain, gibbs]
  linarith [gibbs_pinsker k r.mean (h.bounded T), ρ.pair_comm (ofMix T F w C),
    (ofMix_spec (T := T) h o).1.integral_le (integrates_mix F w C ρ) fun t => On.mono (r.on t) (by grind)]

theorem gain_le' {ρ : RankOneConstantFlag K} (r : IsState T ρ) : gain F w C ρ ≤ gain F w C (gibbs T F w C) - dist ρ (gibbs T F w C) ^ 2 / 2 :=
  h.gain_le (fun _ _ _ => on_univ _) r inter_subset_left

theorem gain_le_img (j : SitedFieldEmbedding K L) {ρ : RankOneConstantFlag L} (o : ∀ j ∈ F, ∀ t, On U (C j t)) (r : IsState T' ρ) (l : T' ∩ U ⊆ T) :
    gain F w (fun i => img j.toEmb (C i)) ρ ≤ gain F w C (gibbs T F w C) - dist ρ (img j.toEmb (gibbs T F w C)) ^ 2 / 2 := by
  have := (h.map (.ofEmb j.toEmb)).gain_le (fun i m t => j.on (o i m t)) r l
  rwa [h.gibbs_img, gain_img] at this

theorem isGreatest (T : Set Site) : IsGreatest (gain F w C '' {ρ | IsState T ρ}) (gain F w C (gibbs T F w C)) :=
  ⟨⟨_, h.isState T, rfl⟩, forall_mem_image.2 fun _ r => (h.gain_le' r).trans (sub_le_self _ (by positivity))⟩

theorem eq_gibbs {ρ : RankOneConstantFlag K} (r : IsState T ρ) (l : gain F w C (gibbs T F w C) ≤ gain F w C ρ) : ρ = gibbs T F w C :=
  dist_eq_zero.1 ((sq_nonpos_iff _).1 (by linarith [h.gain_le' r]))

theorem gibbs_perm {g : Perm Site} (m : g '' T ⊆ T) (e : ∀ ρ, gain F w (fun j => img (perm g) (C j)) ρ = gain F w C ρ) :
    img (perm g) (gibbs T F w C) = gibbs T F w C :=
  have s := h.isState T
  h.eq_gibbs ⟨fun t => On.mono (On.image (s.on t) g) m, s.bounded.imp fun _ k => k.map _, ((Map.isEmb_ofEmb _).mean _).trans s.mean⟩
    ((gain_img ..).symm.trans (e _)).le

theorem gibbs_drop [DecidableEq J] (s : F' ⊆ F) (l : ∑ j ∈ F \ F', w j * (b j - a j) ≤ Λ) (T : Set Site) :
    exp (-Λ) • gibbs T F' w C ≤ gibbs T F w C ∧ gibbs T F w C ≤ exp Λ • gibbs T F' w C := by
  have h' := h.subset s; have k := (h.subset (Finset.sdiff_subset (t := F'))).supermodular
  simp only [mul_sub, Finset.sum_sub_distrib] at l
  generalize ∑ j ∈ F \ F', w j * a j = c at k l
  have e Z : mix (F \ F') w C Z + mix F' w C Z = mix F w C Z := Finset.sum_sdiff s
  have up := (h.isShadow T).mono ((h'.isShadow T).shift (Λ + c)) (isLat_class _) h.supermodular fun X Y m => by
    linear_combination k.le m + e X - e Y + mul_le_mul_of_nonneg_right l (sub_nonneg.2 (rk_mono m))
  have down := (h'.isShadow T).mono ((h.isShadow T).shift (-c)) (isLat_class _) h'.supermodular fun X Y m => by linear_combination k.ge m - e X + e Y
  refine ⟨?_, by simpa [gibbs] using boltzmannNormalizedExp_le (h.bounded T) (h'.bounded T) up down⟩
  refine (comp_mono (.mul (le_max_right (exp (-Λ)) 0)) (boltzmannNormalizedExp_le (h'.bounded T) (h.bounded T) down up)).trans ?_
  rw [← Flag.smul_def]; simp [Flag.smul_smul, exp_nonneg, ← exp_add, gibbs]

end Terms
end GaussianFoundations.Nullstellensatz
