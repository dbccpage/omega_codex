import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeValues.PrimitiveCharacters
import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeValues.OffDiagonal
import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.CongruentPairSums
import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.QuadraticCharacters

noncomputable section

namespace SteinbergRankThree.Analysis.Detect

open NumberField Filter Finset Real Sieve
open Automorphic (one_le_absNorm card_divisors_le absNorm_le_of_dvd summable_ideals mem_primes)
open Automorphic.Fourth.Sums (sum_triples absNorm_le_totient)
open Automorphic.Fourth.Resolve (totient_mul_le)
open scoped Classical ComplexOrder

variable {F : Type} [Field F] [NumberField F] {C M q : ℝ} {k : (InfinitePlace F → ℝ) → ℂ} {g s : Ideal (𝓞 F) → ℂ}

variable (F) in
theorem ratio_le : ∃ C ≥ 0, ∀ 𝔵 : Ideal (𝓞 F), ratio 𝔵 ≤ C * (𝔵.absNorm : ℝ) ^ (0.04 : ℝ) :=
  (card_divisors_le F (ε := 0.04) (by norm_num)).imp fun _ h => ⟨h.1.le, fun 𝔵 => le_trans (by
    obtain rfl | n := eq_or_ne 𝔵 ⊥
    · simp [ratio]
    have := @Fintype.ofFinite _ (𝔵.finiteQuotientOfFreeOfNeBot n)
    exact (div_le_iff₀' (totient_pos n)).2 (mod_cast absNorm_le_totient n)) (h.2 𝔵)⟩

theorem term_nonneg (X c g) (𝔠 : Ideal (𝓞 F)) : 0 ≤ term k X c g 𝔠 := mul_nonneg (ratio_nonneg _) (norm_nonneg _)

variable [HasHeckeFamilyEstimates F]

theorem Detector.sum_pair (d : Detector C q g s) (tk : IsTest k) (X c) {T} (l : T ⊆ ideals F (q ^ 200)) : ∑ 𝔮 ∈ T, 𝔮.absNorm * ‖pair k X c g 𝔮‖ ≤
    density F * ∑ 𝔵 ∈ ideals F (q ^ 200), ratio 𝔵 * ∑ 𝔠 ∈ ideals F (q ^ 200 / 𝔵.absNorm) with 𝔵 * 𝔠 ∈ T, term k X (coprimeRestrict 𝔵 c) g 𝔠 := by
  have p := HasExpansion.density_pos (F := F)
  have e := sum_triples (F := F) (q ^ 200) fun x =>
    if x.1.1 = ⊤ then density F * (ratio x.1.2 * if x.1.2 * x.2 ∈ T then term k X (coprimeRestrict x.1.2 c) g x.2 else 0) else 0
  have top : ⊤ ∈ ideals F (q ^ 200) := by simpa [mem_ideals] using one_le_pow₀ d.one_le
  simp only [sum_product, sum_ite_irrel, sum_const_zero, sum_ite_eq', top, ite_true, Ideal.absNorm_top, Nat.cast_one, one_mul, ← mul_sum] at e
  simp only [sum_filter, ← e]
  refine (sum_le_sum fun 𝔮 m => ?_).trans (sum_le_sum_of_subset_of_nonneg l fun _ _ _ => sum_nonneg fun x _ => ?_)
  swap; · have := ratio_nonneg x.1.2; have := term_nonneg (k := k) X (coprimeRestrict x.1.2 c) g x.2; positivity
  obtain ⟨n, b⟩ := (mem_ideals (X := q ^ 200) (𝔫 := 𝔮)).1 (l m)
  have D {𝔡} (h : 𝔡 ∣ 𝔮) : 𝔡 ∈ ideals F (q ^ 200) := mem_ideals.2 ⟨ne_zero_of_dvd_ne_zero n h, (absNorm_le_of_dvd n h).trans b⟩
  grw [HasExpansion.pair_eq X c g tk n, norm_sum_le, mul_sum]
  refine sum_le_sum fun ((𝔡, 𝔵), 𝔠) x => ?_
  rw [mem_triples n] at x
  dsimp only at x ⊢
  obtain t | rfl := ne_or_eq 𝔡 ⊤
  · simp [d.part_zero (D (Dvd.intro _ ((mul_assoc ..).symm.trans x))) t, t]
  rw [Ideal.top_mul] at x; subst x
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 n
  have := totient_pos a
  have := totient_pos b
  rw [d.part_top (D (dvd_mul_right ..)), Detect.part_top, norm_mul, Complex.norm_of_nonneg (by positivity)]
  simp only [m, ite_true, Ideal.absNorm_top, Nat.cast_one, one_mul, map_mul, Nat.cast_mul, term, ratio]
  grw [← totient_mul_le a b]
  exact le_of_eq (by ring)

variable [IsTotallyReal F] [HasSieve F]

theorem sum_pair_le (S : Finset (Place F)) (tk : IsTest k) (o : 1 ≤ C) (z : 0 ≤ M) : ∃ E : ℝ, ∀ K > 0, S ⊆ primes F K → ∃ Λ > 0, ∀ᶠ B in atTop,
    ∀ {q g s c}, Detector C q g s → mass (q ^ 350) c ≤ M → ∀ T ⊆ rough (primes F K) (q ^ 200), (∀ 𝔮 ∈ T, q ^ 200 ≤ B * Ideal.absNorm 𝔮) →
      ∑ 𝔮 ∈ T, 𝔮.absNorm * ‖pair k (q ^ 350) c g 𝔮‖ ≤
        q ^ 400 * (E / K ^ (0.05 : ℝ) + Λ * share S B (q ^ 200) fun ψ t => B⁻¹ ≤ ‖poly (q ^ 350) c ψ t‖) := by
  obtain ⟨D, _, H⟩ := imprimitive tk o z
  obtain ⟨R, _, r⟩ := ratio_le F
  obtain ⟨Z, s⟩ := summable_ideals (K := F) (σ := 1.01) (by norm_num)
  have p := HasExpansion.density_pos (F := F)
  have one := (ratio_bounds (F := F) (mem_ideals.2 ⟨top_ne_bot, le_rfl⟩)).1
  refine ⟨density F * (ratio (F := F) ⊤ + R * D * Z), fun K _ sub => ?_⟩
  obtain ⟨Λ, _, P⟩ := primitive S tk o M (ε := (K ^ (0.05 : ℝ))⁻¹) (by positivity)
  refine ⟨density F * ratio (F := F) ⊤ * Λ, by positivity, P.mono fun B P q g _ c d m T l big => ?_⟩
  have Q := d.one_le
  have m (𝔵) := (mass_sift_le _ 𝔵 c).trans m
  have top : ⊤ ∈ ideals F (q ^ 200) := by simpa [mem_ideals] using one_le_pow₀ Q
  have t : {𝔠 ∈ ideals F (q ^ 200 / (⊤ : Ideal (𝓞 F)).absNorm) | ⊤ * 𝔠 ∈ T} ⊆ T := by simp [subset_iff]
  have b : ∑ 𝔵 ∈ (ideals F (q ^ 200)).erase ⊤, ratio 𝔵 * ∑ 𝔠 ∈ ideals F (q ^ 200 / 𝔵.absNorm) with 𝔵 * 𝔠 ∈ T, term k (q ^ 350) (coprimeRestrict 𝔵 c) g 𝔠 ≤
      R * D * q ^ 400 / K ^ (0.05 : ℝ) * Z := by
    refine (sum_le_sum fun 𝔵 x => ?_).trans (sum_le_hasSum _ (by intros; positivity) (s.mul_left _))
    rw [mem_erase, mem_ideals] at x
    have N := one_le_absNorm x.2.1
    obtain e | ⟨𝔠, e⟩ := eq_empty_or_nonempty {𝔠 ∈ ideals F (q ^ 200 / 𝔵.absNorm) | 𝔵 * 𝔠 ∈ T}
    · rw [e, sum_empty, mul_zero]; positivity
    obtain ⟨𝔭, a, b⟩ := 𝔵.exists_le_maximal x.1
    have : K ≤ 𝔵.absNorm := le_of_not_ge fun h => (mem_filter.1 (l (mem_filter.1 e).2)).2 ⟨𝔭, a.isPrime, ne_bot_of_le_ne_bot x.2.1 b⟩
      (mem_primes.2 ((absNorm_le_of_dvd x.2.1 (Ideal.dvd_iff_le.2 b)).trans h)) ((Ideal.dvd_iff_le.2 b).mul_right _)
    have _ := ratio_nonneg 𝔵
    grw [sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => term_nonneg .., H d (m 𝔵) _ N x.2.2, r, this,
      show (1.1 : ℝ) = 0.04 + 0.05 + 1.01 by norm_num, rpow_add (by positivity), rpow_add (by positivity)]
    field_simp; rfl
  grw [d.sum_pair tk _ c (l.trans (filter_subset ..)), ← add_sum_erase _ _ top, b, P d (m ⊤) _
    (t.trans (l.trans (monotone_filter_right _ fun _ _ h v m => h v (sub m)))) fun _ m => big _ (t m),
    show coprimeRestrict ⊤ c = c by ext; simp [coprimeRestrict, ← Ideal.one_eq_top, isCoprime_one_right]]
  exact le_of_eq (by ring)

theorem detect {S : Finset (Place F)} {A : Series S} (h : A.IsCover) (z : 0 ≤ M) : ∃ B > (0 : ℝ), ∀ᶠ q : ℝ in atTop, ∀ c, mass (q ^ 350) c ≤ M →
    (∀ v : Place F, q ^ 298 ≤ pnorm v → pnorm v ≤ q ^ 302 → ∃ w ≥ (1 : ℝ), c v.asIdeal = w * A.trace v) →
      B⁻¹ ≤ share S B (q ^ 200) fun ψ t => B⁻¹ ≤ ‖poly (q ^ 350) c ψ t‖ := by
  obtain ⟨C, o, D, _, G⟩ := exists_detector h
  obtain ⟨k, tk, k0, -⟩ := HasExpansion.exists_kernel (F := F) 0
  replace k0 := norm_pos_iff.2 k0.ne'
  let w : ContDiffBump (-2 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have tw : IsTest fun x => (w x : ℂ) := ⟨Complex.ofRealCLM.contDiff.comp w.contDiff, w.hasCompactSupport.comp_left Complex.ofReal_zero⟩
  obtain ⟨E, H⟩ := sum_pair_le S tk o z
  obtain ⟨K, p, sub, R⟩ := many_rough F S (ε := 0.05) (by norm_num) ((2 + exp 4 * E) / (‖k 0‖ * D))
  obtain ⟨Λ, _, H⟩ := H K p sub
  replace p := rpow_pos_of_pos p 0.05
  generalize K ^ (0.05 : ℝ) = κ at *
  obtain ⟨B, H, b⟩ := (H.and (eventually_ge_atTop (max (exp 4) (exp 4 * Λ * κ)))).exists
  refine ⟨B, b.trans_lt' (by positivity), ?_⟩
  filter_upwards [G, (tendsto_pow_atTop (n := 200) (by simp)).eventually R, off_diagonal (primes F K) tk tw o z (inv_pos.2 p)] with q ⟨g, s, d, G⟩ R O c m a
  have Q := d.one_le
  let W (𝔮 : Ideal (𝓞 F)) := w (log (𝔮.absNorm / q ^ 200))
  let T := {𝔮 ∈ rough (primes F K) (q ^ 200) | W 𝔮 ≠ 0}
  have sup {𝔮} (n : 𝔮 ≠ ⊥) (h : W 𝔮 ≠ 0) : q ^ 200 ≤ exp 4 * 𝔮.absNorm ∧ 𝔮.absNorm ≤ q ^ 200 := by
    have := absNorm_pos n
    have : |log (𝔮.absNorm / q ^ 200) - -2| ≤ 2 := le_of_not_ge (mt w.zero_of_le_dist h)
    rw [abs_le, log_div (by positivity) (by positivity)] at this
    constructor <;> rw [← log_le_log_iff (by positivity) (by positivity)]
    · rw [log_mul (by positivity) (by positivity), log_exp]; linarith
    linarith
  replace R : _ ≤ ∑ 𝔮 ∈ T, W 𝔮 := R.trans <| by
    rw [sum_filter_ne_zero, cast_card]
    refine (sum_le_sum fun 𝔮 m => (w.one_of_mem_closedBall (x := log (Ideal.absNorm 𝔮 / q ^ 200)) ?_).ge).trans (sum_le_sum_of_subset_of_nonneg
      (sdiff_subset.trans (filter_subset_filter _ (Automorphic.ideals_mono (div_le_self (a := q ^ 200) (b := exp 1) (by positivity) (by simp))))) fun _ _ _ => w.nonneg)
    simp only [rough, Finset.mem_sdiff, mem_filter, mem_ideals] at m
    have := absNorm_pos m.1.1.1
    have u := log_le_log this m.1.1.2
    have l := log_le_log (by positivity) (le_of_not_ge fun h => m.2 ⟨⟨m.1.1.1, h⟩, m.1.2⟩)
    rw [log_div (by positivity) (by positivity)] at u l ⊢
    rw [log_exp] at u l
    exact (abs_le (b := (1 : ℝ))).2 ⟨by linarith, by linarith⟩
  have mem (𝔮) (m : 𝔮 ∈ T) : 𝔮 ≠ ⊥ ∧ ∀ v ∈ primes F K, ¬v.asIdeal ∣ 𝔮 := by
    simp only [T, rough, mem_filter, mem_ideals] at m; exact ⟨m.1.1.1, m.1.2⟩
  replace O := O d m
  rw [tsum_eq_sum (s := T) fun 𝔮 n => ite_eq_right_iff.2 fun h => mul_eq_zero_of_left (Complex.ofReal_eq_zero.2 (not_not.1 fun z =>
      n (mem_filter.2 ⟨mem_filter.2 ⟨mem_ideals.2 ⟨h.1, (sup h.1 z).2⟩, h.2⟩, z⟩))) _,
    sum_ite_of_true mem] at O
  have big (𝔮) (m : 𝔮 ∈ T) := (sup (mem 𝔮 m).1 (mem_filter.1 m).2).1
  replace H := H d m T (filter_subset ..) fun 𝔮 m => by grw [big 𝔮 m, ← b, ← le_max_left]
  have U : ‖∑ 𝔮 ∈ T, W 𝔮 * pair k (q ^ 350) c g 𝔮‖ ≤ exp 4 / q ^ 200 * ∑ 𝔮 ∈ T, 𝔮.absNorm * ‖pair k (q ^ 350) c g 𝔮‖ := by
    rw [mul_sum]
    refine norm_sum_le_of_le _ fun 𝔮 m => ?_
    rw [norm_mul, Complex.norm_of_nonneg w.nonneg, ← mul_assoc, div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (w.le_one.trans ((one_le_div (by positivity)).2 (big 𝔮 m))) (norm_nonneg _)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← Complex.ofReal_sum] at O
  have N : 0 ≤ ∑ 𝔮 ∈ T, W 𝔮 := sum_nonneg fun _ _ => w.nonneg
  replace O : ‖(∑ 𝔮 ∈ T, W 𝔮 : ℝ) * pair k (q ^ 350) c g ⊥‖ ≤ _ := (norm_le_norm_add_norm_sub ..).trans (add_le_add U O)
  grw [H, norm_mul, Complex.norm_of_nonneg N, HasExpansion.pair_bot, norm_mul, ← G c a, ← R] at O
  generalize share S B _ _ = x at O ⊢
  grw [← b, ← le_max_right]
  field_simp at O ⊢
  linarith

instance hasDetect : HasDetect F where
  out M h := (detect h (le_max_right M 0)).imp fun B h => ⟨h.1, by
    filter_upwards [(tendsto_rpow_atTop (y := 200⁻¹) (by simp)).eventually h.2, eventually_ge_atTop 0] with Q h z
    have p := rpow_nonneg z 200⁻¹
    rw [← rpow_inv_rpow z (y := 200) (by simp)]
    generalize Q ^ (200⁻¹ : ℝ) = q at h p
    simp only [← rpow_mul p, show (200 * (7 / 4) : ℝ) = 350 by norm_num, show (200 * 1.49 : ℝ) = 298 by norm_num, show (200 * 1.51 : ℝ) = 302 by norm_num]
    simp only [rpow_ofNat]
    exact fun c m => h c (le_max_of_le_left m)⟩

end SteinbergRankThree.Analysis.Detect
