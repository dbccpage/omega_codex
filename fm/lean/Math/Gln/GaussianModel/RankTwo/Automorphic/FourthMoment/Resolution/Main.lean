import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.Resolution.ConeExpansion
import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.Resolution.ResidueCharacterOrthogonality
import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.QuadraticCharacters

noncomputable section
namespace Automorphic.Fourth
open NumberField Finset Module ComplexConjugate Classical
open GaussianFoundations.Statement.Hecke hiding absNorm_pos
open Real (log)
variable {F : Type} [Field F] [NumberField F] {a : Ideal (𝓞 F) → ℂ} {𝔞 𝔮 : Ideal (𝓞 F)}
namespace Resolve

theorem archSize_le (ψ : Hecke F) (ξ) : archSize ψ 0 / size ξ ≤ (2 * (1 + ‖typeOf ψ.t ψ.n - ξ‖)) ^ finrank ℚ F := by
  rw [size, div_le_iff₀ (by positivity), ← InfinitePlace.sum_mult_eq, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, archSize]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun v _ => ?_
  rw [← mul_pow]; gcongr
  have t : |0 - ψ.t v / v.mult| ≤ ‖typeOf ψ.t ψ.n v‖ := by
    grw [zero_sub, abs_neg, abs_div, Nat.abs_cast, ← InfinitePlace.one_le_mult, div_one]; exact Complex.abs_re_le_norm (typeOf ψ.t ψ.n v)
  have n : (if v.IsReal then 0 else |(ψ.n v : ℝ)|) ≤ ‖typeOf ψ.t ψ.n v‖ := by
    split; simp; exact (abs_neg _).ge.trans (Complex.abs_im_le_norm (typeOf ψ.t ψ.n v))
  have d : ‖typeOf ψ.t ψ.n v - ξ v‖ ≤ _ := norm_le_pi_norm (typeOf ψ.t ψ.n - ξ) v
  linarith [norm_sub_norm_le (typeOf ψ.t ψ.n v) (ξ v), mul_nonneg (norm_nonneg (typeOf ψ.t ψ.n - ξ)) (norm_nonneg (ξ v))]

variable (a) in
theorem exists_piece (n : 𝔞 ≠ ⊥) (A : ℕ) : ∃ C > 0, ∀ 𝔡 ≠ ⊥, ∀ 𝔨 𝔠, ∀ χ ∈ chars 𝔠, ∀ θ : 𝓞 F → ℂ, (∀ ψ : Hecke F, ψ.fin = χ → ∃ u, ‖u‖ ≤ 1 ∧ ∀ ν ≠ 0,
      θ ν * arch ψ.t ψ.n (ν : F) = u * dilate (𝔞 * 𝔡) (fun 𝔫 => if IsCoprime 𝔫 𝔨 then ψ.χ 𝔫 else 0) (.span {ν})) →
    ∀ ξ G, HasCompactSupport G → ∃ ψ : Hecke F, (ψ.Primitive ∧ ψ.𝔪 = 𝔠 ∧ ψ.fin = χ ∧ drift ψ = pitch ξ) ∧
      ‖∑' ν, θ ν * spread a 𝔞 ν * plane ξ (logs 0 ν) * G (pos ν)‖ * (1 + archSize ψ 0 / size ξ) ^ A ≤
        C * ‖hsum (fun 𝔫 => if IsCoprime 𝔫 𝔨 then a (𝔡 * 𝔫) else 0) ψ fun x => G (x + log (𝔞 * 𝔡).absNorm)‖ := by
  obtain ⟨D, near⟩ := exists_near F
  obtain ⟨C, ex⟩ := unramified F D (finrank ℚ F * A)
  set K := (2 * (2 * (1 + D)) ^ finrank ℚ F) ^ A
  obtain ⟨B, p, lt⟩ : ∃ B > 0, C * K < B := ⟨|C * K| + 1, by positivity, by linarith [le_abs_self (C * K)]⟩
  refine ⟨B, p, fun 𝔡 d 𝔨 𝔠 χ m θ h ξ G g => ?_⟩
  obtain ⟨η, prim, rfl, rfl⟩ := mem_chars.1 m
  obtain ⟨ψ, mod, fin, le⟩ := (exists_mulChar η).choose_spec ▸ near _ η.ne_bot (exists_mulChar η).choose ξ
  have good (φ : Hecke F) (top : φ.𝔪 = ⊤) (e : drift φ = pitch (ξ - typeOf ψ.t ψ.n)) :
      (ψ * φ).Primitive ∧ (ψ * φ).𝔪 = η.𝔪 ∧ (ψ * φ).fin = η.fin ∧ drift (ψ * φ) = pitch ξ := by
    have m : (ψ * φ).𝔪 = ψ.𝔪 := by simp [top]
    have f : (ψ * φ).fin = ψ.fin := funext fun ν => by
      obtain ⟨μ, z, c⟩ := exists_ne_zero ψ.ne_bot ν
      rw [← ψ.fin_congr c, ← fin_congr _ (m.ge c), fin_eq _ z, fin_eq _ z, raw, mul_χ, φ.eq_arch z (top.ge trivial), mul_t, mul_n,
        arch_add (by simpa), mul_div_mul_right _ _ (arch_ne_zero (by simpa)), raw]
    refine ⟨by rwa [primitive_iff, m, f, mod, fin, ← primitive_iff], m.trans mod, f.trans fin, ?_⟩
    simp [drift, pitch, typeOf, sum_add_distrib] at e ⊢; linear_combination e
  set S := ‖∑' ν, θ ν * spread a 𝔞 ν * plane ξ (logs 0 ν) * G (pos ν)‖
  by_contra! no
  have z : 0 < S := (norm_nonneg _).lt_of_ne' fun (e : S = 0) => (no _ (good (power (pitch (ξ - typeOf ψ.t ψ.n)) ⊤ top_ne_bot) rfl (by
    simp [drift, ← mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, finrank_pos.ne']))).not_ge (by rw [e, zero_mul]; positivity)
  obtain ⟨u, one, eq⟩ := h ψ fin
  obtain ⟨X, s⟩ := exists_ideals (F := F) (g.comp_homeomorph (.addRight (log (𝔞 * 𝔡).absNorm)))
  have pos := (norm_nonneg _).trans le
  have := ex _ le (𝔞 * 𝔡) (mul_ne_zero n d) (β := fun 𝔫 => (if IsCoprime 𝔫 𝔨 then a (𝔡 * 𝔫) else 0) * ψ.χ 𝔫 * G (log 𝔫.absNorm + log (𝔞 * 𝔡).absNorm))
    (S * K / B) (by positivity) (fun 𝔫 n z => s 𝔫 n (right_ne_zero_of_mul z)) fun φ top e => by
      rw [div_mul_eq_mul_div, le_div_iff₀' p]
      refine le_of_eq_of_le (by unfold hsum; congr! 4; rw [mul_χ]; ring) ((no _ (good φ top e)).le.trans ?_)
      rw [mul_assoc, pow_mul, ← mul_pow]; gcongr S * ?_ ^ A
      · unfold archSize size; positivity
      have k : 1 ≤ (2 * ((1 + D) * (1 + ‖typeOf φ.t φ.n‖))) ^ finrank ℚ F := one_le_pow₀ (by nlinarith [norm_nonneg (typeOf φ.t φ.n)])
      grw [archSize_le, show 1 + ‖typeOf (ψ * φ).t (ψ * φ).n - ξ‖ ≤ (1 + D) * (1 + ‖typeOf φ.t φ.n‖) from ?_]
      · simp only [mul_pow] at k ⊢; linarith
      grw [show typeOf (ψ * φ).t (ψ * φ).n - ξ = typeOf φ.t φ.n - (ξ - typeOf ψ.t ψ.n) by ext v; apply Complex.ext <;> simp [typeOf] <;> ring, norm_sub_le, le]
      nlinarith [norm_nonneg (typeOf φ.t φ.n)]
  refine lt.not_ge (le_of_mul_le_mul_left ?_ z)
  suffices S ≤ 1 * (C * (S * K / B)) by grw [show S * B ≤ _ from mul_le_mul_of_nonneg_right this p.le]; field_simp; rfl
  refine le_of_eq_of_le (congrArg norm ((tsum_congr fun ν => ?_).trans tsum_mul_left)) (norm_mul_le_of_le one this)
  unfold spread; split_ifs with z; simp
  have e := eq ν z
  rw [show plane ξ (logs 0 ν) = arch ψ.t ψ.n (ν : F) * plane (ξ - typeOf ψ.t ψ.n) (logs 0 ν) by rw [(isLog_logs z).arch, ← add_plane, add_sub_cancel],
    mul_mul_mul_comm (θ ν), e]
  by_cases v : 𝔞 * 𝔡 ∣ .span {ν}; swap; simp [dilate_of_not_dvd v]
  obtain ⟨𝔫, v⟩ := v
  rw [Fourth.pos, v, dilate_mul (mul_ne_zero n d), dilate_mul (mul_ne_zero n d), map_mul _ _ 𝔫, Nat.cast_mul,
    Real.log_mul (absNorm_pos (mul_ne_zero n d)).ne' (absNorm_pos (ne_bot_of_mul v.symm z).2).ne', mul_assoc 𝔞, dilate_mul n, add_comm]
  split_ifs <;> ring

theorem sum_triples (h : 𝔮 ≠ ⊥) (f : _ → ℂ) : ∑ x ∈ triples 𝔮, f x = ∑ x ∈ pairs 𝔮, ∑ y ∈ pairs x.2, f ((x.1, y.1), y.2) := by
  have (x : Σ _, _) : x ∈ (pairs 𝔮).sigma (pairs ·.2) ↔ x.1.1 * x.1.2 = 𝔮 ∧ x.2.1 * x.2.2 = x.1.2 := by
    rw [mem_sigma, mem_pairs h]; exact and_congr_right fun e => mem_pairs (right_ne_zero_of_mul (e.trans_ne h))
  rw [sum_sigma']
  refine sum_nbij' (fun x => ⟨(x.1.1, x.1.2 * x.2), (x.1.2, x.2)⟩) (fun x => ((x.1.1, x.2.1), x.2.2)) ?_ ?_ ?_ ?_ ?_ <;>
    simp +contextual [this, mem_triples h, mul_assoc, -mem_sigma]

theorem sum_common (n : 𝔞 ≠ ⊥) (h : 𝔮 ≠ ⊥) {ν} (m : ν ∈ 𝔞) : ∑ x ∈ pairs 𝔮, (if .span {ν} ⊔ 𝔞 * 𝔮 = 𝔞 * x.1 then 1 else 0) = (1 : ℂ) := by
  obtain ⟨𝔫, e⟩ := Ideal.dvd_span_singleton.2 m
  obtain ⟨𝔪, k⟩ : 𝔫 ⊔ 𝔮 ∣ 𝔮 := Ideal.dvd_iff_le.2 le_sup_right
  simp only [e, ← Ideal.mul_sup, mul_right_inj' (a := 𝔞) n]
  rw [sum_eq_single_of_mem (_, 𝔪) ((mem_pairs h).2 k.symm), ite_eq_left rfl]
  exact fun x m z => ite_eq_right fun e => z (Prod.ext e.symm (mul_left_cancel₀ (left_ne_zero_of_mul (k.symm.trans_ne h)) (by rw [← k, e, (mem_pairs h).1 m])))

end Resolve

open Resolve in
theorem exists_resolution (h : Removable a) (n : 𝔞 ≠ ⊥) (A) : Nonempty (Resolution a 𝔞 A) := by
  obtain ⟨ρ, pos, ⟨σ, lt, sum⟩, rem⟩ := h
  obtain ⟨C, p, piece⟩ := exists_piece a n A
  obtain ⟨D, -, div⟩ := card_divisors_le F (sub_pos.2 lt)
  choose! θ orth eq using fun 𝔟 𝔪 : Ideal (𝓞 F) => exists_local (𝔟 := 𝔟) (𝔪 := 𝔪)
  let w (x : Ideal (𝓞 F) × Ideal (𝓞 F)) := C ^ 2 * (ρ x.1 ^ 2 / x.1.absNorm ^ 2 * (ρ x.2 ^ 2 / (x.2.absNorm * totient x.2)))
  let s (x : Ideal (𝓞 F) × Ideal (𝓞 F)) (𝔠) := √(totient x.2 * totient 𝔠 / totient (x.2 * 𝔠) : ℝ) / (C * (ρ x.1 * ρ x.2))
  refine ⟨w, fun _ => by positivity, .mul_left _ (Summable.mul_of_nonneg (f := fun 𝔫 => ρ 𝔫 ^ 2 / 𝔫.absNorm ^ 2)
    (g := fun 𝔫 => ρ 𝔫 ^ 2 / (𝔫.absNorm * totient 𝔫)) (sum.of_nonneg_of_le (fun _ => by positivity) fun 𝔫 => ?_)
    ((sum.mul_left D).of_norm_bounded_eventually ((Filter.eventually_cofinite_ne ⊥).mono fun 𝔫 z => ?_)) (fun _ => by positivity) fun _ => by positivity),
    fun x 𝔠 χ ν => s x 𝔠 * θ (𝔞 * x.1) (x.2 * 𝔠) x.2 χ ν, fun 𝔮 q μ _ ν m _ _ => ?_, fun x d k 𝔠 χ m ξ G g => ?_⟩
  · rcases eq_or_ne 𝔫 ⊥ with rfl | z
    · simp; positivity
    have := one_le_absNorm z
    rw [← Real.rpow_two 𝔫.absNorm]; gcongr
  · have := Ideal.finiteQuotientOfFreeOfNeBot 𝔫 z
    have := Fintype.ofFinite (𝓞 F ⧸ 𝔫)
    have := totient_pos z
    have p := absNorm_pos z
    have le : (𝔫.absNorm : ℝ) ≤ totient 𝔫 * #(divisors 𝔫) := mod_cast Sums.absNorm_le_totient z
    grw [div, Real.rpow_sub p, Real.rpow_two] at le
    rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv, mul_div_left_comm]; gcongr
    field_simp at le ⊢; linarith
  · rw [sum_triples q, sum_congr rfl (g := fun x => if .span {ν} ⊔ 𝔞 * 𝔮 = 𝔞 * x.1 ∧ μ - ν ∈ 𝔞 * 𝔮 then 1 else 0)]
    · split_ifs with e
      · simp only [e, and_true, sum_common n q m]
      · simp [e]
    rintro ⟨𝔡, 𝔪⟩ e
    obtain rfl := (mem_pairs q).1 e
    obtain ⟨d, z⟩ : 𝔡 ≠ ⊥ ∧ 𝔪 ≠ ⊥ := mul_ne_zero_iff.1 q
    refine mul_right_cancel₀ (b := (totient 𝔪 : ℂ)) (mod_cast (totient_pos z).ne') ?_
    rw [boole_mul, ← mul_assoc, ← orth _ _ (mul_ne_zero n d) z, sum_mul]
    refine sum_congr rfl fun (𝔨, 𝔠) e => ?_
    obtain rfl := (mem_pairs z).1 e
    obtain ⟨k, c⟩ : 𝔨 ≠ ⊥ ∧ 𝔠 ≠ ⊥ := mul_ne_zero_iff.1 z
    have : w (𝔡, 𝔨) * 𝔡.absNorm ^ 2 * 𝔨.absNorm / totient 𝔠 * s (𝔡, 𝔨) 𝔠 ^ 2 * totient (𝔨 * 𝔠) = 1 := by
      have := absNorm_pos d; have := absNorm_pos k; have := totient_pos k; have := totient_pos c; have := totient_pos z; have := pos _ d; have := pos _ k
      simp only [w, s, div_pow]; rw [Real.sq_sqrt (by positivity)]; field_simp
    rw [mul_sum, sum_mul]; refine sum_congr rfl fun χ _ => ?_
    have := congrArg Complex.ofReal this
    rw [map_mul conj, Complex.conj_ofReal]; push_cast at this ⊢; linear_combination θ (𝔞 * 𝔡) (𝔨 * 𝔠) 𝔨 χ μ * conj (θ (𝔞 * 𝔡) (𝔨 * 𝔠) 𝔨 χ ν) * this
  have c : 𝔠 ≠ ⊥ := by obtain ⟨ψ, -, rfl, -⟩ := mem_chars.1 m; exact ψ.ne_bot
  obtain ⟨ψ, good, le⟩ := piece _ d x.2 𝔠 χ m (θ (𝔞 * x.1) (x.2 * 𝔠) x.2 χ)
    (fun ψ e => e ▸ eq _ _ (mul_ne_zero n d) (mul_ne_zero k c) _ (dvd_mul_right ..) ψ) ξ G g
  obtain ⟨ℓ, l, r⟩ := rem _ d _ k ψ (fun y => G (y + log (𝔞 * x.1).absNorm)) (g.comp_homeomorph (.addRight _))
  refine ⟨ψ, good, ℓ + log (𝔞 * x.1).absNorm,
    le_add_of_nonneg_of_le l (Real.log_le_log (absNorm_pos d) (absNorm_le_of_dvd (mul_ne_zero n d) (dvd_mul_left ..))), ?_⟩
  have := pos _ d; have := pos _ k
  simp only [mul_assoc (s x 𝔠 : ℂ), tsum_mul_left, ← add_assoc]
  grw [norm_mul, mul_assoc, le, r, Complex.norm_of_nonneg (by positivity)]; unfold s
  grw [Real.sqrt_le_one.2 (div_le_one_of_le₀ (totient_mul_le k c) (by simp))]; field_simp; rfl

end Automorphic.Fourth
