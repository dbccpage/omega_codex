import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TateSenTheory.AxTateEstimate
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.HodgeTateWeights.TwistDefs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness

set_option maxHeartbeats 200000

noncomputable section

open PadicHodge

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.AxTateTraces

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def th : Ainf p →+* ℂ_[p] := (𝓞_ℂ_[p]).subtype.comp (θ p)

theorem theta_algebraMap_padicInt (c : ℤ_[p]) : th p (algebraMap ℤ_[p] (Ainf p) c) = algebraMap ℚ_[p] ℂ_[p] c := θ_alg c

theorem th_σ (g : Γ p) (a : Ainf p) : th p (σA g a) = σC g (th p a) := congrArg Subtype.val (θ_σA g a)

theorem th_le (a : Ainf p) : ‖th p a‖ ≤ 1 := (mem_padicComplexInt_iff_norm_le_one₃ _).1 (θ p a).2

theorem norm_prime_padicComplex₂₀ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]

theorem th_mv {ι : Type} [Fintype ι] (ψ : Matrix ι ι ℤ_[p]) (x : ι → Ainf p) (a : ι) :
    th p (mv (Ainf p) ψ x a) = mat ψ (fun b => th p (x b)) a := by
  change th p (∑ b, _) = ∑ b, _
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_eq_mul, map_mul, theta_algebraMap_padicInt, Algebra.smul_def]

theorem mem_J {S : Setting p (Γ p) (Ainf p)} (hI : S.I = RingHom.ker (θ p)) (n : ℕ) (a : Ainf p) :
    a ∈ S.J 1 n ↔ ‖th p a‖ ≤ (p : ℝ)⁻¹ ^ n := by
  rw [← norm_prime_padicComplex₂₀]
  refine Iff.trans ?_ (mem_span_p_pow_iff_norm_le n (θ p a))
  rw [Setting.J, hI, pow_one, sup_comm, Ideal.span_singleton_pow, Ideal.mem_span_singleton_sup, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨u, v, hv, rfl⟩
    exact ⟨θ p u, by rw [map_add, show θ p v = 0 from hv, add_zero, map_mul, map_pow, map_natCast]⟩
  · rintro ⟨u, hu⟩
    obtain ⟨u, rfl⟩ := θ_surj u
    refine ⟨u, a - u * p ^ n, ?_, by ring⟩
    rw [RingHom.mem_ker, map_sub, map_mul, map_pow, map_natCast, hu, sub_self]

theorem scale (e : ℕ) {y : ℂ_[p]} {δ : ℝ} (h : ‖y‖ ≤ (p : ℝ) ^ e * δ) : ‖(p : ℂ_[p]) ^ e * y‖ ≤ δ := by
  have := one_lt (p := p)
  rw [norm_mul, norm_pow, norm_prime_padicComplex₂₀, inv_pow, inv_mul_le_iff₀ (by positivity)]
  exact h

theorem sq_dvd (c : ℤ_[p]) : (p : ℤ_[p]) ^ 2 ∣ c ↔ ‖c‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, zpow_neg, zpow_natCast, inv_pow]

theorem sq_lt {c : ℤ_[p]} (h : (p : ℤ_[p]) ^ 2 ∣ c) : ‖c‖ < ‖(p : ℤ_[p])‖ := by
  have p1 := one_lt (p := p)
  have q0 : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  have q1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ p1
  rw [PadicInt.norm_p]
  exact ((sq_dvd c).1 h).trans_lt (by nlinarith)

theorem axTate_of (S : Setting p (Γ p) (Ainf p)) (hσ : ∀ g a, S.σ g a = σA g a) (hχ : ∀ g, (S.χ g : ℤ_[p]) = chi g)
    (hI : S.I = RingHom.ker (θ p)) : S.AxTate := by
  have p1 := one_lt (p := p)
  have q0 : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  have q1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ p1
  refine ⟨fun a h => ?_, fun c h => ?_, ⟨p, fun n a h => ?_⟩, ⟨p + 1, fun n ι _ _ γ ψ x hγ hψ h₁ h₂ a => ?_⟩, ?_⟩
  · rw [hI] at h ⊢
    have h' : th p (p * a) = 0 := congrArg Subtype.val (show θ p _ = 0 from h)
    rw [map_mul, map_natCast] at h'
    exact Subtype.ext ((mul_eq_zero.1 h').resolve_left p_ne_zero)
  · rw [mem_J hI, theta_algebraMap_padicInt, norm_algebraMap', pow_one] at h
    exact (PadicInt.norm_lt_one_iff_dvd c).1 (h.trans_lt q1)
  · obtain ⟨q, hq⟩ := ax_norm (pow_pos q0 n) (th p a) fun g => by
      have := (mem_J hI n _).1 (h g)
      rwa [map_sub, hσ, th_σ] at this
    have h₁ := scale p hq
    rw [mul_sub] at h₁
    have e : algebraMap ℚ_[p] ℂ_[p] (p ^ p * q) = p ^ p * algebraMap ℚ_[p] ℂ_[p] q := by rw [map_mul, map_pow, map_natCast]
    have h₂ : ‖(p : ℚ_[p]) ^ p * q‖ ≤ 1 := by
      have := sub_le (th_le ((p : Ainf p) ^ p * a)) (h₁.trans (pow_le_one₀ q0.le q1.le))
      rwa [map_mul, map_pow, map_natCast, sub_sub_cancel, ← e, norm_algebraMap'] at this
    obtain ⟨c, hc⟩ : ∃ c : ℤ_[p], (c : ℚ_[p]) = p ^ p * q := ⟨⟨_, h₂⟩, rfl⟩
    refine ⟨c, (mem_J hI n _).2 ?_⟩
    rwa [map_sub, theta_algebraMap_padicInt, map_mul, map_pow, map_natCast, hc, e]
  · rw [mem_J hI, map_mul, map_pow, map_natCast, th_mv, mat_sub_one]
    refine scale _ (tate_norm (γ := γ) (sq_lt (hχ γ ▸ hγ)) ψ (fun a b => (sq_dvd _).1 (hψ a b)) (pow_pos q0 n) _
      (fun a g hg => ?_) (fun a => ?_) a)
    · have := (mem_J hI n _).1 (h₁ g (Units.ext ((hχ g).trans hg)) a)
      rwa [map_sub, hσ, th_σ] at this
    · have := (mem_J hI n _).1 (h₂ a)
      rwa [map_sub, hσ, th_σ, th_mv] at this
  · obtain ⟨γ, h₁, h₂⟩ := exists_chi_ne (p := p) 1
    have h₃ : (p : ℤ_[p]) ^ 2 ∣ chi γ - 1 := Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 h₂)
    refine ⟨γ, by rw [Setting.Small, hχ]; exact h₃, fun j hj h => ?_⟩
    refine pow_ne_one' (sq_lt h₃) h₁ (Int.natAbs_ne_zero.2 hj) ?_
    rw [← hχ, ← Units.val_pow_eq_pow_val, pow_natAbs_eq_one.2 h, Units.val_one]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.AxTateTraces
