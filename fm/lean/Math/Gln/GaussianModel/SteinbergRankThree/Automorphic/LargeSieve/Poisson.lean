import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.CharacterCount
import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.CongruentIdeals

noncomputable section

namespace SteinbergRankThree.Analysis.Sieve

open NumberField Finset MeasureTheory Units.dirichletUnitTheorem ComplexConjugate Poisson
open GaussianFoundations.Statement.Hecke (arch)
open scoped Classical ComplexOrder

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {𝔮 𝔪 𝔫 : Ideal (𝓞 F)} {k : (InfinitePlace F → ℝ) → ℂ} {ψ : Hecke F} {μ ν : 𝓞 F}

theorem hat_le (N : ℕ) (h : IsTest k) : ∃ C ≥ 0, ∀ (ψ : Hecke F) t, ‖hat k ψ t‖ ≤ C / archSize ψ t ^ N :=
  (transform_le h N).imp fun _ h => ⟨h.1, by simp [hat_eq, archSize_eq_size, h.2]⟩

omit [IsTotallyReal F] in
theorem integrable_hat (ψ : Hecke F) (h : IsTest k) : Integrable (hat k ψ) := funext (hat_eq k ψ) ▸ integrable_line h _

theorem summable_signed (h : IsTest k) (e) (𝔮 : Ideal (𝓞 F)) : Summable fun ψ : signed e 𝔮 => ∫ t, ‖hat k ψ.1 t‖ := by
  obtain ⟨C, le⟩ := count_parities F {e}
  obtain ⟨D, -, decay⟩ := hat_le 2 h
  have : Summable fun ψ : signed e 𝔮 => ∫ t, (archSize ψ.1 t ^ 2)⁻¹ := summable_of_sum_le (c := C * totient 𝔮) (fun _ => by dsimp; positivity) fun s => by
    simpa using le 𝔮 (s.map (.subtype _)) (forall_mem_map.2 fun ψ _ => ⟨⟨ψ.2.2.2, mem_singleton.2 ψ.2.2.1⟩, ψ.2.1⟩)
  refine (this.mul_left D).of_nonneg_of_le (fun _ => by positivity) fun ψ => ?_
  rw [← integral_const_mul]
  exact integral_mono (integrable_hat _ h).norm ((integrable_archSize _).const_mul _) (decay _)

theorem summable_bounded (h : IsTest k) (e) (𝔮 : Ideal (𝓞 F)) {f : Hecke F → ℝ → ℂ} {C} (le : ∀ ψ t, ‖f ψ t‖ ≤ C) :
    Summable fun ψ : signed e 𝔮 => ∫ t, hat k ψ.1 t * f ψ t := ((summable_signed h e 𝔮).mul_right C).of_norm_bounded fun ψ => by
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le ((integrable_hat _ h).norm.mul_const _) (.of_forall fun _ => norm_mul_le_of_le le_rfl (le ..))

omit [IsTotallyReal F] in
theorem twistedChar_mul (ψ : Hecke F) (t) : twistedChar ψ t (𝔪 * 𝔫) = twistedChar ψ t 𝔪 * twistedChar ψ t 𝔫 := by
  simp [twistedChar, Complex.natCast_mul_natCast_cpow, div_mul_div_comm]

namespace Poisson

theorem Over.wave_span_singleton_eq {η : MulChar (𝓞 F ⧸ 𝔮) ℂ} {t e} (h : Over η t e ψ) (z : ν ≠ 0) (τ) :
    twistedChar ψ τ (.span {ν}) = η ν * arch (t - fun _ => τ) e (ν : F) := by
  have n : (ν : F) ≠ 0 := by simpa
  rw [twistedChar_eq, h.span _ z, arch_eq t e n, arch_eq (t - _) e n, sub_dotProduct, sub_eq_add_neg, cis_add, ← Automorphic.Family.prod_place,
    Real.log_prod (by simp [z])]
  simp [mul_assoc, cis, dotProduct, logs, mul_sum]

omit [IsTotallyReal F] in
theorem tsum_signed [Fintype (MulChar (𝓞 F ⧸ 𝔮) ℂ)] (n : 𝔮 ≠ ⊥) {e} {f : Hecke F → ℂ} (sum : Summable fun ψ : signed e 𝔮 => f ψ) {g : _ → _ → ℂ}
    (h : ∀ (η : MulChar (𝓞 F ⧸ 𝔮) ℂ) t (s : Finset (Hecke F)), (∀ ψ ∈ s, Over η t e ψ) → #s = classNumber F →
      (∀ 𝔟 : Ideal (𝓞 F), ¬𝔟.IsPrincipal → ∑ ψ ∈ s, ψ.χ 𝔟 = 0) → ∑ ψ ∈ s, f ψ = g η t) :
    ∑' ψ : signed e 𝔮, f ψ = ∑ η, ∑' t : dual (onUnits n η e), g η t := by
  choose s mem card zero using fun x : Σ η, dual (onUnits n η e) => (mem_dual_onUnits.1 x.2.2).2.exists_finset n
  have ov (x : Σ x, s x) := (mem _ _).1 x.2.2
  let E : (Σ x, s x) ≃ signed e 𝔮 := .ofBijective (fun x => ⟨x.2, (ov x).modulus, (ov x).parity, (congrFun (ov x).frequency _).trans x.1.2.2.1⟩) <| by
    constructor
    · rintro ⟨⟨η, t, a⟩, ψ, b⟩ ⟨⟨η', t', a'⟩, φ, c⟩ eq
      obtain rfl : ψ = φ := congr($eq.1)
      obtain rfl : t = t' := ((mem ..).1 b).frequency.symm.trans ((mem ..).1 c).frequency
      obtain rfl : η = η' := ((mem ..).1 b).unique ((mem ..).1 c)
      rfl
    rintro ⟨ψ, m, p, z⟩
    obtain ⟨η, o⟩ := exists_over m
    rw [p] at o
    exact ⟨⟨⟨η, ψ.t, mem_dual_onUnits.2 ⟨z, o.fits⟩⟩, ψ, (mem ..).2 o⟩, rfl⟩
  have := (E.hasSum_iff.2 sum.hasSum).sigma (g := fun x => g x.1 x.2) fun x =>
    h x.1 x.2 (s x) (fun ψ => (mem x ψ).1) (card x) (zero x) ▸ (s x).hasSum f
  rw [← this.tsum_eq, this.summable.tsum_sigma, tsum_fintype]

omit [IsTotallyReal F] in
theorem hasSum_generators {𝔞} (z : ν ≠ 0) (z' : μ ≠ 0) (o : ν - 1 ∈ 𝔮) (a : 𝔫 * 𝔞 = .span {ν}) (b : 𝔪 * 𝔞 = .span {μ}) (h : IsTest k) (c : F → ℂ) :
    HasSum (fun u : (𝓞 F)ˣ => if μ * u - 1 ∈ 𝔮 then c (μ / ν * u) * k (logs (μ / ν * u : F)) else 0)
      (∑' γ, if Links 𝔮 𝔪 𝔫 γ then c γ * k (logs γ) else 0) := by
  obtain ⟨R, le⟩ := exists_bound_of_compact h.compact
  have : Summable fun γ => if Links 𝔮 𝔪 𝔫 γ then c γ * k (logs γ) else 0 := summable_of_hasFiniteSupport <|
    (finite_links (GaussianFoundations.Statement.Hecke.ne_bot_of_mul a z).1 R).subset fun γ n => (ite_ne_right_iff.1 n).imp_right fun n => le γ (right_ne_zero_of_mul n)
  have inj : Function.Injective fun u : (𝓞 F)ˣ => (μ / ν * u : F) := fun u v e => Units.coe_injective F (mul_left_cancel₀ (by simp [z, z']) e)
  have key (u : (𝓞 F)ˣ) (x : 𝓞 F) : (x : F) = μ / ν * u * ν ↔ x = μ * u := by
    rw [mul_right_comm, div_mul_cancel₀ _ (by simpa), RingOfIntegers.ext_iff]; rfl
  refine ((inj.hasSum_iff fun γ n => ite_eq_right fun l => n ?_).2 this.hasSum).congr_fun fun u => ?_
  · obtain ⟨x, e, s, -⟩ := (links_iff z o a).1 l
    exact (Ideal.span_singleton_eq_span_singleton.1 (b.symm.trans s)).imp fun u h => mul_right_cancel₀ (by simpa) (((key u x).2 h.symm).symm.trans e)
  simp only [Function.comp, links_iff z o a, key, exists_eq_left, b, Ideal.span_singleton_mul_right_unit u.isUnit, true_and]

end Poisson

variable (F) in
theorem exists_density : ∃ c > (0 : ℝ), ∀ {k}, IsTest k → ∀ {𝔮 𝔪 𝔫 : Ideal (𝓞 F)}, 𝔮 ≠ ⊥ → 𝔪 ≠ ⊥ → 𝔫 ≠ ⊥ → IsCoprime 𝔫 𝔮 → ∀ e,
    (c / totient 𝔮 : ℝ) * ∑' ψ : signed e 𝔮, ∫ t, hat k ψ t * (twistedChar ψ t 𝔪 * conj (twistedChar ψ t 𝔫)) =
      ∑' γ : F, if Links 𝔮 𝔪 𝔫 γ then sign e γ * k (logs γ) else 0 := by
  obtain ⟨J, pos, poisson⟩ := poisson_units F
  have := classNumber_pos F
  refine ⟨(classNumber F * J)⁻¹, by positivity, fun {k} h 𝔮 𝔪 𝔫 q m n c e => ?_⟩
  have := Ideal.finiteQuotientOfFreeOfNeBot 𝔮 q
  have := Fintype.ofFinite (MulChar (𝓞 F ⧸ 𝔮) ℂ)
  obtain ⟨ν, 𝔞, z, o, -, a⟩ := GaussianFoundations.Statement.Hecke.exists_partner n c q le_rfl
  have sum := summable_bounded h e 𝔮 (f := fun ψ t => twistedChar ψ t 𝔪 * conj (twistedChar ψ t 𝔫)) fun ψ t =>
    norm_mul_le_of_le (norm_twistedChar_le ..) ((RCLike.norm_conj _).trans_le (norm_twistedChar_le ..))
  have move {η : MulChar (𝓞 F ⧸ 𝔮) ℂ} {t ψ} (v : Over η t e ψ) (τ) :
      twistedChar ψ τ 𝔪 * conj (twistedChar ψ τ 𝔫) = twistedChar ψ τ (𝔪 * 𝔞) * arch (t - fun _ => τ) e (ν : F)⁻¹ := by
    have one : twistedChar ψ τ 𝔫 * conj (twistedChar ψ τ 𝔫) = 1 := by
      rw [Complex.mul_conj', twistedChar_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, ψ.norm_eq _ n (v.modulus ▸ c)]; simp
    have : twistedChar ψ τ 𝔫 * twistedChar ψ τ 𝔞 * arch (t - fun _ => τ) e (ν : F)⁻¹ = 1 := by
      rw [← twistedChar_mul, a, v.wave_span_singleton_eq z, mul_assoc, ← map_mul]; simp [z, Ideal.Quotient.eq.2 o]
    rw [twistedChar_mul]; grind
  by_cases p : (𝔪 * 𝔞).IsPrincipal; swap
  · have (γ : F) : ¬Links 𝔮 𝔪 𝔫 γ := fun l => p ⟨((links_iff z o a).1 l).imp fun _ h => h.2.1⟩
    rw [tsum_signed q (f := fun ψ => ∫ t, hat k ψ t * (twistedChar ψ t 𝔪 * conj (twistedChar ψ t 𝔫))) sum (g := fun _ _ => 0) fun η t s v _ zero => ?_]; simp [this]
    rw [← zero_mul (∫ τ : ℝ, transform k (t - fun _ => τ) * arch (t - fun _ => τ) e (ν : F)⁻¹ / ((𝔪 * 𝔞).absNorm : ℂ) ^ (τ * Complex.I)), ← zero _ p, sum_mul]
    refine sum_congr rfl fun ψ m => ?_
    simp only [← integral_const_mul, move (v ψ m), hat_eq, (v ψ m).frequency]
    congr! 2; rw [twistedChar]; ring
  obtain ⟨μ, b : _ = Ideal.span _⟩ := p
  have z' : μ ≠ 0 := by rintro rfl; simp [m, (GaussianFoundations.Statement.Hecke.ne_bot_of_mul a z).2] at b
  rw [tsum_signed q (f := fun ψ => ∫ t, hat k ψ t * (twistedChar ψ t 𝔪 * conj (twistedChar ψ t 𝔫))) sum
    (g := fun η t => classNumber F * (η μ * arch 0 e (μ / ν : F) * slice k (logs (μ / ν : F)) t)) fun η t s v card _ => by
      rw [← card, ← nsmul_eq_mul]
      refine sum_eq_card_nsmul fun ψ m => ?_
      simp only [Poisson.slice, ← integral_const_mul, move (v ψ m), hat_eq, (v ψ m).frequency, b, (v ψ m).wave_span_singleton_eq z']
      congr! 2
      rw [mul_assoc (η _), ← map_mul, ← div_eq_mul_inv, arch_eq (t - _) e (by simp [z, z'])]; ring]
  have add (u : (𝓞 F)ˣ) : logs (μ / ν * u : F) = logs (μ / ν : F) + logs (u : F) := by ext; simp [logs, Real.log_mul, z, z']
  have each (η) : Summable fun u => onUnits q η e u * k (logs (μ / ν : F) + logs (u : F)) :=
    .of_norm (by simpa [add] using (hasSum_generators (𝔮 := ⊤) z z' trivial a b h 1).summable.norm)
  simp only [tsum_mul_left, fun η => (poisson h _ _ (each η).hasSum).tsum_eq]
  refine ((hasSum_sum fun η _ => (((each η).hasSum.mul_left _).mul_left _).mul_left _).mul_left _).unique
    ((hasSum_generators z z' o a b h (sign e)).congr_fun fun u => ?_)
  have := totient_pos q
  have orth := Automorphic.Fourth.Resolve.sum_mulChar (Ideal.Quotient.mk 𝔮 (μ * u)) (Ideal.Quotient.mk 𝔮 1)
  rw [Ideal.Quotient.eq] at orth
  calc _ = (∑ η : MulChar (𝓞 F ⧸ 𝔮) ℂ, η (Ideal.Quotient.mk 𝔮 (μ * u)) * conj (η (Ideal.Quotient.mk 𝔮 1))) *
        (sign e (μ / ν * u : F) * k (logs (μ / ν * u : F)) / totient 𝔮) := by
        rw [mul_sum, sum_mul]; congr! 1
        have : (J : ℂ) ≠ 0 := mod_cast pos.ne'
        have : (classNumber F : ℂ) ≠ 0 := mod_cast classNumber_ne_zero F
        simp [coe_onUnits, sign_eq, add]; field_simp
    _ = _ := by rw [orth, ← totient]; simp [mul_div_cancel₀ _ (mod_cast this.ne' : (totient 𝔮 : ℂ) ≠ 0)]

variable (F) in
theorem density_spec : 0 < density F ∧ ∀ k, IsTest k → ∀ 𝔮 𝔪 𝔫 : Ideal (𝓞 F), 𝔮 ≠ ⊥ → 𝔪 ≠ ⊥ → 𝔫 ≠ ⊥ → IsCoprime 𝔫 𝔮 →
    (density F / totient 𝔮 : ℝ) * ∑' ψ : evens 𝔮, ∫ t, hat k ψ t * (twistedChar ψ t 𝔪 * conj (twistedChar ψ t 𝔫)) = link k 𝔮 𝔪 𝔫 := by
  unfold density
  apply Classical.epsilon_spec (p := fun c : ℝ => 0 < c ∧ ∀ k, IsTest k → ∀ 𝔮 𝔪 𝔫 : Ideal (𝓞 F), 𝔮 ≠ ⊥ → 𝔪 ≠ ⊥ → 𝔫 ≠ ⊥ → IsCoprime 𝔫 𝔮 →
    (c / totient 𝔮 : ℝ) * ∑' ψ : evens 𝔮, ∫ t, hat k ψ t * (twistedChar ψ t 𝔪 * conj (twistedChar ψ t 𝔫)) = link k 𝔮 𝔪 𝔫)
  exact (exists_density F).imp fun _ h => ⟨h.1, fun k t _ _ _ q m n c => (h.2 t q m n c 0).trans (by simp [sign]; rfl)⟩

theorem tsum_waves (e) (h : IsTest k) (q : 𝔮 ≠ ⊥) (m : 𝔪 ≠ ⊥) (n : 𝔫 ≠ ⊥) (c : IsCoprime 𝔫 𝔮) :
    (density F / totient 𝔮 : ℝ) * ∑' ψ : signed e 𝔮, ∫ t, hat k ψ t * (twistedChar ψ t 𝔪 * conj (twistedChar ψ t 𝔫)) =
      ∑' γ : F, if Links 𝔮 𝔪 𝔫 γ then sign e γ * k (logs γ) else 0 := by
  obtain ⟨d, -, eq⟩ := exists_density F
  suffices d = density F from this ▸ eq h q m n c e
  obtain ⟨k, h, p, -⟩ := exists_kernel (F := F) 0
  obtain ⟨C, short⟩ := link_short h
  obtain ⟨𝔮, q, lt⟩ : ∃ 𝔮 : Ideal (𝓞 F), 𝔮 ≠ ⊥ ∧ C < 𝔮.absNorm := by
    obtain ⟨v, n, p⟩ := Ring.not_isField_iff_exists_prime.1 (RingOfIntegers.not_isField F)
    obtain ⟨j, lt⟩ := pow_unbounded_of_one_lt C (Nat.one_lt_cast.2 (Automorphic.one_lt_pnorm ⟨v, p, n⟩))
    exact ⟨v ^ j, pow_ne_zero _ n, by rwa [map_pow, Nat.cast_pow]⟩
  have c : IsCoprime ⊤ 𝔮 := (GaussianFoundations.Statement.Hecke.coprime_top _).symm
  have a := (density_spec F).2 k h 𝔮 ⊤ ⊤ q top_ne_bot top_ne_bot c
  have b := (eq h q top_ne_bot top_ne_bot c 0).trans (by simp [sign]; rfl : _ = link k 𝔮 ⊤ ⊤)
  rw [short _ _ _ top_ne_bot (by simpa), ite_eq_left rfl] at a b
  exact (div_left_inj' (totient_pos q).ne').1 (Complex.ofReal_injective (mul_right_cancel₀ (right_ne_zero_of_mul (a.trans_ne p.ne')) (b.trans a.symm)))

theorem hasSum_signed (e) (h : IsTest k) (q : 𝔮 ≠ ⊥) (m : 𝔪 ≠ ⊥) (n : 𝔫 ≠ ⊥) (c : IsCoprime 𝔫 𝔮) :
    HasSum (fun ψ : signed e 𝔮 => (density F / totient 𝔮 : ℝ) * ∫ t, hat k ψ t * (twistedChar ψ t 𝔪 * conj (twistedChar ψ t 𝔫)))
      (∑' γ : F, if Links 𝔮 𝔪 𝔫 γ then sign e γ * k (logs γ) else 0) := tsum_waves e h q m n c ▸
  (summable_bounded h e 𝔮 (f := fun ψ t => twistedChar ψ t 𝔪 * conj (twistedChar ψ t 𝔫)) fun _ _ =>
    norm_mul_le_of_le (norm_twistedChar_le ..) ((RCLike.norm_conj _).trans_le (norm_twistedChar_le ..))).hasSum.mul_left _

end SteinbergRankThree.Analysis.Sieve
