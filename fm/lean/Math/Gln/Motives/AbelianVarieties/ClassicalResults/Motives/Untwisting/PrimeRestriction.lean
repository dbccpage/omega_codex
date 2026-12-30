import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Prime
import Gln.Results.Clauses.AbelianVarieties.InfinitePlaces.DeterminantValuation

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Hodge
open ShtukaTheory.Abelian NumberField IsDedekindDomain Filter
open MainClauses.AbelianCuspForms (Place ResidueFieldCard₂)

variable {p : ℕ} {v : AbsoluteValue Qbar ℝ}

section
variable {F : Type} [Field F]

def intTo (s : F →+* Qbar) : 𝓞 F →+* Qbar := s.comp (algebraMap (𝓞 F) F)

theorem intTo_le_one (h : IsPrimeOver p v) (s : F →+* Qbar) (x : 𝓞 F) : v (intTo s x) ≤ 1 :=
  h.abs_le_one (map_isIntegral_int s x.2)

def idealAt (h : IsPrimeOver p v) (s : F →+* Qbar) : Ideal (𝓞 F) where
  carrier := {x | v (intTo s x) < 1}
  zero_mem' := by simp
  add_mem' {x y} a b := by
    change v (intTo s (x + y)) < 1
    rw [map_add]
    exact (h.ultra _ _).trans_lt (max_lt a b)
  smul_mem' c x a := by
    change v (intTo s (c * x)) < 1
    rw [map_mul, map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) (intTo_le_one h s c)).trans_lt a

theorem mem_idealAt (h : IsPrimeOver p v) (s : F →+* Qbar) {x : 𝓞 F} : x ∈ idealAt h s ↔ v (intTo s x) < 1 := Iff.rfl

theorem idealAt_isPrime (h : IsPrimeOver p v) (s : F →+* Qbar) : (idealAt h s).IsPrime := by
  refine ⟨by simp [Ideal.ne_top_iff_one, mem_idealAt], fun {x y} e => ?_⟩
  simp only [mem_idealAt, map_mul] at e ⊢
  by_contra! n
  exact (one_le_mul_of_one_le_of_one_le n.1 n.2).not_gt e

theorem p_mem_idealAt (h : IsPrimeOver p v) (s : F →+* Qbar) : (p : 𝓞 F) ∈ idealAt h s := by
  have one : (1 : ℝ) < p := by exact_mod_cast h.prime.one_lt
  rw [mem_idealAt, map_natCast, h.apply_eq]
  exact inv_lt_one_of_one_lt₀ one

end

variable {N : Type} [Field N] [NumberField N]

def placeAt (h : IsPrimeOver p v) (s : N →+* Qbar) : Place N where
  asIdeal := idealAt h s
  isPrime := idealAt_isPrime h s
  ne_bot e := h.prime.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (e ▸ p_mem_idealAt h s)))

theorem abs_le_one_of_valuation (h : IsPrimeOver p v) (s : N →+* Qbar) {y : N}
    (hy : (placeAt h s).valuation N y ≤ 1) : v (s y) ≤ 1 := by
  obtain ⟨a, ⟨b, hb⟩, e⟩ := (placeAt h s).exists_primeCompl_mul_eq_of_integer y hy
  have hb' : v (intTo s b) = 1 := (intTo_le_one h s b).antisymm (not_lt.1 hb)
  have e' : s y * intTo s b = intTo s a := (map_mul s _ _).symm.trans (congrArg s e)
  have := intTo_le_one h s a
  rwa [← e', map_mul, hb', mul_one] at this

theorem abs_eq_of_valuation (h : IsPrimeOver p v) (s : N →+* Qbar) {x y : N}
    (e : (placeAt h s).valuation N x = (placeAt h s).valuation N y) : v (s x) = v (s y) := by
  have key {x y : N} (e : (placeAt h s).valuation N x = (placeAt h s).valuation N y) : v (s x) ≤ v (s y) := by
    rcases eq_or_ne y 0 with rfl | hy
    · obtain rfl : x = 0 := by simpa using e
      exact le_rfl
    · have := abs_le_one_of_valuation h s (y := x / y) (by rw [map_div₀, e]; exact div_self_le_one _)
      rwa [map_div₀, map_div₀, div_le_one (v.pos ((map_ne_zero s).2 hy))] at this
  exact (key e).antisymm (key e.symm)

theorem norm_placeAt_eq_of_frobenius_fixes (h : IsPrimeOver p v) (s : N →+* Qbar) {γ : GalQ} (f : IsFrob v p γ) (fix : ∀ x, γ (s x) = s x) :
    ResidueFieldCard₂ (placeAt h s) = p := by
  have hp := h.prime
  set u := placeAt h s
  have := u.isMaximal
  let _ := Ideal.Quotient.field u.asIdeal
  have hc : Nat.card (𝓞 N ⧸ u.asIdeal) = ResidueFieldCard₂ u := by simp only [ResidueFieldCard₂, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have h0 := MainClauses.AbelianCuspForms.DeterminantValuation.residueFieldCard_ne_zero u
  have : Finite (𝓞 N ⧸ u.asIdeal) := Nat.finite_of_card_ne_zero (hc ▸ h0)
  let _ := Fintype.ofFinite (𝓞 N ⧸ u.asIdeal)
  have pow (x : 𝓞 N ⧸ u.asIdeal) : x ^ p = x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [eq_comm, ← map_pow, Ideal.Quotient.eq]
    have := f _ (intTo_le_one h s x)
    rw [show γ (intTo s x) = intTo s x from fix _, ← map_pow, ← map_sub] at this
    exact this
  have dvd := (FiniteField.forall_pow_eq_one_iff (𝓞 N ⧸ u.asIdeal) (p - 1)).1 fun x =>
    mul_right_cancel (b := x) (by rw [pow_sub_one_mul hp.ne_zero, one_mul]; exact Units.ext (pow x))
  rw [← Nat.card_eq_fintype_card, hc] at dvd
  have le := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) dvd
  have ge : p ∣ ResidueFieldCard₂ u := by
    by_contra n
    obtain ⟨a, b, e⟩ := (Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 n)).map (Int.castRingHom (𝓞 N))
    refine u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ add_mem (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_left _ _ ?_)))
    · rw [map_natCast]; exact p_mem_idealAt h s
    · rw [map_natCast]; exact Ideal.absNorm_mem u.asIdeal
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) ge
  have := hp.pos
  omega

variable (N) in
attribute [local instance] FractionRing.liftAlgebra in
theorem eventually_valuation_prime : ∀ᶠ 𝔓 : Place N in cofinite, ∀ p : ℕ, p.Prime → (p : 𝓞 N) ∈ 𝔓.asIdeal →
    𝔓.valuation N (p : N) = WithZero.exp (-1 : ℤ) := by
  have ne : differentIdeal ℤ (𝓞 N) ≠ ⊥ := differentIdeal_ne_bot
  filter_upwards [(Ideal.finite_factors ne).compl_mem_cofinite] with 𝔓 h p hp m
  have pr : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have nb : Ideal.span {(p : ℤ)} ≠ ⊥ := by simpa using hp.ne_zero
  have : (Ideal.span {(p : ℤ)}).IsMaximal := ((Ideal.span_singleton_prime pr.ne_zero).2 pr).isMaximal nb
  have two : ¬ 𝔓.intValuation (p : 𝓞 N) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := fun k => h <| by
    have := pow_sub_one_dvd_differentIdeal ℤ 𝔓.asIdeal 2 nb
      (by simpa [Ideal.map_span] using (𝔓.intValuation_le_pow_iff_dvd _ _).1 k)
    simpa using this
  have one : 𝔓.intValuation (p : 𝓞 N) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) :=
    (𝔓.intValuation_le_pow_iff_mem _ _).2 (by simpa using m)
  have e : 𝔓.valuation N (p : N) = 𝔓.intValuation (p : 𝓞 N) := by
    simpa using 𝔓.valuation_of_algebraMap (K := N) (p : 𝓞 N)
  have z : 𝔓.intValuation (p : 𝓞 N) ≠ 0 := fun z => two (z ▸ zero_le)
  rw [e]
  rw [← WithZero.exp_log z, WithZero.exp_le_exp] at one two
  rw [← WithZero.exp_log z, WithZero.exp_inj]
  omega

theorem abs_eq_of_pow (h : IsPrimeOver p v) (s : N →+* Qbar) {y : N} {d m : ℕ} (hd : 0 < d)
    (u : (placeAt h s).valuation N (p : N) = WithZero.exp (-1 : ℤ))
    (e : (placeAt h s).valuation N y ^ d = (placeAt h s).valuation N (p : N) ^ m) :
    d ∣ m ∧ v (s y) = (p : ℝ) ^ (-((m / d : ℕ) : ℤ)) := by
  have z : (placeAt h s).valuation N y ≠ 0 := fun z => by
    rw [z, zero_pow hd.ne', u] at e
    exact pow_ne_zero _ WithZero.exp_ne_zero e.symm
  have dvd : d ∣ m := by
    rw [← WithZero.exp_log z, u, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_inj] at e
    refine Int.natCast_dvd_natCast.1 ⟨-WithZero.log ((placeAt h s).valuation N y), ?_⟩
    simp only [nsmul_eq_mul] at e
    linarith
  refine ⟨dvd, ?_⟩
  obtain ⟨k, rfl⟩ := dvd
  rw [mul_comm, pow_mul, pow_left_inj₀ zero_le zero_le hd.ne', ← map_pow] at e
  rw [abs_eq_of_valuation h s e, Nat.mul_div_cancel_left _ hd, map_pow, map_pow, map_natCast, h.apply_eq]
  simp

theorem exists_bound {Q : Place N → Prop} (h : ∀ᶠ 𝔓 in cofinite, Q 𝔓) : ∃ p₀, ∀ 𝔓, p₀ ≤ ResidueFieldCard₂ 𝔓 → Q 𝔓 := by
  obtain ⟨b, hb⟩ := ((eventually_cofinite.1 h).image ResidueFieldCard₂).bddAbove
  exact ⟨b + 1, fun 𝔓 l => by_contra fun n => by have := hb ⟨𝔓, n, rfl⟩; omega⟩

theorem isFrobeniusAt_placeAt (h : IsPrimeOver p v) [Algebra N Qbar] (ι : AlgebraicClosure N ≃ₐ[N] Qbar) {γ : GalQ}
    (f : IsFrob v p γ) {σ : MainClauses.AbelianCuspForms.GaloisGroup N} (e : ∀ x, ι (σ x) = γ (ι x)) :
    MainClauses.AbelianCuspForms.IsFrobeniusAt (placeAt h (algebraMap N Qbar)) σ := by
  have n := norm_placeAt_eq_of_frobenius_fixes h (algebraMap N Qbar) f fun x => by rw [← ι.commutes, ← e, σ.commutes]
  refine ⟨idealAt h (ι : AlgebraicClosure N →+* Qbar), idealAt_isPrime h _, ⟨Ideal.ext fun x => ?_⟩, fun x => ?_⟩
  · change v (algebraMap N Qbar x) < 1 ↔ v (ι (algebraMap N _ x)) < 1
    rw [ι.commutes]
  · rw [n, mem_idealAt, map_sub, map_pow, show intTo (ι : AlgebraicClosure N →+* Qbar) (σ • x) =
      γ (intTo (ι : AlgebraicClosure N →+* Qbar) x) from e x]
    exact f _ (intTo_le_one h _ x)

end AbelianMotives.ClassicalResults₂.Hodge
