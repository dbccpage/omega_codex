import Gln.Reciprocity.FontaineMazur.Traces.Galois.Inertia
import Gln.Reciprocity.FontaineMazur.Traces.Representation
import Gln.Reciprocity.FontaineMazur.Traces.UPlusStatement
import Gln.Reciprocity.FontaineMazur.Primes.Main

noncomputable section

open NumberField Finset Real
open scoped BigOperators

namespace FontaineMazurTheory.Traces.Galois

theorem exists_abs_sum_window_sub_le {a : ℕ → ℝ} {δ θ : ℝ} (h : Primes.HasDensity a δ θ) :
    ∃ C : ℕ, ∀ {Λ X : ℝ}, 2 ≤ Λ → Λ ^ C ≤ X → |∑ p ∈ window 1 X, log p / p * a p - δ| ≤ Λ⁻¹ := by
  obtain ⟨A, posA, upper⟩ := h.sum_le
  obtain ⟨B, posB, lower⟩ := h.le_sum
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (A + B) one_lt_two
  have hθ := h.saving_pos
  obtain ⟨C, hC⟩ := exists_nat_ge ((k + 1 : ℕ) / θ)
  refine ⟨C, fun {Λ X} hΛ hX => ?_⟩
  have posΛ : 0 < Λ := by linarith
  have pos : 0 < X := (pow_pos posΛ C).trans_le hX
  have le : X ≤ exp 1 * X := le_mul_of_one_le_left pos.le (one_le_exp zero_le_one)
  have h₁ := upper (window 1 X) X _ pos le fun p hp =>
    Primes.mem_between.2 ((mem_window.1 hp).imp_right (.imp_right le_of_lt))
  have h₂ := lower (window 1 X) X _ pos le fun p hp lt lt' => mem_window.2 ⟨hp, lt.le, lt'⟩
  rw [mul_div_cancel_right₀ _ pos.ne', log_exp] at h₁ h₂
  have small : (A + B) * X ^ (-θ) ≤ Λ⁻¹ := by
    rw [rpow_neg pos.le, mul_inv_le_iff₀ (by positivity), le_inv_mul_iff₀' posΛ]
    calc (A + B) * Λ ≤ Λ ^ k * Λ := by grw [hk, hΛ]
      _ = Λ ^ ((k + 1 : ℕ) : ℝ) := by rw [rpow_natCast, pow_succ]
      _ ≤ Λ ^ (C * θ) := rpow_le_rpow_of_exponent_le (by linarith) ((div_le_iff₀ hθ).1 hC)
      _ ≤ X ^ θ := by rw [rpow_natCast_mul posΛ.le]; gcongr
  have := rpow_pos_of_pos pos (-θ)
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

variable (Ω : Type) [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]

abbrev frobGroup (first C : ℕ) : FrobGroup where
  Γ := Gal(Ω/ℚ)
  frob := Primes.frob Ω
  first := first
  C₀ := C

variable {Ω} {first : ℕ} {U : Subgroup Gal(Ω/ℚ)} [U.Normal]

theorem nonempty_level (h : UPlus) (large : h.choose ≤ first) (isOpen : IsOpen (U : Set Gal(Ω/ℚ)))
    (unramified : UnramifiedFrom first U) {m : ℕ} (hm : m ≠ 0) (wild : WildDvd U m) {γ : ℝ}
    (hγ : first + 2 + log first.factorial + log m ≤ γ) :
    Nonempty ((frobGroup Ω first h.choose).Level U γ) := by
  classical
  obtain ⟨F, _, _, _, _, rfl⟩ := exists_field U isOpen
  have discr := unramified.logRootDiscr_le hm wild
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at discr
  have := logRootDiscr_nonneg F
  have : (0 : ℝ) ≤ first := by positivity
  have two_le : 2 ≤ γ := by linarith
  have first_le : first ≤ γ := by linarith
  obtain ⟨M, φ, law, fibres⟩ := h.choose_spec F first γ large
    (fun _ => unramified.lt_of_mem_ramified) two_le first_le (by linarith)
  have onto := restrict_surjective Ω F
  have lift (p v) : ∃ σ, restrict Ω F σ = φ p v ∧
      (p.Prime ∧ first ≤ p → IsConj (Primes.frob Ω p) σ) := by
    by_cases good : p.Prime ∧ first ≤ p
    · have pos : 0 < 𝔼 v', if φ p v' = φ p v then (1 : ℝ) else 0 :=
        expect_pos' (fun _ _ => by positivity) ⟨v, mem_univ v, by simp⟩
      rw [law p good.1 good.2 fun g => if g = φ p v then 1 else 0] at pos
      obtain ⟨τ, eq⟩ := (Primes.isFrobenius_frob Ω good.1).exists_conj_eq (g := φ p v)
        (fun bad => (unramified.lt_of_mem_ramified bad).not_ge good.2) (by simpa using pos)
      exact ⟨_, eq, fun _ => isConj_iff.2 ⟨τ, rfl⟩⟩
    · exact (onto _).imp fun _ eq => ⟨eq, fun h => (good h).elim⟩
  choose ψ below conj using lift
  refine ⟨⟨M, two_le, first_le, ψ, fun good v => conj _ v good, fun {p} good f hf g => ?_,
    fun {S} _ _ act le x mark => ?_⟩⟩
  · obtain ⟨f, rfl⟩ := (Function.factorsThrough_iff (f := restrict Ω F) f).1 fun a b eq => by
      simpa using (hf a (a⁻¹ * b) (by simp [eq])).symm
    simp only [Function.comp_apply, map_mul, map_inv, below]
    rw [law p good.1 good.2 f, law p good.1 good.2 fun k => f (restrict Ω F g * k * (restrict Ω F g)⁻¹)]
    exact Fintype.sum_equiv (MulAut.conj (restrict Ω F g)).toEquiv _ _ fun k => by
      simp [Primes.law_conj]
  · simpa only [← below, MonoidHom.liftOfRightInverse_comp_apply] using
      fibres S ((restrict Ω F).liftOfSurjective onto ⟨act, le⟩) x mark

theorem expect_eq_sum_law {C p : ℕ} {H : Subgroup Gal(Ω/ℚ)} {γ : ℝ} {F : Type} [Field F]
    [NumberField F] [IsGalois ℚ F] [Algebra F Ω] (M : (frobGroup Ω first C).Level H γ)
    (le : H ≤ (restrict Ω F).ker) (good : (frobGroup Ω first C).Good p)
    (unramified : p ∉ Primes.ramified F) (f : Gal(F/ℚ) → ℝ) :
    𝔼 v, f (restrict Ω F (M.φ p v)) = ∑ g, Primes.law F p g * f g := by
  have h₁ (τ : Gal(F/ℚ)) :
      𝔼 v, f (τ * restrict Ω F (M.φ p v) * τ⁻¹) = 𝔼 v, f (restrict Ω F (M.φ p v)) := by
    obtain ⟨τ, rfl⟩ := restrict_surjective Ω F τ
    simpa only [map_mul, map_inv] using M.central good (fun σ => f (restrict Ω F σ))
      (fun g k hk => by rw [map_mul, le hk, mul_one]) τ
  have h₂ (v) : 𝔼 τ, f (τ * restrict Ω F (M.φ p v) * τ⁻¹) = ∑ g, Primes.law F p g * f g := by
    obtain ⟨τ, eq⟩ := isConj_iff.1 (M.isConj good v)
    exact (Primes.sum_law_mul_eq_expect unramified
      (eq ▸ ((Primes.isFrobenius_frob Ω good.1).conj τ).law_pos F good.1) f).symm
  simpa only [h₁, h₂, Fintype.expect_const] using
    expect_comm univ univ fun τ v => f (τ * restrict Ω F (M.φ p v) * τ⁻¹)

theorem equidistributed (C : ℕ) (isOpen : IsOpen (U : Set Gal(Ω/ℚ)))
    (unramified : UnramifiedFrom first U) : (frobGroup Ω first C).Equidistributed U := by
  classical
  obtain ⟨F, _, _, _, _, rfl⟩ := exists_field U isOpen
  choose A hA using fun g => exists_abs_sum_window_sub_le (Primes.hasDensity_law F g)
  refine ⟨first ⊔ univ.sup A, fun {H γ} M le Λ X hΛ hX g => ?_⟩
  have one_le : 1 ≤ Λ := by linarith
  have first_le : first ≤ X := calc
    (first : ℝ) ≤ 2 ^ first := mod_cast Nat.lt_two_pow_self.le
    _ ≤ Λ ^ first := by gcongr
    _ ≤ X := (pow_le_pow_right₀ one_le le_sup_left).trans hX
  convert hA (restrict Ω F g) hΛ
    ((pow_le_pow_right₀ one_le (le_sup_of_le_right (le_sup (mem_univ _)))).trans hX) using 3
  · refine sum_congr rfl fun p mem => congrArg _ ?_
    obtain ⟨hp, ge, -⟩ := mem_window.1 mem
    have good : first ≤ p := mod_cast first_le.trans ge
    simpa [inv_mul_eq_one] using expect_eq_sum_law M le ⟨hp, good⟩
      (fun bad => (unramified.lt_of_mem_ramified bad).not_ge good)
      fun k => if restrict Ω F g = k then 1 else 0
  · rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 (restrict_surjective Ω F), Subgroup.card_top,
      Nat.card_eq_fintype_card]

end FontaineMazurTheory.Traces.Galois
