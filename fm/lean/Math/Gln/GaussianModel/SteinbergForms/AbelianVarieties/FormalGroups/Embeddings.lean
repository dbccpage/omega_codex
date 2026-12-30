import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Defs
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Limits

noncomputable section
namespace SteinbergForms.Abelian
open NumberField Function

variable {M : Type} [Field M] {P : QPlace} {φ : Qbar →+* Qbar} {σ τ : M →+* Qbar} {x : M} {p : ℕ}

@[simp] theorem turn_zero : turn φ 0 σ = σ := rfl
@[simp] theorem turn_one : turn φ 1 σ = φ.comp σ := rfl
theorem turn_succ (j) : turn φ (j + 1) σ = turn φ j (φ.comp σ) := rfl
theorem turn_succ' (j) : turn φ (j + 1) σ = φ.comp (turn φ j σ) := iterate_succ_apply' ..
theorem turn_add (j k) : turn φ (j + k) σ = turn φ j (turn φ k σ) := iterate_add_apply ..
theorem turn_apply (j x) : turn φ j σ x = φ^[j] (σ x) := by induction j generalizing σ <;> simp [turn_succ, *]
theorem turn_injective (j) : Injective (turn (M := M) φ j) := Injective.iterate (fun _ _ => (RingHom.cancel_left φ.injective).1) j
theorem turn_comp (j) (c : M →+* M) : turn φ j (σ.comp c) = (turn φ j σ).comp c := by ext; simp [turn_apply]
theorem turn_mul {r} (h : turn φ r σ = σ) (k) : turn φ (r * k) σ = σ := IsPeriodicPt.mul_const h k

theorem QPlace.v_emb_le (P : QPlace) (σ : M →+* Qbar) (h : IsIntegral ℤ x) : P.v (σ x) ≤ 1 := P.v_le_of_isIntegral (map_isIntegral_int σ h)

theorem QPlace.Frobenius.v_turn (f : P.Frobenius 1 φ) (j σ) (x : M) : P.v (turn φ j σ x) = P.v (σ x) := by
  induction j <;> simp [turn_succ', f.v_eq, *]

theorem IntegralAt.of_isIntegral (h : IsIntegral ℤ x) : IntegralAt p x := ⟨1, by simp, by simpa⟩

variable [NumberField M]

variable (M φ) in
theorem exists_turn : ∃ r > 0, ∀ σ : M →+* Qbar, turn φ r σ = σ :=
  ⟨_, Nat.factorial_pos _, fun σ => isPeriodicPt_factorial_card_of_mem_periodicPts ((turn_injective (φ := φ) 1).mem_periodicPts σ)⟩

theorem emb_ext (h : ∀ x : 𝓞 M, σ x = τ x) : σ = τ := IsFractionRing.ringHom_ext (A := 𝓞 M) h

theorem exists_nat_mul_isIntegral {K : Type} [Field K] [CharZero K] {x : K} (h : IsAlgebraic ℚ x) : ∃ k : ℕ, 0 < k ∧ IsIntegral ℤ (k * x) := by
  obtain ⟨k, z, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 h).exists_integral_multiple
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  exacts [⟨k, by omega, by simpa using i⟩, ⟨k, by omega, by simpa using i.neg⟩]

namespace QPlace

def large : Filter QPlace := .comap QPlace.p .atTop

theorem eventually_large {Q : QPlace → Prop} : (∀ᶠ P in large, Q P) ↔ ∃ N, ∀ P : QPlace, N ≤ P.p → Q P := by
  simpa [large] using (Filter.atTop_basis.comap QPlace.p).eventually_iff (q := Q)

theorem large_of_lt {Q : QPlace → Prop} (h : ∃ N, ∀ P : QPlace, N < P.p → Q P) : ∀ᶠ P in large, Q P := let ⟨N, h⟩ := h; eventually_large.2 ⟨N + 1, h⟩

theorem large_mem (x : Qbar) : ∀ᶠ P in large, x ∈ P.ring := large_of_lt (eventually_mem_ring x)

variable (M) in
theorem large_separates : ∀ᶠ P in large, P.Separates M := by
  refine Filter.eventually_all.2 fun σ => Filter.eventually_all.2 fun τ => ?_
  by_cases! e : ∀ x : 𝓞 M, σ x = τ x
  · simp [emb_ext e]
  obtain ⟨x, e⟩ := e
  filter_upwards [large_mem (σ x - τ x)⁻¹] with P m h
  simpa [sub_ne_zero.2 e] using (mul_le_of_le_one_right' (P.v_le ⟨_, m⟩)).trans_lt (h x x.2)

variable (M) in
theorem eventually_separates : ∃ N, ∀ P : QPlace, N ≤ P.p → P.Separates M := eventually_large.1 (large_separates M)

theorem separates_of_frobenius (f : M ≃+* M) (h : ∀ x : M, IsIntegral ℤ x → IsIntegral ℤ ((f x - x ^ P.p) / P.p)) : P.Separates M := by
  intro σ τ near
  let m (σ : M →+* Qbar) : 𝓞 M →+* P.v.valuationSubring := (σ.comp (algebraMap ..)).codRestrict _ fun x => P.v_emb_le σ x.2
  let d := (m σ).toAddMonoidHom - (m τ).toAddMonoidHom
  let I : Ideal P.v.valuationSubring := .span (Set.range d)
  have mem x : m σ x - m τ x ∈ I := Ideal.subset_span ⟨x, rfl⟩
  have fg : I.FG := by
    obtain ⟨s, e⟩ := Submodule.fg_range d.toIntLinearMap
    exact ⟨s, (Submodule.span_span_of_tower ℤ _ _).symm.trans (by rw [e]; rfl)⟩
  have pm : (P.p : P.v.valuationSubring) ∈ IsLocalRing.maximalIdeal _ := P.v.mem_maximalIdeal_iff.2 P.v_lt
  have : I = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ I fg (Ideal.span_le.2 <| Set.range_subset_iff.2 fun x => by
    let y : 𝓞 M := ⟨f.symm x, map_isIntegral_int f.symm x.2⟩
    let z : 𝓞 M := ⟨_, h y y.2⟩
    have e : x = y ^ P.p + P.p * z := RingOfIntegers.ext <|
      show (x : M) = f.symm x ^ P.p + P.p * ((f (f.symm x) - f.symm x ^ P.p) / P.p) by simp [mul_div_cancel₀, P.prime.ne_zero]
    obtain ⟨a, b, k⟩ := exists_pow_sub_pow (m σ y) (m τ y) P.p
    have l : m σ y - m τ y ∈ IsLocalRing.maximalIdeal _ := P.v.mem_maximalIdeal_iff.2 (near y y.2)
    have := add_mem (Ideal.mul_mem_mul (add_mem (Ideal.mul_mem_right a _ pm) (Ideal.mul_mem_right b _ l)) (mem y)) (Ideal.mul_mem_mul pm (mem z))
    show m σ x - m τ x ∈ IsLocalRing.maximalIdeal _ * I
    convert this using 1
    clear_value z y; simp only [e, map_add, map_mul, map_pow, map_natCast]; linear_combination k) (IsLocalRing.maximalIdeal_le_jacobson _)
  simp only [this, Ideal.mem_bot, sub_eq_zero] at mem
  exact emb_ext fun x => congrArg Subtype.val (mem x)

def red (P : QPlace) (σ : M →+* Qbar) : 𝓞 M →+* IsLocalRing.ResidueField P.v.valuationSubring :=
  (IsLocalRing.residue _).comp ((σ.comp (algebraMap ..)).codRestrict _ fun x => P.v_emb_le σ x.2)

omit [NumberField M] in
theorem red_eq_zero {x : 𝓞 M} : P.red σ x = 0 ↔ P.v (σ x) < 1 := (IsLocalRing.residue_eq_zero_iff _).trans P.v.mem_maximalIdeal_iff

def below (P : QPlace) (σ : M →+* Qbar) : IsDedekindDomain.HeightOneSpectrum (𝓞 M) :=
  ⟨RingHom.ker (P.red σ), RingHom.ker_isPrime _, (Submodule.ne_bot_iff _).2 ⟨P.p, red_eq_zero.2 (by simpa using P.v_lt), mod_cast P.prime.ne_zero⟩⟩

theorem mem_below {x : 𝓞 M} : x ∈ (P.below σ).asIdeal ↔ P.v (σ x) < 1 := red_eq_zero

theorem exists_fraction (h : P.v (σ x) ≤ 1) : ∃ y z : 𝓞 M, P.v (σ z) = 1 ∧ x * z = y := by
  obtain ⟨y, z, e⟩ := (P.below σ).exists_primeCompl_mul_eq_or_mul_eq x
  have u : P.v (σ z.1) = 1 := (P.v_emb_le σ z.1.2).eq_of_not_lt (mt mem_below.2 z.2)
  obtain e | e := e
  · exact ⟨y, z, u, e⟩
  · refine ⟨z, y, (P.v_emb_le σ y.2).antisymm ?_, e⟩
    rw [← u, show (z.1 : M) = _ from e.symm, map_mul, map_mul]; exact mul_le_of_le_one_left' h

namespace Separates
variable (s : P.Separates M)
include s

omit [NumberField M] in
theorem mem_ring (h : P.v (σ x) ≤ 1) : σ x ∈ P.ring :=
  P.mem_ring.2 ⟨h, fun ρ i => congr($(s (ρ.comp σ) σ fun _ k => i.near _ (P.v_emb_le σ k)) x)⟩

def emb (σ : M →+* Qbar) : 𝓞 M →+* P.ring := (σ.comp (algebraMap ..)).codRestrict _ fun x => s.mem_ring (P.v_emb_le σ x.2)

omit [NumberField M]

@[simp] theorem coe_emb (x : 𝓞 M) : (s.emb σ x).1 = σ x := rfl

theorem res_turn (f : P.Frobenius 1 φ) (j x) : P.res (s.emb (turn φ j σ) x) = P.res (s.emb σ x) ^ P.p ^ j := by
  induction j with
  | zero => simp
  | succ j h => rw [pow_succ, pow_mul, ← h, ← map_pow, P.res_eq_res]; simpa [turn_succ'] using! f _ (P.v_emb_le (turn φ j σ) x.2)

theorem turn_eq_iff (f : P.Frobenius 1 φ) {j} : turn φ j σ = τ ↔ ∀ x, P.res (s.emb σ x) ^ P.p ^ j = P.res (s.emb τ x) := by
  simp only [← s.res_turn f]
  exact ⟨by rintro rfl _; rfl, fun h => s _ _ fun x i => P.res_eq_res.1 (h ⟨x, i⟩)⟩

theorem exists_turn [NumberField M] (f : P.Frobenius 1 φ) (h : P.below σ = P.below τ) : ∃ j, turn φ j σ = τ := by
  let I := (P.below σ).asIdeal
  let := Ideal.Quotient.field I
  have := Ideal.finiteQuotientOfFreeOfNeBot I (P.below σ).ne_bot
  let a := Ideal.Quotient.lift I (P.res.comp (s.emb σ)) fun x m => P.res_eq_zero.2 (mem_below.1 m)
  let b := Ideal.Quotient.lift I (P.res.comp (s.emb τ)) fun x m => P.res_eq_zero.2 (mem_below.1 (h ▸ m))
  suffices k : ∀ (k : Type) [Field k] [Finite k] (a b : k →+* P.Res), ∃ j, ∀ x, a x ^ P.p ^ j = b x from
    (k _ a b).imp fun j e => (s.turn_eq_iff f).2 fun x => e (Ideal.Quotient.mk I x)
  intro k _ _ a b
  have := a.charP a.injective P.p
  let := ZMod.algebra k P.p
  let := ZMod.algebra P.Res P.p
  let := a.toAlgebra
  have : IsScalarTower (ZMod P.p) k P.Res := .of_algebraMap_eq' (Subsingleton.elim ..)
  let c : k →ₐ[ZMod P.p] P.Res := ⟨b, RingHom.congr_fun (Subsingleton.elim (b.comp (algebraMap ..)) _)⟩
  obtain ⟨j, e⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod P.p) k).2 (c.restrictNormal k)
  refine ⟨j, fun x => ?_⟩
  have := c.restrictNormal_commutes k x
  simp only [← e, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card, map_pow] at this
  exact this

end Separates
end QPlace
end SteinbergForms.Abelian
