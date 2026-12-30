import Mathlib

open TensorProduct

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

namespace Separate

variable {p : ℕ} [Fact p.Prime]

theorem flat {M : Type} [AddCommGroup M] [Module ℤ_[p] M] (tf : ∀ x : M, (p : ℤ_[p]) • x = 0 → x = 0) :
    Module.Flat ℤ_[p] M := by
  have pw : ∀ (k : ℕ) (x : M), (p : ℤ_[p]) ^ k • x = 0 → x = 0 := fun k => by
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih => intro x hx; exact tf x (ih _ (by rw [← mul_smul, ← pow_succ, hx]))
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
  rintro x ⟨⟨c, hc⟩, hx⟩
  have hx : c • x = 0 := hx
  rw [PadicInt.unitCoeff_spec (nonZeroDivisors.ne_zero hc), mul_smul] at hx
  exact pw _ x ((Units.isUnit _).smul_eq_zero.1 hx)

theorem baer (t : ℤ_[p]) (ht : t ≠ 0) : Module.Baer (ℤ_[p] ⧸ Ideal.span {t}) (ℤ_[p] ⧸ Ideal.span {t}) := by
  intro I g
  have : IsPrincipalIdealRing (ℤ_[p] ⧸ Ideal.span {t}) :=
    IsPrincipalIdealRing.of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨a, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
  have ha := Submodule.mem_span_singleton_self (R := ℤ_[p] ⧸ Ideal.span {t}) a
  have ann : ∀ c, c * a = 0 → c * g ⟨a, ha⟩ = 0 := fun c hc => by
    rw [← smul_eq_mul, ← map_smul, ← map_zero g]
    exact congrArg g (Subtype.ext hc)
  obtain ⟨y, hy⟩ : a ∣ g ⟨a, ha⟩ := by
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (g ⟨a, ha⟩)
    rw [← hb] at ann ⊢
    clear hb ha g
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rcases ValuationRing.dvd_total a t with ⟨c, hc⟩ | h
    · have h := ann (Ideal.Quotient.mk _ c) (by
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, mul_comm, ← hc]
        exact Ideal.mem_span_singleton_self t)
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
      have h' : c * a ∣ c * b := by rwa [mul_comm c a, ← hc]
      exact map_dvd _ ((mul_dvd_mul_iff_left fun h0 => ht (by rw [hc, h0, mul_zero])).1 h')
    · have h := ann 1 (by rw [one_mul, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton.2 h)
      rw [one_mul] at h
      rw [h]
      exact dvd_zero _
  refine ⟨LinearMap.toSpanSingleton _ _ y, fun x hx => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [LinearMap.toSpanSingleton_apply, smul_assoc, smul_eq_mul a y, ← hy, ← map_smul]
  rfl

variable {E : Type} [AddCommGroup E] [Module ℤ_[p] E] {m : ℕ}

theorem torsion (kill : ∀ x : E, (p : ℤ_[p]) ^ m • x = 0) : Module.IsTorsionBySet ℤ_[p] E (Ideal.span {(p : ℤ_[p]) ^ m}) :=
  (Module.isTorsionBySet_span_singleton_iff _).2 kill

theorem finite [Module.Finite ℤ_[p] E] (kill : ∀ x : E, (p : ℤ_[p]) ^ m • x = 0) : Finite E := by
  letI := (torsion kill).module
  have := (torsion kill).isScalarTower (S := ℤ_[p])
  have : Module.Finite (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ m}) E := Module.Finite.of_restrictScalars_finite ℤ_[p] _ _
  have : Finite (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ m}) := by
    rw [← PadicInt.ker_toZModPow]
    exact Finite.of_injective _ (RingHom.kerLift_injective _)
  exact Module.finite_of_finite (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ m})

theorem exists_form (kill : ∀ x : E, (p : ℤ_[p]) ^ m • x = 0) (e : E) :
    ∃ l : E →ₗ[ℤ_[p]] ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ m}, l e = 0 → e = 0 := by
  by_cases he : e = 0
  · exact ⟨0, fun _ => he⟩
  obtain _ | m := m
  · exact absurd (by simpa using kill e) he
  letI := (torsion kill).module
  have := (torsion kill).isScalarTower (S := ℤ_[p])
  have hp : (p : ℤ_[p]) ≠ 0 := PadicInt.irreducible_p.ne_zero
  let f := LinearMap.toSpanSingleton (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ (m + 1)}) E e
  let g := LinearMap.toSpanSingleton (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ (m + 1)}) (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ (m + 1)})
    (Ideal.Quotient.mk _ ((p : ℤ_[p]) ^ m))
  have le : LinearMap.ker f ≤ LinearMap.ker g := fun r hr => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hr : r • e = 0 := hr
    have : r ∈ IsLocalRing.maximalIdeal ℤ_[p] := fun hu => he (hu.smul_eq_zero.1 hr)
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton, pow_succ']
    exact mul_dvd_mul_right this _
  obtain ⟨l, hl⟩ := (baer _ (pow_ne_zero (m + 1) hp)).extension_property ((LinearMap.ker f).liftQ f le_rfl)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)) ((LinearMap.ker f).liftQ g le)
  refine ⟨l.restrictScalars ℤ_[p], fun h => ?_⟩
  have h1 : l (f 1) = g 1 := LinearMap.congr_fun hl (Submodule.Quotient.mk 1)
  rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, one_smul, one_smul] at h1
  have h2 := h1.symm.trans h
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_dvd_pow_iff hp PadicInt.irreducible_p.not_isUnit] at h2
  omega

end Separate

theorem eq_zero_of_forms {p : ℕ} [Fact p.Prime] {M E : Type} [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup E] [Module ℤ_[p] E]
    (tf : ∀ x : M, (p : ℤ_[p]) • x = 0 → x = 0) {m : ℕ} (kill : ∀ x : E, (p : ℤ_[p]) ^ m • x = 0) (x : M ⊗[ℤ_[p]] E)
    (h : ∀ l : E →ₗ[ℤ_[p]] ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ m}, l.lTensor M x = 0) : x = 0 := by
  classical
  have := Separate.flat tf
  obtain ⟨F, _, hF⟩ := exists_finite_submodule_right_of_setFinite {x} (Set.finite_singleton x)
  obtain ⟨y, rfl⟩ := hF (Set.mem_singleton x)
  have : Finite F := Separate.finite (p := p) (m := m) fun z : F => Subtype.ext (kill z)
  cases nonempty_fintype F
  choose l hl using Separate.exists_form kill
  let Φ : F →ₗ[ℤ_[p]] F → ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ m} := LinearMap.pi fun z => l z ∘ₗ F.subtype
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun z hz => Subtype.ext (hl _ (congrFun hz z))
  have key : ∀ (w : M ⊗[ℤ_[p]] F) (z : F),
      piRight ℤ_[p] ℤ_[p] M _ (Φ.lTensor M w) z = (l z).lTensor M (F.subtype.lTensor M w) := fun w z => by
    induction w using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
  have : y = 0 := by
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := M) Φ inj
    apply (piRight ℤ_[p] ℤ_[p] M _).injective
    rw [map_zero, map_zero]
    exact funext fun z => (key y z).trans (h _)
  rw [this, map_zero]

theorem flat_padicInt_of_torsionFree {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module ℤ_[p] M] (tf : ∀ x : M, (p : ℤ_[p]) • x = 0 → x = 0) :
    Module.Flat ℤ_[p] M := Separate.flat tf

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
