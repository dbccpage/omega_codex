import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Fin
section

set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace CentralFiniteIndex

theorem finiteIndex_comap₂ {G G' : Type} [Group G] [CommGroup G'] (f : G →* G') (H : Subgroup G') [H.FiniteIndex] :
    (H.comap f).FiniteIndex := by
  have : Finite (G' ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let g := (QuotientGroup.mk' H).comp f
  have hk : g.ker = H.comap f := by ext x; simp [g, QuotientGroup.eq_one_iff]
  rw [← hk]
  exact ⟨by rw [Subgroup.index_ker]; exact Nat.card_pos.ne'⟩

theorem powFin (r k : ℕ) (hk : 0 < k) :
    (powMonoidHom k : Multiplicative (Fin r → ℤ) →* Multiplicative (Fin r → ℤ)).range.FiniteIndex := by
  suffices h : Finite (Multiplicative (Fin r → ℤ) ⧸
      (powMonoidHom k : Multiplicative (Fin r → ℤ) →* Multiplicative (Fin r → ℤ)).range) from
    Subgroup.finiteIndex_of_finite_quotient
  refine Finite.of_surjective (fun a : Fin r → Fin k => (QuotientGroup.mk
    (Multiplicative.ofAdd (fun i => ((a i : ℕ) : ℤ))) : Multiplicative (Fin r → ℤ) ⧸ _)) ?_
  intro y
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  refine ⟨fun i => ⟨((Multiplicative.toAdd x i) % k).toNat, ?_⟩, ?_⟩
  · have h1 := Int.emod_nonneg (Multiplicative.toAdd x i) hk'.ne'
    have h2 := Int.emod_lt_of_pos (Multiplicative.toAdd x i) hk'
    omega
  · apply QuotientGroup.eq.2
    refine ⟨Multiplicative.ofAdd (fun i => Multiplicative.toAdd x i / k), ?_⟩
    apply Multiplicative.toAdd.injective
    funext i
    have h1 := Int.emod_nonneg (Multiplicative.toAdd x i) hk'.ne'
    have h3 := Int.emod_add_mul_ediv (Multiplicative.toAdd x i) k
    simp only [powMonoidHom_apply, toAdd_pow, toAdd_mul, toAdd_inv, toAdd_ofAdd, Pi.smul_apply, Pi.add_apply,
      Pi.neg_apply, nsmul_eq_mul, Int.toNat_of_nonneg h1]
    linarith


section mk
variable {G C : Type} [Group G] [CommGroup C] {r : ℕ} (ν : G →* Multiplicative (Fin r → ℤ)) (sc : C →* G)

theorem mkCen (hsc : ∀ c g, sc c * g = g * sc c) (U : Subgroup C) [hW : (U.map (ν.comp sc)).FiniteIndex] :
    ∃ (Γ₀ : Subgroup G) (_ : Γ₀.Normal) (_ : Γ₀.FiniteIndex) (φ : ν.ker × Multiplicative (Fin r → ℤ) ≃* Γ₀),
      (∀ h, (φ (h, 1)).1 = h.1) ∧ ∀ x, ∃ c ∈ U, (φ (1, x)).1 = sc c := by
  set W := U.map (ν.comp sc) with hWdef
  set N := W.index
  have hN : N ≠ 0 := hW.index_ne_zero
  let b : Fin r → Multiplicative (Fin r → ℤ) := fun i => Multiplicative.ofAdd (Pi.single i 1)
  have hb : ∀ i, b i ^ N ∈ W := fun i => Subgroup.pow_index_mem W (b i)
  choose u hu hV using fun i => Subgroup.mem_map.1 (hb i)
  let ε₀ : Multiplicative (Fin r → ℤ) →* C :=
    { toFun := fun x => ∏ i, u i ^ (Multiplicative.toAdd x i)
      map_one' := by simp
      map_mul' := fun x y => by simp [zpow_add, Finset.prod_mul_distrib] }
  have hεU : ∀ x, ε₀ x ∈ U := fun x => by
    show ∏ i, u i ^ (Multiplicative.toAdd x i) ∈ U
    exact Subgroup.prod_mem _ fun i _ => zpow_mem (hu i) _
  have hνε : ∀ x, ν (sc (ε₀ x)) = x ^ N := by
    intro x
    show (ν.comp sc) (∏ i, u i ^ (Multiplicative.toAdd x i)) = x ^ N
    rw [map_prod]
    simp only [map_zpow, hV]
    apply Multiplicative.toAdd.injective
    funext j
    rw [toAdd_prod, Finset.sum_apply]
    simp [b, Pi.single_apply, mul_comm]
  have htf : ∀ x : Multiplicative (Fin r → ℤ), x ^ N = 1 → x = 1 := by
    intro x hx
    apply Multiplicative.toAdd.injective
    funext j
    have := congrFun (congrArg Multiplicative.toAdd hx) j
    simp only [toAdd_pow, Pi.smul_apply, toAdd_one, Pi.zero_apply, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero] at this
    simpa [hN] using this
  let ε := sc.comp ε₀
  have hc : ∀ x g, ε x * g = g * ε x := fun x g => hsc _ g
  let φ₀ : ν.ker × Multiplicative (Fin r → ℤ) →* G :=
    { toFun := fun p => p.1.1 * ε p.2
      map_one' := by simp
      map_mul' := fun p q => by
        simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, map_mul, mul_assoc]
        rw [← mul_assoc q.1.1 (ε p.2), ← hc p.2 q.1.1, mul_assoc] }
  have hinj : Function.Injective φ₀ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨h, x⟩ hp
    have hp' : h.1 * ε x = 1 := hp
    have h1 : ν (h.1 * ε x) = 1 := by rw [hp', map_one]
    rw [map_mul, MonoidHom.mem_ker.1 h.2, one_mul] at h1
    have hx1 : x = 1 := htf x (by rw [← hνε]; exact h1)
    subst hx1
    have : h.1 = 1 := by simpa [ε] using hp'
    exact Prod.ext (Subtype.ext this) rfl
  set P := (powMonoidHom N : Multiplicative (Fin r → ℤ) →* _).range
  have hR : φ₀.range = P.comap ν := by
    ext γ; constructor
    · rintro ⟨⟨h, x⟩, rfl⟩
      show ν (h.1 * ε x) ∈ P
      rw [map_mul, MonoidHom.mem_ker.1 h.2, one_mul]
      exact ⟨x, (hνε x).symm⟩
    · rintro ⟨x, hx⟩
      refine ⟨(⟨γ * (ε x)⁻¹, ?_⟩, x), ?_⟩
      · rw [MonoidHom.mem_ker, map_mul, map_inv, ← hx]
        show x ^ N * (ν (sc (ε₀ x)))⁻¹ = 1
        rw [hνε, mul_inv_cancel]
      · show γ * (ε x)⁻¹ * ε x = γ
        rw [inv_mul_cancel_right]
  have hP : P.FiniteIndex := powFin r N (Nat.pos_of_ne_zero hN)
  refine ⟨P.comap ν, inferInstance, finiteIndex_comap₂ ν P, (MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hR),
    fun h => ?_, fun x => ⟨ε₀ x, hεU x, ?_⟩⟩
  · show h.1 * ε 1 = h.1
    simp
  · show (1 : ν.ker).1 * ε x = sc (ε₀ x)
    simp [ε]
end mk

end CentralFiniteIndex
end IntegralDuality
end
end
section

namespace IntegralDuality
namespace IdealPowerAnnihilation

theorem pow_le_of_prod {R : Type*} [CommRing R] (𝔞 J : Ideal R) (N : ℕ)
    (h : ∀ f : Fin N → R, (∀ k, f k ∈ 𝔞) → (∏ k, f k) ∈ J) : 𝔞 ^ N ≤ J := by
  rw [Submodule.pow_eq_span_pow_set, Submodule.span_le]
  intro a ha
  rw [Set.mem_pow] at ha
  obtain ⟨f, rfl⟩ := ha
  rw [List.prod_ofFn]
  exact h (fun k => (f k : R)) (fun k => (f k).2)

theorem map_pow_kill {R S M : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module S M]
    (g : R →+* S) (𝔞 : Ideal R) (N : ℕ)
    (h : ∀ f : Fin N → R, (∀ k, f k ∈ 𝔞) → ∀ y : M, (∏ k, g (f k)) • y = 0) :
    ∀ x ∈ (𝔞.map g) ^ N, ∀ y : M, x • y = 0 := by
  intro x hx y
  rw [← Ideal.map_pow] at hx
  have hle : Ideal.map g (𝔞 ^ N) ≤ Module.annihilator S M := by
    rw [Ideal.map_le_iff_le_comap]
    apply pow_le_of_prod
    intro f hf
    rw [Ideal.mem_comap, Module.mem_annihilator, map_prod]
    exact h f hf
  exact Module.mem_annihilator.mp (hle hx) y

end IdealPowerAnnihilation
end IntegralDuality
end
