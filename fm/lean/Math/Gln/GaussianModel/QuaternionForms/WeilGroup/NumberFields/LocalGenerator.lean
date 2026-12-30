import Mathlib

namespace QuaternionForms.Weil.Numbers
open NumberField Ideal Polynomial
variable {K : Type} [Field K] [NumberField K] {θ c : 𝓞 K}

theorem exists_generator (P : Ideal (𝓞 K)) [max : P.IsMaximal] {p : ℕ} (ne : p ≠ 0) (mem : (p : 𝓞 K) ∈ P) : ∃ θ, ∃ c ∉ P, c ∈ conductor ℤ θ := by
  classical
  have bot : P ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨p, mem, by simpa⟩
  let _ := Quotient.field P
  have := finiteQuotientOfFreeOfNeBot _ bot
  obtain ⟨u, gen⟩ := IsCyclic.exists_monoid_generator (α := (𝓞 K ⧸ P)ˣ)
  obtain ⟨N, pos, one, card⟩ : ∃ N : ℕ, N ≠ 0 ∧ u.1 ^ N = 1 ∧ (N + 1 : 𝓞 K) ∈ P := ⟨Nat.card (𝓞 K ⧸ P)ˣ, Nat.card_pos.ne', congrArg Units.val pow_card_eq_one', by
    rw [← Nat.cast_add_one, ← Nat.card_eq_card_units_add_one]; exact absNorm_mem P⟩
  obtain ⟨θ, lift, simple⟩ : ∃ θ, Ideal.Quotient.mk P θ = u ∧ θ ^ N - 1 ∉ P ^ 2 := by
    obtain ⟨θ, e⟩ := Ideal.Quotient.mk_surjective u.1
    obtain ⟨π, m, n⟩ := exists_mem_pow_notMem_pow_succ P bot max.ne_top 1
    rw [pow_one] at m
    contrapose! n
    obtain ⟨k, f⟩ := sq_dvd_add_pow_sub_sub π 1 N
    have := sq P ▸ mul_mem_mul m (add_mem card (P.mul_mem_left k m))
    convert sub_mem (add_mem this (mul_mem_left _ ((1 + π) ^ N) (n θ e))) (n (θ * (1 + π)) (by simp [e, Quotient.eq_zero_iff_mem.2 m])) using 1
    rw [mul_pow]; linear_combination f
  obtain ⟨Q, cop, split⟩ := eq_prime_pow_mul_coprime (I := span {(p : 𝓞 K)}) (by simpa) P
  obtain ⟨θ, lift, simple, small⟩ : ∃ θ, Ideal.Quotient.mk P θ = u ∧ θ ^ N - 1 ∉ P ^ 2 ∧ θ ∈ Q := by
    obtain ⟨a, m, b, n, e⟩ := ((isCoprime_iff_sup_eq.2 cop).pow_left (m := 2)).exists
    obtain rfl := eq_sub_of_add_eq' e
    exact ⟨θ * (1 - a), by simp [lift, Quotient.eq_zero_iff_mem.2 (pow_le_self two_ne_zero m)],
      by simpa [← Ideal.Quotient.eq, Quotient.eq_zero_iff_mem.2 m] using simple, Q.mul_mem_left _ n⟩
  have prime : θ ^ N - 1 ∈ P := by simp [← Ideal.Quotient.eq, lift, one]
  obtain ⟨A, e⟩ := dvd_span_singleton.2 prime
  obtain ⟨a, m, _, n, f⟩ := IsCoprime.exists (I := A) (J := span {(p : 𝓞 K)}) <| split ▸ .mul_right
    (isCoprime_iff_codisjoint.2 (max.out.not_le_iff_codisjoint.1 fun l => simple (dvd_span_singleton.1 (by
      rw [e, sq]; exact mul_dvd_mul_left _ (dvd_iff_le.2 l))))).symm.pow_right
    (.of_mul_left_right (x := P) (e ▸ isCoprime_iff_exists.2 ⟨_, neg_mem (mem_span_singleton_self _), _, Q.pow_mem_of_mem small N (by omega), by ring⟩))
  obtain ⟨b, rfl⟩ := mem_span_singleton.1 n
  let B := Algebra.adjoin ℤ {θ}
  let t : B := ⟨θ, Algebra.self_mem_adjoin_singleton ℤ θ⟩
  obtain ⟨c, near, le⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (R := B) (M := 𝓞 K) (I := P.comap (algebraMap B _)) (N := 1)
    (Module.Finite.of_restrictScalars_finite ℤ B (𝓞 K)).fg_top le_rfl fun x _ => by
      obtain ⟨y, k⟩ : ∃ y : B, x - y ∈ P := by
        by_cases z : Ideal.Quotient.mk P x = 0
        · exact ⟨0, Ideal.Quotient.eq.1 z⟩
        obtain ⟨n, e⟩ := gen (.mk0 _ z)
        exact ⟨t ^ n, Ideal.Quotient.eq.1 (by simpa [t, lift] using congrArg Units.val e.symm)⟩
      obtain ⟨z, g⟩ := mem_span_singleton.1 (e ▸ mul_mem_mul k m)
      rw [show x = y + ((t ^ N - 1) • z + (p : B) • (b * (x - y))) by simp [Subalgebra.smul_def, t]; linear_combination g - (x - y) * f]
      exact Submodule.add_mem_sup (Submodule.algebraMap_mem y) (add_mem (Submodule.smul_mem_smul prime trivial) (Submodule.smul_mem_smul mem trivial))
  refine ⟨θ, c, fun m => P.one_notMem ((P.sub_mem_iff_right m).1 near), fun x => ?_⟩
  obtain ⟨y, e⟩ := Submodule.mem_one.1 (le ⟨x, trivial, rfl⟩)
  exact (congrArg (· ∈ B) e).mp y.2

omit [NumberField K] in
theorem sub_dvd_of_conductor (m : c ∈ conductor ℤ θ) {S : Type*} [CommRing S] (φ ψ : 𝓞 K →+* S) (x) : φ θ - ψ θ ∣ ψ c * (φ x - ψ x) := by
  have key x : φ θ - ψ θ ∣ φ (c * x) - ψ (c * x) := by
    obtain ⟨f, e⟩ := Algebra.adjoin_mem_exists_aeval ℤ θ (m x)
    have (φ : 𝓞 K →+* S) : φ (aeval θ f) = _ := (aeval_algHom_apply φ.toIntAlgHom θ f).symm
    rw [← e, this, this]; simpa only [eval_map_algebraMap] using! sub_dvd_eval_sub (φ θ) (ψ θ) (f.map (algebraMap ..))
  convert (key x).sub ((key 1).mul_right (φ x)) using 1; simp; ring

theorem adjoin_of_conductor (m : c ∈ conductor ℤ θ) (ne : c ≠ 0) : Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
  have key (x : 𝓞 K) : (c * x : K) ∈ IntermediateField.adjoin ℚ {(θ : K)} :=
    Algebra.adjoin_le (S := ((IntermediateField.adjoin ℚ {(θ : K)}).toSubalgebra.restrictScalars ℤ).comap (IsScalarTower.toAlgHom ℤ (𝓞 K) K))
      (Set.singleton_subset_iff.2 (IntermediateField.mem_adjoin_simple_self ℚ (θ : K))) (m x)
  refine IntermediateField.adjoin_eq_top_iff.1 (top_unique fun x _ => ?_)
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  simpa [mul_div_mul_left, ne] using div_mem (key a) (key b)

end QuaternionForms.Weil.Numbers
