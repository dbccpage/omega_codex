import Gln.PCurvature.GrothendieckKatz.Basic.Defs

namespace GrothendieckKatz

namespace Simple

variable {k S : Type} [CommRing k] [CommRing S] [Algebra k S]

theorem derivation_mem_mul [Algebra.FormallySmooth k S] {I J : Ideal S}
    (h : ∀ D : Derivation k S S, ∀ a ∈ I, D a ∈ I) (E : Derivation k S J) {a : S} (ha : a ∈ I) :
    (E a : S) ∈ I * J := by
  obtain ⟨s, hs⟩ := (Module.projective_def (R := S) (P := Ω[S⁄k])).1 inferInstance
  rw [← E.liftKaehlerDifferential_comp_D, ← hs (KaehlerDifferential.D k S a),
    Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Submodule.coe_sum]
  refine sum_mem fun w _ => ?_
  rw [map_smul]
  exact Ideal.mul_mem_mul (h ((Finsupp.lapply w ∘ₗ s).compDer (KaehlerDifferential.D k S)) a ha)
    (E.liftKaehlerDifferential w).2

variable (k) in
theorem exists_euler_derivation [Algebra.FormallySmooth k S] (J : Ideal S)
    [Algebra.FormallySmooth k (S ⧸ J)] :
    ∃ E : Derivation k S J, ∀ a ∈ J, (E a : S) - a ∈ J ^ 2 := by
  obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := k) (P := S) (A := S ⧸ J)
    Ideal.Quotient.mk_surjective).1 inferInstance
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property (Ideal.toCotangent _)
    (l ∘ₗ TensorProduct.mk S (S ⧸ J) Ω[S⁄k] 1) (Ideal.toCotangent_surjective _)
  have hJ : RingHom.ker (algebraMap S (S ⧸ J)) = J := Ideal.mk_ker
  rw [← hJ]
  refine ⟨φ.compDer (KaehlerDifferential.D k S), fun a ha => ?_⟩
  exact (Ideal.toCotangent_eq _).1 ((LinearMap.congr_fun hφ (KaehlerDifferential.D k S a)).trans
    (LinearMap.congr_fun hl (Ideal.toCotangent _ ⟨a, ha⟩)))

theorem euler_identity {J : Ideal S} {E : Derivation k S J} (hE : ∀ a ∈ J, (E a : S) - a ∈ J ^ 2)
    {n : ℕ} {a : S} (ha : a ∈ J ^ n) : (E a : S) - n * a ∈ J ^ (n + 1) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun b hb c hc => ?_) fun b c hb hc => ?_
    · have h₁ := Ideal.mul_mem_mul (ih hb) hc
      have h₂ := Ideal.mul_mem_mul hb (hE c hc)
      rw [← pow_succ] at h₁
      rw [← pow_add] at h₂
      convert Ideal.add_mem _ h₁ h₂ using 1
      simp only [Derivation.leibniz, Submodule.coe_add, Submodule.coe_smul, smul_eq_mul,
        Nat.cast_succ]
      ring
    · rw [map_add, Submodule.coe_add, mul_add, add_sub_add_comm]
      exact add_mem hb hc

theorem le_pow_of_derivation_stable {k : Type} [Field k] [CharZero k] [Algebra k S]
    [Algebra.FormallySmooth k S] {I J : Ideal S} [Algebra.FormallySmooth k (S ⧸ J)]
    (h : ∀ D : Derivation k S S, ∀ a ∈ I, D a ∈ I) (hIJ : I ≤ J) (n : ℕ) : I ≤ J ^ n := by
  obtain ⟨E, hE⟩ := exists_euler_derivation k J
  induction n with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using hIJ
    intro a ha
    have hunit : IsUnit (n : S) := by
      simpa only [map_natCast] using (Nat.cast_ne_zero.2 hn : (n : k) ≠ 0).isUnit.map
        (algebraMap k S)
    have hEa : (E a : S) ∈ J ^ (n + 1) := by
      rw [pow_succ]
      exact Ideal.mul_mono_left ih (derivation_mem_mul h E ha)
    exact (Ideal.unit_mul_mem_iff_mem _ hunit).1
      ((Submodule.sub_mem_iff_right _ hEa).1 (euler_identity hE (ih ha)))

end Simple

theorem eq_top_of_derivation_stable (k : Type) {S : Type} [Field k] [CharZero k] [CommRing S]
    [IsDomain S] [Algebra k S] [Algebra.Smooth k S] {I : Ideal S} (h0 : I ≠ ⊥)
    (h : ∀ D : Derivation k S S, ∀ a ∈ I, D a ∈ I) : I = ⊤ := by
  by_contra hI
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  have : Algebra.FormallySmooth k (S ⧸ m) := by
    let _ := Ideal.Quotient.field m
    exact Algebra.FormallySmooth.of_perfectField
  refine h0 (eq_bot_iff.2 ?_)
  rw [← m.iInf_pow_eq_bot_of_isDomain hm.ne_top]
  exact le_iInf (Simple.le_pow_of_derivation_stable h hIm)

end GrothendieckKatz
