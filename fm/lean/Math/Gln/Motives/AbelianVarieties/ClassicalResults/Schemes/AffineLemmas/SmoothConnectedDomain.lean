import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Statements
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Ideal.IdempotentFG

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open scoped TensorProduct

theorem exists_sq_mul_eq_of_isArtinianRing {T : Type} [CommRing T] [IsArtinianRing T] [IsReduced T] (a : T) :
    ∃ c, a * a * c = a := by
  obtain ⟨n, c, hc⟩ := IsArtinian.exists_pow_succ_smul_dvd a (1 : T)
  simp only [smul_eq_mul, Nat.succ_eq_add_one, mul_one] at hc
  refine ⟨c, sub_eq_zero.mp (IsNilpotent.eq_zero ⟨n + 1, ?_⟩)⟩
  have : (a * a * c - a) ^ (n + 1) = (a ^ (n + 1) * c - a ^ n) * (a * (a * c - 1) ^ n) := by
    rw [show a * a * c - a = a * (a * c - 1) by ring, mul_pow]; ring
  rw [this, hc, sub_self, zero_mul]

theorem exists_separate_of_etale (R : Type) {S : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing S]
    [Algebra R S] [Algebra.Etale R S] {a b : S} (hab : a * b = 0) : ∃ e : S, (1 - e) * a = 0 ∧ e * b = 0 := by
  let F := FractionRing R
  have : Module.Finite F (F ⊗[R] S) := Algebra.FormallyUnramified.finite_of_free _ _
  have : IsReduced (F ⊗[R] S) := Algebra.FormallyUnramified.isReduced_of_field F _
  have : IsArtinianRing (F ⊗[R] S) := isArtinian_of_tower F inferInstance
  have hinj : Function.Injective (algebraMap S (S ⊗[R] F)) :=
    Algebra.TensorProduct.includeLeft_injective (S := R) (IsFractionRing.injective R F)
  obtain ⟨c, hc⟩ : ∃ c, algebraMap S (S ⊗[R] F) a * algebraMap S (S ⊗[R] F) a * c = algebraMap S (S ⊗[R] F) a := by
    obtain ⟨c, hc⟩ := exists_sq_mul_eq_of_isArtinianRing (Algebra.TensorProduct.comm R S F (algebraMap S (S ⊗[R] F) a))
    exact ⟨(Algebra.TensorProduct.comm R S F).symm c, (Algebra.TensorProduct.comm R S F).injective
      (by rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, hc])⟩
  have hi : IsIntegral S (algebraMap S (S ⊗[R] F) a * c) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.X, Polynomial.monic_X_pow_sub (Polynomial.degree_X_le.trans_lt (by decide)), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    linear_combination c * hc
  obtain ⟨z, hz⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := R) (S := S) (B := F)).2 ⟨_, hi⟩
  have hr : ∀ z, ∃ e, algebraMap S (S ⊗[R] F) e = (TensorProduct.toIntegralClosure R S F z).1 := by
    intro z
    induction z with
    | add x y hx hy =>
      obtain ⟨e, he⟩ := hx
      obtain ⟨e', he'⟩ := hy
      exact ⟨e + e', by simp only [map_add, he, he', Subalgebra.coe_add]⟩
    | tmul x y =>
      obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp y.2
      refine ⟨r • x, ?_⟩
      change (r • x) ⊗ₜ[R] (1 : F) = x ⊗ₜ[R] (y : F)
      rw [← hr, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
  obtain ⟨e, he⟩ := hr z
  rw [hz] at he
  replace he : algebraMap S (S ⊗[R] F) e = algebraMap S (S ⊗[R] F) a * c := he
  refine ⟨e, hinj ?_, hinj ?_⟩
  · rw [map_mul, map_sub, map_one, map_zero, he]
    linear_combination -hc
  · rw [map_mul, map_zero, he, mul_right_comm, ← map_mul, hab, map_zero, zero_mul]

theorem exists_separate_of_smooth (K : Type) {B : Type} [Field K] [CommRing B] [Algebra K B] [Algebra.Smooth K B] {a b : B}
    (hab : a * b = 0) : ∃ u v : B, u + v = 1 ∧ u * a = 0 ∧ v * b = 0 := by
  have h : Ideal.torsionOf B B a ⊔ Ideal.torsionOf B B b = ⊤ := by
    by_contra H
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ H
    obtain ⟨f, hfm, n, _, _, _⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := K) (p := m)
    obtain ⟨e, h1, h2⟩ := exists_separate_of_etale (MvPolynomial (Fin n) K) (S := Localization.Away f)
      (a := algebraMap B _ a) (b := algebraMap B _ b) (by rw [← map_mul, hab, map_zero])
    obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers f) e
    have hp : ∀ t : Submonoid.powers f, (t : B) ∉ m := by
      rintro ⟨_, k, rfl⟩ ht
      exact hfm (hm.isPrime.mem_of_pow_mem k ht)
    obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) (Localization.Away f) ((s - r) * a)).mp
      (by rw [map_mul, map_sub, ← hs]; linear_combination (algebraMap B (Localization.Away f) s) * h1)
    obtain ⟨t', ht'⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) (Localization.Away f) (r * b)).mp
      (by rw [map_mul, ← hs]; linear_combination (algebraMap B (Localization.Away f) s) * h2)
    have k1 : (t : B) * (s - r) ∈ m :=
      hle (Ideal.mem_sup_left ((Ideal.mem_torsionOf_iff _ _).mpr (by rw [smul_eq_mul, mul_assoc, ht])))
    have k2 : (t' : B) * r ∈ m :=
      hle (Ideal.mem_sup_right ((Ideal.mem_torsionOf_iff _ _).mpr (by rw [smul_eq_mul, mul_assoc, ht'])))
    have := m.add_mem ((hm.isPrime.mem_or_mem k1).resolve_left (hp t)) ((hm.isPrime.mem_or_mem k2).resolve_left (hp t'))
    rw [sub_add_cancel] at this
    exact hp s this
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp h)
  exact ⟨u, v, huv, (Ideal.mem_torsionOf_iff _ _).mp hu, (Ideal.mem_torsionOf_iff _ _).mp hv⟩

theorem lSmoothDomain_of : LSmoothDomain := by
  intro K B _ _ _ _ _ h
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  have : NoZeroDivisors B := ⟨fun {a b} hab => by
    have hI : IsIdempotentElem (Ideal.torsionOf B B a) := by
      refine le_antisymm Ideal.mul_le_left fun c hc => ?_
      have hc' : c * a = 0 := (Ideal.mem_torsionOf_iff _ _).mp hc
      obtain ⟨u, v, huv, hu, hv⟩ := exists_separate_of_smooth K (a := a) (b := c) (by rw [mul_comm, hc'])
      rw [show c = u * c by linear_combination hv - c * huv]
      exact Ideal.mul_mem_mul ((Ideal.mem_torsionOf_iff _ _).mpr hu) hc
    obtain ⟨e, he, hIe⟩ := (Ideal.isIdempotentElem_iff_of_fg _ (IsNoetherian.noetherian _)).mp hI
    rcases h e he with rfl | rfl
    · have : b ∈ Ideal.torsionOf B B a := (Ideal.mem_torsionOf_iff _ _).mpr (by rw [smul_eq_mul, mul_comm, hab])
      rw [hIe] at this
      exact Or.inr (by simpa using this)
    · have : (1 : B) ∈ Ideal.torsionOf B B a := hIe ▸ Submodule.mem_span_singleton_self _
      exact Or.inl (by simpa using this)⟩
  exact NoZeroDivisors.to_isDomain B

end AbelianMotives.ClassicalResults₂.Cv
