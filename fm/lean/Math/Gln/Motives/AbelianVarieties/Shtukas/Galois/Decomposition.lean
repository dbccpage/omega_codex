import Gln.Motives.AbelianVarieties.Shtukas.Galois.Frobenius
import Gln.Motives.AbelianVarieties.ArithmeticSquare.Galois.Frobenius

set_option backward.isDefEq.respectTransparency false
namespace ShtukaTheory.Galois
open NumberField

theorem exists_pow_of_finite {k Ω : Type} [Field k] [Finite k] [Field Ω] (p : ℕ) [Fact p.Prime] [CharP k p]
    (f f' : k →+* Ω) : ∃ n : ℕ, ∀ x, f' x = f x ^ p ^ n := by
  let := ZMod.algebra k p
  let := f.toAlgebra
  let := (f.comp (algebraMap (ZMod p) k)).toAlgebra
  have : IsScalarTower (ZMod p) k Ω := .of_algebraMap_eq' rfl
  let τ : k →ₐ[ZMod p] Ω := ⟨f', RingHom.congr_fun (Subsingleton.elim (f'.comp (algebraMap (ZMod p) k)) _)⟩
  obtain ⟨n, e⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) k).2 (τ.restrictNormal k)
  refine ⟨n, fun x => (τ.restrictNormal_commutes k x).symm.trans ?_⟩
  rw [← e, ← map_pow]
  refine congrArg f ?_
  simp [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom]

theorem Unram.decomposition {S : Finset ℕ} {H : Subgroup GalQ} (h : Unram S H) (o : IsOpen (H : Set GalQ)) {v : AlgebraicPrime}
    (hp : v.p.Prime) (hv : v.p ∉ S) {δ : GalQ} (hδ : δ • v = v) : ∃ k : ℕ, (v.frob ^ k)⁻¹ * δ ∈ H := by
  obtain ⟨K, _, rfl⟩ := exists_fixingSubgroup o
  have := Fact.mk hp
  have F := AlgebraicPrime.isFrob_frob hp
  have keep {g : GalQ} (e : g • v = v) (x : 𝓞 Qbar) : g • x ∈ v.ideal hp ↔ x ∈ v.ideal hp := by
    have : v.abs (g x) = v.abs x := by conv_lhs => rw [← e, AlgebraicPrime.smul_abs, g.symm_apply_apply]
    exact iff_of_eq (congrArg (· < 1) this)
  obtain ⟨Ω, _, π, ker⟩ : ∃ (Ω : Type) (_ : Field Ω) (π : 𝓞 Qbar →+* Ω), ∀ x, π x = 0 ↔ x ∈ v.ideal hp :=
    ⟨(v.ideal hp).ResidueField, inferInstance, algebraMap _ _, fun _ => Ideal.algebraMap_residueField_eq_zero⟩
  let j := algebraMap (𝓞 K) (𝓞 Qbar)
  let u := Weights.Field.placeOf j (v.ideal hp) hp (AlgebraicPrime.p_mem_ideal hp)
  let := Ideal.Quotient.field u.asIdeal
  have : CharP (𝓞 K ⧸ u.asIdeal) v.p := (CharP.charP_iff_prime_eq_zero hp).2 <|
    Ideal.Quotient.eq_zero_iff_mem.2 (show j v.p ∈ v.ideal hp by simpa using AlgebraicPrime.p_mem_ideal hp)
  obtain ⟨k, hk⟩ := exists_pow_of_finite v.p (Ideal.Quotient.lift u.asIdeal (π.comp j) fun x hx => (ker _).2 hx)
    (Ideal.Quotient.lift u.asIdeal (π.comp ((MulSemiringAction.toRingHom GalQ _ δ).comp j))
      fun x hx => (ker _).2 ((keep hδ _).2 hx))
  have pow (n : ℕ) (x : 𝓞 Qbar) : π ((v.frob ^ n) • x) = π x ^ v.p ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, pow_succ, pow_mul, ← ih, ← map_pow, ← sub_eq_zero, ← map_sub, ker]
      exact F.2 _ ((v.frob ^ n) • x).2
  obtain ⟨g, hg⟩ := Motives.Galois.lift_inertia (K := K) (v.ideal hp)
    (MulSemiringAction.toRingEquiv GalQ _ ((v.frob ^ k)⁻¹ * δ)) fun x => by
      change ((v.frob ^ k)⁻¹ * δ) • j x - j x ∈ _
      rw [← keep (g := v.frob ^ k) ((MulAction.stabilizer GalQ v).pow_mem F.smul_eq k), smul_sub, smul_smul,
        mul_inv_cancel_left, ← ker, map_sub, sub_eq_zero, pow]
      exact hk (Ideal.Quotient.mk _ x)
  exact ⟨k, (Subgroup.mul_mem_cancel_right K.fixingSubgroup (x := g.restrictScalars ℚ) fun x => g.commutes x).1
    (h v hv _ ⟨hp, fun x hx => hg ⟨x, hx⟩⟩)⟩

end ShtukaTheory.Galois
