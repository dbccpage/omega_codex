import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open Polynomial
open ShtukaTheory.Abelian (Qbar GalQ IsPrimeOver IsFrob)

namespace AlgebraicValuationRing

def ring {K : Type} [Field K] (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) : ValuationSubring K where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    change v (a * b) ≤ 1
    rw [map_mul]
    exact mul_le_one₀ ha (v.nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (hv a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by
    change v (-a) ≤ 1
    rwa [v.map_neg]
  mem_or_inv_mem' a := by
    rcases le_total (v a) 1 with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      change v a⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ h

theorem mem_maximalIdeal {K : Type} [Field K] (v : AbsoluteValue K ℝ) (O : ValuationSubring K) (hO : ∀ a, a ∈ O ↔ v a ≤ 1) (a : O) :
    a ∈ IsLocalRing.maximalIdeal O ↔ v a < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    by_contra hc
    have h1 : 1 ≤ v a := not_lt.1 hc
    have h0 : (a : K) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h1
      exact absurd h1 (by norm_num)
    have hi : (a : K)⁻¹ ∈ O := by
      rw [hO, map_inv₀]
      exact inv_le_one_of_one_le₀ h1
    exact h (IsUnit.of_mul_eq_one ⟨_, hi⟩ (Subtype.ext (mul_inv_cancel₀ h0)))
  · intro h hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have h1 : v a * v b = 1 := by
      rw [← map_mul]
      have : (a : K) * b = 1 := congrArg Subtype.val hb
      rw [this, map_one]
    have h2 : v b ≤ 1 := (hO _).1 b.2
    have h3 := v.nonneg (a : K)
    nlinarith

theorem exists_primitive (O : ValuationSubring Qbar) (a : O) : ∃ f : ℤ[X], f.IsPrimitive ∧ aeval a f = 0 := by
  have h : IsAlgebraic ℤ (a : Qbar) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨f, hf, ha⟩ := h
  refine ⟨f.primPart, f.isPrimitive_primPart, ?_⟩
  have h1 : aeval (a : Qbar) f.primPart = 0 := aeval_primPart_eq_zero hf ha
  apply O.subtype_injective
  rw [map_zero, ← h1]
  exact (aeval_algHom_apply O.subtype.toIntAlgHom a f.primPart).symm

end AlgebraicValuationRing

open AlgebraicValuationRing in
theorem val : LVal := by
  intro p v hp
  have hO : ∀ a, a ∈ ring v hp.ultra ↔ v a ≤ 1 := fun _ => Iff.rfl
  generalize ring v hp.ultra = O at hO
  have hm := mem_maximalIdeal v O hO
  have : Fact p.Prime := ⟨hp.prime⟩
  have hpm : (p : O) ∈ IsLocalRing.maximalIdeal O := by
    rw [hm]
    have : ((p : O) : Qbar) = p := map_natCast O.subtype p
    rw [this, hp.apply_eq]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.prime.one_lt)
  have : CharP (IsLocalRing.ResidueField O) p := by
    rw [CharP.charP_iff_prime_eq_zero hp.prime, ← map_natCast (IsLocalRing.residue O), IsLocalRing.residue_eq_zero_iff]
    exact hpm
  refine ⟨O, hO, hm, fun n hn => ?_, fun q σ hσ => ?_, fun k _ _ _ => ?_⟩
  · by_contra hc
    apply hn
    rw [← CharP.cast_eq_zero_iff (IsLocalRing.ResidueField O) p, ← map_natCast (IsLocalRing.residue O), IsLocalRing.residue_eq_zero_iff]
    exact hc
  · have hs : ∀ a : O, ((σ : Qbar →+* Qbar).comp O.subtype) a ∈ O := by
      intro a
      have h1 : σ a - (a : Qbar) ^ q ∈ O := (hO _).2 (hσ a ((hO _).1 a.2)).le
      have h2 := add_mem h1 (pow_mem a.2 q)
      rw [sub_add_cancel] at h2
      exact h2
    refine ⟨((σ : Qbar →+* Qbar).comp O.subtype).codRestrict O hs, fun a => ⟨rfl, ?_⟩⟩
    rw [hm]
    exact hσ a ((hO _).1 a.2)
  · let : Algebra (ZMod p) (IsLocalRing.ResidueField O) := ZMod.algebra _ p
    let : Algebra (ZMod p) k := ZMod.algebra _ p
    have : Algebra.IsAlgebraic (ZMod p) (IsLocalRing.ResidueField O) := by
      refine ⟨fun x => ?_⟩
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
      obtain ⟨f, hf, ha⟩ := exists_primitive O a
      refine ⟨f.map (algebraMap ℤ (ZMod p)), fun h0 => ?_, ?_⟩
      · have hd : C (p : ℤ) ∣ f := by
          rw [C_dvd_iff_dvd_coeff]
          intro i
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have := congrArg (coeff · i) h0
          simpa using this
        exact (Nat.prime_iff_prime_int.1 hp.prime).not_isUnit (hf _ hd)
      · rw [aeval_def] at ha
        have := hom_eval₂ f (algebraMap ℤ O) (IsLocalRing.residue O) a
        rw [ha, map_zero] at this
        rw [aeval_def, eval₂_map, this]
        congr 1
        exact RingHom.ext_int _ _
    let j : IsLocalRing.ResidueField O →ₐ[ZMod p] k := IsAlgClosed.lift
    refine ⟨(j : IsLocalRing.ResidueField O →+* k).comp (IsLocalRing.residue O), ?_⟩
    ext a
    rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero, IsLocalRing.residue_eq_zero_iff]

end AbelianMotives.ClassicalResults₂.VersalFamily
