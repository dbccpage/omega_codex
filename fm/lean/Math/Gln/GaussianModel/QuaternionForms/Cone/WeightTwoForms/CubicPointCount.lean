import Gln.GaussianModel.QuaternionForms.Statement.Modularity

noncomputable section
namespace QuaternionForms.Cone.Forms
open Finset Polynomial
variable {q : ℕ} [hq : Fact q.Prime] {R : Type} [CommRing R] [IsDomain R] [CharZero R] {ω : R}

def cubic : WeierstrassCurve ℤ := ⟨0, 0, 1, 0, 0⟩

theorem cubic_ne : cubic.Δ ≠ 0 := by decide

theorem trace_cubic : frobTrace cubic q = q - ∑ y : ZMod q, #{x | x ^ 3 = y * (1 - y)} := by
  rw [frobTrace, Nat.card_congr ((Equiv.neg _).subtypeEquiv (q := fun P : ZMod q × ZMod q => P.1 ^ 3 = P.2 * (1 - P.2)) fun P => by
    simp [WeierstrassCurve.Affine.equation_iff, cubic]; grind), Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [card_filter, Fintype.sum_prod_type_right]

theorem trace_inert (h : q % 3 ≠ 1) : frobTrace cubic q = 0 := by
  have l := hq.out.two_le
  have : Function.Bijective fun x : ZMod q => x ^ 3 := Finite.surjective_iff_bijective.1 fun a => by
    obtain rfl | n := eq_or_ne a 0
    · exact ⟨0, by simp⟩
    obtain ⟨u, e⟩ := (Nat.Coprime.pow_left_bijective (G := (ZMod q)ˣ) (n := 3)
      (by rw [Nat.card_eq_fintype_card, ZMod.card_units]; exact (Nat.prime_three.coprime_iff_not_dvd.2 (by omega)).symm)).2 (.mk0 a n)
    exact ⟨u, congrArg Units.val e⟩
  have one (a : ZMod q) : #{x | x ^ 3 = a} = 1 := Fintype.existsUnique_iff_card_one _ |>.1 (this.existsUnique a)
  simp [trace_cubic, one]

theorem trace_split (w : IsPrimitiveRoot ω 3) (h : q % 3 = 1) : ∃ a b : R, 3 ∣ a - 1 ∧ 3 ∣ b - 1 ∧ a * b = q ∧ a + b = frobTrace cubic q := by
  classical
  have dvd : 3 ∣ q - 1 := by omega
  have sum : 1 + ω + ω ^ 2 = 0 := by simpa [sum_range_succ] using w.geom_sum_eq_zero
  obtain ⟨χ, o⟩ := MulChar.exists_mulChar_orderOf (ZMod q) (by simpa) w
  have cube : χ ^ 3 = 1 := o ▸ pow_orderOf_eq_one χ
  have ne (k) (n : ¬3 ∣ k) : χ ^ k ≠ 1 := fun e => n (o ▸ orderOf_dvd_of_pow_eq_one e)
  have inv : χ⁻¹ = χ * χ := inv_eq_of_mul_eq_one_right (pow_three χ ▸ cube)
  have val {a : ZMod q} (n : a ≠ 0) : χ a ^ 3 = 1 := by rw [← χ.pow_apply' (by simp), cube, MulChar.one_apply n.isUnit]
  have count (a : ZMod q) : (#{x | x ^ 3 = a} : R) = 1 + χ a + χ⁻¹ a := by
    obtain rfl | n := eq_or_ne a 0
    · simp [filter_eq', MulChar.map_zero]
    obtain ⟨g, gen⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
    obtain ⟨ζ, z⟩ := exists_prime_orderOf_dvd_card (G := (ZMod q)ˣ) 3 (by rwa [ZMod.card_units])
    have z : IsPrimitiveRoot (ζ : ZMod q) 3 := IsPrimitiveRoot.coe_units_iff.2 (z ▸ .orderOf ζ)
    rw [show univ.filter (· ^ 3 = a) = (nthRoots 3 a).toFinset by ext; simp, Multiset.toFinset_card_of_nodup (z.nthRoots_nodup n), z.card_nthRoots, inv, χ.mul_apply]
    split_ifs with c
    · obtain ⟨x, rfl⟩ := c
      rw [map_pow, val (by simpa using n)]; norm_num
    refine mul_left_cancel₀ (a := χ a - 1) (sub_ne_zero.2 fun e => c ?_) (by push_cast; linear_combination -val n)
    obtain ⟨k, f⟩ := mem_powers_iff_mem_zpowers.2 (gen (.mk0 a n))
    obtain rfl : (g : ZMod q) ^ k = a := congrArg Units.val f
    obtain ⟨k, rfl⟩ := not_imp_not.1 (ne k) ((MulChar.eq_iff gen ..).2 (by simpa [χ.pow_apply_coe] using e))
    exact ⟨_, (pow_mul' ..).symm⟩
  have primary {χ : MulChar (ZMod q) R} (c : χ ^ 3 = 1) : 3 ∣ -jacobiSum χ χ - 1 := by
    obtain ⟨z, -, e⟩ := exists_jacobiSum_eq_neg_one_add (by simp) c c (by simpa) w
    exact ⟨z * ω, by linear_combination -e - z * sum⟩
  refine ⟨_, _, primary cube, primary (χ := χ⁻¹) (by simp [cube]), ?_, ?_⟩
  · have i := IsFractionRing.injective R (FractionRing R)
    have n := (MulChar.ringHomComp_ne_one_iff i).2 (pow_one χ ▸ ne 1 (by omega))
    apply i
    rw [neg_mul_neg, map_mul, ← jacobiSum_ringHomComp, ← jacobiSum_ringHomComp, ← MulChar.ringHomComp_inv, jacobiSum_mul_jacobiSum_inv _ n n]
    · simp
    · rw [← MulChar.ringHomComp_mul, MulChar.ringHomComp_ne_one_iff i, ← sq]; exact ne 2 (by omega)
    · simp [ZMod.ringChar_zmod_n]; omega
  simp [trace_cubic, count, sum_add_distrib, jacobiSum, -sum_boole]; ring

end QuaternionForms.Cone.Forms
