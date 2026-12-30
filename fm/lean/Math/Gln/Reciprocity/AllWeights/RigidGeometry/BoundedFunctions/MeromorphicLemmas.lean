import Gln.Reciprocity.AllWeights.RigidGeometry.BoundedFunctions.OrderOfVanishing
import Gln.Reciprocity.AllWeights.RigidGeometry.BoundedFunctions.EisensteinTheorem
import Gln.Reciprocity.AllWeights.RigidGeometry.BoundedFunctions.TaylorExpansion

noncomputable section

open PowerSeries IntermediateField WithZero

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Disc

section Fractions

variable {k Ω K A : Type} [Field k] [Field Ω] [Algebra k Ω] [Field K] [CommRing A] [IsDomain A] [Algebra K A]

def fractions (R : Subalgebra K A) (θ : Ω →+* A) (const : ∀ x : k, θ (algebraMap k Ω x) ∈ R) : IntermediateField k Ω where
  carrier := {x | ∃ r s : R, s ≠ 0 ∧ θ x * s = r}
  mul_mem' := by
    rintro x y ⟨r, s, hs, h⟩ ⟨r', s', hs', h'⟩
    refine ⟨r * r', s * s', mul_ne_zero hs hs', ?_⟩
    rw [map_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, ← h, ← h']; ring
  add_mem' := by
    rintro x y ⟨r, s, hs, h⟩ ⟨r', s', hs', h'⟩
    refine ⟨r * s' + r' * s, s * s', mul_ne_zero hs hs', ?_⟩
    simp only [map_add, Subalgebra.coe_mul, Subalgebra.coe_add, ← h, ← h']; ring
  algebraMap_mem' x := ⟨⟨_, const x⟩, 1, one_ne_zero, by simp⟩
  inv_mem' := by
    rintro x ⟨r, s, hs, h⟩
    by_cases hx : x = 0
    · exact ⟨0, 1, one_ne_zero, by simp [hx]⟩
    have e : θ x⁻¹ * r = s := by rw [← h, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hx, map_one, one_mul]
    refine ⟨s, r, ?_, e⟩
    rintro rfl
    exact hs (Subtype.ext (by simpa using e.symm))

omit [IsDomain A] in
theorem exists_valuation {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {F : Type} [Field F] {R : Subalgebra K A} (θ : F →+* A)
    (frac : ∀ x, ∃ r s : R, s ≠ 0 ∧ θ x * s = r) (w : Valuation R Γ) (supp : ∀ f, w f = 0 → f = 0) :
    ∃ v : Valuation F Γ, ∀ (x : F) (r s : R), θ x * s = r → v x * w s = w r := by
  choose num den ne eq using frac
  have wne : ∀ x, w (den x) ≠ 0 := fun x h => ne x (supp _ h)
  have key : ∀ (x : F) (r s : R), θ x * s = r → w (num x) / w (den x) * w s = w r := by
    intro x r s h
    have e : num x * s = r * den x := Subtype.ext (by
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul, ← h, ← eq x]; ring)
    rw [div_mul_eq_mul_div, div_eq_iff (wne x), ← map_mul, e, map_mul]
  refine ⟨{ toFun := fun x => w (num x) / w (den x)
            map_zero' := ?_, map_one' := ?_, map_mul' := ?_, map_add_le_max' := ?_ }, key⟩
  · simpa using key 0 0 1 (by simp)
  · have := key 1 1 1 (by simp)
    rwa [map_one, mul_one] at this
  · intro x y
    have := key (x * y) (num x * num y) (den x * den y) (by
      rw [map_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, ← eq x, ← eq y]; ring)
    rw [map_mul, map_mul] at this
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero (wne x) (wne y)), this]
  · intro x y
    have h := key (x + y) (num x * den y + num y * den x) (den x * den y) (by
      simp only [map_add, Subalgebra.coe_mul, Subalgebra.coe_add, ← eq x, ← eq y]; ring)
    have hx := key x (num x * den y) (den x * den y) (by
      simp only [Subalgebra.coe_mul, ← eq x]; ring)
    have hy := key y (num y * den x) (den x * den y) (by
      simp only [Subalgebra.coe_mul, ← eq y]; ring)
    have pos : 0 < w (den x * den y) := zero_lt_iff.2 (by rw [map_mul]; exact mul_ne_zero (wne x) (wne y))
    have le := w.map_add (num x * den y) (num y * den x)
    rw [← h, ← hx, ← hy] at le
    change w (num (x + y)) / w (den (x + y)) ≤ max (w (num x) / w (den x)) (w (num y) / w (den y))
    rcases le_max_iff.1 le with l | l
    · exact le_max_of_le_left (le_of_mul_le_mul_of_pos_right l pos)
    · exact le_max_of_le_right (le_of_mul_le_mul_of_pos_right l pos)

theorem mem_of_pow_eq [IsAlgClosed K] [CharZero K] {R : Subalgebra K A} {ℓ : ℕ} (pos : 0 < ℓ) {x y : A} (mem : y ∈ R)
    (eq : x ^ ℓ = y ^ ℓ) : x ∈ R := by
  haveI : NeZero ℓ := ⟨pos.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K ℓ
  have h := hζ.map_of_injective (algebraMap K A).injective
  have e := h.pow_sub_pow_eq_prod_sub_mul x y pos
  rw [eq, sub_self] at e
  obtain ⟨ξ, hξ, e⟩ := Finset.prod_eq_zero_iff.1 e.symm
  obtain ⟨i, -, rfl⟩ := h.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset pos _).1 hξ)
  rw [sub_eq_zero.1 e]
  exact R.mul_mem (R.pow_mem (R.algebraMap_mem ζ) i) mem

end Fractions

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable {k Ω : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Ω] [Algebra k Ω]

theorem exists_isTaylor_bounded (ι : Ω →+* 𝕂) {τ : Ω} (out : τ ∉ Set.range (algebraMap k Ω)) [Algebra.IsAlgebraic k⟮τ⟯ Ω]
    (S : Finset Ω) : ∃ (m : ℕ) (θ : Ω →+* 𝕂⟦X⟧), IsTaylor k ι τ ((p : 𝕂) ^ m) θ ∧ ∀ x ∈ S, θ x ∈ Bounded p := by
  obtain ⟨θ, h⟩ := exists_isTaylor (k := k) ι 1 out
  have : ∀ x, ∃ m : ℕ, ∀ m' ≥ m, IsBounded (rescale ((p : 𝕂) ^ m') (θ x)) := fun x => by
    obtain ⟨P, root, simple⟩ := h.exists_equation out x
    exact exists_isBounded_rescale root simple
  choose m hm using this
  have hC : ∀ a b : 𝕂, rescale a (C b) = C b := fun a b => by
    ext n
    rw [coeff_rescale, coeff_C]
    split_ifs with hn <;> simp [hn]
  refine ⟨S.sup m, (rescale ((p : 𝕂) ^ S.sup m)).comp θ, ⟨fun x => ?_, ?_, fun x => ?_⟩, fun x hx => hm x _ (Finset.le_sup hx)⟩
  · rw [RingHom.comp_apply, h.const, hC]
  · rw [RingHom.comp_apply, h.gen, map_one, one_mul, map_add, hC, rescale_X]
  · rw [RingHom.comp_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, h.zero]

theorem map_symm_map (g : Gal(𝕂/ℚ_[p])) (f : 𝕂⟦X⟧) :
    PowerSeries.map (g.symm : 𝕂 →+* 𝕂) (PowerSeries.map (g : 𝕂 →+* 𝕂) f) = f := by
  ext n
  simp

theorem equivariant {ι : Ω →+* 𝕂} {τ : Ω} {τ₀ : ℚ_[p]} (rational : ι τ = algebraMap ℚ_[p] 𝕂 τ₀)
    (out : τ ∉ Set.range (algebraMap k Ω)) [Algebra.IsAlgebraic k⟮τ⟯ Ω] {m : ℕ} {θ : Ω →+* 𝕂⟦X⟧}
    (h : IsTaylor k ι τ ((p : 𝕂) ^ m) θ) {g : Gal(𝕂/ℚ_[p])} {γ : Ω ≃+* Ω} {γ₀ : k ≃+* k} (above : ∀ x, ι (γ x) = g (ι x))
    (base : ∀ x, γ (algebraMap k Ω x) = algebraMap k Ω (γ₀ x)) (x : Ω) :
    PowerSeries.map (g.symm : 𝕂 →+* 𝕂) (θ (γ x)) = θ x := by
  have fix : γ τ = τ := ι.injective (by rw [above, rational, g.commutes])
  have h' : IsTaylor k ι τ ((p : 𝕂) ^ m) ((PowerSeries.map (g.symm : 𝕂 →+* 𝕂)).comp (θ.comp (γ : Ω →+* Ω))) := by
    refine ⟨fun x => ?_, ?_, fun x => ?_⟩
    · change PowerSeries.map (g.symm : 𝕂 →+* 𝕂) (θ (γ _)) = _
      rw [base, h.const, ← base, above, map_C]
      simp
    · change PowerSeries.map (g.symm : 𝕂 →+* 𝕂) (θ (γ _)) = _
      rw [fix, h.gen, map_add, map_mul, map_C, map_C, map_X, rational, map_pow (g.symm : 𝕂 →+* 𝕂), map_natCast]
      simp
    · change constantCoeff (PowerSeries.map (g.symm : 𝕂 →+* 𝕂) (θ (γ _))) = _
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h.zero, above]
      simp
  exact DFunLike.congr_fun (h'.unique out h) x

theorem exists_rat (τ₀ : ℚ_[p]) (m : ℕ) : ∃ (q : ℚ) (c : ℚ_[p]), ‖c‖ < 1 ∧ (q : ℚ_[p]) = τ₀ + (p : ℚ_[p]) ^ m * c := by
  have ne : (p : ℚ_[p]) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨q, hq⟩ := Padic.rat_dense p τ₀ (norm_pos_iff.2 ne)
  refine ⟨q, (q - τ₀) / (p : ℚ_[p]) ^ m, ?_, by field_simp; ring⟩
  rwa [norm_div, div_lt_one (norm_pos_iff.2 ne), norm_sub_rev]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Disc
