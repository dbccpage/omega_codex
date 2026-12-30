import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.IntegralPoints
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.Nagata

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal
open Function Set Filter

variable [Datum] (𝕜 : Coef) (A : Type) [CommRing A] [Algebra 𝕜.int A] [Algebra.FiniteType 𝕜.int A] [IsDomain A] [CharZero A]

theorem exists_conductor : ∃ d : A, d ≠ 0 ∧ ∀ a b : A, b ≠ 0 → (∀ φ : A →ₐ[𝕜.int] Cl, (∀ x, ‖φ x‖₊ ≤ 1) → ‖φ a‖₊ ≤ ‖φ b‖₊) →
    ∃ u : A, b ∣ (1 - ℓ * u) * d * a := by
  have l := (Fact.out : ℓ.Prime).ne_zero
  have := 𝕜.faithfulSMul (A := A) (Nat.cast_ne_zero.2 l)
  obtain ⟨K, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra A K), IsFractionRing A K := ⟨FractionRing A, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨d, n, D⟩ := Nagata.exists_isConductor 𝕜.int A K
  refine ⟨d, n, fun a b n h => (D ℓ (algebraMap A K a / algebraMap A K b) fun V v w => ?_).imp fun u => .imp fun c e => ?_⟩; swap
  · have n : algebraMap A K b ≠ 0 := by simpa
    refine IsFractionRing.injective A K ?_
    simp only [map_mul, e, Algebra.smul_def]; field_simp
  by_contra f
  have z : a ≠ 0 := by rintro rfl; simp at f
  have g : V.valuation (algebraMap A K b / algebraMap A K a) < 1 := by
    rw [← inv_div, map_inv₀]; exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (V.mem_of_valuation_le_one _) f))
  let ψ : Polynomial A →+* V := Polynomial.eval₂RingHom ((algebraMap A K).codRestrict V v) ⟨_, V.mem_of_valuation_le_one _ g.le⟩
  have J (x) : x ∈ (IsLocalRing.maximalIdeal V).comap ψ ↔ V.valuation (ψ x) < 1 := V.valuation_lt_one_iff _
  obtain ⟨u, m, k, e⟩ := nullstellensatz 𝕜 (RingHom.ker ψ) _ ((J _).2 (by simpa using w)) (h := .C a) fun φ i j k => by
    have e : φ (.C b) = φ (.C a) * φ .X := by
      rw [← map_mul, ← sub_eq_zero, ← map_sub]
      exact k _ (Subtype.ext (by simp [ψ, mul_div_cancel₀, z]))
    have q : ‖φ (.C a)‖₊ ≤ ‖φ (.C b)‖₊ := h (φ.comp Polynomial.CAlgHom) fun _ => i _
    rw [e, nnnorm_mul] at q
    exact by_contra fun n => q.not_gt (mul_lt_of_lt_one_right (nnnorm_pos.2 n) (j _ ((J _).2 (by simpa [ψ] using g))))
  have p : ψ ((ℓ * .C a) ^ k) ≠ 0 := by
    rw [← map_natCast Polynomial.C, ← map_mul, ← map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact fun e => by simpa [l, z] using (IsFractionRing.to_map_eq_zero_iff (K := K)).1 (congrArg Subtype.val e)
  rw [RingHom.mem_ker, map_mul, mul_eq_zero_iff_right p, map_sub, sub_eq_zero] at e
  simpa [← e] using (J u).1 m

end SteinbergRankThree.Half
