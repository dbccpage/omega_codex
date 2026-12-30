import Mathlib

open Matrix Polynomial

namespace ReciprocityAllWeights.GaloisAwayFromEll

variable {k n : Type} [Field k] [Fintype n] [DecidableEq n]

theorem ker_le_of_trace_eq {A : Type} [Ring A] [Algebra k A] {φ ψ : A →ₐ[k] Matrix n n k} (onto : Function.Surjective φ)
    (h : ∀ a, (φ a).trace = (ψ a).trace) {a : A} (zero : ψ a = 0) : φ a = 0 := by
  refine ext_iff_trace_mul_right.2 fun x => ?_
  obtain ⟨b, rfl⟩ := onto x
  rw [← map_mul, h, map_mul, zero, zero_mul, zero_mul]

theorem exists_conj_of_algEquiv (e : Matrix n n k ≃ₐ[k] Matrix n n k) : ∃ T : GL n k, ∀ x, e x = T.val * x * (T⁻¹).val := by
  obtain ⟨T, hT⟩ := ((toLinAlgEquiv' (R := k) (n := n)).symm.trans (e.trans toLinAlgEquiv')).eq_linearEquivConjAlgEquiv
  refine ⟨⟨LinearMap.toMatrix' T.toLinearMap, LinearMap.toMatrix' T.symm.toLinearMap, by simp [← LinearMap.toMatrix'_comp],
    by simp [← LinearMap.toMatrix'_comp]⟩, fun x => ?_⟩
  have := congrArg LinearMap.toMatrix' (AlgEquiv.congr_fun hT (toLinAlgEquiv' x))
  rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, AlgEquiv.trans_apply, LinearEquiv.conjAlgEquiv_apply, LinearMap.toMatrix'_comp,
    LinearMap.toMatrix'_comp] at this
  have back (y : Matrix n n k) : LinearMap.toMatrix' (toLinAlgEquiv' y) = y := LinearMap.toMatrix'_toLin' y
  rw [back, back, ← mul_assoc] at this
  exact this

theorem exists_conj_of_trace_eq {G : Type} [Group G] {ρ ρ₁ : G →* GL n k} (span : Submodule.span k (Set.range fun g => (ρ g).val) = ⊤)
    (h : ∀ g, (ρ g).val.trace = (ρ₁ g).val.trace) : ∃ T : GL n k, ∀ g, ρ₁ g = T * ρ g * T⁻¹ := by
  let φ := MonoidAlgebra.lift k (Matrix n n k) G ((Units.coeHom _).comp ρ)
  let ψ := MonoidAlgebra.lift k (Matrix n n k) G ((Units.coeHom _).comp ρ₁)
  have traces (a) : (φ a).trace = (ψ a).trace := by
    induction a using MonoidAlgebra.induction_on with
    | of g => simpa [φ, ψ] using h g
    | add a b ha hb => simp [ha, hb]
    | smul c a ha => simp [ha]
  have onto : Function.Surjective φ := by
    rw [show Function.Surjective φ ↔ LinearMap.range φ.toLinearMap = ⊤ from (LinearMap.range_eq_top (f := φ.toLinearMap)).symm, eq_top_iff, ← span, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact ⟨MonoidAlgebra.of k G g, by simp [φ]⟩
  obtain ⟨s, hs⟩ := φ.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 onto)
  have right (x) : φ (s x) = x := LinearMap.congr_fun hs x
  have inj : Function.Injective (ψ.toLinearMap ∘ₗ s) :=
    (injective_iff_map_eq_zero _).2 fun x zero => right x ▸ ker_le_of_trace_eq onto traces zero
  have surj := LinearMap.injective_iff_surjective.1 inj
  have onto' : Function.Surjective ψ := Function.Surjective.of_comp (g := s) surj
  have same (a) : ψ (s (φ a)) = ψ a := by
    rw [← sub_eq_zero, ← map_sub]
    exact ker_le_of_trace_eq onto' (fun a => (traces a).symm) (by rw [map_sub, right, sub_self])
  obtain ⟨T, hT⟩ := exists_conj_of_algEquiv (.ofLinearEquiv (.ofBijective _ ⟨inj, surj⟩) (show ψ (s 1) = 1 by simpa using same 1) fun x y => by
    obtain ⟨a, rfl⟩ := onto x
    obtain ⟨b, rfl⟩ := onto y
    change ψ (s _) = ψ (s _) * ψ (s _)
    rw [← map_mul, same, same, same, map_mul])
  refine ⟨T, fun g => Units.ext ?_⟩
  have := (same (MonoidAlgebra.of k G g)).symm.trans (hT _)
  simpa [φ, ψ] using this

theorem trace_eq_of_roots_eq {L : Type} [Field L] [IsAlgClosed L] (σ : k →+* L) {A B : Matrix n n k}
    (h : (A.charpoly.map σ).roots = (B.charpoly.map σ).roots) : A.trace = B.trace := by
  refine σ.injective ?_
  rw [AddMonoidHom.map_trace, AddMonoidHom.map_trace, trace_eq_sum_roots_charpoly, trace_eq_sum_roots_charpoly, charpoly_map, charpoly_map, h]

theorem charpoly_conj (T A : GL n k) : (T * A * T⁻¹).val.charpoly = A.val.charpoly := by
  simp

end ReciprocityAllWeights.GaloisAwayFromEll
