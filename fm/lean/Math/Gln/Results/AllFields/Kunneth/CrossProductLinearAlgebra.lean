import Gln.Results.AllFields.Kunneth.PerfectPairings

set_option autoImplicit false

open TensorProduct

namespace MainClauses.ArithmeticGeometry.Chow.Tensor.Kun

variable {K A B C A' B' C' : Type} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
  [AddCommGroup A'] [Module K A'] [AddCommGroup B'] [Module K B'] [AddCommGroup C'] [Module K C']

theorem injective (c : A →ₗ[K] B →ₗ[K] C) {I J : Type} (s : I → A →ₗ[K] K) (t : J → B →ₗ[K] K) (τ : I → J → C →ₗ[K] K) (hs : ∀ x, (∀ i, s i x = 0) → x = 0)
    (ht : ∀ y, (∀ j, t j y = 0) → y = 0) (h : ∀ i j x y, τ i j (c x y) = s i x * t j y) : Function.Injective (lift c) := by
  classical
  let b := Module.Basis.ofVectorSpace K B
  have key (i) (u : A ⊗[K] B) : (∀ k, s i (equivFinsuppOfBasisRight b u k) = b.repr (lift (.lsmul K B ∘ₗ s i) u) k) ∧ ∀ j, t j (lift (.lsmul K B ∘ₗ s i) u) = τ i j (lift c u) := by
    induction u with
    | add _ _ h h' => simp only [map_add, Finsupp.add_apply, h, h', implies_true, and_self]
    | tmul x y => simp [h, mul_comm]
  refine (injective_iff_map_eq_zero _).2 fun u hu => (equivFinsuppOfBasisRight b).map_eq_zero_iff.1 (Finsupp.ext fun k => hs _ fun i => ?_)
  rw [(key i u).1, ht _ fun j => ((key i u).2 j).trans (by rw [hu, map_zero]), map_zero, Finsupp.zero_apply]

theorem eq_of_pairing {c : A →ₗ[K] B →ₗ[K] C} (onto : Function.Surjective (lift c)) {m : C →ₗ[K] C →ₗ[K] C} {t : C →ₗ[K] K} (perfect : ∀ z, (∀ w, t (m z w) = 0) → z = 0)
    {z z' : C} (h : ∀ x y, t (m z (c x y)) = t (m z' (c x y))) : z = z' := by
  have e : t ∘ₗ m z = t ∘ₗ m z' := (LinearMap.cancel_right onto).1 (ext' h)
  refine sub_eq_zero.1 (perfect _ fun w => ?_)
  rw [map_sub, LinearMap.sub_apply, map_sub]
  exact sub_eq_zero.2 (LinearMap.congr_fun e w)

theorem sum_cross {E : Type} [Field E] {I J L : Type*} (j : E →+* K) {c : A →ₗ[K] B →ₗ[K] C} {c' : A' →ₗ[K] B' →ₗ[K] C'} {u : I → A →ₗ[K] A'} {w : J → B →ₗ[K] B'}
    {z : L → C →ₗ[K] C'} {σ : I → J → L} {x : A} {y : B} (h : ∀ i k, z (σ i k) (c x y) = c' (u i x) (w k y)) (p : I →₀ E) (q : J →₀ E) :
    ((p.sum fun i a => q.sum fun k b => Finsupp.single (σ i k) (a * b)).sum fun l a => j a • z l) (c x y) =
      c' ((p.sum fun i a => j a • u i) x) ((q.sum fun k b => j b • w k) y) := by
  have zero (l) : j 0 • z l = 0 := by rw [map_zero, zero_smul]
  have add (l a b) : j (a + b) • z l = j a • z l + j b • z l := by rw [map_add, add_smul]
  simp only [Finsupp.sum_sum_index (h := fun l a => j a • z l) zero add, Finsupp.sum_single_index (h := fun l a => j a • z l) (zero _)]
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum c', map_smul c', h]
  simp only [map_sum, map_smul, map_mul, Finset.smul_sum, smul_smul]

theorem base_cross {L : Type} [Field L] [Algebra K L] {m : LinearMap.BilinMap K C C} {m' : LinearMap.BilinMap K C' C'} {a : A →ₗ[K] C} {b : B →ₗ[K] C} {a' : A' →ₗ[K] C'}
    {b' : B' →ₗ[K] C'} {u : A →ₗ[K] A'} {w : B →ₗ[K] B'} {z : C →ₗ[K] C'} (h : ∀ x y, z (m (a x) (b y)) = m' (a' (u x)) (b' (w y))) (x : L ⊗[K] A) (y : L ⊗[K] B) :
    z.baseChange L (m.baseChange L (a.baseChange L x) (b.baseChange L y)) = m'.baseChange L (a'.baseChange L (u.baseChange L x)) (b'.baseChange L (w.baseChange L y)) := by
  simpa [LinearMap.baseChange_comp] using Base.mul_congr (u' := a' ∘ₗ u) (w' := b' ∘ₗ w) (t' := .id) h x y

end MainClauses.ArithmeticGeometry.Chow.Tensor.Kun
