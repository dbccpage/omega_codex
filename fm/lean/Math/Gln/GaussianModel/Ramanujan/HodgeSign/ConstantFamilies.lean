import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Families
import Gln.GaussianModel.Ramanujan.Variety.Constructions

namespace RamanujanBound.Variety.Params

open Function TensorProduct

variable {k : Type} [Field k] {X W X' W' : Variety k}

structure Free (B : W.Params) (f : X.A →ₐ[k] W.A) : Prop where
  lift (R : Type) [CommRing R] [Algebra k R] (φ : X.A →ₐ[k] R) (a : B.ι → R) (b : B.τ → R) :
    ∃ ψ : W.A →ₐ[k] R, (∀ x, ψ (f x) = φ x) ∧ (∀ j, ψ (B.lead j) = a j) ∧ ∀ v, ψ (B.eqn v) = b v
  ext {R : Type} [CommRing R] [Algebra k R] (φ ψ : W.A →ₐ[k] R) :
    (∀ x, φ (f x) = ψ (f x)) → (∀ j, φ (B.lead j) = ψ (B.lead j)) → (∀ v, φ (B.eqn v) = ψ (B.eqn v)) → ∀ w, φ w = ψ w

namespace Free

variable {B : W.Params} {f : X.A →ₐ[k] W.A} (h : B.Free f)
include h

theorem exists_poly : ∃ ψ : W.A →ₐ[k] MvPolynomial (B.ι ⊕ B.τ) X.A, (∀ v, ψ (B.eqn v) = .X (.inr v)) ∧
    ∀ w, (ψ w).eval₂ f (Sum.elim B.lead B.eqn) = w := by
  obtain ⟨ψ, a, b, c⟩ := h.lift (MvPolynomial (B.ι ⊕ B.τ) X.A) (IsScalarTower.toAlgHom ..) (.X ∘ .inl) (.X ∘ .inr)
  exact ⟨ψ, c, h.ext ((MvPolynomial.aevalTower f (Sum.elim B.lead B.eqn)).comp ψ) (.id ..) (by simp [a]) (by simp [b]) (by simp [c])⟩

theorem isDomain [IsDomain X.A] : IsDomain W.A :=
  have ⟨ψ, _, e⟩ := h.exists_poly
  (LeftInverse.injective e).isDomain ψ

theorem prime [IsDomain X.A] (S : Set B.τ) : (Ideal.span (B.eqn '' S)).IsPrime ∧ ∀ v ∉ S, B.eqn v ∉ Ideal.span (B.eqn '' S) := by
  classical
  have := h.isDomain
  have le (ψ : W.A →ₐ[k] W.A) (z : ∀ v ∈ S, ψ (B.eqn v) = 0) : Ideal.span (B.eqn '' S) ≤ RingHom.ker ψ :=
    Ideal.span_le.2 (Set.image_subset_iff.2 z)
  refine ⟨?_, fun v n m => ?_⟩
  · obtain ⟨ψ, a, b, c⟩ := h.lift W.A f B.lead fun v => if v ∈ S then 0 else B.eqn v
    convert RingHom.ker_isPrime ψ
    refine (le ψ (by simp +contextual [c])).antisymm fun w (z : ψ w = 0) => ?_
    have := h.ext (Ideal.Quotient.mkₐ k (.span (B.eqn '' S))) ((Ideal.Quotient.mkₐ k _).comp ψ) (by simp [a]) (by simp [b]) (fun v => ?_) w
    · simpa [z, Ideal.Quotient.eq_zero_iff_mem] using this
    · by_cases m : v ∈ S <;> simp [c, m, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨v, m, rfl⟩
  · obtain ⟨ψ, -, -, c⟩ := h.lift W.A f B.lead fun v => if v ∈ S then 0 else 1
    simpa [c, n] using le ψ (by simp +contextual [c]) m

theorem isPrime [IsDomain X.A] : B.ideal.IsPrime := by simpa [ideal] using (h.prime .univ).1

theorem prod {B' : W'.Params} {f' : X'.A →ₐ[k] W'.A} (h' : B'.Free f') :
    Free (X := X.prod X') ((B.comap (W.fst W')).sum (B'.comap (W.snd W'))) (Algebra.TensorProduct.map f f') where
  lift R _ _ (φ : X.A ⊗[k] X'.A →ₐ[k] R) a b := by
    obtain ⟨ψ, e, ea, eb⟩ := h.lift R (φ.comp Algebra.TensorProduct.includeLeft) (a ∘ .inl) (b ∘ .inl)
    obtain ⟨ψ', e', ea', eb'⟩ := h'.lift R (φ.comp Algebra.TensorProduct.includeRight) (a ∘ .inr) (b ∘ .inr)
    have l := Algebra.TensorProduct.productMap_left_apply ψ ψ'
    have r := Algebra.TensorProduct.productMap_right_apply ψ ψ'
    have : (Algebra.TensorProduct.productMap ψ ψ').comp (Algebra.TensorProduct.map f f') = φ := by ext <;> simp [e, e']
    exact ⟨Algebra.TensorProduct.productMap ψ ψ', DFunLike.congr_fun this, Sum.rec (fun j => (l _).trans (ea j)) fun j => (r _).trans (ea' j),
      Sum.rec (fun j => (l _).trans (eb j)) fun j => (r _).trans (eb' j)⟩
  ext φ ψ e a b := DFunLike.congr_fun <| Algebra.TensorProduct.ext
    (AlgHom.ext (h.ext (φ.comp (W.fst W').alg) (ψ.comp (W.fst W').alg) (fun x => by
      have := e (x ⊗ₜ 1); erw [Algebra.TensorProduct.map_tmul, map_one] at this; exact this) (a <| .inl ·) (b <| .inl ·)))
    (AlgHom.ext (h'.ext (φ.comp (W.snd W').alg) (ψ.comp (W.snd W').alg) (fun x => by
      have := e (1 ⊗ₜ x); erw [Algebra.TensorProduct.map_tmul, map_one] at this; exact this) (a <| .inr ·) (b <| .inr ·)))

end Free

end RamanujanBound.Variety.Params
