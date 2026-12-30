import Gln.GaussianModel.Ramanujan.Tube.FormalScheme.Foliations.Completion
import Gln.GaussianModel.Ramanujan.Tube.FormalScheme.Foliations.AdjoinRoots
import Gln.GaussianModel.Ramanujan.FormalSchemes.Charts.FrobeniusBasis

set_option backward.isDefEq.respectTransparency false

namespace RamanujanBound.Tube.CompletedPolynomialRing
open MvPolynomial
variable {k A σ τ : Type} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] [CommRing A] [Algebra k A]
  [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {e d : ℕ}

theorem exists_subring [CharDvd A p] (v : σ → A) : ∃ B : Subring A, (∀ a, a ^ p ∈ B) ∧ (∀ i, v i ∈ B) ∧
    ∀ x ∈ B, ∃ c : (σ → Fin p) → A, ∑ α, c α ^ p * smallMonomial v α = x := by
  obtain ⟨ψ, u, w⟩ : ∃ ψ : Roots p v →+* A, (∀ a, ψ (algebraMap A _ a) = a ^ p) ∧ ∀ i, ψ (Roots.Y p v i) = v i :=
    ⟨Roots.lift (Q := p) (c := v) (AddPow.hom A p).toIntAlgHom v fun _ => rfl, by simp, by simp⟩
  refine ⟨ψ.range, fun a => ⟨_, u a⟩, fun i => ⟨_, w i⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨(Roots.basis p v).repr x, by
    simpa only [map_sum, Algebra.smul_def, map_mul, u, Roots.basis_apply, map_smallMonomial, w] using congrArg ψ ((Roots.basis p v).sum_repr x)⟩

theorem isPBasis (I : Ideal (MvPolynomial σ k)) : IsPBasis p fun i => algebraMap (MvPolynomial σ k) (AdicCompletion I (MvPolynomial σ k)) (X i) := by
  let A := AdicCompletion I (MvPolynomial σ k)
  let ι := algebraMap (MvPolynomial σ k) A
  have := CharDvd.map p ι
  have root (x : k) : (frobeniusEquiv k p).symm (x ^ p) = x := (frobeniusEquiv k p).symm_apply_apply x
  refine isFrobBasis_iff.2 ⟨fun c z => funext fun α => AdicCompletion.ext_evalₐ fun n => ?_, ?_⟩
  · let T := Roots p fun i => Ideal.Quotient.mk (I ^ n) (X i)
    have := CharDvd.map p (algebraMap k T)
    let a : MvPolynomial σ k →+* T := eval₂Hom ((algebraMap k T).comp (frobeniusEquiv k p).symm) (Roots.Y _ _)
    have E : (AddPow.hom T p).comp a = (algebraMap _ T).comp (Ideal.Quotient.mk (I ^ n)) :=
      ringHom_ext (fun x => by simp [a, ← map_pow, root]; rfl) fun i => by simp [a, T]
    have nil (f) (m : f ∈ I) : IsNilpotent (a f ^ p) := (congrArg IsNilpotent (RingHom.congr_fun E f)).mpr ((isNilpotent_mk n m).map (algebraMap _ T))
    obtain ⟨b, B⟩ := exists_ringHom a fun f m => (nil f m).of_pow
    have E : ∀ x, b x ^ p = algebraMap _ T (AdicCompletion.evalₐ I n x) :=
      hom_ext ((AddPow.hom T p).comp b) ((algebraMap _ T).comp (AdicCompletion.evalₐ I n).toRingHom) (by simpa [B] using nil)
        fun f => by simpa [B] using RingHom.congr_fun E f
    rw [Pi.zero_apply, map_zero]
    refine Fintype.linearIndependent_iff.1 (Roots.independent (c := fun i => Ideal.Quotient.mk (I ^ n) (X i))) (fun α => AdicCompletion.evalₐ I n (c α)) ?_ α
    simpa only [map_sum, map_mul, map_pow, E, map_smallMonomial, B, a, eval₂Hom_X', map_zero, Algebra.smul_def] using congrArg b z
  have : IsHausdorff ((I.map ι).map (AddPow.hom A p)) A := .of_map (J := I.map ι) <| (Ideal.map_id _).trans_le <|
    Ideal.map_le_iff_le_comap.2 fun x m => Ideal.pow_mem_of_mem _ m p (NeZero.pos p)
  refine exists_sum (I := I.map ι) (AddPow.hom A p) _ fun x => ?_
  obtain ⟨f, E⟩ := exists_eq (Ideal.Quotient.mk ((I.map ι).map (AddPow.hom A p)))
    (fun f m => ⟨p, (map_pow ..).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem (AddPow.hom A p) (Ideal.mem_map_of_mem _ m)))⟩) x
  obtain ⟨B, u, v, h⟩ := exists_subring p fun i => ι (X i)
  refine (h (ι f) ?_).imp fun c e => Ideal.Quotient.eq.1 ((congrArg _ e).trans E)
  exact f.induction_on (motive := (· ∈ B.comap ι)) (fun a => by simpa [← map_pow, root] using u (ι (C ((frobeniusEquiv k p).symm a))))
    (fun _ _ => add_mem) fun _ i m => mul_mem m (v i)

variable {p}

theorem isPBasis_comp {v : σ → A} (h : IsPBasis p v) (s : τ ≃ σ) : IsPBasis p fun i => v (s i) :=
  h.reindex (s.arrowCongr (.refl _)) fun α => by simp [smallMonomial, ← s.prod_comp]

theorem independent_right {u : σ → A} {v : τ → A} [CharDvd A p] (h : IsPBasis p (Sum.elim u v)) {c : (τ → Fin p) → A}
    (z : ∑ α, c α ^ p * smallMonomial v α = 0) (α) : c α = 0 := by
  have := h.reindex (Equiv.sumArrowEquivProdArrow ..).symm (e' := fun α => smallMonomial u α.1 * smallMonomial v α.2)
    fun ⟨α, β⟩ => by simp [smallMonomial]
  simpa using congrFun ((isFrobBasis_iff.1 this).1 (fun α => if α.1 = 0 then c α.2 else 0)
    (by simpa [Fintype.sum_prod_type, NeZero.ne p, smallMonomial] using z)) (0, α)

variable (k) in
theorem exists_jacobian {x : Fin e ⊕ Fin d → A} (h : IsPBasis p x) (f : Fin d → A) : ∃ Δ : A,
    (IsUnit Δ → IsPBasis p (Sum.elim (fun i => x (.inl i)) f)) ∧ ∀ (a : A →ₐ[k] k) (t : Fin d → A →ₐ[k] DualNumber k),
      (∀ i g, (t i g).fst = a g) → (∀ i j, (t i (x j)).snd = if j = .inr i then 1 else 0) → a Δ = Matrix.det (.of fun j i => (t i (f j)).snd) := by
  obtain ⟨s⟩ : Nonempty (Fin e ⊕ Fin d ≃ Fin (e + d)) := ⟨finSumFinEquiv⟩
  have H : Formal.IsPBasis p fun i => x (s.symm i) := isPBasis_comp h s.symm
  have D (i j) : H.deriv k (s i) (x j) = if j = i then 1 else 0 := by simpa using H.deriv_self k (s i) (s j)
  let M : Matrix _ _ A := .of fun j i => H.deriv k (s (.inr i)) (f j)
  refine ⟨M.det, fun u => ?_, fun a t u v => ?_⟩
  · suffices Formal.IsPBasis p fun i => Sum.elim (fun i => x (.inl i)) f (s.symm i) by simpa using isPBasis_comp this s
    rw [H.iff_det k, ← Matrix.det_submatrix_equiv_self s]
    convert show IsUnit (Matrix.fromBlocks 1 0 (.of fun j i => H.deriv k (s (.inl i)) (f j)) M).det by simpa using u
    ext (i | i) (j | j) <;> simp [D, M, Matrix.one_apply]
  rw [AlgHom.map_det]
  congr 1
  ext j i
  let := a.toRingHom.toAlgebra
  have : IsScalarTower k A k := .of_algHom a
  have S (g : A) (c : k) : g • c = a g * c := rfl
  have := H.eq_sum k (.mk' (TrivSqZeroExt.sndHom k k ∘ₗ (t i).toLinearMap) fun g h => by simp [S, u, mul_comm]) (f j)
  simpa [← s.sum_comp, v, S, M] using this.symm

end RamanujanBound.Tube.CompletedPolynomialRing
