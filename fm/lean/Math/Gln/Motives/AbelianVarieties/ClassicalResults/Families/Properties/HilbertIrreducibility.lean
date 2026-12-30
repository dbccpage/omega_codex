import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.EmptyFibre
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.HilbertIrreducibility

noncomputable section
namespace AbelianMotives.ClassicalResults₂
open MvPolynomial Filter ShtukaTheory.Abelian ShtukaTheory.Abelian.Reference.Approx

theorem exists_algHom_over {k σ A : Type} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    (g : MvPolynomial σ k →ₐ[k] A) (inj : Function.Injective g) (int : (g : MvPolynomial σ k →+* A).IsIntegral)
    (t : σ → k) : ∃ φ : A →ₐ[k] k, ∀ r, φ (g r) = aeval t r := by
  let _ := (g : MvPolynomial σ k →+* A).toAlgebra
  have : Algebra.IsIntegral (MvPolynomial σ k) A := ⟨int⟩
  have := RingHom.ker_isPrime (eval t)
  obtain ⟨Q, -, _, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker (eval t)) (⊥ : Ideal A) fun r h => by
    have : r = 0 := inj ((show g r = 0 from h).trans (map_zero g).symm)
    rw [this]; exact zero_mem _
  have e (r) : Ideal.Quotient.mk Q (g r) = algebraMap k (A ⧸ Q) (eval t r) := by
    have : r - C (eval t r) ∈ Q.under (MvPolynomial σ k) := by rw [hQ]; simp [RingHom.mem_ker]
    have h : g (r - C (eval t r)) ∈ Q := this
    rw [map_sub, algHom_C] at h
    exact Ideal.Quotient.eq.2 h
  have i : ((Ideal.Quotient.mk Q).comp (g : MvPolynomial σ k →+* A)).IsIntegral :=
    int.trans _ _ (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)
  rw [show (Ideal.Quotient.mk Q).comp (g : MvPolynomial σ k →+* A) = (algebraMap k (A ⧸ Q)).comp (eval t) from
    RingHom.ext e] at i
  have : Algebra.IsIntegral k (A ⧸ Q) := ⟨i.tower_top _ _⟩
  let E := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ Q)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨(E.symm : (A ⧸ Q) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k Q), fun r => E.symm_apply_eq.2 (e r)⟩

theorem exists_of_classes {σ : Type} {P : (σ → ℤ) → Prop} (h : ∀ᶠ t in classes σ, P t) {a : MvPolynomial σ Qbar}
    (ha : a ≠ 0) : ∃ t, P t ∧ aeval (fun i => (t i : Qbar)) a ≠ 0 := by
  obtain ⟨q, c, q0, -, h⟩ := classes_iff.1 h 1 one_pos
  by_contra! H
  refine ha (funext_set (fun i => Set.range fun n : ℤ => ((c i + q * n : ℤ) : Qbar)) (fun i => ?_) fun x hx => ?_)
  · refine Set.infinite_range_of_injective fun n n' e => ?_
    exact mul_left_cancel₀ (Int.natCast_ne_zero.2 q0.ne') (add_left_cancel (Int.cast_injective e))
  · choose n hn using fun i => hx i (Set.mem_univ i)
    obtain rfl : x = fun i => ((c i + q * n i : ℤ) : Qbar) := _root_.funext fun i => (hn i).symm
    rw [map_zero]
    exact H _ (h _ fun i => (Int.modEq_iff_dvd.2 ⟨n i, by ring⟩).symm)

theorem comap_map_Qbar {σ : Type} (I : Ideal (MvPolynomial σ ℚ)) :
    (I.map (MvPolynomial.map (algebraMap ℚ Qbar))).comap (MvPolynomial.map (algebraMap ℚ Qbar)) = I := by
  let _ := algebraMvPolynomial (σ := σ) (R := ℚ) (S := Qbar)
  have := Module.FaithfullyFlat.of_linearEquiv _ _
    (Algebra.IsPushout.equiv ℚ (MvPolynomial σ ℚ) Qbar (MvPolynomial σ Qbar)).symm.toLinearEquiv
  exact I.comap_map_eq_self_of_faithfullyFlat (B := MvPolynomial σ Qbar)

theorem exists_transitive_fibre {m : ℕ} {κ : Type} [Finite κ] (Y : Ideal (MvPolynomial (Fin m ⊕ κ) Qbar)) [Y.IsPrime]
    (int : ((Ideal.Quotient.mk Y).comp (rename (R := Qbar) Sum.inl).toRingHom).IsIntegral)
    {N : Subgroup GalQ} (o : IsOpen (N : Set GalQ)) {F : MvPolynomial (Fin m) Qbar} (hF : rename Sum.inl F ∉ Y) :
    ∃ x : Fin m → Qbar, (∀ G : MvPolynomial (Fin m) Qbar, rename Sum.inl G ∈ Y → aeval x G = 0) ∧ aeval x F ≠ 0 ∧
      ∀ y z : κ → Qbar, (∀ G ∈ Y, aeval (Sum.elim x y) G = 0) → (∀ G ∈ Y, aeval (Sum.elim x z) G = 0) →
        ∃ τ ∈ N, τ ∘ x = x ∧ τ ∘ y = z := by
  let r : MvPolynomial (Fin m) Qbar →ₐ[Qbar] MvPolynomial (Fin m ⊕ κ) Qbar := rename Sum.inl
  let I : Ideal (MvPolynomial (Fin m) Qbar) := Y.comap r
  have prime : I.IsPrime := Ideal.IsPrime.comap r
  obtain ⟨s, -, g, inj, ig⟩ := exists_integral_inj_algHom_of_quotient I prime.ne_top
  let j : (MvPolynomial (Fin m) Qbar ⧸ I) →ₐ[Qbar] MvPolynomial (Fin m ⊕ κ) Qbar ⧸ Y := Ideal.quotientMapₐ Y r le_rfl
  have ij : (j : (MvPolynomial (Fin m) Qbar ⧸ I) →+* MvPolynomial (Fin m ⊕ κ) Qbar ⧸ Y).IsIntegral :=
    RingHom.IsIntegral.tower_top (Ideal.Quotient.mk I) _ (by exact int)
  have hil := hilbert_of emptyFibre (Fin s) (Fin m ⊕ κ) _ (j.comp g ∘ X) (fun k => Ideal.Quotient.mk Y (X k))
    (fun k => by rw [← aeval_unique]; exact RingHom.IsIntegral.trans _ _ ig ij _) N o
  obtain ⟨a, c, a0, ha⟩ : ∃ a c, a ≠ 0 ∧ c * Ideal.Quotient.mk I F = g a := by
    let _ := (g : MvPolynomial (Fin s) Qbar →+* MvPolynomial (Fin m) Qbar ⧸ I).toAlgebra
    have F0 : Ideal.Quotient.mk I F ≠ 0 := fun h => hF (Ideal.Quotient.eq_zero_iff_mem (I := I).1 h)
    obtain ⟨a, h, a0⟩ := (Submodule.ne_bot_iff _).1 (Ideal.under_ne_bot_of_integral_mem (R := MvPolynomial (Fin s) Qbar)
      F0 (Ideal.mem_span_singleton_self _) (ig _))
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
    exact ⟨a, c, a0, hc⟩
  obtain ⟨t, ht, ta⟩ := exists_of_classes hil a0
  obtain ⟨φ, hφ⟩ := exists_algHom_over g inj ig fun i => (t i : Qbar)
  let x : Fin m → Qbar := φ.comp (Ideal.Quotient.mkₐ Qbar I) ∘ X
  have hx (G) : aeval x G = φ (Ideal.Quotient.mk I G) := by rw [← aeval_unique]; rfl
  have above {y : κ → Qbar} (h : ∀ G ∈ Y, aeval (Sum.elim x y) G = 0) (i) :
      Ideal.Quotient.liftₐ Y (aeval (Sum.elim x y)) h ((j.comp g ∘ X) i) = t i := by
    obtain ⟨G, hG⟩ := Ideal.Quotient.mk_surjective (g (X i))
    have : aeval (Sum.elim x y) (r G) = (t i : Qbar) := by
      rw [aeval_rename, Sum.elim_comp_inl, hx, hG, hφ, aeval_X]
    rw [← this, Function.comp_apply, AlgHom.comp_apply, ← hG]
    rfl
  refine ⟨x, fun G h => ?_, fun h => ta ?_, fun y z hy hz => ?_⟩
  · rw [hx, Ideal.Quotient.eq_zero_iff_mem (I := I).2 h, map_zero]
  · rw [← hφ, ← ha, map_mul, ← hx, h, mul_zero]
  · obtain ⟨τ, n, e⟩ := ht _ _ (above hy) (above hz)
    replace e (k) : τ (Sum.elim x y k) = Sum.elim x z k := by simpa using e k
    exact ⟨τ, n, _root_.funext fun i => e (.inl i), _root_.funext fun i => e (.inr i)⟩

end AbelianMotives.ClassicalResults₂
