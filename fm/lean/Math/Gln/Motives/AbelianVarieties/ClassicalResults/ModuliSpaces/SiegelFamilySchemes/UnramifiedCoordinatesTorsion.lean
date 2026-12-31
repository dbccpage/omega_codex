import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Algebra.DualNumber

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily.UnramifiedTorsionCoordinates
open MvPolynomial TrivSqZeroExt ShtukaTheory.Abelian

theorem aeval_dual {σ : Type} [Fintype σ] (x v : σ → ℂ) (G : MvPolynomial σ ℚ) :
    aeval (fun s => (inl (x s) + inr (v s) : DualNumber ℂ)) G = inl (aeval x G) + inr (∑ s, aeval x (pderiv s G) * v s) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simp [TrivSqZeroExt.algebraMap_eq_inl']
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib, inl_add, inr_add]
    abel
  | mul_X p s hp =>
    rw [map_mul, hp]
    ext
    · simp
    · simp [pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib, apply_ite, Finset.mul_sum, add_comm,
        mul_comm, mul_left_comm]

theorem eq_of_unramified {R B : Type} [CommRing R] [CommRing B] [Algebra R B] [Algebra.FormallyUnramified R B]
    (f₁ f₂ : B →+* DualNumber ℂ) (h : ∀ r, f₁ (algebraMap R B r) = f₂ (algebraMap R B r)) (h' : ∀ b, (f₁ b).fst = (f₂ b).fst) :
    f₁ = f₂ := by
  let _ : Algebra R (DualNumber ℂ) := (f₂.comp (algebraMap R B)).toAlgebra
  have := Algebra.FormallyUnramified.ext' (R := R) (fstHom ℂ ℂ ℂ).toRingHom ⟨2, kerIdeal_sq ℂ ℂ⟩
    { f₁ with commutes' := h } { f₂ with commutes' := fun _ => rfl } h'
  exact RingHom.ext fun b => AlgHom.congr_fun this b

theorem lift_form {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Surjective f) {e : ℕ}
    {G : MvPolynomial σ S} (hG : G.IsHomogeneous e) : ∃ G' : MvPolynomial σ R, G'.IsHomogeneous e ∧ MvPolynomial.map f G' = G := by
  obtain ⟨G', rfl⟩ := MvPolynomial.map_surjective f hf G
  refine ⟨homogeneousComponent e G', homogeneousComponent_isHomogeneous _ _, ?_⟩
  rw [← homogeneousComponent_eq_self hG]
  ext c
  simp only [coeff_map, coeff_homogeneousComponent, apply_ite f, map_zero]

theorem torsion_of {ℓ : ℕ} [Fact ℓ.Prime] {g d : ℕ} {Z : Family ℓ g} (Φ : Frames Z d) (N : ℕ) (B : Type) [CommRing B]
    [Algebra (MvPolynomial (Fin Z.m) ℚ) B] [Module.Finite (MvPolynomial (Fin Z.m) ℚ) B]
    [Algebra.FormallyUnramified (MvPolynomial (Fin Z.m) ℚ) B] (β : Pts Z → (HomologyBasisIndex g → ℤ) → B →+* ℂ)
    (hβ : ∀ z a r, β z a (algebraMap (MvPolynomial (Fin Z.m) ℚ) B r) = aeval z.1 r)
    (hof : ∀ (b : B) i, ∃ (e : ℕ) (G : MvPolynomial (Fin (Z.n + 1)) (MvPolynomial (Fin Z.m) ℚ)), G.IsHomogeneous e ∧
      ∀ (z : Pts Z) a, β z a b * (Φ.fr z).tors N a i ^ e = eval ((Φ.fr z).tors N a) (spec z.1 G))
    (hto : ∃ (r : ℕ) (o : Fin r → Fin (Z.n + 1) → B), ∀ (z : Pts Z) a,
      (∀ j, ∃ c : ℂ, β z a ∘ o j = c • (Φ.fr z).tors N a) ∧ ∃ j i, β z a (o j i) ≠ 0) : Nonempty (Torsion Φ N) := by
  obtain ⟨κ, b, hb⟩ := Module.Finite.exists_fin (R := MvPolynomial (Fin Z.m) ℚ) (M := B)
  let π : MvPolynomial (Fin Z.m ⊕ Fin κ) ℚ →+* B := eval₂Hom ((algebraMap (MvPolynomial (Fin Z.m) ℚ) B).comp C)
    (Sum.elim (fun i => algebraMap (MvPolynomial (Fin Z.m) ℚ) B (X i)) b)
  have hπl (r : MvPolynomial (Fin Z.m) ℚ) : π (rename Sum.inl r) = algebraMap _ B r := by
    have : π.comp (rename Sum.inl : MvPolynomial (Fin Z.m) ℚ →ₐ[ℚ] _).toRingHom = algebraMap (MvPolynomial (Fin Z.m) ℚ) B :=
      ringHom_ext (fun c => by simp [π]) fun i => by simp [π]
    exact RingHom.congr_fun this r
  have hπr (k) : π (X (.inr k)) = b k := by simp [π]
  have hπ : Function.Surjective π := fun y => by
    have hy : y ∈ Submodule.span (MvPolynomial (Fin Z.m) ℚ) (Set.range b) := hb ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem _ h => obtain ⟨k, rfl⟩ := h; exact ⟨_, hπr k⟩
    | zero => exact ⟨0, map_zero _⟩
    | add _ _ _ _ h h' => obtain ⟨p, rfl⟩ := h; obtain ⟨q, rfl⟩ := h'; exact ⟨p + q, map_add ..⟩
    | smul r _ _ h => obtain ⟨p, rfl⟩ := h; exact ⟨rename Sum.inl r * p, by rw [map_mul, hπl, Algebra.smul_def]⟩
  have hev (z : Pts Z) (a G) : aeval (Sum.elim z.1 fun k => β z a (b k)) G = β z a (π G) := by
    have : (aeval (Sum.elim z.1 fun k => β z a (b k)) : MvPolynomial (Fin Z.m ⊕ Fin κ) ℚ →ₐ[ℚ] ℂ).toRingHom = (β z a).comp π :=
      ringHom_ext (fun c => by simp [π]) fun i => by cases i <;> simp [π, hβ]
    exact RingHom.congr_fun this G
  refine ⟨{ κ := κ
            J := RingHom.ker π
            w := fun z a k => β z a (b k)
            mem := fun z a G hG => by rw [hev, RingHom.mem_ker.1 hG, map_zero]
            integral := fun k => ?_
            unram := fun z a v hv => ?_
            ofPoint := fun k i => hof (b k) i
            toPoint := ?_ }⟩
  · obtain ⟨Q, hQ, h0⟩ := IsIntegral.of_finite (MvPolynomial (Fin Z.m) ℚ) (b k)
    refine ⟨Q, hQ, fun z a => ?_⟩
    have : (aeval z.1 : MvPolynomial (Fin Z.m) ℚ →ₐ[ℚ] ℂ).toRingHom = (β z a).comp (algebraMap _ B) :=
      RingHom.ext fun r => (hβ z a r).symm
    rw [this, ← Polynomial.hom_eval₂, h0, map_zero]
  · let D : MvPolynomial (Fin Z.m ⊕ Fin κ) ℚ →+* DualNumber ℂ :=
      (aeval fun s => (inl (Sum.elim z.1 (fun k => β z a (b k)) s) + inr (Sum.elim 0 v s) : DualNumber ℂ)).toRingHom
    have hD (G) : D G = inl (β z a (π G)) + inr (∑ k, aeval (Sum.elim z.1 fun k => β z a (b k)) (pderiv (.inr k) G) * v k) := by
      refine (aeval_dual _ _ G).trans ?_
      rw [hev, Fintype.sum_sum_type]
      simp
    have hk : RingHom.ker π ≤ RingHom.ker D := fun G hG => by
      rw [RingHom.mem_ker, hD, hv G hG, RingHom.mem_ker.1 hG]
      simp
    have hl (G) : π.liftOfSurjective hπ ⟨D, hk⟩ (π G) = D G := π.liftOfSurjective_comp_apply hπ _ G
    have := eq_of_unramified (R := MvPolynomial (Fin Z.m) ℚ) (π.liftOfSurjective hπ ⟨D, hk⟩) ((inlHom ℂ ℂ).comp (β z a))
      (fun r => by
        have : D.comp (rename Sum.inl : MvPolynomial (Fin Z.m) ℚ →ₐ[ℚ] _).toRingHom =
            (inlHom ℂ ℂ).comp (aeval z.1 : MvPolynomial (Fin Z.m) ℚ →ₐ[ℚ] ℂ).toRingHom :=
          ringHom_ext (fun c => by simp [D, TrivSqZeroExt.algebraMap_eq_inl']) fun i => by simp [D]
        rw [RingHom.comp_apply, hβ, ← hπl, hl]
        exact RingHom.congr_fun this r)
      (fun y => by
        obtain ⟨G, rfl⟩ := hπ y
        rw [hl, hD]
        simp)
    funext k
    have h := hl (X (.inr k))
    rw [this] at h
    simpa [D] using (congrArg snd h).symm
  · obtain ⟨r, o, ho⟩ := hto
    choose p hp using fun j i => hπ (o j i)
    refine ⟨r, p, fun z a => ?_⟩
    simp only [hev, hp]
    exact ho z a

end AbelianMotives.ClassicalResults₂.SiegelFamily.UnramifiedTorsionCoordinates
