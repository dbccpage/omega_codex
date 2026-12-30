import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.GoingDown
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.Powers

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference.Approx
open Filter MvPolynomial

namespace Family
variable {m e : ℕ} {I : Ideal (MvPolynomial (Fin m) ℚ)} {h : Fin e → MvPolynomial (Fin m) ℚ}
  {A K : Type} [CommRing A] [Algebra ℚ A] [CommRing K] [Algebra ℚ K]

private theorem map_aeval_rat {σ : Type} (j : A →+* K) (x : σ → A) (f : MvPolynomial σ ℚ) : aeval (j ∘ x) f = j (aeval x f) :=
  (comp_aeval_apply x j.toRatAlgHom f).symm

private theorem through_map (j : A →+* K) (M x) : through h (j ∘ M) (j ∘ x) = j ∘ through h M x := by
  ext (i | i) <;> simp [through, map_aeval_rat, -map_aeval]

theorem comp_rat {σ : Type} (j : A →+* K) (x : σ → A) :
    j.comp (aeval (R := ℚ) x).toRingHom = (aeval (R := ℚ) (j ∘ x)).toRingHom := RingHom.ext fun f => (map_aeval_rat j x f).symm

theorem integral_map {σ : Type} (j : A →+* K) {x : σ → A} {a : A} (H : (aeval (R := ℚ) x).toRingHom.IsIntegralElem a) :
    (aeval (R := ℚ) (j ∘ x)).toRingHom.IsIntegralElem (j a) := comp_rat j x ▸ H.map j

theorem exists_generic [IsDomain A] (M : Fin e × Fin m → A) (x : Fin m → A) (p : Fin e → MvPolynomial (Fin m) ℚ)
    (H : ∀ k, (aeval (R := ℚ) fun j => aeval x (p j)).toRingHom.IsIntegralElem (x k)) :
    ∃ h, ∀ k, (aeval (R := ℚ) (through h M x)).toRingHom.IsIntegralElem (x k) := by
  obtain ⟨L, _, _, F, inj⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (F : A →+* L), Function.Injective F :=
    ⟨FractionRing A, _, inferInstance, _, IsFractionRing.injective A _⟩
  obtain ⟨D, hD⟩ := exists_power fun k => integral_map F (H k)
  refine ⟨fun j => p j ^ D, fun k => .of_map inj ?_⟩
  rw [comp_rat]
  exact hD _ (fun j => by simp [through, -map_aeval]) k

theorem exists_integral [IsDomain A] (q : MvPolynomial (Fin m) ℚ →ₐ[ℚ] A) (surj : Function.Surjective q)
    (ker : ∀ f, q f = 0 → f ∈ I) : ∃ (e : ℕ) (h : Fin e → _) (π : Fin e → A), Integral I h ∧ AlgebraicIndependent ℚ π := by
  have := Algebra.FiniteType.of_surjective q surj
  obtain ⟨e, g, inj, int⟩ := exists_integral_inj_algHom_of_fg ℚ A
  obtain ⟨π, rfl⟩ : ∃ π, g = aeval π := ⟨_, aeval_unique g⟩
  obtain ⟨ξ, rfl⟩ : ∃ ξ, q = aeval ξ := ⟨_, aeval_unique q⟩
  choose p hp using fun j => surj (π j)
  obtain ⟨h, H⟩ := exists_generic (A := MvPolynomial (Fin e × Fin m) A) X (C ∘ ξ) p fun k => by
    simp only [map_aeval_rat, hp]
    exact integral_map C (int (ξ k))
  refine ⟨e, h, π, fun k => (H k).imp fun P r => ⟨r.1, fun K _ _ t x o => ?_⟩, inj⟩
  obtain ⟨j, hj⟩ : ∃ j : A →+* K, ∀ f : MvPolynomial (Fin m) ℚ, j (aeval ξ f) = aeval x f :=
    ⟨(aeval (R := ℚ) ξ).toRingHom.liftOfSurjective surj ⟨(aeval x).toRingHom, fun f z => o.1 f (ker f z)⟩,
      RingHom.liftOfRightInverse_comp_apply (aeval (R := ℚ) ξ).toRingHom _ _ _⟩
  have a : eval₂Hom j (t ∘ .inr) ∘ C ∘ ξ = x := _root_.funext fun k => by simpa using hj (X k)
  have b : eval₂Hom j (t ∘ .inr) ∘ X = t ∘ .inr := _root_.funext fun k => by simp
  have := congrArg (eval₂Hom j (t ∘ .inr)) r.2
  rw [Polynomial.hom_eval₂, comp_rat, ← through_map, a, b, o.2, map_zero] at this
  rwa [← congrFun a k]

theorem independent [IsDomain A] (u : Par e m → A) (x : Fin m → A) [Algebra Qbar A]
    (int : ∀ k, (aeval (R := ℚ) u).toRingHom.IsIntegralElem (x k))
    (gen : ∀ S : Subalgebra Qbar A, (∀ i, u i ∈ S) → (∀ k, x k ∈ S) → ∀ a, a ∈ S)
    {w : Par e m → A} (ind : AlgebraicIndependent ℚ w) : AlgebraicIndependent Qbar u := by
  have : IsScalarTower ℚ Qbar A := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let R := Algebra.adjoin Qbar (Set.range u)
  let r (i) : R := ⟨u i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have : Algebra.IsIntegral R A := by
    refine ⟨gen ((integralClosure R A).restrictScalars Qbar) (fun i => isIntegral_algebraMap (x := r i)) fun k => ?_⟩
    obtain ⟨P, mon, root⟩ := int k
    refine ⟨P.map (aeval r).toRingHom, mon.map _, ?_⟩
    rwa [Polynomial.eval₂_map, comp_rat]
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Qbar u (ind.extendScalars Qbar).cardinalMk_le_trdeg).1

theorem lifts [IsDomain A] [Algebra Qbar A] (ξ : Fin m → A) (on : IsCommonZero I ξ) (surj : Function.Surjective (aeval (R := Qbar) ξ))
    (hom : ∀ y, IsCommonZero I y → ∃ φ : A →ₐ[Qbar] Qbar, ∀ k, φ (ξ k) = y k) (H : Integral I h) {π : Fin e → A}
    (ind : AlgebraicIndependent ℚ π) : ∀ᶠ v in large, ∀ (t : Par e m → ℤ) (y : Fin m → Qbar), IsCommonZero I y →
      Near v.abs (through h (fun i => (t (.inr i) : Qbar)) y) (fun i => (t i : Qbar)) →
      ∃ x, Fibre I h (fun i => (t i : Qbar)) x ∧ Near v.abs x y := by
  let g : Fin m → MvPolynomial (Fin e × Fin m) A := C ∘ ξ
  replace on : IsCommonZero I g := fun f z => by rw [map_aeval_rat, on f z, map_zero]
  have int (k) : (aeval (R := ℚ) (through h X g)).toRingHom.IsIntegralElem (g k) := (H k).imp fun P r => ⟨r.1, r.2 _ _ _ ⟨on, rfl⟩⟩
  have w := (ind.sumElim_comp (algebraicIndependent_X (Fin e × Fin m) A)).comp _ (Equiv.sumComm _ _).injective
  refine (exists_near (independent _ g int (fun S a b f => ?_) w) int).mono fun v k t y o near => ?_
  · induction f using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨f, rfl⟩ := surj c
      induction f using MvPolynomial.induction_on with
      | C c => rw [aeval_C]; exact S.algebraMap_mem c
      | add f f' a b => rw [map_add, map_add]; exact add_mem a b
      | mul_X f k a => rw [map_mul, map_mul, aeval_X]; exact mul_mem a (b k)
    | add f f' a b => exact add_mem a b
    | mul_X f i b => exact mul_mem b (a (.inr i))
  obtain ⟨χ, hχ⟩ := hom y o
  obtain ⟨φ, a, b⟩ : ∃ φ : MvPolynomial (Fin e × Fin m) A →ₐ[Qbar] Qbar, φ ∘ X = (fun i => (t (.inr i) : Qbar)) ∧ φ ∘ g = y :=
    ⟨aevalTower χ _, _root_.funext fun i => aevalTower_X .., _root_.funext fun k => (aevalTower_C ..).trans (hχ k)⟩
  have c : through h (φ ∘ X) (φ ∘ g) = φ ∘ through h X g := through_map φ.toRingHom X g
  obtain ⟨x, n, rel⟩ := k φ t (by rwa [← c, a, b])
  refine ⟨x, ⟨fun f z => ?_, _root_.funext ?_⟩, b ▸ n⟩
  · simpa [aeval_rename, on f z] using rel (rename .inr f)
  · rintro (j | i)
    · have := rel (rename .inr (h j) + ∑ k, X (.inl (.inr (j, k))) * X (.inr k) - X (.inl (.inl j)))
      simpa [aeval_rename, through, sub_eq_zero] using this
    · rfl

end Family

open Approx.Family in
theorem exists_family {m} (I : Ideal (MvPolynomial (Fin m) ℚ)) (H : (I.map (MvPolynomial.map (algebraMap ℚ Qbar))).IsPrime) :
    ∃ (e : ℕ) (h : Fin e → MvPolynomial (Fin m) ℚ), Integral I h ∧ ∀ᶠ v in large, ∀ (t : Par e m → ℤ) (y : Fin m → Qbar), IsCommonZero I y →
      (∀ k, v.abs (y k) ≤ 1) → Near v.abs (through h (fun i => (t (.inr i) : Qbar)) y) (fun i => (t i : Qbar)) →
      ∃ x, Fibre I h (fun i => (t i : Qbar)) x ∧ Near v.abs x y := by
  have comap : (I.map (MvPolynomial.map (algebraMap ℚ Qbar))).comap (MvPolynomial.map (algebraMap ℚ Qbar)) = I := by
    let _ := algebraMvPolynomial (σ := Fin m) (R := ℚ) (S := Qbar)
    have := Module.FaithfullyFlat.of_linearEquiv _ _
      (Algebra.IsPushout.equiv ℚ (MvPolynomial (Fin m) ℚ) Qbar (MvPolynomial (Fin m) Qbar)).symm.toLinearEquiv
    exact I.comap_map_eq_self_of_faithfullyFlat (B := MvPolynomial (Fin m) Qbar)
  have : I.IsPrime := comap ▸ H.comap _
  obtain ⟨e, h, π, int, ind⟩ := exists_integral (I := I) (Ideal.Quotient.mkₐ ℚ I) Ideal.Quotient.mk_surjective
    fun f => Ideal.Quotient.eq_zero_iff_mem.1
  let J := I.map (MvPolynomial.map (algebraMap ℚ Qbar))
  have q := aeval_unique (Ideal.Quotient.mkₐ Qbar J)
  refine ⟨e, h, int, (lifts (Ideal.Quotient.mkₐ Qbar J ∘ X) (fun f z => ?_) (by rw [← q]; exact Ideal.Quotient.mk_surjective)
    (fun y o => ?_) int (ind.map' (f := (Ideal.quotientMap J _ comap.ge).toRatAlgHom) (Ideal.quotientMap_injective' (H := comap.ge) comap.le))).mono
      fun v k t y o _ => k t y o⟩
  · rw [← aeval_map_algebraMap Qbar, ← q]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ z)
  · have : J ≤ RingHom.ker (aeval y) := Ideal.map_le_iff_le_comap.2 fun f z => (aeval_map_algebraMap _ _ _).trans (o f z)
    exact ⟨Ideal.Quotient.liftₐ J (aeval y) this, aeval_X y⟩

end ShtukaTheory.Abelian.Reference.Approx
