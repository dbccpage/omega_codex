import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Etale.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.StalkCriterion
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.BettiComparison.FinitePushforwardStalks
section
open Algebra KaehlerDifferential TensorProduct
noncomputable section
namespace NearbyCycles
namespace FormallyEtaleOfBijective

theorem formallyEtale_of_bij (R S T : Type) [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
    [Algebra S T] [Algebra R T] [IsScalarTower R S T] [FormallySmooth R T]
    (h : Function.Bijective (mapBaseChange R S T)) : FormallyEtale S T := by
  rw [Algebra.formallyEtale_iff]
  constructor
  · have hz : ∀ a : Ω[T⁄S], a = 0 := by
      intro a
      obtain ⟨a', rfl⟩ := map_surjective R S T a
      obtain ⟨u, hu⟩ := h.2 a'
      exact (exact_mapBaseChange_map R S T a').mpr ⟨u, hu⟩
    exact ⟨fun a b => by rw [hz a, hz b]⟩
  · have hz : ∀ z : H1Cotangent S T, z = 0 := by
      intro z
      have h0 : H1Cotangent.δ R S T z = 0 := by
        apply h.1
        rw [map_zero]
        exact (H1Cotangent.exact_δ_mapBaseChange R S T _).mpr ⟨z, rfl⟩
      obtain ⟨w, rfl⟩ := (H1Cotangent.exact_map_δ R S T z).mp h0
      rw [Subsingleton.elim w 0, map_zero]
    exact ⟨fun a b => by rw [hz a, hz b]⟩

theorem bij_of_surj {T M N : Type} [CommRing T] [AddCommGroup M] [Module T M] [AddCommGroup N]
    [Module T N] {ι : Type} [Fintype ι] (bM : Module.Basis ι T M) (bN : Module.Basis ι T N)
    (L : M →ₗ[T] N) (hL : Function.Surjective L) : Function.Bijective L := by
  refine ⟨?_, hL⟩
  haveI : Module.Finite T M := Module.Finite.of_basis bM
  let E := bN.equiv bM (Equiv.refl ι)
  have hs : Function.Surjective (E.toLinearMap ∘ₗ L) := E.surjective.comp hL
  have hi := OrzechProperty.injective_of_surjective_endomorphism _ hs
  intro a b hab
  exact hi (by simp [hab])

end FormallyEtaleOfBijective
end NearbyCycles
end
end
section
open Algebra KaehlerDifferential TensorProduct MvPolynomial
noncomputable section
namespace NearbyCycles
namespace ExistsDifferentialCoordinate

theorem mvPolynomialBasis_apply₂ (R : Type) [CommRing R] (σ : Type) (i : σ) :
    mvPolynomialBasis R σ i = D R (MvPolynomial σ R) (X i) :=
  Module.Basis.apply_eq_iff.mpr (mvPolynomialBasis_repr_D_X R σ i)

theorem exists_coord {R B K : Type} [CommRing R] [CommRing B] [Algebra R B] [CommRing K] {ι : Type}
    [Fintype ι] (b : Module.Basis ι B Ω[B⁄R]) (u : ι → B) (hb : ∀ k, b k = D R B (u k))
    (φ : B →+* DualNumber K) (hR : ∀ r, (φ (algebraMap R B r)).snd = 0) (t : B) (ht : (φ t).snd ≠ 0) :
    ∃ k, (φ (b.repr (D R B t) k)).fst ≠ 0 := by
  by_contra hc
  push Not at hc
  let _ : Algebra B K := ((TrivSqZeroExt.fstHom K K K).toRingHom.comp φ).toAlgebra
  let _ : Algebra R K := ((algebraMap B K).comp (algebraMap R B)).toAlgebra
  haveI : IsScalarTower R B K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hsm : ∀ (a : B) (k : K), a • k = (φ a).fst * k := fun a k => rfl
  have hsmR : ∀ (r : R) (k : K), r • k = (φ (algebraMap R B r)).fst * k := fun r k => rfl
  let δ : Derivation R B K :=
    { toFun := fun a => (φ a).snd
      map_add' := fun a b => by simp
      map_smul' := fun r a => by
        simp only [RingHom.id_apply, hsmR, Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul, hR,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, zero_mul, add_zero, Algebra.algebraMap_self,
          RingHom.id_apply]
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, TrivSqZeroExt.snd_mul, hsm, smul_eq_mul,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        ring }
  have h1 := congrArg δ.liftKaehlerDifferential (b.sum_repr (D R B t))
  rw [Derivation.liftKaehlerDifferential_comp_D, map_sum] at h1
  apply ht
  change δ t = 0
  rw [← h1]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [LinearMap.map_smul, hsm, hc k, zero_mul]

end ExistsDifferentialCoordinate
end NearbyCycles
end
end
section
open Algebra KaehlerDifferential TensorProduct MvPolynomial
noncomputable section
namespace NearbyCycles
namespace EtaleOfSpan

theorem etale_of_span (R T : Type) [CommRing R] [CommRing T] [Algebra R T] [FormallySmooth R T]
    [FinitePresentation R T] {M : ℕ} (bT : Module.Basis (Fin M) T Ω[T⁄R]) (y : Fin M → T)
    (hy : ∀ k, bT k ∈ Submodule.span T (Set.range fun i => D R T (y i))) :
    (aeval (R := R) y).toRingHom.Etale := by
  let _ : Algebra (MvPolynomial (Fin M) R) T := (aeval (R := R) y).toRingHom.toAlgebra
  have : IsScalarTower R (MvPolynomial (Fin M) R) T :=
    IsScalarTower.of_algebraMap_eq (fun r => ((aeval (R := R) y).commutes r).symm)
  have hX : ∀ i, algebraMap (MvPolynomial (Fin M) R) T (X i) = y i := fun i => aeval_X y i
  have hL : Function.Surjective (mapBaseChange R (MvPolynomial (Fin M) R) T) := by
    rw [← LinearMap.range_eq_top, _root_.eq_top_iff, ← bT.span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine Submodule.span_le.2 ?_ (hy k)
    rintro _ ⟨i, rfl⟩
    exact ⟨1 ⊗ₜ D R _ (X i), by rw [mapBaseChange_tmul, one_smul, map_D, hX]⟩
  have hb := FormallyEtaleOfBijective.bij_of_surj (Algebra.TensorProduct.basis T (mvPolynomialBasis R (Fin M))) bT _ hL
  have : FormallyEtale (MvPolynomial (Fin M) R) T := FormallyEtaleOfBijective.formallyEtale_of_bij R _ T hb
  have : FinitePresentation (MvPolynomial (Fin M) R) T :=
    FinitePresentation.of_restrict_scalars_finitePresentation R _ T
  exact ⟨inferInstance, inferInstance⟩

end EtaleOfSpan
end NearbyCycles
end
end
section
open Algebra KaehlerDifferential TensorProduct MvPolynomial
noncomputable section
namespace NearbyCycles
namespace EtaleChartAlgebra

theorem chart_alg {R B K : Type} [CommRing R] [CommRing B] [Algebra R B] [CommRing K] (m : ℕ)
    (e : MvPolynomial (Fin (m + 1)) R →ₐ[R] B) (he : e.toRingHom.Etale) (φ : B →+* DualNumber K)
    (hR : ∀ r, (φ (algebraMap R B r)).snd = 0) (t : B) (ht : (φ t).snd ≠ 0) :
    ∃ f : B, (φ f).fst ≠ 0 ∧ ∃ y : Fin (m + 1) → Localization.Away f,
      y 0 = algebraMap B _ t ∧ (aeval (R := R) y).toRingHom.Etale := by
  let _ : Algebra (MvPolynomial (Fin (m + 1)) R) B := e.toRingHom.toAlgebra
  have : IsScalarTower R (MvPolynomial (Fin (m + 1)) R) B :=
    IsScalarTower.of_algebraMap_eq (fun r => (e.commutes r).symm)
  have : Algebra.Etale (MvPolynomial (Fin (m + 1)) R) B := he
  have hPB : ∀ p, algebraMap (MvPolynomial (Fin (m + 1)) R) B p = e p := fun _ => rfl
  let bB := IsBaseChange.basis (mvPolynomialBasis R (Fin (m + 1)))
    (isBaseChange_of_formallyEtale R (MvPolynomial (Fin (m + 1)) R) B)
  have hbB : ∀ k, bB k = D R B (e (X k)) := by
    intro k
    rw [IsBaseChange.basis_apply, ExistsDifferentialCoordinate.mvPolynomialBasis_apply₂, map_D, hPB]
  obtain ⟨j, hj⟩ := ExistsDifferentialCoordinate.exists_coord bB _ hbB φ hR t ht
  set c := bB.repr (D R B t) with hc
  refine ⟨c j, hj, ?_⟩
  let T := Localization.Away (c j)
  let y : Fin (m + 1) → T := Fin.cons (algebraMap B T t) (fun i => algebraMap B T (e (X (j.succAbove i))))
  refine ⟨y, rfl, ?_⟩
  have : IsScalarTower R (MvPolynomial (Fin (m + 1)) R) T := IsScalarTower.of_algebraMap_eq (fun r => by
    rw [IsScalarTower.algebraMap_apply R B T r, IsScalarTower.algebraMap_apply (MvPolynomial (Fin (m + 1)) R) B T,
      hPB, e.commutes])
  have : FormallyEtale B T := FormallyEtale.of_isLocalization (Submonoid.powers (c j))
  have : FormallyEtale (MvPolynomial (Fin (m + 1)) R) T := FormallyEtale.comp _ B T
  have : FormallySmooth R T := FormallySmooth.comp R (MvPolynomial (Fin (m + 1)) R) T
  have : FinitePresentation R B := FinitePresentation.trans R (MvPolynomial (Fin (m + 1)) R) B
  have : FinitePresentation B T := IsLocalization.Away.finitePresentation (c j)
  have : FinitePresentation R T := FinitePresentation.trans R B T
  let bT := IsBaseChange.basis (mvPolynomialBasis R (Fin (m + 1)))
    (isBaseChange_of_formallyEtale R (MvPolynomial (Fin (m + 1)) R) T)
  have hbT : ∀ k, bT k = D R T (algebraMap B T (e (X k))) := by
    intro k
    rw [IsBaseChange.basis_apply, ExistsDifferentialCoordinate.mvPolynomialBasis_apply₂, map_D]; rfl
  have hDt : D R T (algebraMap B T t) = ∑ k, algebraMap B T (c k) • bT k := by
    rw [← map_D R R B T t, ← bB.sum_repr (D R B t), map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.map_smul, hbB, map_D, hbT, algebraMap_smul]
  have hy0 : D R T (y 0) = ∑ k, algebraMap B T (c k) • D R T (algebraMap B T (e (X k))) := by
    simp only [y, Fin.cons_zero, hDt, hbT]
  have hys : ∀ i, D R T (y i.succ) = bT (j.succAbove i) := fun i => by
    simp only [y, Fin.cons_succ, hbT]
  refine EtaleOfSpan.etale_of_span R T bT y fun k => ?_
  have hmem : ∀ i, bT (j.succAbove i) ∈ Submodule.span T (Set.range fun i => D R T (y i)) :=
    fun i => Submodule.subset_span ⟨i.succ, hys i⟩
  rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨i, rfl⟩
  · have hu : IsUnit (algebraMap B T (c k)) := IsLocalization.Away.algebraMap_isUnit (c k)
    rw [← Submodule.smul_mem_iff_of_isUnit _ hu]
    have h2 : algebraMap B T (c k) • bT k = D R T (y 0) -
        ∑ i, algebraMap B T (c (k.succAbove i)) • bT (k.succAbove i) := by
      rw [hy0, Fin.sum_univ_succAbove _ k]
      simp only [hbT, add_sub_cancel_right]
    rw [h2]
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨0, rfl⟩) (Submodule.sum_mem _ fun i _ => ?_)
    exact Submodule.smul_mem _ _ (hmem i)
  · exact hmem i

end EtaleChartAlgebra
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace DualNumberPoint

theorem mem_prime_dual {κ : Type} [Field κ] (p : PrimeSpectrum (DualNumber κ)) (a : DualNumber κ) :
    a ∈ p.asIdeal ↔ a.fst = 0 := by
  constructor
  · intro ha
    by_contra h0
    have hu : IsUnit a := (TrivSqZeroExt.isUnit_iff_isUnit_fst).mpr (isUnit_iff_ne_zero.mpr h0)
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha hu)
  · intro h0
    have h2 : a * a = 0 := by
      ext
      · simp [h0]
      · simp [h0]
    exact p.isPrime.mem_of_pow_mem 2 (by rw [pow_two, h2]; exact p.asIdeal.zero_mem)

theorem dual_pt_eq {κ : Type} [Field κ] (p q : PrimeSpectrum (DualNumber κ)) : p = q :=
  PrimeSpectrum.ext (Ideal.ext fun a => by rw [mem_prime_dual, mem_prime_dual])

theorem unit_of_ne {κ : Type} [Field κ] (s : Γ(Sp κ, ⊤)) (h : (Scheme.ΓSpecIso (.of κ)).hom s ≠ 0) :
    IsUnit s := by
  have := (isUnit_iff_ne_zero.mpr h).map (Scheme.ΓSpecIso (.of κ)).inv.hom
  rwa [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply] at this

theorem mem_iff {κ : Type} [Field κ] {Y : SmallScheme₂} (x : Sp κ ⟶ Y) (s : Γ(Y, ⊤)) (o : Sp κ) :
    x o ∈ Y.basicOpen s ↔ (Scheme.ΓSpecIso (.of κ)).hom (fn x s) ≠ 0 := by
  have hpre : x o ∈ Y.basicOpen s ↔ o ∈ (Sp κ).basicOpen (fn x s) := by
    rw [show (Sp κ).basicOpen (fn x s) = x ⁻¹ᵁ Y.basicOpen s from (Scheme.preimage_basicOpen x s).symm]
    rfl
  rw [hpre]
  constructor
  · intro h h0
    rw [Scheme.mem_basicOpen_top] at h
    have hs : fn x s = 0 := by
      have := congrArg (Scheme.ΓSpecIso (.of κ)).inv.hom h0
      rwa [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply, map_zero] at this
    rw [hs, map_zero] at h
    exact not_isUnit_zero h
  · intro h
    rw [Scheme.basicOpen_of_isUnit _ (unit_of_ne _ h)]
    trivial

theorem nat_apply {R S : CommRingCat} (f : R ⟶ S) (s : Γ(Spec R, ⊤)) :
    (Scheme.ΓSpecIso S).hom ((Spec.map f).appTop s) = f ((Scheme.ΓSpecIso R).hom s) := by
  rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply]

theorem nat_inv_apply {R S : CommRingCat} (f : R ⟶ S) (r : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv r) = (Scheme.ΓSpecIso S).inv (f r) := by
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]

theorem fn_comp {X Y Z : SmallScheme₂} (a : X ⟶ Y) (b : Y ⟶ Z) (s : Γ(Z, ⊤)) : fn (a ≫ b) s = fn a (fn b s) := by
  rw [fn, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

end DualNumberPoint
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing MvPolynomial
noncomputable section
namespace NearbyCycles
namespace AffineEtaleChart

theorem fn_isoSpec_inv (W : SmallScheme₂) [IsAffine W] (b : Γ(W, ⊤)) :
    fn W.isoSpec.inv b = (Scheme.ΓSpecIso Γ(W, ⊤)).inv b := by
  have h1 : fn W.isoSpec.hom ((Scheme.ΓSpecIso Γ(W, ⊤)).inv b) = b := by
    rw [fn, Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop, Iso.inv_hom_id_apply]
  conv_lhs => rw [← h1]
  rw [← DualNumberPoint.fn_comp, Iso.inv_hom_id]
  simp [fn]

theorem fn_spec_inv {R S : CommRingCat} (f : R ⟶ S) (r : R) :
    fn (Spec.map f) ((Scheme.ΓSpecIso R).inv r) = (Scheme.ΓSpecIso S).inv (f r) :=
  DualNumberPoint.nat_inv_apply f r

theorem chart_aux (κ : Type) [Field κ] (n : ℕ) {Y : SmallScheme₂} (g : Y ⟶ Sp κ)
    [SmoothOfRelativeDimension (n + 1) g] (t : Γ(Y, ⊤)) (x : Sp κ ⟶ Y)
    (hxt : x (closedPoint κ) ∉ Y.basicOpen t) (ξ : Sp (DualNumber κ) ⟶ Y)
    (hξg : ξ ≫ g = specMapOfRingHom₂ (algebraMap κ _)) (hξx : specMapOfRingHom₂ (TrivSqZeroExt.fstHom κ κ κ).toRingHom ≫ ξ = x)
    (hξt : fn ξ t ≠ 0) :
    ∃ (V : SmallScheme₂) (v : V ⟶ Y) (_ : IsOpenImmersion v) (_ : IsAffine V) (h : Fin (n + 1) → Γ(V, ⊤)),
      x (closedPoint κ) ∈ Set.range v ∧ IsChart (v ≫ g) h ∧ h 0 = fn v t := by
  let o : Sp κ := closedPoint κ
  obtain ⟨U, e, hxU, hU, he, hea⟩ := exists_chart g (isAff_spec κ (Fin (n + 1))) (x (closedPoint κ))
  have : IsAffine U.toScheme := hU
  have hrx : Set.range x ⊆ Set.range U.ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι, Subsingleton.elim w (closedPoint κ)]
    exact hxU
  let x' := IsOpenImmersion.lift U.ι x hrx
  have hx' : x' ≫ U.ι = x := IsOpenImmersion.lift_fac _ _ _
  have hrξ : Set.range ξ ⊆ Set.range U.ι := by
    rintro _ ⟨w, rfl⟩
    have hw : ξ w = x o := by
      rw [← hξx, Scheme.Hom.comp_apply]
      exact congrArg ξ (DualNumberPoint.dual_pt_eq _ _)
    rw [Scheme.Opens.range_ι, hw]
    exact hxU
  let ξ' := IsOpenImmersion.lift U.ι ξ hrξ
  have hξ' : ξ' ≫ U.ι = ξ := IsOpenImmersion.lift_fac _ _ _
  have hξx' : specMapOfRingHom₂ (TrivSqZeroExt.fstHom κ κ κ).toRingHom ≫ ξ' = x' := by
    rw [← cancel_mono U.ι, Category.assoc, hξ', hx', hξx]
  have hξe : ξ' ≫ e ≫ specMapOfRingHom₂ (algebraMap κ (MvPolynomial (Fin (n + 1)) κ)) = specMapOfRingHom₂ (algebraMap κ (DualNumber κ)) := by
    rw [hea, ← Category.assoc, hξ', hξg]
  let es : MvPolynomial (Fin (n + 1)) κ →+* Γ(U.toScheme, ⊤) :=
    e.appTop.hom.comp (Scheme.ΓSpecIso (.of (MvPolynomial (Fin (n + 1)) κ))).inv.hom
  let _ : Algebra κ Γ(U.toScheme, ⊤) := (es.comp (algebraMap κ _)).toAlgebra
  let eA : MvPolynomial (Fin (n + 1)) κ →ₐ[κ] Γ(U.toScheme, ⊤) := { es with commutes' := fun _ => rfl }
  have hes : eA.toRingHom.Etale := by
    have h1 : Spec.map e.appTop = U.toScheme.isoSpec.inv ≫ e ≫ (Sp (MvPolynomial (Fin (n + 1)) κ)).isoSpec.hom := by
      rw [← Scheme.isoSpec_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
    have h2 : Etale (Spec.map (CommRingCat.ofHom es)) := by
      rw [show CommRingCat.ofHom es = (Scheme.ΓSpecIso _).inv ≫ e.appTop from rfl, Spec.map_comp, h1]
      infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp h2
  let φ : Γ(U.toScheme, ⊤) →+* DualNumber κ := (Scheme.ΓSpecIso (.of (DualNumber κ))).hom.hom.comp ξ'.appTop.hom
  have hR : ∀ r, (φ (algebraMap κ _ r)).snd = 0 := by
    intro r
    have h3 := DualNumberPoint.nat_inv_apply (CommRingCat.ofHom (algebraMap κ (MvPolynomial (Fin (n + 1)) κ))) r
    have h4 := DualNumberPoint.nat_apply (CommRingCat.ofHom (algebraMap κ (DualNumber κ))) ((Scheme.ΓSpecIso (.of κ)).inv r)
    have h5 : φ (algebraMap κ _ r) = algebraMap κ (DualNumber κ) r := by
      change (Scheme.ΓSpecIso _).hom (fn ξ' (fn e ((Scheme.ΓSpecIso _).inv (algebraMap κ _ r)))) = _
      erw [← h3, ← DualNumberPoint.fn_comp, ← DualNumberPoint.fn_comp]
      rw [Category.assoc, hξe]
      erw [h4]
      rw [Iso.inv_hom_id_apply]
      rfl
    rw [h5, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl]
  have ht : (φ (fn U.ι t)).snd ≠ 0 := by
    have hφt : φ (fn U.ι t) = (Scheme.ΓSpecIso (.of (DualNumber κ))).hom (fn ξ t) := by
      change (Scheme.ΓSpecIso _).hom (fn ξ' (fn U.ι t)) = _
      rw [← DualNumberPoint.fn_comp, hξ']
    have hfst : (φ (fn U.ι t)).fst = 0 := by
      rw [hφt]
      have h6 := DualNumberPoint.nat_apply (CommRingCat.ofHom (TrivSqZeroExt.fstHom κ κ κ).toRingHom) (fn ξ t)
      have h0 : (Scheme.ΓSpecIso (.of κ)).hom (fn x t) = 0 := by
        by_contra h
        exact hxt ((DualNumberPoint.mem_iff x t o).mpr h)
      rw [← hξx, DualNumberPoint.fn_comp] at h0
      erw [h6] at h0
      exact h0
    intro hs
    apply hξt
    have h7 : φ (fn U.ι t) = 0 := TrivSqZeroExt.ext hfst hs
    rw [hφt] at h7
    have h8 := congrArg (Scheme.ΓSpecIso (.of (DualNumber κ))).inv.hom h7
    rwa [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply, map_zero] at h8
  obtain ⟨f, hf, y, hy0, hy⟩ := EtaleChartAlgebra.chart_alg n eA hes φ hR (fn U.ι t) ht
  let v : Sp (Localization.Away f) ⟶ Y :=
    Spec.map (CommRingCat.ofHom (algebraMap Γ(U.toScheme, ⊤) (Localization.Away f))) ≫ U.toScheme.isoSpec.inv ≫ U.ι
  let c : Sp (Localization.Away f) ⟶ Sp (MvPolynomial (Fin (n + 1)) κ) :=
    Spec.map (CommRingCat.ofHom (aeval (R := κ) y).toRingHom)
  refine ⟨Sp (Localization.Away f), v, inferInstance, inferInstance,
    fun i => fn c ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin (n + 1)) κ))).inv (X i)), ?_,
    ⟨_, _, _, c, isAff_spec κ (Fin (n + 1)), ?_, ?_, fun i => rfl⟩, ?_⟩
  · have hfx : (Scheme.ΓSpecIso (.of κ)).hom (fn x' f) ≠ 0 := by
      rw [← hξx', DualNumberPoint.fn_comp]
      erw [DualNumberPoint.nat_apply]
      exact hf
    have hmem : x' o ∈ U.toScheme.basicOpen f := (DualNumberPoint.mem_iff x' f o).mpr hfx
    have hmem2 : U.toScheme.toSpecΓ (x' o) ∈ PrimeSpectrum.basicOpen f := by
      rw [← Scheme.toSpecΓ_preimage_basicOpen] at hmem
      exact hmem
    let p : PrimeSpectrum Γ(U.toScheme, ⊤) := U.toScheme.toSpecΓ (x' o)
    have hr := PrimeSpectrum.localization_away_comap_range (Localization.Away f) f
    obtain ⟨q, hq⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap Γ(U.toScheme, ⊤) (Localization.Away f))) := by
      rw [hr]
      exact hmem2
    let q' : ↥(Spec (CommRingCat.of (Localization.Away f))) := q
    refine ⟨q', ?_⟩
    have hq' : (Spec.map (CommRingCat.ofHom (algebraMap Γ(U.toScheme, ⊤) (Localization.Away f)))) q' =
        U.toScheme.toSpecΓ (x' o) := hq
    change (Spec.map (CommRingCat.ofHom (algebraMap Γ(U.toScheme, ⊤) (Localization.Away f))) ≫
      U.toScheme.isoSpec.inv ≫ U.ι) q' = x o
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hq', ← Scheme.isoSpec_hom, Scheme.hom_inv_apply,
      ← Scheme.Hom.comp_apply, hx']
  · rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom]
    exact hy
  · have hiso : (Sp (MvPolynomial (Fin (n + 1)) κ)).isoSpec.inv = Spec.map (Scheme.ΓSpecIso _).inv := by
      rw [Scheme.isoSpec_Spec]; rfl
    simp only [v, c, Category.assoc]
    rw [← hea, ← Scheme.isoSpec_inv_naturality_assoc, hiso]
    simp only [← Spec.map_comp]
    congr 1
    ext r
    change (aeval (R := κ) y) (algebraMap κ _ r) = algebraMap Γ(U.toScheme, ⊤) (Localization.Away f) (es (algebraMap κ _ r))
    rw [AlgHom.commutes]
    rfl
  · change fn (Spec.map (CommRingCat.ofHom (aeval (R := κ) y).toRingHom))
      ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin (n + 1)) κ))).inv (X 0)) = fn v t
    rw [fn_spec_inv]
    simp only [v, DualNumberPoint.fn_comp]
    rw [fn_isoSpec_inv]
    erw [fn_spec_inv]
    congr 1
    change (aeval (R := κ) y) (X 0) = algebraMap Γ(U.toScheme, ⊤) (Localization.Away f) (fn U.ι t)
    rw [aeval_X, hy0]

end AffineEtaleChart

theorem chartT : ChartT := by
  intro κ _ _ n Y g _ t x _ hxt ⟨ξ, hξg, hξx, hξt⟩
  exact AffineEtaleChart.chart_aux κ n g t x hxt ξ hξg hξx hξt

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
def ChartO : Prop := ∀ (O : Type) [CommRing O] [SH O] (n : ℕ) ⦃V : SmallScheme₂⦄ (g : V ⟶ Sp O)
  [SmoothOfRelativeDimension n g] (x : Sp (ResidueField O) ⟶ V), x ≫ g = specMapOfRingHom₂ (residue O) →
  ∃ (V' : SmallScheme₂) (v : V' ⟶ V) (_ : IsOpenImmersion v) (h : Fin n → Γ(V', ⊤)) (y : Sp O ⟶ V'),
    y ≫ v ≫ g = 𝟙 _ ∧ specMapOfRingHom₂ (residue O) ≫ y ≫ v = x ∧ IsChart (v ≫ g) h ∧ Zer h = Set.range y
def PtLift (Λ : Type) [CommRing Λ] (l : ℕ) : Prop := ∀ (k : ℕ) [Coef Λ l k] (O K : Type) [CommRing O] [Field K]
  [Algebra O K] [Trait O K], IsUnit (l : O) → ∀ {ζ : O} (hζ : Prim (l ^ k) ζ) (n : ℕ) ⦃X V Xs Xe : SmallScheme₂⦄
  (f : X ⟶ Sp O), IsProj f → ∀ (j : V ⟶ X) [IsOpenImmersion j] [SmoothOfRelativeDimension n (j ≫ f)]
  (is : Xs ⟶ X) (fs : Xs ⟶ Sp (ResidueField O)) (_ : IsPullback is fs f (specMapOfRingHom₂ (residue O)))
  (ie : Xe ⟶ X) (fe : Xe ⟶ Sp K) (_ : IsPullback ie fe f (specMapOfRingHom₂ (algebraMap O K)))
  ⦃Vs Ve : SmallScheme₂⦄ (js : Vs ⟶ Xs) (jse : Vs ⟶ V) (specialOpenSquare : IsPullback jse js j is) (je : Ve ⟶ Xe) (jee : Ve ⟶ V)
  (sqw : IsPullback jee je j ie) [IsOpenImmersion js] [IsOpenImmersion je]
  ⦃J : D Λ X⦄ ⦃Js : D Λ Xs⦄ ⦃Je : D Λ Xe⦄ (e : DerivedArrowOver j 0 (done Λ V) J) (es : DerivedArrowOver js 0 (done Λ Vs) Js)
  (ee : DerivedArrowOver je 0 (done Λ Ve) Je), e.IsExt0 → es.IsExt0 → ee.IsExt0 →
  ∀ (as : DerivedArrowOver is 0 Js J) (ae : DerivedArrowOver ie 0 Je J), es.comp as (js ≫ is) 0 = (DerivedArrowOver.u jse).comp e (js ≫ is) 0 (by rw [specialOpenSquare.w]) →
    ee.comp ae (je ≫ ie) 0 = (DerivedArrowOver.u jee).comp e (je ≫ ie) 0 (by rw [sqw.w]) →
  ∀ ⦃V' : SmallScheme₂⦄ (v : V' ⟶ V) [IsOpenImmersion v] (h : Fin n → Γ(V', ⊤)) (y : Sp O ⟶ V'), y ≫ v ≫ j ≫ f = 𝟙 _ →
    IsChart (v ≫ j ≫ f) h → Zer h = Set.range y → ∀ x : Sp (ResidueField O) ⟶ Vs,
    x ≫ jse = specMapOfRingHom₂ (residue O) ≫ y ≫ v → ∃ W : EtaleHypercohomology J (2 * n),
    (∃ (V₁ : SmallScheme₂) (v₁ : V₁ ⟶ Vs) (h₁ : Fin n → Γ(V₁, ⊤)) (x₁ : Sp (ResidueField O) ⟶ V₁), x₁ ≫ v₁ = x ∧
      IsPtCl (l ^ k) (hζ.map (residue O)) fs es v₁ h₁ x₁ (as.act W (2 * n))) ∧
    ∃ (V₂ : SmallScheme₂) (v₂ : V₂ ⟶ Ve) (h₂ : Fin n → Γ(V₂, ⊤)) (x₂ : Sp K ⟶ V₂),
      IsPtCl (l ^ k) (hζ.map (algebraMap O K)) fe ee v₂ h₂ x₂ (ae.act W (2 * n))
theorem specializationOfFunctional_of_chart_of_lift (Λ : Type) [CommRing Λ] (l : ℕ) (hG : ChartO) (hC : PtLift Λ l) : SpecializationOfFunctional Λ l := by
  intro k _ O K _ _ _ _ hl ζ hζ n X V Xs Xe f hf j _ _ is fs sqs ie fe sqe Vs Ve js jse specialOpenSquare je jee sqw _ _
    J Js Je e es ee he hes hee as ae was wae ts te hts hte _ W
  refine ProperBaseChangeSpecialization.specialisation_of_point_classes Λ l k O K hl hζ n f hf j is fs sqs ie js jse specialOpenSquare e es he hes as ae was ts te hts ?_ W
  intro x hx
  have hx' : (x ≫ jse) ≫ j ≫ f = specMapOfRingHom₂ (residue O) := by
    rw [Category.assoc, ← Category.assoc jse, specialOpenSquare.w, Category.assoc, sqs.w, ← Category.assoc, ← Category.assoc,
      Category.assoc x, hx, Category.id_comp]
  obtain ⟨V', v, _, h, y, hy, hyx, hch, hz⟩ := hG O n (j ≫ f) (x ≫ jse) hx'
  obtain ⟨W, ⟨V₁, v₁, h₁, x₁, hx₁, H₁⟩, V₂, v₂, h₂, x₂, H₂⟩ := hC k O K hl hζ n f hf j is fs sqs ie fe sqe js jse
    specialOpenSquare je jee sqw e es ee he hes hee as ae was wae v h y hy hch hz x hyx.symm
  exact ⟨V₁, v₁, h₁, x₁, W, hx₁, H₁, hte _ _ _ _ H₂⟩
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]
theorem loSq (hP : PieceCalculus Λ) {X' X : SmallScheme₂} {p' : TruncationPiece X'} {g : X' ⟶ X} {p : TruncationPiece X} {K' : D Λ X'} {K : D Λ X} (φ : DerivedArrowOver g 0 K' K)
    (hle : p'.TruncationPieceLeOver g p) (hK' : Bdd K') (hK : Bdd K) (w : (p'.Y : SmallScheme₂) ⟶ p.Y) (hw : w ≫ p.Y.ι = p'.Y.ι ≫ g)
    (h : p'.t.ClosedPairMapsTo g p.t) : ∃ a : DerivedArrowOver w 0 (p'.inn K') (p.inn K),
    a.comp (DerivedArrowOver.cartesianArrow p.Y.ι (LocalisedObject p.t K)) (p'.Y.ι ≫ g) 0 hw = (DerivedArrowOver.cartesianArrow p'.Y.ι (LocalisedObject p'.t K')).comp (lo h φ) (p'.Y.ι ≫ g) 0 ∧
    (p'.res K').comp (TruncationPiece.lo p' p φ) (p'.Y.ι ≫ g) 0 = a.comp (p.res K) (p'.Y.ι ≫ g) 0 hw := by
  have A := localisedArrowFunctoriality_full (Λ := Λ)
  have hv : w ≫ p.Y.ι = (𝟙 _ ≫ p'.Y.ι) ≫ g := by rw [Category.id_comp, hw]
  have h0 : (p'.t.pre (𝟙 _ ≫ p'.Y.ι)).ClosedPairMapsTo (w ≫ p.Y.ι) p.t := by
    rw [hv]
    exact ⟨fun y hy => h.1 hy, fun y hy => h.2 hy⟩
  have c' := DerivedArrowOver.cart_isCartesianOfDegree p'.Y.ι (LocalisedObject p'.t K')
  have c := DerivedArrowOver.cart_isCartesianOfDegree p.Y.ι (LocalisedObject p.t K)
  obtain ⟨a', ha'⟩ := (c'.bij (𝟙 _) (𝟙 _ ≫ p'.Y.ι) rfl 0 0 (add_zero 0) _).2
    (lo (s' := p'.t.pre (𝟙 _ ≫ p'.Y.ι)) (s := p'.t) ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.cartesianArrow (𝟙 _ ≫ p'.Y.ι) K'))
  obtain ⟨a₀, ha₀⟩ := (c.bij w (w ≫ p.Y.ι) rfl 0 0 (add_zero 0) _).2
    (lo h0 ((DerivedArrowOver.cartesianArrow (𝟙 _ ≫ p'.Y.ι) K').comp φ (w ≫ p.Y.ι) 0 hv.symm))
  simp only at ha' ha₀
  have hI := (hP.isLo φ hle hK' hK _).2 rfl (𝟙 _) w hv h0 a' a₀ ha' ha₀
  have hc : a'.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (ha' ▸ A.2.2.2.1 p'.t _ (DerivedArrowOver.cart_isCartesianOfDegree _ _)) c'
  have hp : a'.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree a').2 hc
  obtain ⟨a, ha⟩ := (hp.bij w w (Category.id_comp _) 0 0 (add_zero 0) _).2 a₀
  simp only at ha
  have e : w ≫ p.Y.ι = p'.Y.ι ≫ g := hw
  refine ⟨a, (hp.bij (p'.Y.ι ≫ g) (w ≫ p.Y.ι) (by rw [Category.id_comp, hw]) 0 0 (add_zero 0) _).1 ?_,
    (hp.bij (p'.Y.ι ≫ g) (w ≫ p.Y.ι) (by rw [Category.id_comp, hw]) 0 0 (add_zero 0) _).1 ?_⟩
  · refine (DerivedArrowOver.comp_assoc a' a (DerivedArrowOver.cartesianArrow p.Y.ι (LocalisedObject p.t K)) (Category.id_comp w) hw rfl (add_zero 0) (add_zero 0)
      (add_zero 0)).symm.trans ?_
    refine Eq.trans ?_ (DerivedArrowOver.comp_assoc a' (DerivedArrowOver.cartesianArrow p'.Y.ι (LocalisedObject p'.t K')) (lo h φ) rfl rfl hv.symm (add_zero 0) (add_zero 0)
      (add_zero 0))
    refine (congrArg (fun x => DerivedArrowOver.comp x (DerivedArrowOver.cartesianArrow p.Y.ι (LocalisedObject p.t K)) (w ≫ p.Y.ι) 0) ha).trans (ha₀.trans ?_)
    refine Eq.trans ?_ (congrArg (fun x => DerivedArrowOver.comp x (lo h φ) (w ≫ p.Y.ι) 0 hv.symm) ha').symm
    exact (A.1 (w ≫ p.Y.ι) hv.symm _ h h0 (m := 0) (m' := 0) _ φ).symm
  · refine (DerivedArrowOver.comp_assoc a' (p'.res K') (TruncationPiece.lo p' p φ) rfl rfl hv.symm (add_zero 0) (add_zero 0)
      (add_zero 0)).symm.trans (hI.trans ?_)
    refine Eq.trans ?_ (DerivedArrowOver.comp_assoc a' a (p.res K) (Category.id_comp w) hw rfl (add_zero 0) (add_zero 0) (add_zero 0))
    exact (congrArg (fun x => DerivedArrowOver.comp x (p.res K) (w ≫ p.Y.ι) 0) ha).symm
end NearbyCycles
end
end
