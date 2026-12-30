import Gln.Functoriality.SmallRank.EtaleCohomology.StrictHenselization.PointsOfSites
import Gln.Functoriality.SmallRank.EtaleCohomology.StrictHenselization.Cohomology
import Mathlib.RingTheory.Smooth.IntegralClosure
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.DualityCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.BlowupBaseChangeExcision
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.MixedExtensions
section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct
noncomputable section
namespace NearbyCycles
namespace HenselianEtaleLifting

variable {R B Q : Type} [CommRing R] [CommRing B] [Algebra R B] [CommRing Q] [Algebra R Q] [Algebra.Etale R Q]

theorem idem_local [IsLocalRing B] {e : B} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with h | h
  · right
    obtain ⟨u, rfl⟩ := h
    have := he.eq
    calc (u : B) = u * u * ↑u⁻¹ := by simp [mul_assoc]
      _ = 1 := by rw [this]; simp
  · left
    have h2 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
    obtain ⟨u, hu⟩ := h
    rw [← hu] at h2
    calc e = e * u * ↑u⁻¹ := by simp [mul_assoc]
      _ = 0 := by rw [h2, zero_mul]

theorem lift_unique [IsLocalRing B] (φ₁ φ₂ : Q →ₐ[R] B) (h : ∀ q, residue B (φ₁ q) = residue B (φ₂ q)) :
    φ₁ = φ₂ := by
  obtain ⟨e, he, hsp⟩ : ∃ e, IsIdempotentElem e ∧ KaehlerDifferential.ideal R Q = Q ⊗[R] Q ∙ e :=
    (Ideal.isIdempotentElem_iff_of_fg _ (KaehlerDifferential.ideal_fg R Q)).mp <|
      (Ideal.cotangent_subsingleton_iff _).mp <| inferInstanceAs <| Subsingleton Ω[Q⁄R]
  let Φ : Q ⊗[R] Q →ₐ[R] B := Algebra.TensorProduct.lift φ₁ φ₂ (fun _ _ => Commute.all _ _)
  have hres : ∀ t : Q ⊗[R] Q, residue B (Φ t) = residue B (φ₁ (Algebra.TensorProduct.lmul' R t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [Φ, h y]
    | add x y hx hy => simp only [map_add, hx, hy]
  have heJ : e ∈ KaehlerDifferential.ideal R Q := hsp ▸ Submodule.mem_span_singleton_self e
  have hΦe : Φ e = 0 := by
    rcases idem_local (he.map Φ) with h0 | h1
    · exact h0
    · exfalso
      have := hres e
      rw [h1, (RingHom.mem_ker).1 heJ, map_zero, map_zero, map_one] at this
      exact one_ne_zero this
  ext x
  have hx : x ⊗ₜ[R] (1 : Q) - 1 ⊗ₜ x ∈ KaehlerDifferential.ideal R Q := by
    rw [KaehlerDifferential.ideal, RingHom.mem_ker]; simp
  rw [hsp, Submodule.mem_span_singleton] at hx
  obtain ⟨c, hc⟩ := hx
  have := congrArg Φ hc
  rw [smul_eq_mul, map_mul, hΦe, mul_zero, map_sub] at this
  simpa [Φ, sub_eq_zero] using this.symm


theorem exists_lift [HenselianLocalRing B] (p : Q →ₐ[R] ResidueField B) :
    ∃ φ : Q →ₐ[R] B, ∀ q, residue B (φ q) = p q := by
  let ψ : B ⊗[R] Q →ₐ[B] ResidueField B :=
    Algebra.TensorProduct.lift (Algebra.ofId B _) p (fun _ _ => Commute.all _ _)
  have hu : Etale (EtaleCohomologyTheory.specMapOfRingHom₂ (algebraMap B (B ⊗[R] Q))) :=
    HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 inferInstance)
  have he : EtaleCohomologyTheory.specMapOfRingHom₂ ψ.toRingHom ≫ EtaleCohomologyTheory.specMapOfRingHom₂ (algebraMap B (B ⊗[R] Q)) = EtaleCohomologyTheory.specMapOfRingHom₂ (residue B) := by
    rw [EtaleCohomologyTheory.specMapOfRingHom₂, EtaleCohomologyTheory.specMapOfRingHom₂, EtaleCohomologyTheory.specMapOfRingHom₂, ← Spec.map_comp]
    congr 1
    ext b
    simp [ψ]
  obtain ⟨σ, hσ, hσe⟩ := EtaleCohomologyTheory.exists_sec_res (EtaleCohomologyTheory.specMapOfRingHom₂ (algebraMap B (B ⊗[R] Q))) (EtaleCohomologyTheory.specMapOfRingHom₂ ψ.toRingHom) he
  have hθ : Spec.map (Spec.preimage σ) = σ := Spec.map_preimage σ
  set θ := Spec.preimage σ
  have h1 : ∀ b : B, θ.hom (algebraMap B (B ⊗[R] Q) b) = b := by
    have : Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[R] Q)) ≫ θ) = Spec.map (𝟙 _) := by
      rw [Spec.map_comp, hθ, Spec.map_id]; exact hσ
    have := Spec.map_injective this
    intro b
    exact congrArg (fun g => g.hom b) this
  have h2 : ∀ t, residue B (θ.hom t) = ψ t := by
    have : Spec.map (θ ≫ CommRingCat.ofHom (residue B)) = Spec.map (CommRingCat.ofHom ψ.toRingHom) := by
      rw [Spec.map_comp, hθ]; exact hσe
    have := Spec.map_injective this
    intro t
    exact congrArg (fun g => g.hom t) this
  have hc : ∀ r : R, θ.hom ((1 : B) ⊗ₜ[R] algebraMap R Q r) = algebraMap R B r := fun r => by
    rw [← h1 (algebraMap R B r), Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one r]
    congr 1
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one, Algebra.algebraMap_self,
      RingHom.id_apply]
  refine ⟨{ toRingHom := θ.hom.comp Algebra.TensorProduct.includeRight.toRingHom, commutes' := hc }, fun q => ?_⟩
  change residue B (θ.hom ((1 : B) ⊗ₜ q)) = p q
  rw [h2]
  simp [ψ]

end HenselianEtaleLifting
end NearbyCycles
end
end
section
open CategoryTheory Limits IsLocalRing
noncomputable section
namespace NearbyCycles
namespace StrictHenselisationLifts

variable {R B : Type} [CommRing R] [CommRing B] [HenselianLocalRing B] [Algebra R B]

def lifts (a : EtaleCohomologyTheory.SL.PointedEtaleAlgebra R (ResidueField B)) : a.Q →ₐ[R] B := Classical.choose (HenselianEtaleLifting.exists_lift a.pt)

theorem lifts_spec (a : EtaleCohomologyTheory.SL.PointedEtaleAlgebra R (ResidueField B)) (y : a.Q) : residue B (lifts a y) = a.pt y :=
  Classical.choose_spec (HenselianEtaleLifting.exists_lift a.pt) y

theorem lifts_map {a b : EtaleCohomologyTheory.SL.PointedEtaleAlgebra R (ResidueField B)} (f : a ⟶ b) : (lifts b).comp f.1 = lifts a :=
  HenselianEtaleLifting.lift_unique _ _ fun y => by
    rw [AlgHom.comp_apply, lifts_spec, lifts_spec, EtaleCohomologyTheory.SL.PointedEtaleAlgebra.w]

variable (R B) in
def liftingCocone : Cocone (EtaleCohomologyTheory.SL.D R (ResidueField B)) where
  pt := CommRingCat.of B
  ι := { app a := CommRingCat.ofHom (lifts a).toRingHom
         naturality a b f := by
           ext y
           exact congrArg (fun g : a.Q →ₐ[R] B => g y) (lifts_map f) }

variable (R B) in
def colimitLiftHom : EtaleCohomologyTheory.SL.A R (ResidueField B) →+* B := (colimit.desc (EtaleCohomologyTheory.SL.D R (ResidueField B)) (liftingCocone R B)).hom

theorem nn_ι (a : EtaleCohomologyTheory.SL.PointedEtaleAlgebra R (ResidueField B)) (y : a.Q) : colimitLiftHom R B (EtaleCohomologyTheory.SL.ι a y) = lifts a y :=
  congrArg (fun g => g.hom y) (colimit.ι_desc (liftingCocone R B) a)

theorem res_nn (x : EtaleCohomologyTheory.SL.A R (ResidueField B)) : residue B (colimitLiftHom R B x) = EtaleCohomologyTheory.SL.r0 R _ x := by
  obtain ⟨a, y, rfl⟩ := EtaleCohomologyTheory.SL.exists_rep x
  rw [nn_ι, lifts_spec, EtaleCohomologyTheory.SL.r0_ι]

theorem nn_toA (r : R) : colimitLiftHom R B (EtaleCohomologyTheory.SL.toA R _ r) = algebraMap R B r := by
  rw [← EtaleCohomologyTheory.SL.ι_alg (Classical.choice (IsFiltered.nonempty : Nonempty (EtaleCohomologyTheory.SL.PointedEtaleAlgebra R (ResidueField B)))),
    RingHom.comp_apply, nn_ι, AlgHom.commutes]

theorem comap_max : (maximalIdeal B).comap (colimitLiftHom R B) = maximalIdeal (EtaleCohomologyTheory.SL.A R (ResidueField B)) := by
  ext x
  rw [Ideal.mem_comap, EtaleCohomologyTheory.SL.mem_max_iff, ← res_nn, residue_eq_zero_iff]

end StrictHenselisationLifts
end NearbyCycles
end
end
section
open IsLocalRing
open scoped TensorProduct
noncomputable section
namespace NearbyCycles
namespace StrictHenselisationInjective

variable {R0 Q : Type} [CommRing R0] [IsDomain R0] [IsIntegrallyClosed R0] [CommRing Q] [Algebra R0 Q]
  [Algebra.Etale R0 Q]

theorem int_mem (z : Q ⊗[R0] FractionRing R0) (hz : IsIntegral Q z) :
    ∃ q : Q, q ⊗ₜ[R0] (1 : FractionRing R0) = z := by
  obtain ⟨w, hw⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := R0) (S := Q)
    (B := FractionRing R0)).2 ⟨z, hz⟩
  have key : ∀ w : Q ⊗[R0] integralClosure R0 (FractionRing R0), ∃ q : Q,
      q ⊗ₜ[R0] (1 : FractionRing R0) = (TensorProduct.toIntegralClosure R0 Q (FractionRing R0) w : _) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul x y =>
      obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 y.2
      refine ⟨r • x, ?_⟩
      simp only [TensorProduct.toIntegralClosure, AlgHom.coe_codRestrict, Algebra.TensorProduct.map_tmul,
        AlgHom.coe_id, id_eq, Subalgebra.coe_val]
      rw [← hr, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]
    | add x y hx hy =>
      obtain ⟨qx, hqx⟩ := hx
      obtain ⟨qy, hqy⟩ := hy
      exact ⟨qx + qy, by rw [TensorProduct.add_tmul, hqx, hqy, map_add]; rfl⟩
  obtain ⟨q, hq⟩ := key w
  exact ⟨q, by rw [hq, hw]⟩


section Idem
variable {E K' : Type} [CommRing E] [IsArtinianRing E] [IsReduced E] [Field K']

theorem idem_of_ker (Φ : E →+* K') : ∃ e : E, IsIdempotentElem e ∧ Φ e = 1 ∧ ∀ p, Φ p = 0 → e * p = 0 := by
  classical
  have hP : (RingHom.ker Φ).IsPrime := RingHom.ker_isPrime Φ
  have hM : (RingHom.ker Φ).IsMaximal := IsArtinianRing.isMaximal_of_isPrime _
  let M : MaximalSpectrum E := ⟨RingHom.ker Φ, hM⟩
  let eq := IsArtinianRing.equivPi E
  let e : E := eq.symm (Pi.single M 1)
  have he : eq e = Pi.single M 1 := eq.apply_symm_apply _
  have hcomp : ∀ (x : E) (I : MaximalSpectrum E), eq x I = Ideal.Quotient.mk I.asIdeal x := fun _ _ => rfl
  refine ⟨e, ?_, ?_, fun p hp => ?_⟩
  · change e * e = e
    apply eq.injective
    rw [map_mul, he, ← Pi.single_mul, mul_one]
  · have h1 : 1 - e ∈ RingHom.ker Φ := by
      have : eq (1 - e) M = 0 := by
        rw [map_sub, he, map_one, Pi.sub_apply, Pi.single_eq_same, Pi.one_apply, sub_self]
      rw [hcomp] at this
      exact Ideal.Quotient.eq_zero_iff_mem.1 this
    have := (RingHom.mem_ker).1 h1
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this.symm
  · apply eq.injective
    rw [map_mul, he, map_zero]
    funext I
    rw [Pi.mul_apply, Pi.zero_apply]
    by_cases hI : I = M
    · subst hI
      rw [hcomp, Ideal.Quotient.eq_zero_iff_mem.2 ((RingHom.mem_ker).2 hp), mul_zero]
    · rw [Pi.single_eq_of_ne hI, zero_mul]
end Idem


section Ker
variable {R0 Q K' : Type} [CommRing R0] [IsDomain R0] [IsIntegrallyClosed R0] [CommRing Q] [Algebra R0 Q]
  [Algebra.Etale R0 Q] [Field K'] [Algebra R0 K']

theorem incl_inj : Function.Injective (Algebra.TensorProduct.includeRight : Q →ₐ[R0] FractionRing R0 ⊗[R0] Q) := by
  have h := Module.Flat.rTensor_preserves_injective_linearMap (M := Q) (Algebra.linearMap R0 (FractionRing R0))
    (IsFractionRing.injective R0 (FractionRing R0))
  have e : ∀ q : Q, (Algebra.TensorProduct.includeRight : Q →ₐ[R0] FractionRing R0 ⊗[R0] Q) q =
      (Algebra.linearMap R0 (FractionRing R0)).rTensor Q ((TensorProduct.lid R0 Q).symm q) := fun q => by
    simp [Algebra.TensorProduct.includeRight_apply]
  intro x y hxy
  rw [e, e] at hxy
  exact (TensorProduct.lid R0 Q).symm.injective (h hxy)

theorem ker_local (hK : Function.Injective (algebraMap R0 K')) (φ : Q →ₐ[R0] K') (y : Q) (hy : φ y = 0) :
    ∃ q : Q, φ q = 1 ∧ q * y = 0 := by
  let F := FractionRing R0
  let jF : F →ₐ[R0] K' := IsFractionRing.liftAlgHom (R := R0) (A := R0) (K := F) (g := Algebra.ofId R0 K') hK
  let Φ : F ⊗[R0] Q →ₐ[R0] K' := Algebra.TensorProduct.lift jF φ (fun _ _ => Commute.all _ _)
  have : Module.Finite F (F ⊗[R0] Q) := Algebra.FormallyUnramified.finite_of_free F _
  have : IsReduced (F ⊗[R0] Q) := Algebra.FormallyUnramified.isReduced_of_field F _
  have : IsArtinianRing (F ⊗[R0] Q) := isArtinian_of_tower F inferInstance
  obtain ⟨e, he, hΦe, hker⟩ := idem_of_ker Φ.toRingHom
  let c := Algebra.TensorProduct.comm R0 F Q
  have : Nontrivial Q := φ.toRingHom.domain_nontrivial
  have heI : IsIntegral Q (c e) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.X, Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; norm_num), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, pow_two, ← map_mul, he.eq, sub_self]
  obtain ⟨q, hq⟩ := int_mem (c e) heI
  have hqe : e = (1 : F) ⊗ₜ[R0] q := by
    have := congrArg c.symm hq
    rw [AlgEquiv.symm_apply_apply] at this
    rw [← this]
    rfl
  have hΦ : ∀ z : Q, Φ ((1 : F) ⊗ₜ[R0] z) = φ z := fun z => by simp [Φ]
  refine ⟨q, ?_, ?_⟩
  · rw [← hΦ, ← hqe]; exact hΦe
  · apply incl_inj (R0 := R0)
    rw [map_mul, map_zero]
    change ((1 : F) ⊗ₜ[R0] q) * ((1 : F) ⊗ₜ[R0] y) = 0
    rw [← hqe]
    exact hker _ (by change Φ _ = 0; rw [hΦ, hy])
end Ker


section Inj
variable {R0 B : Type} [CommRing R0] [IsDomain R0] [IsIntegrallyClosed R0] [CommRing B] [IsDomain B]
  [HenselianLocalRing B] [Algebra R0 B]

theorem nn_inj (hinj : Function.Injective (algebraMap R0 B)) : Function.Injective (StrictHenselisationLifts.colimitLiftHom R0 B) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨a, y, rfl⟩ := EtaleCohomologyTheory.SL.exists_rep x
  rw [StrictHenselisationLifts.nn_ι] at hx
  let K' := FractionRing B
  have hB : Function.Injective (algebraMap B K') := IsFractionRing.injective B K'
  have hK : Function.Injective (algebraMap R0 K') := by
    rw [IsScalarTower.algebraMap_eq R0 B K']
    exact hB.comp hinj
  let φ : a.Q →ₐ[R0] K' := (IsScalarTower.toAlgHom R0 B K').comp (StrictHenselisationLifts.lifts a)
  obtain ⟨q, hq1, hqy⟩ := ker_local hK φ y (by simp [φ, hx])
  have hq : StrictHenselisationLifts.lifts a q = 1 := hB (by simpa [φ] using hq1)
  have hpt : a.pt q ≠ 0 := by
    rw [← StrictHenselisationLifts.lifts_spec, hq, map_one]; exact one_ne_zero
  have hu := EtaleCohomologyTheory.SL.isUnit_ι a q hpt
  have : EtaleCohomologyTheory.SL.ι a q * EtaleCohomologyTheory.SL.ι a y = 0 := by rw [← map_mul, hqy, map_zero]
  exact (hu.mul_right_eq_zero).1 this
end Inj

end StrictHenselisationInjective
end NearbyCycles
end
end
section
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
namespace NearbyCycles
namespace StrictHenselisationNormal

section Stage
variable {R0 Q K' : Type} [CommRing R0] [IsDomain R0] [IsIntegrallyClosed R0] [CommRing Q] [Algebra R0 Q]
  [Algebra.Etale R0 Q] [Field K'] [Algebra R0 K'] (hK : Function.Injective (algebraMap R0 K')) (φ : Q →ₐ[R0] K')

def tensorFractionRingExtension : Q ⊗[R0] FractionRing R0 →ₐ[R0] K' :=
  Algebra.TensorProduct.lift φ (IsFractionRing.liftAlgHom (R := R0) (A := R0) (K := FractionRing R0)
    (g := Algebra.ofId R0 K') hK) (fun _ _ => Commute.all _ _)

omit [IsIntegrallyClosed R0] [Algebra.Etale R0 Q] in
theorem ext_tmul (y : Q) : tensorFractionRingExtension hK φ (y ⊗ₜ[R0] (1 : FractionRing R0)) = φ y := by simp [tensorFractionRingExtension]

include hK in
theorem stage_data : ∃ q : Q, φ q = 1 ∧ IsIdempotentElem (q ⊗ₜ[R0] (1 : FractionRing R0)) ∧
    (∀ t, tensorFractionRingExtension hK φ t = 0 → (q ⊗ₜ[R0] (1 : FractionRing R0)) * t = 0) ∧
    ∀ u, tensorFractionRingExtension hK φ u ≠ 0 → ∃ w, u * w = q ⊗ₜ[R0] (1 : FractionRing R0) := by
  let F := FractionRing R0
  let c := Algebra.TensorProduct.comm R0 F Q
  let Φ' : F ⊗[R0] Q →ₐ[R0] K' := (tensorFractionRingExtension hK φ).comp c.toAlgHom
  have : Module.Finite F (F ⊗[R0] Q) := Algebra.FormallyUnramified.finite_of_free F _
  have : IsReduced (F ⊗[R0] Q) := Algebra.FormallyUnramified.isReduced_of_field F _
  have : IsArtinianRing (F ⊗[R0] Q) := isArtinian_of_tower F inferInstance
  have : Nontrivial Q := φ.toRingHom.domain_nontrivial
  obtain ⟨e, he, hΦe, hker⟩ := StrictHenselisationInjective.idem_of_ker Φ'.toRingHom
  have heI : IsIntegral Q (c e) := by
    refine ⟨X ^ 2 - X, monic_X_pow_sub (by rw [degree_X]; norm_num), ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_X, pow_two, ← map_mul, he.eq, sub_self]
  obtain ⟨q, hq⟩ := StrictHenselisationInjective.int_mem (c e) heI
  have := RingHom.ker_isPrime Φ'.toRingHom
  have hM : (RingHom.ker Φ'.toRingHom).IsMaximal := IsArtinianRing.isMaximal_of_isPrime _
  refine ⟨q, ?_, ?_, fun t ht => ?_, fun u hu => ?_⟩
  · rw [← ext_tmul hK φ, hq]; exact hΦe
  · rw [hq]; exact he.map c
  · have h1 : e * c.symm t = 0 := hker _ (by simpa [Φ'] using ht)
    have := congrArg c h1
    rwa [map_mul, AlgEquiv.apply_symm_apply, map_zero, ← hq] at this
  · have hu' : c.symm u ∉ RingHom.ker Φ'.toRingHom := by
      rw [RingHom.mem_ker]; simpa [Φ'] using hu
    obtain ⟨w0, i, hi, hwi⟩ := hM.exists_inv hu'
    refine ⟨(q ⊗ₜ[R0] (1 : F)) * c w0, ?_⟩
    have h2 : (q ⊗ₜ[R0] (1 : F)) * c i = 0 := by
      rw [hq, ← map_mul, hker i hi, map_zero]
    have h3 : c w0 * u + c i = 1 := by
      have := congrArg c hwi
      rwa [map_add, map_mul, AlgEquiv.apply_symm_apply, map_one] at this
    calc u * ((q ⊗ₜ[R0] (1 : F)) * c w0) = (q ⊗ₜ[R0] (1 : F)) * (c w0 * u + c i) - (q ⊗ₜ[R0] (1 : F)) * c i := by ring
      _ = q ⊗ₜ[R0] (1 : F) := by rw [h3, h2, mul_one, sub_zero]


include hK in
theorem normal_stage (y1 y2 : Q) (h2 : φ y2 ≠ 0) (p : Q[X]) (hp : p.Monic)
    (hpx : p.eval₂ φ.toRingHom (φ y1 / φ y2) = 0) : ∃ t : Q, φ t = φ y1 / φ y2 := by
  obtain ⟨q, hq1, hqi, hker, hinv⟩ := stage_data hK φ
  let E := Q ⊗[R0] FractionRing R0
  let g := algebraMap Q E
  have hg : ∀ y : Q, g y = y ⊗ₜ[R0] (1 : FractionRing R0) := fun y => rfl
  set e : E := q ⊗ₜ[R0] (1 : FractionRing R0) with he
  set Φ := tensorFractionRingExtension hK φ
  have hΦ : ∀ y : Q, Φ (g y) = φ y := fun y => ext_tmul hK φ y
  have hΦe : Φ e = 1 := by rw [he, ext_tmul, hq1]
  obtain ⟨w0, hw0⟩ := hinv (g y2) (by rw [hΦ]; exact h2)
  have hw : g y2 * (e * w0) = e := by
    rw [mul_left_comm, hw0, hqi.eq]
  have hΦw : Φ (e * w0) = (φ y2)⁻¹ := by
    have := congrArg Φ hw
    rw [map_mul, hΦ, hΦe] at this
    exact eq_inv_of_mul_eq_one_right this
  set z := g y1 * (e * w0) with hzdef
  have hez : e * z = z := by
    rw [hzdef, mul_left_comm, ← mul_assoc e e, hqi.eq]
  have hΦz : Φ z = φ y1 / φ y2 := by rw [hzdef, map_mul, hΦ, hΦw, div_eq_mul_inv]
  have hPz : Φ (p.eval₂ g z) = 0 := by
    change (Φ : E →+* K') (p.eval₂ g z) = 0
    rw [Polynomial.hom_eval₂]
    have : (Φ : E →+* K').comp g = φ.toRingHom := RingHom.ext hΦ
    rw [this]
    change eval₂ φ.toRingHom (Φ z) p = 0
    rw [hΦz]; exact hpx
  have hkill : e * p.eval₂ g z = 0 := hker _ hPz
  have hdeg : 0 < p.degree := by
    by_contra hd
    have h0 : p.natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.2 (not_lt.1 hd)
    rw [Polynomial.eq_one_of_monic_natDegree_zero hp h0, eval₂_one] at hpx
    exact one_ne_zero hpx
  obtain ⟨s, hs⟩ := X_dvd_sub_C (p := p)
  have hsz : p.eval₂ g z - g (p.coeff 0) = z * s.eval₂ g z := by
    have := congrArg (eval₂ g z) hs
    rwa [eval₂_sub, eval₂_C, eval₂_mul, eval₂_X] at this
  let p' := p + C ((q - 1) * p.coeff 0)
  have hp' : p'.Monic := hp.add_of_left (degree_C_le.trans_lt hdeg)
  have hp'z : p'.eval₂ g z = 0 := by
    have hge : g q = e := rfl
    have h1 : p.eval₂ g z = g (p.coeff 0) + z * s.eval₂ g z := by rw [← hsz]; ring
    have : p'.eval₂ g z = e * p.eval₂ g z := by
      calc p'.eval₂ g z = p.eval₂ g z + (e - 1) * g (p.coeff 0) := by
            rw [eval₂_add, eval₂_C, map_mul, map_sub, map_one, hge]
        _ = e * p.eval₂ g z := by
            rw [h1, mul_add, ← mul_assoc, hez]
            ring
    rw [this, hkill]
  obtain ⟨t, ht⟩ := StrictHenselisationInjective.int_mem z ⟨p', hp', hp'z⟩
  exact ⟨t, by rw [← hΦz, ← ht, ext_tmul]⟩

end Stage


section Col
variable {R0 B K' : Type} [CommRing R0] [IsDomain R0] [IsIntegrallyClosed R0] [CommRing B] [HenselianLocalRing B]
  [Algebra R0 B] [Field K'] [Algebra R0 K'] (ψ : B →+* K') (hψ : ∀ r, ψ (algebraMap R0 B r) = algebraMap R0 K' r)

def etaleNbhdStageHom (a : EtaleCohomologyTheory.SL.PointedEtaleAlgebra R0 (ResidueField B)) : a.Q →ₐ[R0] K' :=
  { toRingHom := ψ.comp (StrictHenselisationLifts.lifts a).toRingHom, commutes' := fun r => by simp [hψ] }

include hψ in
theorem nn_normal (hK : Function.Injective (algebraMap R0 K')) (hinj : Function.Injective (ψ.comp (StrictHenselisationLifts.colimitLiftHom R0 B)))
    (x : K') (hx : x ∈ Subfield.closure (Set.range (ψ.comp (StrictHenselisationLifts.colimitLiftHom R0 B))))
    (p : (EtaleCohomologyTheory.SL.A R0 (ResidueField B))[X]) (hp : p.Monic) (hpx : p.eval₂ (ψ.comp (StrictHenselisationLifts.colimitLiftHom R0 B)) x = 0) :
    x ∈ Set.range (ψ.comp (StrictHenselisationLifts.colimitLiftHom R0 B)) := by
  set f := ψ.comp (StrictHenselisationLifts.colimitLiftHom R0 B)
  rw [Subfield.mem_closure_iff] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  have hcl : Subring.closure (Set.range f) = f.range := by rw [← RingHom.coe_range, Subring.closure_eq]
  rw [hcl] at hy hz
  obtain ⟨r1, rfl⟩ := hy
  obtain ⟨r2, rfl⟩ := hz
  by_cases h2 : r2 = 0
  · exact ⟨0, by simp [h2]⟩
  obtain ⟨a, yv, hyv⟩ := EtaleCohomologyTheory.SL.exists_rep_fam (Sum.elim (fun i : Fin p.natDegree => p.coeff i) ![r1, r2])
  let φ := etaleNbhdStageHom ψ hψ a
  have hφ : ∀ y, φ y = f (EtaleCohomologyTheory.SL.ι a y) := fun y => by
    simp [φ, etaleNbhdStageHom, f, StrictHenselisationLifts.nn_ι]
  have hφr : φ.toRingHom = f.comp (EtaleCohomologyTheory.SL.ι a) := RingHom.ext hφ
  have e1 : φ (yv (Sum.inr 0)) = f r1 := by rw [hφ, hyv]; rfl
  have e2 : φ (yv (Sum.inr 1)) = f r2 := by rw [hφ, hyv]; rfl
  have hf2 : f r2 ≠ 0 := fun h => h2 (hinj (by rw [h, map_zero]))
  let pt : a.Q[X] := X ^ p.natDegree + ∑ i : Fin p.natDegree, C (yv (Sum.inl i)) * X ^ (i : ℕ)
  have hmap : pt.map (EtaleCohomologyTheory.SL.ι a) = p := EtaleCohomologyTheory.SL.map_lift (EtaleCohomologyTheory.SL.ι a) p hp (fun i => yv (Sum.inl i))
    (fun i => by rw [hyv]; rfl)
  obtain ⟨t, ht⟩ := normal_stage hK φ (yv (Sum.inr 0)) (yv (Sum.inr 1)) (by rw [e2]; exact hf2) pt
    (EtaleCohomologyTheory.SL.monic_lift _ _) (by rw [e1, e2, hφr, ← eval₂_map, hmap]; exact hpx)
  exact ⟨EtaleCohomologyTheory.SL.ι a t, by rw [← hφ, ht, e1, e2]⟩
end Col

end StrictHenselisationNormal
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace EmbeddingExistence₂

theorem exists_emb {O : Type} [CommRing O] {X : SmallScheme₂} [IsAffine X] (f : X ⟶ Sp O) [LocallyOfFiniteType f] :
    ∃ (N : ℕ) (ν : X ⟶ Sp (MvPolynomial (Fin N) O)), IsClosedImmersion ν ∧
      ν ≫ specMapOfRingHom₂ (algebraMap O (MvPolynomial (Fin N) O)) = f := by
  let φ : O →+* Γ(X, ⊤) := f.appTop.hom.comp (Scheme.ΓSpecIso (.of O)).inv.hom
  have hf : f.appTop.hom.FiniteType := (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).1 inferInstance
  have hφ : φ.FiniteType := hf.comp (RingHom.FiniteType.of_surjective _ (Scheme.ΓSpecIso (.of O)).commRingCatIsoToRingEquiv.symm.surjective)
  let _ := φ.toAlgebra
  obtain ⟨N, σ, hσ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hφ
  have hf' : f = X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) := by
    have h1 := Scheme.isoSpec_hom_naturality f
    rw [Scheme.isoSpec_Spec_hom] at h1
    rw [← cancel_mono (Spec.map (Scheme.ΓSpecIso (.of O)).hom), ← h1, Category.assoc, ← Spec.map_comp]
    congr 2
    ext a
    simp [φ]
  refine ⟨N, X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom σ.toRingHom), ?_, ?_⟩
  · have : IsClosedImmersion (Spec.map (CommRingCat.ofHom σ.toRingHom)) :=
      IsClosedImmersion.spec_of_surjective _ hσ
    infer_instance
  · rw [hf', Category.assoc, ← Spec.map_comp]
    congr 2
    ext a
    simp [RingHom.algebraMap_toAlgebra]

end EmbeddingExistence₂
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace TensorShiftDuality

variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem lcomp_bij {k : ℤ} {K' K : D Λ X} {e : DerivedArrowOver (𝟙 X) k K' K} (he : e.IsCartesianOfDegree) (n m : ℤ) (hm : k + n = m)
    (M : D Λ X) : Function.Bijective fun a : DerivedArrowOver (𝟙 X) n K M => e.comp a (𝟙 X) m (by simp) hm := by
  obtain ⟨d, -, hed, hde⟩ := he.exists_inv (-k) (by ring)
  have key : ∀ b : DerivedArrowOver (𝟙 X) m K' M, e.comp (d.comp b (𝟙 X) n (by simp) (by omega)) (𝟙 X) m (by simp) hm = b := by
    intro b
    rw [← DerivedArrowOver.comp_assoc e d b (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := 0) (b := n) (c := m) (by simp) (by simp)
      (by simp) (by ring) (by omega) (by omega), hed, DerivedArrowOver.id_comp]
  have key' : ∀ a : DerivedArrowOver (𝟙 X) n K M, d.comp (e.comp a (𝟙 X) m (by simp) hm) (𝟙 X) n (by simp) (by omega) = a := by
    intro a
    rw [← DerivedArrowOver.comp_assoc d e a (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := 0) (b := m) (c := n) (by simp) (by simp)
      (by simp) (by ring) hm (by omega), hde, DerivedArrowOver.id_comp]
  refine ⟨fun a a' h => ?_, fun b => ⟨_, key b⟩⟩
  have h' : e.comp a (𝟙 X) m (by simp) hm = e.comp a' (𝟙 X) m (by simp) hm := h
  rw [← key' a, ← key' a', h']

theorem tensor_shift_pairing_eq (T : TD₀ Λ) {ω ω₁ E E₁ B M : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) {k : ℤ}
    (c : DerivedArrowOver (𝟙 X) k ω₁ ω) (e : DerivedArrowOver (𝟙 X) k E₁ E) (π₁ : DerivedArrowOver (𝟙 X) 0 ω₁ (T.ten E₁ B))
    (h : π₁.comp (T.tn e (DerivedArrowOver.id B)) (𝟙 X) k (by simp) (by simp) = c.comp π (𝟙 X) k (by simp) (by simp))
    (n m : ℤ) (hm : k + n = m) (a : DerivedArrowOver (𝟙 X) n E M) :
    π₁.comp (T.tn (e.comp a (𝟙 X) m (by simp) hm) (DerivedArrowOver.id B)) (𝟙 X) m (by simp) (by simp) =
      c.comp (π.comp (T.tn a (DerivedArrowOver.id B)) (𝟙 X) n (by simp) (by simp)) (𝟙 X) m (by simp) hm := by
  have t := T.tensorArrow_comp (Category.comp_id (𝟙 X)) hm e (DerivedArrowOver.id B) a (DerivedArrowOver.id B)
  rw [DerivedArrowOver.id_comp] at t
  rw [t, ← DerivedArrowOver.comp_assoc π₁ (T.tn e (DerivedArrowOver.id B)) (T.tn a (DerivedArrowOver.id B)) (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := k)
    (b := m) (c := m) (by simp) (by simp) (by simp) (by simp) hm hm, h,
    DerivedArrowOver.comp_assoc c π (T.tn a (DerivedArrowOver.id B)) (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := k) (b := n) (c := m)
    (by simp) (by simp) (by simp) (by simp) (by simp) hm]

theorem isDual_pairing_iff_shift (T : TD₀ Λ) {ω ω₁ E E₁ B : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) {k : ℤ}
    {c : DerivedArrowOver (𝟙 X) k ω₁ ω} {e : DerivedArrowOver (𝟙 X) k E₁ E} (hc : c.IsCartesianOfDegree) (he : e.IsCartesianOfDegree) (π₁ : DerivedArrowOver (𝟙 X) 0 ω₁ (T.ten E₁ B))
    (h : π₁.comp (T.tn e (DerivedArrowOver.id B)) (𝟙 X) k (by simp) (by simp) = c.comp π (𝟙 X) k (by simp) (by simp)) :
    T.IsDual π ↔ T.IsDual π₁ := by
  have key : ∀ (M : D Λ X) (n m : ℤ) (hm : k + n = m),
      Function.Bijective (fun a : DerivedArrowOver (𝟙 X) n E M => π.comp (T.tn a (DerivedArrowOver.id B)) (𝟙 X) n) ↔
      Function.Bijective (fun a : DerivedArrowOver (𝟙 X) m E₁ M => π₁.comp (T.tn a (DerivedArrowOver.id B)) (𝟙 X) m) := by
    intro M n m hm
    have hLe := lcomp_bij he n m hm M
    have hLc := lcomp_bij hc n m hm (T.ten M B)
    have hcomm : (fun a : DerivedArrowOver (𝟙 X) m E₁ M => π₁.comp (T.tn a (DerivedArrowOver.id B)) (𝟙 X) m) ∘
        (fun a : DerivedArrowOver (𝟙 X) n E M => e.comp a (𝟙 X) m (by simp) hm) =
        (fun y : DerivedArrowOver (𝟙 X) n ω (T.ten M B) => c.comp y (𝟙 X) m (by simp) hm) ∘
        (fun a : DerivedArrowOver (𝟙 X) n E M => π.comp (T.tn a (DerivedArrowOver.id B)) (𝟙 X) n) := by
      funext a
      exact tensor_shift_pairing_eq T π c e π₁ h n m hm a
    rw [← Function.Bijective.of_comp_iff' hLc, ← hcomm, Function.Bijective.of_comp_iff _ hLe]
  constructor
  · intro hd M m
    exact (key M (m - k) m (by ring)).1 (hd M (m - k))
  · intro hd M n
    exact (key M n (k + n) rfl).2 (hd M (k + n))

end TensorShiftDuality
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ChartDivisibilityExistence
open EtaleDuality EtaleDuality.FunctionPullbackUnits

theorem dvd_rng {T A : SmallScheme₂} (j : A ⟶ T) [IsOpenImmersion j] (a b : Γ(T, ⊤)) (h : fn j a ∣ fn j b) :
    T.presheaf.map (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op a ∣
      T.presheaf.map (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op b := by
  let e := j.appIso ⊤
  have key : ∀ c : Γ(T, ⊤), e.hom (T.presheaf.map (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op c) = fn j c := by
    intro c
    rw [Scheme.Hom.appIso_hom]
    rw [← CommRingCat.comp_apply, ← Category.assoc, Scheme.Hom.naturality, Category.assoc, ← Functor.map_comp]
    have hx : ∀ (u : Opposite.op (j ⁻¹ᵁ (⊤ : T.Opens)) ⟶ Opposite.op (⊤ : A.Opens)), A.presheaf.map u = 𝟙 _ := fun u => by
      rw [Subsingleton.elim u (𝟙 _)]; exact A.presheaf.map_id _
    erw [hx, Category.comp_id]
  obtain ⟨d, hd⟩ := h
  refine ⟨e.inv d, ?_⟩
  have h1 := key (b)
  have h2 := key a
  apply e.commRingCatIsoToRingEquiv.injective
  change e.hom _ = e.hom (_ * e.inv d)
  rw [map_mul, h1, h2, hd]
  simp

theorem naiveBlowUp_locally_dvd_or_dvd {S W : SmallScheme₂} {p : W ⟶ S} {f : Fin 2 → Γ(S, ⊤)} {h : Fin 0 → Γ(S, ⊤)} (C : Ch W 2 0 0)
    (hC : C.IsUniversalBlowup p f h) (x : W) : ∃ V : W.Opens, x ∈ V ∧
      (W.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (fn p (f 1)) ∣ W.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (fn p (f 0)) ∨
       W.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (fn p (f 0)) ∣ W.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (fn p (f 1))) := by
  obtain ⟨i, y, hy⟩ := C.cov x
  refine ⟨(C.j i) ''ᵁ ⊤, ⟨y, trivial, hy⟩, ?_⟩
  fin_cases i
  · right
    refine dvd_rng (C.j 0) _ _ ⟨C.c 0 1, ?_⟩
    have e := (hC.1 0).2.1 1
    rw [fn_comp, fn_comp] at e
    rw [← e, mul_comm]
  · left
    refine dvd_rng (C.j 1) _ _ ⟨C.c 1 0, ?_⟩
    have e := (hC.1 1).2.1 0
    rw [fn_comp, fn_comp] at e
    change fn (C.j 1) (fn p (f 0)) = fn (C.j 1) (fn p (f 1)) * C.c 1 0
    rw [← e, mul_comm]

theorem exW (Λ : Type) [CommRing Λ] {S : SmallScheme₂} [IsAffine S] {n : ℕ} [Tor Λ n] (hn : IsUnit (n : Γ(S, ⊤)))
    (f : Fin 2 → Γ(S, ⊤)) : ∃ (W : SmallScheme₂) (p : W ⟶ S) (C : Ch W 2 0 0), C.IsUniversalBlowup p f Fin.elim0 ∧ IsProper p ∧
      UniversalPushforwardBaseChange Λ p ∧ QuasiCompact p ∧ IsSeparated p ∧ LocallyOfFiniteType p ∧ IsoOver p (Zer f)ᶜ := by
  obtain ⟨W, p, C, hC⟩ := stW.ex (S := Sp Γ(S, ⊤)) 0 (pullbackSectionTuple S.isoSpec.inv f) (Fin.elim0 : Fin 0 → Γ(Sp Γ(S, ⊤), ⊤))
  obtain ⟨hP, hPr⟩ := stWp.proj C hC
  have sq : IsPullback (𝟙 W) (p ≫ S.isoSpec.inv) p S.isoSpec.hom :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  obtain ⟨C', hC'⟩ := stW.bc C sq hC
  have ef : pullbackSectionTuple S.isoSpec.hom (pullbackSectionTuple S.isoSpec.inv f) = f := by
    funext i
    change fn S.isoSpec.hom (fn S.isoSpec.inv (f i)) = f i
    rw [← fn_comp, Iso.hom_inv_id, fn_id]
  have eh : pullbackSectionTuple S.isoSpec.hom (Fin.elim0 : Fin 0 → Γ(Sp Γ(S, ⊤), ⊤)) = Fin.elim0 := funext fun i => i.elim0
  rw [ef, eh] at hC'
  have h1 : UniversalPushforwardBaseChange Λ p := properBaseChange_of_isProj hn hP
  have h2 : UniversalPushforwardBaseChange Λ (p ≫ S.isoSpec.inv) := h1.comp (universalPushforwardBaseChange_integral _)
  obtain ⟨-, h3, -, -, h4⟩ := stW.chart C' hC'
  exact ⟨W, p ≫ S.isoSpec.inv, C', hC', inferInstance, h2, inferInstance, inferInstance, h3, h4⟩
end ChartDivisibilityExistence
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace AppLEFromSpec
open EtaleDuality.ProjStandardCharts

theorem appLE_spec_fromSpec {X : SmallScheme₂} {W : X.Opens} (hW : IsAffineOpen W) {R : Type} [CommRing R]
    (φ : Γ(X, W) →+* R) (h : ⊤ ≤ (Spec.map (CommRingCat.ofHom φ) ≫ hW.fromSpec) ⁻¹ᵁ W) (s : Γ(X, W)) :
    (Spec.map (CommRingCat.ofHom φ) ≫ hW.fromSpec).appLE W ⊤ h s = (Scheme.ΓSpecIso (.of R)).inv (φ s) := by
  rw [Scheme.Hom.comp_appLE, CommRingCat.comp_apply, hW.fromSpec_app_self_apply]
  rw [← CommRingCat.comp_apply]
  erw [Scheme.Hom.map_appLE]
  have e : Scheme.Hom.appLE (Spec.map (CommRingCat.ofHom φ)) ⊤ ⊤ (by simp) = (Spec.map (CommRingCat.ofHom φ)).appTop := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]; rfl
  rw [e]
  exact fn_specMap (CommRingCat.ofHom φ) s

theorem comp_over {X : SmallScheme₂} {W : X.Opens} (hW : IsAffineOpen W) {O R : Type} [CommRing O] [CommRing R]
    (f : X ⟶ Sp O) (φ : Γ(X, W) →+* R) (ψ : O →+* R)
    (hψ : ∀ o, φ (f.appLE ⊤ W le_top ((Scheme.ΓSpecIso (.of O)).inv o)) = ψ o) :
    Spec.map (CommRingCat.ofHom φ) ≫ hW.fromSpec ≫ f = Spec.map (CommRingCat.ofHom ψ) := by
  have hW' : ⊤ ≤ (Spec.map (CommRingCat.ofHom φ) ≫ hW.fromSpec) ⁻¹ᵁ W := by
    intro z _
    show _ ∈ (W : Set X)
    rw [← hW.range_fromSpec]; exact ⟨_, rfl⟩
  refine hom_spec_ext_of_sections fun o => ?_
  rw [fn_specMap, ← Category.assoc, EtaleDuality.FunctionPullbackUnits.fn_comp]
  have e1 : ∀ (g : Spec (CommRingCat.of R) ⟶ X) (hg : ⊤ ≤ g ⁻¹ᵁ W) (t : Γ(X, ⊤)),
      fn g t = g.appLE W ⊤ hg (X.presheaf.map (homOfLE le_top).op t) := by
    intro g hg t
    rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
    rfl
  rw [e1 _ hW', appLE_spec_fromSpec]
  congr 1
  refine Eq.trans ?_ (hψ o)
  congr 1
end AppLEFromSpec
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ToSpecFromSpec₂
open EtaleDuality.ProjStandardCharts

theorem toSpec_fromSpec {X Y : SmallScheme₂} (f : Y ⟶ X) {W : X.Opens} (hW : IsAffineOpen W) (h : ⊤ ≤ f ⁻¹ᵁ W) :
    Y.toSpecΓ ≫ Spec.map (f.appLE W ⊤ h) ≫ hW.fromSpec = f := by
  set f' : Y ⟶ W := IsOpenImmersion.lift W.ι f (by
    rintro _ ⟨y, rfl⟩; rw [Scheme.Opens.range_ι]; exact h (show y ∈ (⊤ : Y.Opens) from trivial)) with hf'
  have hff : f' ≫ W.ι = f := IsOpenImmersion.lift_fac _ _ _
  have key : Y.toSpecΓ ≫ Spec.map (f.appLE W ⊤ h) = f' ≫ hW.isoSpec.hom := by
    refine hom_spec_ext_of_sections fun r => ?_
    refine (fn_toSpecΓ (B := Y) (f.appLE W ⊤ h).hom r).trans ?_
    rw [EtaleDuality.FunctionPullbackUnits.fn_comp]
    simp only [fn]
    rw [hW.isoSpec_hom_appTop, CommRingCat.comp_apply, Iso.inv_hom_id_apply]
    have e1 : ∀ (g : Y ⟶ X) (hg : g = f' ≫ W.ι) (e : ⊤ ≤ g ⁻¹ᵁ W),
        g.appLE W ⊤ e = W.topIso.inv ≫ f'.appTop := by
      intro g hg e
      subst hg
      rw [Scheme.Hom.comp_appLE]
      simp only [Scheme.Opens.topIso, Scheme.Hom.appLE, Scheme.Hom.appTop]
      have hb : (⊤ : (W : SmallScheme₂).Opens) ≤ W.ι ⁻¹ᵁ W := fun x _ => x.2
      have nat := f'.naturality (homOfLE hb).op
      have nat' : f'.app (W.ι ⁻¹ᵁ W) ≫ Y.presheaf.map (homOfLE e).op =
          (W : SmallScheme₂).presheaf.map (homOfLE hb).op ≫ f'.app ⊤ := nat.symm
      erw [nat']
      erw [← Category.assoc]
      congr 1
      rw [Scheme.Opens.ι_app]
      erw [← X.presheaf.map_comp]
      rfl
    rw [e1 f hff.symm h, CommRingCat.comp_apply]
  rw [← Category.assoc, key, Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec, hff]
end ToSpecFromSpec₂
end NearbyCycles
end
end
