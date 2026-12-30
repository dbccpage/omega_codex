import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Gln.Results.Clauses.IntegralRepresentations.FrobeniusElements
import Gln.Results.Clauses.AbelianVarieties.AbstractNumberField.TateModuleTransport

set_option autoImplicit false

open NumberField Filter Topology AlgebraicGeometry CategoryTheory MonObj

namespace MainClauses.ArithmeticGeometry.AbelGeometry.Red
open MainClauses.AbelianCuspForms (AbelianVariety Tate GaloisGroup IsInertiaAt IsBaseChange specAlong specAut)
open MainClauses.IntegralRep.FrobeniusElements (exists_prime exists_carries)
open _root_.NumberField.RingOfIntegers (mapRingEquiv)
open _root_.MainClauses.ArithmeticGeometry.Field (specMap specIso)

variable {F L : Type} [Field F] [Field L] [Algebra F L]

structure Extends (φ : L →ₐ[F] AlgebraicClosure F) (J : AlgebraicClosure L ≃+* AlgebraicClosure F) (θ : GaloisGroup L →* GaloisGroup F) : Prop where
  base (a) : J (algebraMap L _ a) = φ a
  act (g z) : θ g (J z) = J (g z)
  onto (σ : GaloisGroup F) : (∀ a, σ (φ a) = φ a) → ∃ g, θ g = σ

theorem exists_extends (φ : L →ₐ[F] AlgebraicClosure F) : ∃ J θ, Extends φ J θ := by
  let _ : Algebra L (AlgebraicClosure F) := φ.toRingHom.toAlgebra
  have : IsScalarTower F L (AlgebraicClosure F) := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have : IsAlgClosure L (AlgebraicClosure F) := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := F) L⟩
  let J := IsAlgClosure.equiv L (AlgebraicClosure L) (AlgebraicClosure F)
  refine ⟨J.toRingEquiv, MonoidHom.mk' (fun g => (J.autCongr g).restrictScalars F) fun a b => ?_, J.commutes,
    fun g z => congrArg (fun x => J (g x)) (J.symm_apply_apply z), fun σ h => ⟨J.autCongr.symm (AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) h), ?_⟩⟩
  · rw [map_mul]
    rfl
  · show (J.autCongr (J.autCongr.symm _)).restrictScalars F = σ
    rw [MulEquiv.apply_symm_apply]
    rfl

variable {φ : L →ₐ[F] AlgebraicClosure F} {J : AlgebraicClosure L ≃+* AlgebraicClosure F} {θ : GaloisGroup L →* GaloisGroup F} (h : Extends φ J θ)
include h

theorem Extends.inertia (Q : Ideal (𝓞 (AlgebraicClosure L))) (g : GaloisGroup L) :
    (∀ x, θ g • x - x ∈ Q.comap (mapRingEquiv J).symm) ↔ ∀ x, g • x - x ∈ Q := by
  refine (mapRingEquiv J).surjective.forall.trans (forall_congr' fun x => ?_)
  have : θ g • mapRingEquiv J x = mapRingEquiv J (g • x) := RingOfIntegers.ext (h.act g x)
  rw [Ideal.mem_comap, this, ← map_sub, RingEquiv.symm_apply_apply]

theorem Extends.over {v : Ideal (𝓞 F)} {w : Ideal (𝓞 L)} {Q : Ideal (𝓞 (AlgebraicClosure L))} (hw : w.LiesOver v) (hQ : Q.LiesOver w) :
    (Q.comap (mapRingEquiv J).symm).LiesOver v := ⟨Ideal.ext fun a => by
  have : (mapRingEquiv J).symm (algebraMap (𝓞 F) _ a) = algebraMap (𝓞 L) _ (algebraMap (𝓞 F) (𝓞 L) a) :=
    RingOfIntegers.ext (J.symm_apply_eq.2 ((h.base (algebraMap F L a)).trans (φ.commutes a)).symm)
  rw [Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap, this]
  exact (w.mem_of_liesOver v a).trans (Q.mem_of_liesOver w _)⟩

theorem Extends.exists_points {A : AbelianVariety F} {B : AbelianVariety L} {pr : B.X.left ⟶ A.X.left} (hb : IsBaseChange (algebraMap F L) A.X B.X pr) :
    ∃ e : (specAlong (algebraMap F (AlgebraicClosure F)) ⟶ A.X) ≃* (specAlong (algebraMap L (AlgebraicClosure L)) ⟶ B.X),
      ∀ x, (e x).left ≫ pr = specMap J.symm ≫ x.left := by
  obtain ⟨e, he⟩ := hb.points (specAlong (algebraMap L (AlgebraicClosure L))) _ rfl
  let u : Over.mk ((specAlong (algebraMap L (AlgebraicClosure L))).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap F L))) ≅ specAlong (algebraMap F (AlgebraicClosure F)) :=
    Over.isoMk (specIso J.symm) (show Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _ by
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun a => J.symm_apply_eq.2 ((h.base _).trans (φ.commutes a)).symm))
  let c : (_ ⟶ A.X) ≃* (_ ⟶ A.X) := ⟨⟨(u.hom ≫ ·), (u.inv ≫ ·), u.inv_hom_id_assoc, u.hom_inv_id_assoc⟩, MonObj.comp_mul u.hom⟩
  exact ⟨c.trans e.symm, fun x => (he _).symm.trans (congrArg Over.Hom.left (e.apply_symm_apply (c x)))⟩

theorem Extends.exists_tate {ℓ : ℕ} [Fact ℓ.Prime] {A : AbelianVariety F} {B : AbelianVariety L} {pr : B.X.left ⟶ A.X.left} (hb : IsBaseChange (algebraMap F L) A.X B.X pr)
    (T : Tate ℓ A) : ∃ S : Tate ℓ B, ∀ g, S.ρ g = 1 ↔ T.ρ (θ g) = 1 := by
  obtain ⟨e, he⟩ := h.exists_points hb
  refine ⟨⟨T.N, T.ρ.comp θ, e.toMonoidHom.comp T.p, fun x => e.map_eq_one_iff.trans (T.ker x), fun y => ?_, fun g x => ?_⟩, fun _ => .rfl⟩
  · obtain ⟨y, rfl⟩ := e.surjective y
    refine (exists_congr fun x => e.apply_eq_iff_eq).trans ((T.range y).trans (exists_congr fun m => ?_))
    rw [← map_pow, MulEquiv.map_eq_one_iff]
  · have c : specMap J.symm ≫ Spec.map (CommRingCat.ofHom (θ g : AlgebraicClosure F →+* AlgebraicClosure F)) =
        Spec.map (CommRingCat.ofHom (g : AlgebraicClosure L →+* AlgebraicClosure L)) ≫ specMap J.symm := by
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      refine congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun z => J.symm_apply_eq.2 ?_)
      exact (congrArg (θ g) (J.apply_symm_apply z).symm).trans (h.act g _)
    refine congrArg Over.Hom.left (hb.hom_ext (y := specAut g ≫ e (T.p (.ofAdd x))) ((he _).trans ?_))
    refine (congrArg (specMap J.symm ≫ ·) (T.gal (θ g) x)).trans ((Category.assoc ..).symm.trans ((congrArg (· ≫ _) c).trans ((Category.assoc ..).trans ?_)))
    exact (congrArg (Spec.map (CommRingCat.ofHom (g : AlgebraicClosure L →+* AlgebraicClosure L)) ≫ ·) (he _).symm).trans (Category.assoc ..).symm

variable [NumberField F] [NumberField L] {v : MainClauses.AbelianCuspForms.Place F} {w : MainClauses.AbelianCuspForms.Place L} (hw : w.asIdeal.LiesOver v.asIdeal)
include hw

omit [NumberField F] [NumberField L] in
theorem Extends.isInertiaAt {g : GaloisGroup L} : IsInertiaAt w g → IsInertiaAt v (θ g) :=
  fun ⟨Q, _, o, i⟩ => ⟨Q.comap (mapRingEquiv J).symm, inferInstance, h.over hw o, (h.inertia Q g).2 i⟩

theorem Extends.eventually {G : Type} [Group G] (ρ : GaloisGroup F →* G) (unr : ∀ g, IsInertiaAt w g → ρ (θ g) = 1) : ∀ᶠ σ in 𝓝 1, IsInertiaAt v σ → ρ σ = 1 := by
  have fin : FiniteDimensional F φ.fieldRange := φ.equivFieldRange.toLinearEquiv.finiteDimensional
  obtain ⟨E, fd, _, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal F _ _).1 ((krullTopology_mem_nhds_one_iff F _ _).2 ⟨_, fin, subset_rfl⟩)
  have : IsGalois F E := ⟨⟩
  obtain ⟨Q, q, o'⟩ := exists_prime w
  filter_upwards [(krullTopology_mem_nhds_one_iff F _ _).2 ⟨E, fd, subset_rfl⟩] with σ hσ ⟨P, p, o, i⟩
  obtain ⟨τ, c⟩ := exists_carries (𝔓 := P) (𝔓' := Q.comap (mapRingEquiv J).symm) ⟨p, o⟩ ⟨inferInstance, h.over hw o'⟩
  obtain ⟨g, e⟩ := h.onto (τ * σ * τ⁻¹) fun a => (IntermediateField.mem_fixingSubgroup_iff _ _).1
    (hE ((IsGalois.fixingSubgroup_normal_of_isGalois E).conj_mem σ hσ τ)) _ ⟨a, rfl⟩
  have := unr g ⟨Q, q, o', (h.inertia Q g).1 (by rw [e]; exact c.inertia i)⟩
  rwa [e, map_mul, map_mul, map_inv, conj_eq_one_iff] at this

end MainClauses.ArithmeticGeometry.AbelGeometry.Red
