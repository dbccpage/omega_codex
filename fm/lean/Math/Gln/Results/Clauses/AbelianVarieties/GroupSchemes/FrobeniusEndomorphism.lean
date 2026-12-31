import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.TorsionPointsShort
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianQuasiRetractionOntoProperSubgroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Topology.KrullDimension.ProperClosedSubset
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.Frobenius

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NeronModelInfra GoodReductionJacobian

theorem retraction_aux (k : Type) [Field k] [IsAlgClosed k] (A : AbelianVariety k) {B : Scheme.{0}} (j : B ⟶ A.X.left) [IsClosedImmersion j] (f : B ⟶ Spec (.of k)) (hf : j ≫ A.X.hom = f)
    (L : RelativeGroupLaw k f) (hB : AbelianSchemePropertyBundle k f) (hj : Additive' L (law A.X) ⟨j, hf⟩) :
    ∃ (n : ℕ) (π : SchemeHomOver A.X.hom f), 0 < n ∧ Additive' (law A.X) L π ∧ j ≫ π.1 = (L.nsmul f n RelativeGroupLaw.idPoint).1 := by
  subst hf
  obtain ⟨hA, hc, -, -⟩ := to_bundle.1 k A
  have := hA.smooth
  have := hB.smooth
  have := hB.proper
  have := hB.geometricallyIntegral
  have : IrreducibleSpace A.X.left := GeometricallyIrreducible.irreducibleSpace_of_subsingleton A.X.hom
  have : IrreducibleSpace B := GeometricallyIrreducible.irreducibleSpace_of_subsingleton (j ≫ A.X.hom)
  obtain ⟨n, π, hn, h1, h2⟩ := RelativeGroupLaw.exists_schemeHomOverComp_schemeHomOverComp_eq_nsmul_of_isProper_of_isCommutative_of_isAlgClosed k A.X.hom (law A.X) hc j L hj
  refine ⟨n, π, hn, h1, ?_⟩
  have h3 : (𝟙 B ≫ j) ≫ π.1 = _ := congrArg Subtype.val (h2 _ RelativeGroupLaw.idPoint)
  rwa [Category.id_comp] at h3

theorem retraction_closed : St_retraction_closed := by
  intro k _ _ A B j hj hc
  obtain ⟨n, π, hn, h1, h2⟩ := retraction_aux k A j.left B.X.hom (Over.w j) (law B.X) (to_bundle.1 k B).1 (((law_spec k B.X).2.2 A.X j).1 hj)
  obtain ⟨π, rfl⟩ := toPt_surjective π
  exact ⟨π, n, ((law_spec k A.X).2.2 B.X π).2 h1, hn, Over.OverMorphism.ext (h2.trans (congrArg Subtype.val (toPt_pow (𝟙 B.X) n)).symm)⟩

theorem dimension_lt : St_dimension_lt := by
  intro K _ A B j a b hj hi ha hb
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have hne : Set.range j.left ≠ Set.univ := fun h => hi <| by
    have : Surjective j.left := ⟨Set.range_eq_univ.1 h⟩
    have : IsIso j.left := isIso_of_isClosedImmersion_of_surjective j.left
    have : IsIso ((Over.forget _).map j) := this
    exact isIso_of_reflects_iso j (Over.forget _)
  have h := IsIrreducible.topologicalKrullDim_add_one_le_of_isClosed_of_ne (IrreducibleSpace.isIrreducible_univ A.X.left) j.left.isClosedEmbedding.isClosed_range (Set.subset_univ _) hne
  rw [← j.left.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq, (Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq, ha, hb] at h
  exact_mod_cast h

section
variable {k : Type} [Field k] {p : ℕ} (hp : p.Prime) (hk : (p : k) = 0) (m : ℕ) (hm : ∀ x : k, x ^ p ^ m = x)
include hk in
theorem cast_sections (T : Over (Spec (.of k))) : (p : Γ(T.left, ⊤)) = 0 := by
  have := congrArg T.hom.appTop (Scheme.natCast_eq_zero_ΓSpec hk)
  simpa using this

def frob (T : Over (Spec (.of k))) : T ⟶ T := Over.homMk (T.left.frobenius p m hp (cast_sections hk T)) <| by
  have h : powCharRingHom k p m hp hk = RingHom.id k := RingHom.ext hm
  have := Scheme.frobenius_comp T.hom p m hp (cast_sections hk T) (Scheme.natCast_eq_zero_ΓSpec hk)
  rw [Scheme.frobenius_Spec p m hp hk, h, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id] at this
  exact this

theorem frob_comm {T U : Over (Spec (.of k))} (x : T ⟶ U) : x ≫ frob hp hk m hm U = frob hp hk m hm T ≫ x :=
  Over.OverMorphism.ext (Scheme.frobenius_comp x.left p m hp _ _).symm

theorem frob_power (A : AbelianVariety k) : IsPowerMap A (frob hp hk m hm A.X) (p ^ m) := by
  refine ⟨isMonHom_of_points _ fun T x y => by rw [frob_comm, frob_comm, frob_comm, MonObj.comp_mul], fun R _ f τ hτ y => ?_⟩
  have hR : (p : R) = 0 := by simpa using congrArg f hk
  have h : τ = powCharRingHom R p m hp hR := RingHom.ext hτ
  rw [frob_comm, h, ← Scheme.frobenius_Spec]
  rfl

include hp hk in
theorem power_unique (A : AbelianVariety k) (π π' : A.X ⟶ A.X) (h : IsPowerMap A π (p ^ m)) (h' : IsPowerMap A π' (p ^ m)) : π = π' := by
  refine Over.OverMorphism.ext (A.X.left.affineOpenCover.openCover.hom_ext _ _ fun i => ?_)
  obtain ⟨f, hf⟩ := Spec.map_surjective (A.X.left.affineOpenCover.f i ≫ A.X.hom)
  have hR : (p : A.X.left.affineOpenCover.X i) = 0 := by simpa using congrArg f.hom hk
  let y : specAlong f.hom ⟶ A.X := Over.homMk (A.X.left.affineOpenCover.f i) hf.symm
  exact (h.2 _ f.hom (powCharRingHom _ p m hp hR) (fun _ => rfl) y).trans (h'.2 _ f.hom (powCharRingHom _ p m hp hR) (fun _ => rfl) y).symm
end

theorem frobenius_end : St_frobenius_end := by
  intro k _ _ A
  have := Fintype.ofFinite k
  obtain ⟨p, hc, n, hp, hn⟩ := FiniteField.card' k
  generalize (n : ℕ) = n at hn
  have hk : (p : k) = 0 := CharP.cast_eq_zero k p
  have hq : ∀ r, Nat.card k ^ r = p ^ (n * r) := fun r => by rw [Nat.card_eq_fintype_card, hn, pow_mul]
  have hm : ∀ r (x : k), x ^ p ^ (n * r) = x := fun r x => by rw [← hq, Nat.card_eq_fintype_card]; exact FiniteField.pow_card_pow r x
  refine ⟨fun r => frob hp hk (n * r) (hm r) A.X, Over.OverMorphism.ext (Scheme.frobenius_zero _ p hp (cast_sections hk A.X)), fun r => Over.OverMorphism.ext ?_,
    fun r => ⟨hq r ▸ frob_power hp hk _ (hm r) A, fun π' h => power_unique hp hk _ A _ _ (hq r ▸ h) (frob_power hp hk _ (hm r) A), fun φ => frob_comm hp hk _ (hm r) φ⟩⟩
  refine Eq.trans ?_ (Scheme.frobenius_comp_frobenius _ p (n * 1) hp (cast_sections hk A.X) (n * r)).symm
  rw [← mul_add]
  rfl

end MainClauses.AbelianCuspForms
