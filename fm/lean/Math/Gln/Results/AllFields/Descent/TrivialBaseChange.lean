import Gln.Results.AllFields.Descent.Reduction
import Gln.Results.Clauses.GaloisRepresentations.LGroup.DescentMain
import Gln.Results.Clauses.GaloisRepresentations.ArtinFormalism.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter
open scoped Classical

namespace MainClauses.ArithmeticGeometry.DescentOverNumberFields
open CharactersWithLocalConditions (Fld)
open LGroupGaloisRepresentations

theorem corresponds_one (k : Fld) [NumberField k] (n : ℕ) : Formal.Corresponds (1 : Formal.Rep k n) (n • {normPower k 0}) := by
  have sat (v) (m : ℕ) : AutomorphicTensorProduct.satI (m • {normPower k 0}) v = m • {1} := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [succ_nsmul, succ_nsmul, ← ih, ← CliffordTheory.sat_one v]
      exact Multiset.add_bind ..
  refine (Formal.iff_weak Formal.inputs continuous_const).2 (Eventually.of_forall fun v 𝔓 _ _ g _ => ?_)
  rw [sat, MonoidHom.one_apply, Units.val_one, Matrix.charpoly_one, Polynomial.roots_pow, ← Polynomial.C_1, Polynomial.roots_X_sub_C, Fintype.card_fin]

theorem st_trivial : St_trivial := by
  have T := transfers_holds
  have P := exactOperations.2.2.2.1
  have R := Formal.restriction Formal.inputs exactOperations.2
  refine ⟨fun f k _ _ h ξ => ⟨fun b => ?_, fun ⟨r, res, c, t, e⟩ => (((R f _ r _ c k h).2 res t).2 _).1 (e ▸ corresponds_one k _)⟩,
    fun f _ χ _ _ e _ => FunctorialOperations.exists_hecke ((CliffordTheory.rank_one χ).trans e), fun f k _ _ n x y η C => ⟨?_, ⟨AlgEquiv.ofRingEquiv (f := y) fun x => by simp,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a => Subtype.ext ((C.res _).trans ((IntermediateField.mem_fixingSubgroup_iff _ _).1 C.mem a a.2))⟩, rfl⟩, fun χ A b e => ?_⟩⟩
  · have o := corresponds_one k ξ.rk
    obtain ⟨r, c⟩ : ∃ r : Formal.Rep f ξ.rk, Formal.Corresponds r {ξ} := by
      rw [← CliffordTheory.rank_one ξ]
      refine Formal.exists_rep (((descents.2.2.2.1 f k h _).1 _ b).1 o.type.1) (Formal.artinType_of fun π m τ z hz => ?_)
      obtain ⟨τ', rfl⟩ : ∃ τ' : k →+* ℂ, τ'.comp (AutomorphicRepresentationsGL.incl h) = τ :=
        letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
        ⟨ComplexEmbedding.lift k τ, ComplexEmbedding.lift_comp_algebraMap k τ⟩
      have : z ∈ BaseChangeAndInduction.pE {ξ} (τ'.comp (AutomorphicRepresentationsGL.incl h)) := Multiset.mem_bind.2 ⟨π, m, hz⟩
      rw [← b.complex, o.pE] at this
      exact Multiset.eq_of_mem_replicate this
    obtain ⟨⟨res, t⟩, all⟩ := R f _ r _ c k h
    obtain ⟨a, e⟩ := ((Formal.pairs k _ _ _ o).classes _).1 (((all res t).2 _).2 b)
    exact ⟨r, res, c, t, MonoidHom.ext fun g => (e g).trans (by simp)⟩
  · obtain ⟨X, r, -⟩ := (CliffordTheory.ai T f k C.le {normPower k 0}).1
    have reg := CliffordTheory.regular T (Transfer.Desc.galOver C) r
    have e : AutomorphicTensorProduct.twI η {normPower f 0} = LocalLanglandsTheory.isobaricOfHecke η := ((P f _).1 _).1.unique ((P f _).2.1 η) (CliffordTheory.mul_one P _).symm
    have m : normPower f 0 ∈ X := (reg _).1.1 ((one_nsmul ({normPower k 0} : AutomorphicTensorProduct.Isob k)).symm ▸ CliffordTheory.isBaseChange_normPower_zero T)
    have m' : AutomorphicTensorProduct.cf η.cusp one_pos ∈ AutomorphicTensorProduct.twI η X := Multiset.singleton_inj.1 e ▸ Multiset.mem_map_of_mem _ m
    rw [Cyc.twist_eq_of_isInduction C r] at m'
    exact one_nsmul ({normPower k 0} : AutomorphicTensorProduct.Isob k) ▸ (reg _).1.2 m'
  · obtain ⟨B, i⟩ := ((descents.2.2.2.2.1 f k n x y η C).2 A).2 e
    exact (CliffordTheory.ai T f k C.le B).1.unique (CliffordTheory.proj T b i (CliffordTheory.mul_one P B).symm ((P f A).2.1 χ).symm) i

end MainClauses.ArithmeticGeometry.DescentOverNumberFields
