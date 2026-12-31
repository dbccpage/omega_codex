import Gln.Results.AllFields.RankTwo.Statement
import Gln.Results.AllFields.RankTwo.FiniteLevel
import Gln.Results.AllFields.RankTwo.InfinitesimalCharacter
import Gln.Results.AllFields.RankTwo.SmoothVectors
import Gln.Results.Clauses.AutomorphicForms.Eigenforms.Main
import Gln.Results.Clauses.AutomorphicForms.Eigenforms.Comparison
import Gln.GaussianModel.FiniteCovers.MainTheoremPart03
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix

namespace SectionsAndComplements.Close.Two
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Eigen
open GeneralLinearForms.MainStatements₂ (GaloisRep)
open CharactersWithLocalConditions (Fld Gal Qb)
open AutomorphicTensorProduct (cf)

variable {k : Fld} [NumberField k]

omit [NumberField k] in
theorem irred {c : Qb ≃ₐ[k] AlgebraicClosure k} {r : GaloisRep k ℂ 2} {R : Gal k →* LocalLanglandsTheory.Mat 2} (d : IsDualAlong c r R) (i : FiniteCoverTheory.Statement.IsIrreducible r) : WeilDeligneTheory.Irred R := by
  obtain ⟨e, he⟩ := ArtinAux.exists_equiv c
  obtain ⟨a, d⟩ := d
  have j : WeilDeligneTheory.Irred ((Units.coeHom _).comp r.toMonoidHom) := ⟨two_pos, i⟩
  refine ⟨two_pos, fun V h => ((j.dual.comp e.toMonoidHom e.surjective).2 (V.comap a.val.mulVecLin) fun g x m => ?_).imp (fun z => ?_) fun z => ?_⟩
  · show a.val *ᵥ ((r (e g)⁻¹).valᵀ *ᵥ x) ∈ V
    rw [mulVec_mulVec, ← d g _ ((he _ _).2 rfl), ← mulVec_mulVec]
    exact h g _ m
  · refine eq_bot_iff.2 fun x m => ?_
    have y : a.val *ᵥ (a⁻¹.val *ᵥ x) = x := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
    have : a⁻¹.val *ᵥ x = 0 := eq_bot_iff.1 z (show a.val *ᵥ (a⁻¹.val *ᵥ x) ∈ V from y.symm ▸ m)
    rw [this, mulVec_zero] at y
    exact y.symm
  · refine eq_top_iff.2 fun x _ => ?_
    have y : a.val *ᵥ (a⁻¹.val *ᵥ x) = x := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
    exact y ▸ (show a.val *ᵥ (a⁻¹.val *ᵥ x) ∈ V from eq_top_iff.1 z trivial)

omit [NumberField k] in
theorem conjugate {c : Qb ≃ₐ[k] AlgebraicClosure k} {r r' : GaloisRep k ℂ 2} {R R' : Gal k →* LocalLanglandsTheory.Mat 2} (d : IsDualAlong c r R) (d' : IsDualAlong c r' R')
    {b : GL (Fin 2) ℂ} (h : ∀ g, R g * b.val = b.val * R' g) : ∃ a, ∀ s, r' s = a * r s * a⁻¹ := by
  obtain ⟨e, he⟩ := ArtinAux.exists_equiv c
  obtain ⟨a, d⟩ := d
  obtain ⟨a', d'⟩ := d'
  let m := a⁻¹ * b * a'
  refine ⟨⟨m.valᵀ, m⁻¹.valᵀ, by rw [← transpose_mul, Units.inv_mul, transpose_one], by rw [← transpose_mul, Units.mul_inv, transpose_one]⟩, fun s => ?_⟩
  obtain ⟨g, y⟩ := e.surjective s⁻¹
  have p := d g _ ((he _ _).2 y)
  have p' := d' g _ ((he _ _).2 y)
  rw [inv_inv] at p p'
  refine eq_mul_inv_of_mul_eq (Units.ext (transpose_injective ?_))
  show ((r' s).val * m.valᵀ)ᵀ = (m.valᵀ * (r s).val)ᵀ
  rw [transpose_mul, transpose_mul, transpose_transpose, Units.val_mul, Units.val_mul, mul_assoc, ← p', mul_assoc, ← mul_assoc b.val, ← h, Units.inv_mul_eq_iff_eq_mul,
    ← mul_assoc a.val, ← p, mul_assoc a⁻¹.val, mul_assoc (R g) a.val, Units.mul_inv_cancel_left, mul_assoc]

theorem converse (T : RankTwo k) : Converse k := by
  obtain ⟨c⟩ := T.dual.1
  have D := (T.dual.2 c).2
  have B := (artin_correspondence_holds.2.2.2.1 k).2 2
  refine ⟨fun f r r' p p' => ?_, fun f f' σ r v p => ?_, fun r i => ?_⟩
  · obtain ⟨σ, v, -⟩ := T.representation f
    obtain ⟨R, h, d⟩ := (D r).1
    obtain ⟨R', h', d'⟩ := (D r').1
    have A := (T.artin f σ ((v σ).2 rfl)).2 c
    obtain ⟨b, y⟩ := (((B R h).2 _ ((A r R h d).1 p)).2.2.2.1 R' h').1 ((A r' R' h' d').1 p')
    exact conjugate d d' y
  · obtain ⟨σ', v', -⟩ := T.representation f'
    obtain ⟨R, h, d⟩ := (D r).1
    have C := ((T.artin f σ v).2 c r R h d).1 p
    exact ⟨fun p' => (v' σ).2 (auxiliaryMap_injective (Multiset.singleton_inj.1 ((B R h).1.unique C (((T.artin f' σ' ((v' σ').2 rfl)).2 c r R h d).1 p')))),
      fun w => ((T.artin f' σ w).2 c r R h d).2 C⟩
  · obtain ⟨R, h, d⟩ := (D r).1
    obtain ⟨A, C, -⟩ := (B R h).1
    obtain ⟨t, n, one, -⟩ := (B R h).2 A C
    obtain ⟨⟨⟨m, σ⟩, pos⟩, rfl⟩ := Multiset.card_eq_one.1 (one.2 (irred d i))
    obtain rfl : m = 2 := by simpa [AutomorphicTensorProduct.rank] using n
    obtain ⟨f, v, s, x⟩ := T.back σ (C.unitary _ (Multiset.mem_singleton_self _))
    have z (τ) : σ.inf τ = {0, 0} := t _ (Multiset.mem_singleton_self _) τ
    exact ⟨f, σ, fun τ => ⟨0, le_rfl, 0, le_rfl, (x τ _ _).2 ((z τ).trans (by norm_num))⟩, ((T.artin f σ v).2 c r R h d).2 C, v, s⟩

theorem cusp_forms_are_eigenforms : RankTwoAndConverse := fun k _ =>
  have E := GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers
  have R := result.2.1 k 2 two_pos
  have T := rankTwo (E.1.fields k).foundations E.2.free.spectrum R.forms R.artin FiniteCoverTheory.Main.artin_at_every_prime s_level s_exponents s_smooth
  ⟨T, converse T⟩

end SectionsAndComplements.Close.Two
