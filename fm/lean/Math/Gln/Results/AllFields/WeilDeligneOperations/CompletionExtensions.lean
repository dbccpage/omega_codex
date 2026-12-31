import Gln.Results.AllFields.LHomomorphisms.ChartLemmas
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.Induction
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.MonodromyScaling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix
open scoped Pointwise

noncomputable section
namespace SectionsAndComplements.Close.Gq.LocB
open MainClauses.ArithmeticGeometry FunctorialLifts
open Place (WeilDeligne)
open FunctorialOperations (ComplexWeilDeligne IsWeilDeligneRestriction)
open LocalCorrespondence (LF LocalFieldModel Pre)
open LocalCorrespondence.Fin0 (dw3)
open WeilDeligneDictionary.Fin1 (ovFact)
open WeilDeligneTheory (weil mv)

variable {x y : LF} {e : LocalCorrespondence.Ext x y} {M : LocalFieldModel x} {M' : LocalFieldModel y} {t : CharactersWithLocalConditions.G} {ℓ n m : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)

def Tie (M : LocalFieldModel x) {k P} (V : WeilDeligne x (PadicAlgCl ℓ) n) (U : WeilDeligneTheory.WeilDeligneRep₂ k P (PadicAlgCl ℓ) n) (X : GL (Fin n) (PadicAlgCl ℓ)) : Prop :=
  U.N * X.val = X.val * V.N ∧ ∀ w w', w'.val = (M.θ w).val → U.ρ w' * X.val = X.val * V.ρ w

theorem symm_comp : ι.symm ∘ ι = id := funext ι.symm_apply_apply

theorem back {A : Matrix (Fin n) (Fin n) _} {B : Matrix (Fin m) (Fin m) _} {j : Matrix (Fin n) (Fin m) ℂ} (h : A.map ι * j = j * B.map ι) : A * j.map ι.symm = j.map ι.symm * B := by
  have := congrArg (Matrix.map · ι.symm) h
  simpa only [Matrix.map_mul, Matrix.map_map, symm_comp, Matrix.map_id] using this

theorem Tie.iso {k P V} {U U' : WeilDeligneTheory.WeilDeligneRep₂ k P (PadicAlgCl ℓ) n} {X} (h : Tie M V U X) : (U.map ι.toRingHom).Iso (U'.map ι.toRingHom) → ∃ X', Tie M V U' X' := fun ⟨Z, p, q⟩ =>
  ⟨GeneralLinearGroup.map ι.symm.toRingHom Z * X, (SemiconjBy.mul_left (back ι p.symm).symm h.1.symm).symm,
    fun w w' a => (SemiconjBy.mul_left (back ι (q w').symm).symm (h.2 w w' a).symm).symm⟩

theorem exists_comap (X : GL (Fin n) (PadicAlgCl ℓ)) (S : Submodule (PadicAlgCl ℓ) (Fin n → PadicAlgCl ℓ)) : ∃ S' : Submodule ℂ (Fin n → ℂ), (⊤ ≤ S' → S = ⊤) ∧
    ∀ A : Matrix (Fin n) (Fin m) ℂ, LinearMap.range (X.val * A.map ι.symm).mulVecLin ≤ S → LinearMap.range A.mulVecLin ≤ S' := by
  let L : (Fin n → ℂ) →ₛₗ[ι.symm.toRingHom] Fin n → PadicAlgCl ℓ := ⟨⟨(ι.symm ∘ ·), fun _ _ => funext fun _ => map_add ι.symm _ _⟩, fun _ _ => funext fun _ => map_mul ι.symm _ _⟩
  refine ⟨(S.comap X.val.mulVecLin).comap L, fun h => eq_top_iff.2 fun z _ => ?_, fun A h => ?_⟩
  · have : X.val *ᵥ (ι.symm ∘ ι ∘ (X⁻¹.val *ᵥ z)) ∈ S := h trivial
    rwa [← Function.comp_assoc, symm_comp, Function.id_comp, mulVec_mulVec, Units.mul_inv, one_mulVec] at this
  · rintro _ ⟨z, rfl⟩
    exact h ⟨ι.symm ∘ z, (mulVec_mulVec ..).symm.trans (congrArg (X.val *ᵥ ·) (funext fun a => (ι.symm.toRingHom.map_mulVec A z a).symm))⟩

theorem exists_model_inclusion_eq_conj (o : LocalCorrespondence.ModelLiesOver e M M' t) : ∃ (κ : _) (h : Pre y M'.pt M'.c κ) (b : x.W), ∀ g' g, e.Im g' g →
    (mv M.pt M'.pt)⁻¹ * (h.toModel₂ dw3).θ g' * mv M.pt M'.pt = M.θ (b⁻¹ * g * b) := by
  have ov := (ovFact _ _ e M M' t o).1
  have os := WeilDeligneDictionary.GlobalInductionFinitePlace.over_mover ov
  generalize mv M.pt M'.pt = s at os ⊢
  have mem : s * t⁻¹ ∈ ov.mid.D := ⟨show (s * t⁻¹) • M'.pt.P = M'.pt.P by rw [mul_smul, inv_smul_eq_iff.2 ov.eq, ← os.eq], Subgroup.mul_mem _ os.mem (inv_mem ov.mem)⟩
  obtain ⟨a, ha, gal⟩ := weil.dense ov.mid M'.pt.k M'.pt.fd _ mem
  have dec := mul_mem (inv_mem ((weil.le _).2 ha)) mem
  generalize hd : a⁻¹ * (s * t⁻¹) = d at gal dec
  have h : Pre y M'.pt M'.c (M'.ι.comp d⁻¹.toRingEquiv.toRingHom) := ⟨M'.tp, fun z => (congrArg M'.ι (CharactersWithLocalConditions.mem_Gal.1 (inv_mem gal) _ z.2)).trans (M'.alg z),
    fun z => ((congrArg (z ∈ ·) (CharactersWithLocalConditions.mem_Dec.1 dec.1)).to_iff.symm.trans Ideal.mem_pointwise_smul_iff_inv_smul_mem).trans (M'.ind (d⁻¹ • z))⟩
  obtain ⟨b, hb⟩ := M.θ.surjective ⟨_, (os.memW weil).1 ha⟩
  refine ⟨_, h, b, fun g' g im => ?_⟩
  rw [((ovFact _ _ e M (h.toModel₂ dw3) (d * t) ⟨o.1, mul_mem dec.2 o.2.1, fun z => (o.2.2 z).trans (congrArg M'.ι (d.symm_apply_apply _).symm)⟩).2.2 g' g).1 im, ← hd]
  show _ = M.pt.W.subtype.comp M.θ.toMonoidHom _
  rw [map_mul, map_mul, map_inv, show M.pt.W.subtype.comp M.θ.toMonoidHom b = s⁻¹ * a * s from congrArg Subtype.val hb]
  show _ = _ * (M.θ g : CharactersWithLocalConditions.G) * _
  group

theorem carry (o : LocalCorrespondence.ModelLiesOver e M M' t) {V U V₀ X} {U₀ : WeilDeligneTheory.WeilDeligneRep₂ M'.pt.k M'.pt.P (PadicAlgCl ℓ) m} (hV : Tie M V V₀ X) (hU : ∀ κ (h : Pre y M'.pt M'.c κ), ∃ Y, Tie (h.toModel₂ dw3) U U₀ Y)
    {T : ComplexWeilDeligne M'.pt n} (r : IsWeilDeligneRestriction (x := M.pt) (mv M.pt M'.pt) (V₀.map ι.toRingHom) T) {j : Matrix (Fin n) (Fin m) ℂ}
    (p : T.N * j = j * U₀.N.map ι) (q : ∀ g, T.ρ g * j = j * (U₀.ρ g).map ι) :
    ∃ (b : x.W) (Y : GL (Fin m) (PadicAlgCl ℓ)) (J : Matrix (Fin n) (Fin m) (PadicAlgCl ℓ)), J = V.ρ b * (X⁻¹.val * j.map ι.symm * Y.val) ∧ V.N * J = J * U.N ∧ ∀ g' g, e.Im g' g → V.ρ g * J = J * U.ρ g' := by
  obtain ⟨κ, h, b, im⟩ := exists_model_inclusion_eq_conj o
  obtain ⟨Y, yN, yρ⟩ := hU κ h
  have := M'.pt.max
  have ne : (x.q : PadicAlgCl ℓ) ^ LocalCorrespondence.LF.deg b ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.cast_ne_zero.1 (FinitePlaceParameters.q_ne x)))
  obtain ⟨Z, zN, zρ⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_scale U₀ (inv_ne_zero ne)
  have pull {A B} {C : Matrix (Fin m) (Fin m) _} (u : B * X.val = X.val * A) (v : B.map ι * j = j * C.map ι) : A * (X⁻¹.val * j.map ι.symm) = X⁻¹.val * j.map ι.symm * C := by
    rw [Matrix.mul_assoc, ← back ι v, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (SemiconjBy.units_inv_symm_left u.symm).eq]
  have aN := pull hV.1 ((congrArg (· * j) r.2).symm.trans p)
  have aρ (g' g) (i : e.Im g' g) := (r.1 ((h.toModel₂ dw3).θ g')).elim fun w u => pull (hV.2 _ w (u.1.trans (im g' g i))) ((congrArg (· * j) u.2).symm.trans (q _))
  generalize X⁻¹.val * j.map ι.symm = A at aN aρ ⊢
  refine ⟨b, Z * Y, _, rfl, ?_, fun g' g i => ?_⟩ <;> simp only [Units.val_mul, Matrix.mul_assoc]
  · rw [← yN, ← mul_assoc Z.val, zN, smul_mul_assoc, Matrix.mul_smul, Matrix.mul_smul, mul_assoc, ← Matrix.mul_assoc A U₀.N, ← aN, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ V.N, V.rel, Matrix.smul_mul, inv_smul_smul₀ ne, Matrix.mul_assoc]
  · rw [← yρ g' _ rfl, ← mul_assoc Z.val, zρ, mul_assoc, ← Matrix.mul_assoc A (U₀.ρ _), ← aρ g' g i, Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc (V.ρ b) (V.ρ _),
      ← map_mul, ← map_mul, mul_assoc b⁻¹, mul_inv_cancel_left]

end SectionsAndComplements.Close.Gq.LocB
