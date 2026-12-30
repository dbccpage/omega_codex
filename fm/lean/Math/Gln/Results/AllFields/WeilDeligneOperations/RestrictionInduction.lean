import Gln.Results.AllFields.WeilDeligneOperations.CompletionExtensions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts
open Place (IsWeilDeligneAt)
open FunctorialOperations (IsComplexWeilDeligneOf)
open CharactersWithLocalConditions (Fld Qb)
open WeilDeligneDictionary (ptOf Ext')
open WeilDeligneDictionary.Fin1 (ovFact)
open AutomorphicRepresentationsGL (plE)

namespace LocB
variable {ℓ n : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) {k : Fld} [NumberField k] (i : Qb ≃ₐ[k] AlgebraicClosure k)

theorem commutes {ρ : FunctorialOperations.Rep k ℓ n} (g : IsGeometric ρ) {v V} (h : IsComplexWeilDeligneOf i ι ρ v V) : Rest.WeilDeligneOperations₂.Commutes i ι ρ v V :=
  (em _).elim (Rest.WeilDeligneOperations₂.aboveEll k i ℓ n ι ρ v V g · h) fun a => (Rest.WeilDeligneOperations₂.awayEll k i ℓ n ι ρ v V g a h).1

theorem inducedAt {ρ : FunctorialOperations.Rep k ℓ n} (g : IsGeometric ρ) {f : Fld} [NumberField f] (h : f ≤ k) (v) : Rest.WeilDeligneOperations₂.InducedAt i ι ρ h v :=
  (em _).elim ((Rest.WeilDeligneOperations₂.moreAbove k i ℓ n ι ρ g).2 f h v) ((Rest.WeilDeligneOperations₂.moreAway k i ℓ n ι ρ g).2 f h v)

variable {F : Type} [Field F] [NumberField F] {σ : k ≃+* F} {θ : Γ k ≃* Γ F} (τ : IsTransport σ θ) {ρ : AdicRepresentation F ℓ n}
include τ

theorem model (c : Continuous ρ) {v V} (h : IsWeilDeligneAt ρ v V) :
    ∃ V₀, IsComplexWeilDeligneOf i ι (ρ.comp θ.toMonoidHom) (plE σ v) (WeilDeligneTheory.WeilDeligneRep₂.map ι.toRingHom V₀) ∧ ∀ M, M.pt = ptOf σ v → Ext' σ M → ∃ X, Tie M V V₀ X :=
  have W := (((Place.result.1 F).2.2 ℓ).2 n ρ c).models k σ _ v (InducedRepresentationBlocks.chart τ i)
  (W.1.1 ⟨V, h⟩).imp fun U u => ⟨⟨U, u, rfl⟩, fun M p x => W.2 M V U p x h u⟩

omit [NumberField k] [NumberField F] in
theorem geometric (g : Geometric ρ) : IsGeometric (ρ.comp θ.toMonoidHom) := have h := g.move τ; ⟨h.1, h.2, h.3⟩
end LocB
open LocB

theorem a_localB : A_localB := fun _ _ _ _ F _ _ ℓ n _ ρ v V geo hV => by
  obtain ⟨ι⟩ := Etale.nonempty_ringEquiv ℓ
  refine ⟨fun K _ _ _ res w e a U r ov im hU => ?_, fun K _ _ _ res m τ e U r geo' ind ov hU => ?_⟩
  all_goals
    obtain ⟨f, k, _, _, le, s, σ, cm⟩ := models.2.2.2.1.1.2 F K
    obtain ⟨η, t', ⟨c⟩⟩ := InducedRepresentationBlocks.choices s
    obtain ⟨θ, t, ⟨i⟩⟩ := InducedRepresentationBlocks.choices σ
    obtain ⟨_, _, h, x, -⟩ := FinitePlaceParameters.pre s v
    obtain ⟨V₀, wV, tie⟩ := model ι c t' geo.1 hV
    obtain ⟨X, hX⟩ := tie _ rfl x
    have C := commutes ι c (geometric t' geo) wV
    have r' := InducedRepresentationBlocks.isRestriction cm t' t r
  · obtain ⟨j, hj⟩ := r
    obtain ⟨U₀, wU, tie⟩ := model ι i t (geo.1.comp (System.Clifford.continuous (j := j.symm.toRingEquiv) fun g z =>
      j.symm_apply_eq.2 ((congrArg (res g) (j.apply_symm_apply z).symm).trans (hj g _)))) hU
    obtain ⟨_, _, h', x', -⟩ := FinitePlaceParameters.pre σ w
    obtain ⟨u, o⟩ := WeilDeligneDictionary.GlobalInductionFinitePlace.exists_over_of_compatible_points le s σ cm WeilDeligneDictionary.indep e ov _ _ rfl rfl x x'
    obtain ⟨T, rT, Z, p, q⟩ := C.restriction k i le _ _ _ r' ((AutomorphicRepresentationsGL.CM.over_iff le _ _ (ptOf σ w).ov).2 (ovFact _ _ _ _ _ _ o).1.mid.ov)
      ((congrArg (IsComplexWeilDeligneOf i ι · _ _) (MonoidHom.ext fun g => congrArg ρ (η.apply_symm_apply _))).mpr wU)
    obtain ⟨b, Y, _, rfl, p, q⟩ := carry ι o hX (fun _ _ => tie _ rfl x') rT p.symm fun g => (q g).symm
    let J := V.ρ.toHomUnits b * (X⁻¹ * GeneralLinearGroup.map ι.symm.toRingHom Z * Y)
    exact ⟨J⁻¹, (SemiconjBy.units_inv_symm_left (a := J) p.symm).symm, fun g => (SemiconjBy.units_inv_symm_left (a := J) (q g _ (im g)).symm).symm⟩
  obtain ⟨ρ', ind', T, conj⟩ := InducedRepresentationBlocks.induced_move (res' := η.symm.toMonoidHom.comp (res.comp θ.toMonoidHom)) (InducedRepresentationBlocks.injective r) θ η (fun g => η.apply_symm_apply _) ind
  obtain ⟨V₁, w₁⟩ := IsobaricReciprocityDirectSums.st_exists f c ℓ n ρ' (FunctorialOperations.Galois.geometric_image ⟨LinearMap.mulLeftRight _ (T.val, T⁻¹.val), fun g => congrArg Units.val (conj g)⟩ (geometric t' geo)) (plE s v)
  obtain ⟨X, hX⟩ := hX.iso ι (C.unique ρ' _ ⟨T, conj⟩ ⟨V₁, w₁, rfl⟩)
  have each (u) : ∃ U₀, IsComplexWeilDeligneOf i ι (τ.comp θ.toMonoidHom) u (WeilDeligneTheory.WeilDeligneRep₂.map ι.toRingHom U₀) ∧ ∀ w, plE σ w = u → ∀ M, M.pt = ptOf σ w → Ext' σ M → ∃ Y, Tie M (U w) U₀ Y := by
    obtain ⟨w, rfl⟩ := (plE σ).surjective u
    exact (model ι i t geo'.1 (hU w)).imp fun _ p => ⟨p.1, fun _ q => by cases (plE σ).injective q; exact p.2⟩
  choose U₀ wU tie using each
  obtain ⟨-, dim, j, map, span⟩ := inducedAt ι i (geometric t geo') le (plE s v) c _ r' n ρ' ind' _ _ wU ⟨V₁, w₁, rfl⟩
  have under := WeilDeligneDictionary.GlobalInductionFinitePlace.under_iff le s σ cm v
  choose _ _ h' x' _ using FinitePlaceParameters.pre σ
  choose u o using fun w => WeilDeligneDictionary.GlobalInductionFinitePlace.exists_over_of_compatible_points le s σ cm WeilDeligneDictionary.indep (e w) (ov w) _ _ rfl rfl x (x' w)
  choose b Y J hJ eqv using fun w : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} =>
    (map _ ((under _).1 w.2)).elim fun _ p => carry ι (o w) hX (fun _ _ => tie _ _ rfl _ rfl (x' w)) p.1 p.2.1 p.2.2
  refine ⟨?_, J, ?_, eqv⟩
  · rw [dim, ← Finset.sum_coe_sort, ← finsum_eq_sum_of_fintype]
    exact (finsum_eq_of_bijective _ ((plE σ).subtypeEquiv fun w => (under w).trans (AutomorphicRepresentationsGL.finite_placeLiesOver le _).mem_toFinset.symm).bijective fun w =>
      (congrArg (· * m) (ovFact _ _ _ _ _ _ (o w)).2.1).trans (mul_comm _ _)).symm
  obtain ⟨S, top, sub⟩ := exists_comap (m := m) ι X⁻¹ (⨆ (w) (g), LinearMap.range (V.ρ g * J w).mulVecLin)
  refine top (span.ge.trans (iSup_le ((plE σ).surjective.forall.2 fun w => iSup_le fun p => iSup_le ((h.toModel₂ LocalCorrespondence.Fin0.dw3).θ.surjective.forall.2 fun g => sub _ ?_))))
  lift w to {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} using (under w).2 p
  refine le_iSup₂_of_le w (g * (b w)⁻¹) (.trans (Eq.le ?_) (LinearMap.range_comp_le_range (Y w)⁻¹.val.mulVecLin _))
  rw [← mulVecLin_mul, hJ, ← Matrix.mul_assoc (V.ρ _), ← map_mul, inv_mul_cancel_right, Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, ← Matrix.mul_assoc,
    ← (SemiconjBy.units_inv_symm_left (hX.2 g _ rfl).symm).eq, Matrix.mul_assoc, Matrix.map_mul]
  congr 4
  exact Matrix.ext fun _ _ => ι.symm_apply_apply _

end SectionsAndComplements.Close.Gq
