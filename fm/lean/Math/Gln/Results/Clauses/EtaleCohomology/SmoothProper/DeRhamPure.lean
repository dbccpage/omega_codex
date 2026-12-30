import Gln.Results.Clauses.EtaleCohomology.SmoothProper.PuritySteps
import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.Main

set_option autoImplicit false

open ReciprocityAllWeights.EtaleCohomologyOfVarieties MainClauses.ArithmeticGeometry.PureGeometricRepresentations

namespace MainClauses.ArithmeticGeometry.Proper

theorem IsSummand.isImage {G E : Type} [Group G] [Field E] {r r' : ℕ} {ρ : G →* GL (Fin r) E} {ρ' : G →* GL (Fin r') E} (h : IsSummand ρ ρ') : IsImage ρ ρ' := by
  obtain ⟨S, T, one, h⟩ := h
  refine ⟨⟨⟨fun M => T * M * S, fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]⟩, fun g => ?_⟩
  change _ = T * _ * S
  rw [(h g).2, Matrix.mul_assoc, one, Matrix.mul_one]

theorem IsSummand.localRep {k : CharactersWithLocalConditions.Fld} {ℓ r r' : ℕ} [Fact ℓ.Prime] {ρ : Rep k ℓ r} {ρ' : Rep k ℓ r'} (h : IsSummand ρ ρ') (e H) :
    IsSummandOn H (ReciprocityAllWeights.LocalGlobalCompatibility.localRep ρ e) (ReciprocityAllWeights.LocalGlobalCompatibility.localRep ρ' e) := by
  classical
  obtain ⟨S, T, one, h⟩ := h
  refine ⟨S, T, one, fun g _ => ?_⟩
  simp only [ReciprocityAllWeights.LocalGlobalCompatibility.localRep, Function.extend_def]
  split_ifs
  · exact h _
  · simp

theorem global : St_Summand → PadicPurityOfSummands → JannsenOverNumberFields → Proper.PureAtAllPlaces := fun summand atP jannsen k _ X f d hf ℓ _ i => by
  have : IsAlgClosure k CharactersWithLocalConditions.Qb := ⟨inferInstance, .tower_top (K := ℚ) k⟩
  obtain ⟨Y, g, var, sum⟩ := summand k f d hf.1 hf.2
  obtain ⟨r', ρ', coh'⟩ := (jannsen.1 k Y g d var ℓ i).1
  refine (sum CharactersWithLocalConditions.Qb ℓ i r' ρ' coh').imp_right fun sum r ρ coh => ?_
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  obtain ⟨σ⟩ := Etale.nonempty_ringEquiv ℓ
  have image (c) := (st_image k c ℓ r r' ρ ρ').2 (sum r ρ coh).isImage
  have geo (c) := (image c).1 ((pureMotives.2.2.2.2.1 k c Y g d var ℓ σ i).2 r' ρ' coh').1
  have wm := pureWeilDeligne k c ℓ σ r ρ i (geo c)
    ((image c).2 σ i (((st_geo k c ℓ r' ρ').2.2 i (delignePurity k Y g d var ℓ i r' ρ' coh')).1 σ))
  exact ⟨fun v away => ⟨(wm v).1.imp fun V hV => (hV.resolve_right fun e => away e.1).2, fun V hV => (wm v).2 V (.inl ⟨away, hV⟩)⟩,
    fun v above => ⟨(wm v).1.imp fun V hV => (hV.resolve_left fun e => e.1 above).2, fun V hV => (wm v).2 V (.inr ⟨above, hV⟩)⟩,
    fun c => (geo c).deRham, fun e => (atP ℓ r r' _ _ _ ((sum r ρ coh).localRep e _)).2 i (jannsen.2 k Y g d var ℓ i r' ρ' coh' e)⟩

end MainClauses.ArithmeticGeometry.Proper
