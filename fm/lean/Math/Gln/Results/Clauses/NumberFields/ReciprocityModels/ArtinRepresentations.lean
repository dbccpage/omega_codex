import Gln.Results.Clauses.AutomorphicForms.AbstractNumberField.BaseChangeInduction
import Gln.Results.Clauses.GaloisRepresentations.Artin.Conductor
import Gln.Results.Clauses.GaloisRepresentations.Artin.DirectSums
import Gln.Functoriality.Statements.LFunctions.ArtinLFunctions.GaloisFamilyUnique

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Model
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
open AutomorphicRepresentation (Fam)
open Artin (Corresponds invariants mem_invariants)

variable {k : Fld} {F : Type} [Field F] {σ : k ≃+* F} {n : ℕ} {j j' : AlgebraicClosure F ≃+* CharactersWithLocalConditions.Qb}
  {r r' : Gal(AlgebraicClosure F/F) →* GL (Fin n) ℂ} {a : GL (Fin n) ℂ} {t : Gal k →* LocalLanglandsTheory.Mat n}

theorem gal_up (h : ∀ a : k, j (algebraMap F _ (σ a)) = a) (h' : ∀ a : k, j' (algebraMap F _ (σ a)) = a) (g : Gal k) :
    ∃ u : Gal(AlgebraicClosure F/F), ∀ z, j (u z) = g.1 (j' z) := by
  refine ⟨AlgEquiv.ofRingEquiv (f := (j'.trans g.1.toRingEquiv).trans j.symm) fun b => ?_, fun z => j.apply_symm_apply _⟩
  obtain ⟨a, rfl⟩ := σ.surjective b
  show j.symm (g.1 (j' _)) = _
  rw [h', j.symm_apply_eq, h]
  exact (IntermediateField.mem_fixingSubgroup_iff k g.1).1 g.2 a a.2

theorem gal_down (h : ∀ a : k, j (algebraMap F _ (σ a)) = a) (u : Gal(AlgebraicClosure F/F)) : ∃ g : Gal k, ∀ z, j (u z) = g.1 (j z) := by
  refine ⟨⟨AlgEquiv.ofRingEquiv (f := (j.symm.trans u.toRingEquiv).trans j) fun b => by rw [eq_ratCast, map_ratCast],
    (IntermediateField.mem_fixingSubgroup_iff k _).2 fun x m => ?_⟩, fun z => congrArg (fun y => j (u y)) (j.symm_apply_apply z).symm⟩
  show j (u (j.symm x)) = x
  rw [j.symm_apply_eq.2 (h ⟨x, m⟩).symm, u.commutes]
  exact h ⟨x, m⟩

theorem forall_gal (m : WeilDeligneDictionary.IsGaloisRepTransport σ j r t) (P : LocalLanglandsTheory.Mat n → Prop) : (∀ g, P (t g)) ↔ ∀ g, P (r g).val :=
  ⟨fun p u => (gal_down m.1 u).elim fun g e => m.2 g u e ▸ p g, fun p g => (gal_up m.1 m.1 g).elim fun u e => (m.2 g u e).symm ▸ p u⟩

theorem conj_symm (e : ∀ g, r g * a = a * r' g) (g) : r' g * a⁻¹ = a⁻¹ * r g := by
  rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← e, mul_inv_cancel_right]

theorem irreducible_conj (e : ∀ g, r g * a = a * r' g) (i : IsIrreducible r) : IsIrreducible r' := by
  have inj : Function.Injective a.val.mulVecLin := mulVec_injective_of_isUnit a.isUnit
  refine ⟨i.1, fun W s => (i.2 (W.map a.val.mulVecLin) ?_).imp (fun z => Submodule.map_injective_of_injective inj (z.trans (Submodule.map_bot _).symm))
    fun z => top_le_iff.1 ((Submodule.map_le_map_iff_of_injective inj ⊤ W).1 (le_top.trans z.ge))⟩
  rintro g _ ⟨v, m, rfl⟩
  refine ⟨_, s g v m, ?_⟩
  simp only [mulVecLin_apply, mulVec_mulVec, ← Units.val_mul, e]

theorem invariants_conj (e : ∀ g, r g * a = a * r' g) :
    Module.finrank ℂ (invariants ((Units.coeHom _).comp r')) ≤ Module.finrank ℂ (invariants ((Units.coeHom _).comp r)) :=
  Artin.finrank_le_of_intertwine _ _ a.val a⁻¹.val a.inv_mul fun g => congrArg Units.val (e g)

variable [NumberField k] [NumberField F] {ψ : Fam F n}

omit [NumberField k] in
theorem gal_conj (e : ∀ g, r g * a = a * r' g) (G : ψ.Gal r) : ψ.Gal r' := by
  have e (g) : (r g).val * a.val = a.val * (r' g).val := congrArg Units.val (e g)
  refine ⟨fun v ι h => ⟨(G.1 v ι h).1, (G.1 v ι h).2.elim fun X x => ⟨X * a, fun w g y => ?_⟩⟩, fun θ => (G.2 θ).elim fun X x => ⟨X * a, fun w g y z => ?_⟩⟩
  · rw [Units.val_mul, ← mul_assoc, x w g y, mul_assoc, e, mul_assoc]
  · rw [Units.val_mul, ← mulVec_mulVec, x w g y]
    simp only [mulVec_mulVec, mul_assoc, e]

omit [NumberField k] in
theorem trivial_of_gal (G : ψ.Gal r) (τ : F →+* ℂ) (x : ArchimedeanLanglandsParameter.W τ) (z : ℂ) (e : x.1.val = z) : ψ.inf τ x = 1 := by
  obtain ⟨θ, rfl⟩ : ∃ θ : AlgebraicClosure F →+* ℂ, θ.comp (algebraMap F _) = τ :=
    letI := τ.toAlgebra
    ⟨(IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ), AlgHom.comp_algebraMap _⟩
  obtain ⟨X, h⟩ := G.2 θ
  refine LinearMap.ext fun v => ?_
  have := h x 1 (fun y => by rw [e, AlgEquiv.one_apply, ← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_mul, mul_comm]) (X⁻¹.val *ᵥ v)
  simpa [mulVec_mulVec] using this

variable (H : ReciprocityModelsHypotheses)
include H

theorem artinType_of {A : Isob k} (h : Has σ ψ A) (o : ∀ τ (x : ArchimedeanLanglandsParameter.W τ) (z : ℂ), x.1.val = z → ψ.inf τ x = 1) : Artin.IsArtinType A := fun π mem s => by
  obtain ⟨τ, rfl⟩ : ∃ τ : F →+* ℂ, τ.comp σ.toRingHom = s := ⟨s.comp σ.symm.toRingHom, RingHom.ext fun x => congrArg s (σ.symm_apply_apply x)⟩
  have e := ((H.auxiliaryHypotheses₂.di.ex k F τ (τ.comp σ.toRingHom) n _ ((ComplexEmbedding.isReal_comp_iff (f := σ)).symm.trans InfinitePlace.isReal_mk_iff.symm)).2 _ (h.2 τ)).2.2
    (Pi.basisFun ℂ _) 0 0 ⟨fun x z b y => by simp [o τ x z y, ArchimedeanLanglandsParameter.complexQuasiCharacter], antitone_const⟩
  rw [atEm_family H.transfers.2.1] at e
  have : π.f.parameterAtEmbedding (τ.comp σ.toRingHom) = Multiset.replicate π.rk (0, 0) := Multiset.eq_replicate.2 ⟨ReciprocityAllWeights.GaloisAwayFromEll.card_archimedeanParameter π.f _, fun b hb =>
    (Multiset.mem_map.1 (Multiset.mem_of_le e.le (Multiset.mem_bind.2 ⟨π, mem, hb⟩))).elim fun _ c => c.2.symm⟩
  rw [Inf.inf_eq, this]
  simp [pz]

theorem poles_of {h : IsArtin t} {A : Isob k} (c : Corresponds h A) : poles A = Multiset.replicate (Module.finrank ℂ (invariants t)) 0 := by
  obtain ⟨p, m, b, η, Λ, -, -, -, e⟩ := (H.artin.2.2.2.2.2.1 k n t h).1
  obtain ⟨x, z, -⟩ := e _ rfl
  rw [← funext fun v => ((((H.artin.2.2.2.1 k).2 n t h).2 A c).2.2.2.2.2 v).1] at x
  exact ((H.poles.2.1 k A c.unitary).2.1 _ _ _ _ _ x fun s y => by rw [z s y]; norm_num).symm

theorem artin_data {rec : LocalCorrespondence.Rec} (p : Forms rec σ) (G : GaloisRepresentations σ) (c : Continuous r) :
    ∃ (a j r₁ t : _) (h : IsArtin t) (A : Isob k), (∀ g, r₁ g * a = a * r g) ∧ WeilDeligneDictionary.IsGaloisRepTransport σ j r₁ t ∧ Corresponds h A ∧
      (∃ ψ : Fam F n, ψ.Gal r) ∧ ∀ ψ : Fam F n, ψ.Gal r → Has σ ψ A := by
  obtain ⟨a, j, t, h, m⟩ := (G n).1 r c
  obtain ⟨⟨A, d, -⟩, u⟩ := (H.artin.2.2.2.1 k).2 n t h
  obtain rfl := (u A d).2.1
  obtain ⟨ψ, b⟩ := p.exist A
  have e (g) : (MulAut.conj a).toMonoidHom.comp r g * a = a * r g := inv_mul_cancel_right _ _
  have y := gal_conj e ((((G _).2 t h).2 j _ ψ A m b).2 d)
  exact ⟨a, j, _, t, h, A, e, m, d, ⟨ψ, y⟩, fun χ x => ((p.unique _ ψ A b).2.1 χ).2 (CompletedLFunctionTheory.galoisFamilyUniqueness_holds F _ r ψ χ y x)⟩

omit H in
theorem s_artin : St_artin := fun H P Q G x ε rec L F _ _ n => by
  obtain ⟨k, _, ⟨σ⟩⟩ := H.models.1 F
  have p := P x ε rec L k F σ
  have G := G k F σ
  refine ⟨fun r c => ?_, fun ψ i => ⟨fun ⟨_, y, _⟩ => trivial_of_gal y, fun o => ?_⟩⟩
  · obtain ⟨a, j, r₁, t, h, A, e, m, d, ex, u⟩ := artin_data H p G c
    obtain ⟨-, -, one, iso, -⟩ := ((H.artin.2.2.2.1 k).2 n t h).2 A d
    refine ⟨ex, fun ψ y => ?_⟩
    have b := u ψ y
    obtain ⟨-, -, un, card⟩ := p.unique n ψ A b
    refine ⟨(p.isobaric n ψ).2.2.2 ⟨A, b, d.unitary⟩, ?_, fun r' c' => ⟨fun y' => ?_, fun ⟨_, z⟩ => gal_conj z y⟩, fun pos => ?_⟩
    · have i : Irred t ↔ IsIrreducible r₁ := and_congr_right fun _ => forall_congr' fun W => imp_congr_left (forall_gal m fun M => ∀ v ∈ W, M *ᵥ v ∈ W)
      refine ⟨fun ⟨ρ, s, _, q⟩ => irreducible_conj e (i.1 (one.1 (card.2 ⟨ρ, s, q⟩))), fun s => ?_⟩
      obtain ⟨ρ, s, q⟩ := card.1 (one.2 (i.2 (irreducible_conj (conj_symm e) s)))
      obtain ⟨π, w, -⟩ := (p.bijection n).2 ρ s
      have l := p.cuspidal n s.1 π ρ w
      exact ⟨ρ, s, l.unitary.2 (d.unitary (AutomorphicTensorProduct.cf π s.1) (un _ ((l.parameters ψ).1 q) ▸ Multiset.mem_singleton_self _)), q⟩
    · obtain ⟨a', j', r₂, t', h', A', e', m', d', -, u'⟩ := artin_data H p G c'
      obtain rfl := un A' (u' ψ y')
      obtain ⟨b, z⟩ := (iso t' h').1 d'
      obtain ⟨w, hw⟩ := gal_up m.1 m'.1 1
      refine ⟨a⁻¹ * (b * (r₂ w⁻¹ * a')), fun g => ?_⟩
      obtain ⟨g₀, hg⟩ := gal_down m.1 g
      have hw (z) : j' z = j (w z) := (hw z).symm
      have f : r₁ g * b = b * r₂ (w⁻¹ * g * w) := Units.ext (by
        rw [Units.val_mul, Units.val_mul, ← m.2 g₀ g hg, ← m'.2 g₀ _ fun z => by rw [hw, hw, ← hg]; simp, z])
      rw [← mul_assoc, conj_symm e, mul_assoc, ← mul_assoc _ b, f]
      simp only [mul_assoc, ← e', map_mul, map_inv, mul_inv_cancel_left]
    · have i : invariants t = invariants ((Units.coeHom _).comp r₁) := Submodule.ext fun v =>
        (mem_invariants ..).trans ((forall_gal m fun M => M *ᵥ v = v).trans (mem_invariants ((Units.coeHom _).comp r₁) v).symm)
      rw [le_antisymm (invariants_conj e) (invariants_conj (conj_symm e)), ← i, ← poles_of H d]
      exact (Q x ε rec L k F σ n ψ A b).2 d.unitary pos
  · obtain ⟨A, b, u⟩ := (p.isobaric n ψ).2.2.1 i
    obtain rfl := (p.unique n ψ A b).1
    obtain ⟨t, h, d⟩ := (H.artin.2.2.2.1 k).1 A u (artinType_of H b o)
    obtain ⟨⟨j, r, m, c⟩, z⟩ := (G _).2 t h
    exact ⟨r, (z j r ψ A m b).2 d, c⟩

end MainClauses.ArithmeticGeometry.Model
