import Gln.Reciprocity.AllWeights.AutomorphicForms.GaloisConjugates.Statement
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.Main

open Filter Matrix
open NumberField hiding Place

namespace ReciprocityAllWeights.GaloisConjugates

open ReciprocityAllWeights.GaloisAwayFromEll FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Automorphy.Parameters FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F)
  {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}

theorem exists_weights (descend : HodgeTateWeightsDescend) (pos : 0 < r) (geometric : IsIrreducibleGeometric ρ) {m : ℕ}
    {ρ' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)}
    (twist : ∀ g, (ρ' (i.autCongr.symm g)).val = (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter _ ℓ g.toRingEquiv))⁻¹ ^ m • (ρ g).val) :
    ∃ H : (F →+* PadicAlgCl ℓ) → Multiset ℤ, (∀ e e', (∀ x ∈ realOrCMPart F, e' x = e x) → H e' = H e) ∧
      ∀ e h, HasTateWeights ρ' e h → h.map (Nat.cast : ℕ → ℤ) = H (e.comp (algebraMap F CharactersWithLocalConditions.Qb)) := by
  obtain ⟨ρ₀, geometric₀, back⟩ := geometric.exists_twist (-m)
  have same (s : Gal(CharactersWithLocalConditions.Qb/F)) : (ρ₀ (i.autCongr s)).val = (ρ' s).val := by
    have := twist (i.autCongr s)
    rw [MulEquiv.symm_apply_apply, back, smul_smul, _root_.zpow_neg, zpow_natCast,
      mul_inv_cancel₀ (pow_ne_zero _ (inv_ne_zero ((Units.isUnit _).map _).ne_zero)), one_smul] at this
    exact this.symm
  obtain ⟨-, H, -, unique, descent, -⟩ := descend F ℓ r ρ₀ geometric₀.1 pos geometric₀.2 geometric₀.3 geometric₀.4
  refine ⟨H, descent, ?_⟩
  rintro e _ ⟨x, a, rfl, near⟩
  refine ((unique (e.comp i.symm.toRingEquiv.toRingHom) _).1 ⟨x, fun j => a j, (Multiset.map_map ..).symm, near.mono ?_⟩).trans
    (congrArg H (RingHom.ext fun y => congrArg e (i.symm.commutes y)))
  rintro g ⟨s, carries, acts⟩
  refine ⟨i.autCongr s, fun y => (congrArg e (i.symm_apply_apply _)).trans (carries (i.symm y)), fun j => ?_⟩
  rw [same, zpow_natCast]
  exact acts j

theorem exists_lift (e : F →+* PadicAlgCl ℓ) : ∃ e' : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ, e'.comp (algebraMap F CharactersWithLocalConditions.Qb) = e := by
  let _ := e.toAlgebra
  have : Algebra.IsAlgebraic F CharactersWithLocalConditions.Qb := .tower_top (K := ℚ) F
  exact ⟨(IsAlgClosed.lift : CharactersWithLocalConditions.Qb →ₐ[F] PadicAlgCl ℓ), RingHom.ext (IsAlgClosed.lift : CharactersWithLocalConditions.Qb →ₐ[F] PadicAlgCl ℓ).commutes⟩

variable [Borrowed] [Inputs.EllipticCurves] [Correspondence] [Modularity]

theorem exists_uniform (seam : ReciprocityAllWeights.ExactInductionAndTransfers) (pos : 0 < r) (geometric : IsIrreducibleGeometric ρ) :
    ∃ (m w : ℕ) (ρ' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)),
      (∀ g, (ρ' (i.autCongr.symm g)).val = (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter _ ℓ g.toRingEquiv))⁻¹ ^ m • (ρ g).val) ∧
      ∀ (σ : PadicAlgCl ℓ ≃+* ℂ) (P : AutomorphicRepresentationsGL.Cusp F (Fin r)), Matches σ ρ P → ∃ (π : AutomorphicRepresentationsGL.Cusp F (Fin r)) (u : 0 < r ∧ π.Unitary),
        P = π.twAbs (((m : ℝ) - w / 2 : ℝ) : ℂ) ∧ (∀ v, ∀ a ∈ AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) π, a.2 = 0) ∧
        (∀ v : Automorphy.Place F, v.residueChar ≠ ℓ → MatchesAway σ.toRingHom ρ' w (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) π)) ∧
        (∀ v : Automorphy.Place F, v.residueChar = ℓ → MatchesAbove σ.toRingHom ρ' w (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) π)) ∧
        MatchesWeights σ.toRingHom ρ' w (⟨⟨r, π⟩, u⟩ : AutomorphicRepresentationsGL.UC F) := by
  obtain ⟨transfers, induction⟩ := ReciprocityAllWeights.transfers_and_induction_overEveryField seam
  have laws := CuspFormDescent.laws induction transfers.baseChange transfers.tensor
  obtain ⟨m, w, bad, ρ', twist, cont, deRham, arithmetic, irr⟩ := exists_isArithmetic_twist i geometric.1 pos geometric.2 geometric.3 geometric.4
  refine ⟨m, w, ρ', twist, fun σ P k => ?_⟩
  obtain ⟨⟨⟨n, π⟩, u⟩, h⟩ := CuspFormDescent.exists_isAttached σ laws arithmetic irr
  obtain rfl : n = r := by
    obtain ⟨Z, hZ, sat⟩ := h
    obtain ⟨v, ⟨rank, -⟩, α, -, e⟩ := (hZ.eventually_unitary.and sat).exists
    rw [extendedTrace_one, map_natCast, Nat.cast_inj, ← e] at rank
    simpa [AutomorphicRepresentationsGL.ms] using rank.symm
  have hF := transfers.exact F
  refine ⟨π, u, (form_unique pos k (matches_of_isAttached i m u (fun g => by rw [zpow_natCast]; exact twist g) h)).trans
    (congrArg π.twAbs (by push_cast; rfl)), (hF.tempered h).1, fun v k => hF.matchesAway h cont k, fun v k => hF.matchesAbove h cont deRham k,
    EveryField.matchesWeights transfers h cont deRham⟩

include i in
theorem exists_profile (seam : ReciprocityAllWeights.ExactInductionAndTransfers) (descend : HodgeTateWeightsDescend) (pos : 0 < r) (geometric : IsIrreducibleGeometric ρ)
    {σ₀ : PadicAlgCl ℓ ≃+* ℂ} {P₀ : AutomorphicRepresentationsGL.Cusp F (Fin r)} (k₀ : Matches σ₀ ρ P₀) :
    ∃ (m w : ℕ) (V : ∀ v, WeilDeligneTheory.WeilDeligneRep₂ F (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r) (H : (F →+* PadicAlgCl ℓ) → Multiset ℤ),
      (∀ e e', (∀ x ∈ realOrCMPart F, e' x = e x) → H e' = H e) ∧
      ∀ (σ : PadicAlgCl ℓ ≃+* ℂ) (P : AutomorphicRepresentationsGL.Cusp F (Fin r)), Matches σ ρ P →
        (∀ v, SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf (WeilDeligneTheory.ptV F v)) m ((V v).map σ.toRingHom).par = AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) P) ∧
        (∀ v, ∀ a ∈ AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) P, a.2 = (m : ℝ) - w / 2) ∧
        ∀ e : F →+* PadicAlgCl ℓ, P.parameterAtEmbedding (σ.toRingHom.comp e) = (H e).map fun a => ((w - 2 * a : ℤ), (((m : ℝ) - w / 2 : ℝ) : ℂ)) := by
  obtain ⟨m, w, ρ', twist, all⟩ := exists_uniform i seam pos geometric
  obtain ⟨H, descent, weights⟩ := exists_weights i descend pos geometric twist
  have each (v : Automorphy.Place F) : ∃ V : WeilDeligneTheory.WeilDeligneRep₂ F (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r,
      (v.residueChar ≠ ℓ → WeilDeligneTheory.IsAttachedWeilDeligne F (WeilDeligneTheory.ptV F v).P (matrixOf ρ') V) ∧ (v.residueChar = ℓ → IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf ρ') V) := by
    obtain ⟨π, -, -, -, away, above, -⟩ := all σ₀ P₀ k₀
    by_cases e : v.residueChar = ℓ
    · exact (above v e).1.imp fun V h => ⟨fun k => absurd e k, fun _ => h⟩
    · exact (away v e).1.imp fun V h => ⟨fun _ => h, fun k => absurd k e⟩
  choose V off on using each
  refine ⟨m, w, V, H, descent, fun σ P k => ?_⟩
  obtain ⟨π, u, rfl, tempered, away, above, infinite⟩ := all σ P k
  have shift (v) := (LocalCoefficients.Det.parOps Correspondence.supercuspidal r (WeilDeligneTheory.ptV F v) π).2.2.1 ((m : ℝ) - w / 2)
  refine ⟨fun v => ?_, fun v a mem => ?_, fun e => ?_⟩
  · have par : IsParameterOf σ.toRingHom w (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) π) (V v) := by
      by_cases e : v.residueChar = ℓ
      exacts [(above v e).2 _ (on v e), (away v e).2 _ (off v e)]
    refine .trans ?_ (shift v).symm
    refine .trans ?_ (congrArg _ par)
    refine .trans ?_ (SymmetricPowerDeduction.Loc.shift_shift ..).symm
    exact congrArg (SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf (WeilDeligneTheory.ptV F v)) · _) (by ring)
  · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le (shift v).le mem)
    exact (congrArg (· + _) (tempered v b hb)).trans (zero_add _)
  · obtain ⟨e, rfl⟩ := exists_lift e
    obtain ⟨h, tate, eq⟩ := infinite e
    rw [archimedeanParameter_twist_abs, ← weights e h tate]
    refine (congrArg _ eq).trans ?_
    simp only [Multiset.map_map, Function.comp_def, zero_add]

end ReciprocityAllWeights.GaloisConjugates
