import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.Main
import Gln.Reciprocity.AllWeights.AutomorphicForms.GaloisConjugates.Main

open Filter
open NumberField hiding Place

namespace ReciprocityAllWeights.AdmissibleFields₃

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F)
  {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}

section

open Matrix ReciprocityAllWeights.GaloisAwayFromEll ReciprocityAllWeights.GaloisConjugates FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Automorphy.Parameters FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler

variable [Borrowed] [Inputs.EllipticCurves] [Correspondence] [Modularity]

theorem At.exists_uniform (here : At F) (pos : 0 < r) (geometric : IsIrreducibleGeometric ρ) :
    ∃ (m w : ℕ) (ρ' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)),
      (∀ g, (ρ' (i.autCongr.symm g)).val = (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter _ ℓ g.toRingEquiv))⁻¹ ^ m • (ρ g).val) ∧
      ∀ (σ : PadicAlgCl ℓ ≃+* ℂ) (P : AutomorphicRepresentationsGL.Cusp F (Fin r)), Matches σ ρ P → ∃ (π : AutomorphicRepresentationsGL.Cusp F (Fin r)) (u : 0 < r ∧ π.Unitary),
        P = π.twAbs (((m : ℝ) - w / 2 : ℝ) : ℂ) ∧ (∀ v, ∀ a ∈ AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) π, a.2 = 0) ∧
        (∀ v : Automorphy.Place F, v.residueChar ≠ ℓ → MatchesAway σ.toRingHom ρ' w (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) π)) ∧
        (∀ v : Automorphy.Place F, v.residueChar = ℓ → MatchesAbove σ.toRingHom ρ' w (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) π)) ∧
        MatchesWeights σ.toRingHom ρ' w (⟨⟨r, π⟩, u⟩ : AutomorphicRepresentationsGL.UC F) := by
  obtain ⟨m, w, bad, ρ', twist, cont, deRham, arithmetic, irr⟩ := exists_isArithmetic_twist i geometric.1 pos geometric.2 geometric.3 geometric.4
  refine ⟨m, w, ρ', twist, fun σ P k => ?_⟩
  obtain ⟨⟨⟨n, π⟩, u⟩, h⟩ := here.exists_isAttached σ arithmetic irr
  obtain rfl : n = r := by
    obtain ⟨Z, hZ, sat⟩ := h
    obtain ⟨v, ⟨rank, -⟩, α, -, e⟩ := (hZ.eventually_unitary.and sat).exists
    rw [extendedTrace_one, map_natCast, Nat.cast_inj, ← e] at rank
    simpa [AutomorphicRepresentationsGL.ms] using rank.symm
  have hF := here.exact
  refine ⟨π, u, (form_unique pos k (matches_of_isAttached i m u (fun g => by rw [zpow_natCast]; exact twist g) h)).trans
    (congrArg π.twAbs (by push_cast; rfl)), (hF.tempered h).1, fun v k => hF.matchesAway h cont k, fun v k => hF.matchesAbove h cont deRham k,
    here.weights h cont deRham⟩

include i in
theorem At.exists_profile (here : At F) (descend : HodgeTateWeightsDescend) (pos : 0 < r) (geometric : IsIrreducibleGeometric ρ)
    {σ₀ : PadicAlgCl ℓ ≃+* ℂ} {P₀ : AutomorphicRepresentationsGL.Cusp F (Fin r)} (k₀ : Matches σ₀ ρ P₀) :
    ∃ (m w : ℕ) (V : ∀ v, WeilDeligneTheory.WeilDeligneRep₂ F (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r) (H : (F →+* PadicAlgCl ℓ) → Multiset ℤ),
      (∀ e e', (∀ x ∈ realOrCMPart F, e' x = e x) → H e' = H e) ∧
      ∀ (σ : PadicAlgCl ℓ ≃+* ℂ) (P : AutomorphicRepresentationsGL.Cusp F (Fin r)), Matches σ ρ P →
        (∀ v, SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf (WeilDeligneTheory.ptV F v)) m ((V v).map σ.toRingHom).par = AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) P) ∧
        (∀ v, ∀ a ∈ AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) P, a.2 = (m : ℝ) - w / 2) ∧
        ∀ e : F →+* PadicAlgCl ℓ, P.parameterAtEmbedding (σ.toRingHom.comp e) = (H e).map fun a => ((w - 2 * a : ℤ), (((m : ℝ) - w / 2 : ℝ) : ℂ)) := by
  obtain ⟨m, w, ρ', twist, all⟩ := here.exists_uniform i pos geometric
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

end

end ReciprocityAllWeights.AdmissibleFields₃

open Polynomial IsDedekindDomain

namespace ReciprocityAllWeights.AdmissibleFields₃

open ReciprocityAllWeights.GaloisAwayFromEll ReciprocityAllWeights.GaloisConjugates FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.Parameters

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) {σ : PadicAlgCl ℓ ≃+* ℂ}
  {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P : AutomorphicRepresentationsGL.Cusp F (Fin r)}
  [Borrowed] [Inputs.EllipticCurves] [Correspondence] [Modularity]

include i in
theorem At.isArithmeticForm (here : At F) (descend : HodgeTateWeightsDescend) (pos : 0 < r)
    (geometric : IsIrreducibleGeometric ρ) (h : Matches σ ρ P) : IsArithmeticForm P := by
  obtain ⟨m, w, V, H, descent, all⟩ := here.exists_profile i descend pos geometric h
  obtain ⟨finite, -, infinite⟩ := all σ P h
  have back (e : F →+* ℂ) : e = σ.toRingHom.comp (σ.symm.toRingHom.comp e) := RingHom.ext fun x => (σ.apply_symm_apply _).symm
  have unramified (γ : ℂ ≃+* ℂ) (P') (k : Matches (σ.trans γ) ρ P') (v α) (a : AutomorphicRepresentationsGL.HeckeM (P.loc v) α) :
      ∃ α', AutomorphicRepresentationsGL.HeckeM (P'.loc v) α' ∧ AutomorphicRepresentationsGL.ms α' = (AutomorphicRepresentationsGL.ms α).map γ := by
    have finite' : SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf (WeilDeligneTheory.ptV F v)) m (((V v).map σ.toRingHom).map γ.toRingHom).par = _ := (all _ P' k).1 v
    obtain ⟨b, c⟩ := unr_shift_map (x := WeilDeligneTheory.ptV F v) γ m ((V v).map σ.toRingHom) ((congrArg SymmetricPowerDeduction.Loc.Unr (finite v)).mpr (unr_of_hecke a).1)
    obtain ⟨α', a'⟩ := hecke_of_unr ((congrArg SymmetricPowerDeduction.Loc.Unr finite').mp b)
    exact ⟨α', a', (unr_of_hecke a').2.symm.trans ((congrArg SymmetricPowerDeduction.Loc.sat finite'.symm).trans (c.trans
      (congrArg (Multiset.map γ) ((congrArg SymmetricPowerDeduction.Loc.sat (finite v)).trans (unr_of_hecke a).2))))⟩
  have pure (v α) (a : AutomorphicRepresentationsGL.HeckeM (P.loc v) α) : ∀ z ∈ AutomorphicRepresentationsGL.ms α, ∀ γ : ℂ ≃+* ℂ,
      ‖γ z‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (((w - 2 * m : ℤ) : ℝ) / 2) := fun z hz γ => by
    obtain ⟨P', -, k, -⟩ := here.exists_form i (σ.trans γ) pos geometric
    obtain ⟨α', a', e⟩ := unramified γ P' k v α a
    have q : (WeilDeligneTheory.ptV F v).q = Ideal.absNorm v.asIdeal := (WeilDeligneTheory.weil.phi (WeilDeligneTheory.ptV F v)).2.2.2
    rw [norm_of_mem_sat (unr_of_hecke a').1 ((all _ P' k).2.1 v) _ (Multiset.mem_of_le ((unr_of_hecke a').2.trans e).ge (Multiset.mem_map_of_mem _ hz)), q]
    congr 1
    push_cast
    ring
  have stabiliser (γ : ℂ ≃+* ℂ) : IsConjugate γ P P ↔ ∀ x ∈ heckeField P, γ x = x := by
    refine ⟨fun k => fixes_adjoin γ ?_, fun k => Eventually.mono h fun v ⟨α, a, _⟩ => ⟨α, α, a, a, (map_eq_self_iff γ _).2 fun n =>
      k _ (IntermediateField.subset_adjoin _ _ ⟨v, α, n, a, rfl⟩)⟩⟩
    rintro _ ⟨v, α, n, a, rfl⟩
    obtain ⟨α', a', e⟩ := unramified γ P ((isConjugate_iff h).1 k) v α a
    exact (map_eq_self_iff γ _).1 ((RankinSelbergTheory.GammaVerticalStrips.ms_eq_of_heckeM a a').trans e) n
  obtain ⟨E, _, _, ι, m', poly⟩ := exists_polynomials geometric h
  have finiteField : FiniteDimensional ℚ (heckeField P) := finite_of_fixed ι extension fun γ fix => (stabiliser γ).1 <|
    poly.mono fun v ⟨α, f, a, _, _, e⟩ => ⟨α, α, a, a, eq_map_of_roots fix (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot) e⟩
  refine ⟨fun γ => ?_, finiteField, realOrCM extension _ (IntermediateField.adjoin_le_iff.2 ?_), stabiliser, ⟨w - 2 * m, fun e x hx => ?_, pure⟩,
    ⟨m', poly.mono fun v ⟨α, f, a, monic, integral, e⟩ => ⟨α, a, fun z hz =>
      isIntegral_of_mem_roots ι monic integral (Multiset.mem_of_le e.ge (Multiset.mem_map_of_mem _ hz))⟩⟩, fun e e' k => ?_⟩
  · obtain ⟨P', algebraic, k, -⟩ := here.exists_form i (σ.trans γ) pos geometric
    refine ⟨P', (isConjugate_iff h).2 k, ⟨algebraic, unramified γ P' k, ⟨m, fun v => ⟨_, finite v, (all _ P' k).1 v⟩⟩, fun e => ?_⟩,
      fun P₁ k₁ => form_unique pos ((isConjugate_iff h).1 k₁) k⟩
    exact (congrArg (fun e => P'.parameterAtEmbedding (γ.toRingHom.comp e)) (back e)).trans
      (((all _ P' k).2.2 _).trans ((infinite _).symm.trans (congrArg P.parameterAtEmbedding (back e).symm)))
  · rintro _ ⟨v, α, n, a, rfl⟩
    exact esymm_mem (fun z hz => mem_central (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)) (pure v α a z hz)) n
  · obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le ((congrArg P.parameterAtEmbedding (back e)).trans (infinite _)).le hx)
    push_cast
    ring
  · exact ((congrArg P.parameterAtEmbedding (back e')).trans (infinite _)).trans ((congrArg (Multiset.map _)
      (descent (σ.symm.toRingHom.comp e) (σ.symm.toRingHom.comp e') fun x hx => congrArg σ.symm (k x hx))).trans
      ((congrArg P.parameterAtEmbedding (back e)).trans (infinite _)).symm)

theorem At.arithmetic (here : At F) (existence : AlgebraicFormsHaveRepresentations F) (deRham : ArithmeticRepresentationsAreDeRham)
    (descend : HodgeTateWeightsDescend) (pos : 0 < r) (algebraic : IsLAlgebraic P) : IsArithmeticForm P := by
  have : IsAlgClosure F CharactersWithLocalConditions.Qb := ⟨inferInstance, .tower_top (K := ℚ) F⟩
  have i := IsAlgClosure.equiv F CharactersWithLocalConditions.Qb (AlgebraicClosure F)
  obtain ⟨σ, -⟩ := Completion.exists_equiv_comp (ℓ := 2) (algebraMap ℚ _) (algebraMap ℚ ℂ)
  obtain ⟨ρ, geometric, h⟩ := (here.reciprocity i existence deRham σ pos).galois P algebraic
  exact here.isArithmeticForm i descend pos geometric h

end ReciprocityAllWeights.AdmissibleFields₃
