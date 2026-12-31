import Gln.Reciprocity.AllWeights.AutomorphicForms.GaloisConjugates.ComplexAutomorphisms
import Gln.Reciprocity.AllWeights.AutomorphicForms.GaloisConjugates.UnramifiedParameters
import Gln.Reciprocity.AllWeights.AutomorphicForms.GaloisConjugates.UniformWeilDeligne

open Filter Polynomial IsDedekindDomain
open NumberField hiding Place

namespace ReciprocityAllWeights.GaloisConjugates

open ReciprocityAllWeights.GaloisAwayFromEll FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.Parameters

theorem extension : Extension := fun _ _ _ f g => Complex.exists_ringEquiv_apply_eq f g

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ}
  {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P P' : AutomorphicRepresentationsGL.Cusp F (Fin r)} {γ : ℂ ≃+* ℂ}

theorem roots_trans (f : (PadicAlgCl ℓ)[X]) : (f.map (σ.trans γ).toRingHom).roots = (f.map σ.toRingHom).roots.map γ := by
  rw [← roots_map, Polynomial.map_map]; rfl

theorem isConjugate_iff (h : Matches σ ρ P) : IsConjugate γ P P' ↔ Matches (σ.trans γ) ρ P' := by
  refine eventually_congr ?_
  filter_upwards [h, eventually_exists_frobenius (F := F) (AlgebraicClosure F)] with v ⟨α, a, e⟩ ⟨g, 𝔓, max, lies, acts⟩
  refine ⟨fun ⟨β, α', b, a', k⟩ => ⟨α', a', fun 𝔔 max lies g acts => ?_⟩, fun ⟨α', a', k⟩ => ⟨α, α', a, a', ?_⟩⟩
  · rw [roots_trans, e 𝔔 max lies g acts, k, RankinSelbergTheory.GammaVerticalStrips.ms_eq_of_heckeM a b]
  · rw [← k 𝔓 max lies g acts, roots_trans, e 𝔓 max lies g acts]

theorem exists_polynomials (geometric : IsIrreducibleGeometric ρ) (h : Matches σ ρ P) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (ι : E →+* ℂ) (m : ℕ), ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∃ (α : Fin r → ℂ) (f : E[X]),
      AutomorphicRepresentationsGL.HeckeM (P.loc v) α ∧ f.Monic ∧ (∀ n, _root_.IsIntegral ℤ (f.coeff n)) ∧
      (f.map ι).roots = (AutomorphicRepresentationsGL.ms α).map ((Ideal.absNorm v.asIdeal : ℂ) ^ m * ·) := by
  obtain ⟨E, _, _, j, m, -, S, Q, poly, integral, -⟩ := geometricRepresentationsAreArithmetic F ℓ r ρ geometric.1 geometric.2 geometric.3 geometric.4
  refine ⟨E, _, ‹_›, σ.toRingHom.comp j, m, ?_⟩
  filter_upwards [h, eventually_exists_frobenius (F := F) (AlgebraicClosure F), S.eventually_cofinite_notMem] with v ⟨α, a, e⟩ ⟨g, 𝔓, max, lies, acts⟩ good
  have eq := poly v good 𝔓 max lies g acts
  refine ⟨α, Q v, a, Polynomial.monic_of_injective j.injective (eq ▸ Matrix.charpoly_monic _), integral v good, ?_⟩
  rw [← Polynomial.map_map, ← eq, roots_charpoly_smul _ _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot))),
    e 𝔓 max lies g acts, map_pow, map_natCast]

variable [Borrowed] [Inputs.EllipticCurves] [Correspondence] [Modularity]

theorem isArithmeticForm (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (seam : ReciprocityAllWeights.ExactInductionAndTransfers) (descend : HodgeTateWeightsDescend) (pos : 0 < r)
    (geometric : IsIrreducibleGeometric ρ) (h : Matches σ ρ P) : IsArithmeticForm P := by
  obtain ⟨m, w, V, H, descent, all⟩ := exists_profile i seam descend pos geometric h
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
    obtain ⟨P', -, k, -⟩ := exists_form i seam (σ.trans γ) pos geometric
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
  · obtain ⟨P', algebraic, k, -⟩ := exists_form i seam (σ.trans γ) pos geometric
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

theorem fromReciprocity_of : FromReciprocity := fun seam reciprocity descend F _ r P pos algebraic => by
  have : IsAlgClosure F CharactersWithLocalConditions.Qb := ⟨inferInstance, .tower_top (K := ℚ) F⟩
  have i := IsAlgClosure.equiv F CharactersWithLocalConditions.Qb (AlgebraicClosure F)
  obtain ⟨σ, -⟩ := Completion.exists_equiv_comp (ℓ := 2) (algebraMap ℚ _) (algebraMap ℚ ℂ)
  obtain ⟨ρ, geometric, h⟩ := (reciprocity.2 F i 2 σ r pos).galois P algebraic
  exact isArithmeticForm i seam descend pos geometric h

end ReciprocityAllWeights.GaloisConjugates
