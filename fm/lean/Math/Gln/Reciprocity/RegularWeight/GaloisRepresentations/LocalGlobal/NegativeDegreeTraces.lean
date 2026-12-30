import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.TotallyReal
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.DeterminantNormalisations
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilGroupEmbedding
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SatakeFrobeniusTraces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.PatchingRepresentations
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraRepresentations.CharactersMatchingElements
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace RegularReciprocity.RestrictedParameterSupport
open AutomorphyLifting.TrivialMonodromyCompatibility.WeilGroupTraceCharacter

def weilGroupComplexHom {l m : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (x : Pt) (r : Rep m (Ol l)) (hr : AutomorphicRepresentationsGL.IsRepQ x.D (gen r)) :
    x.W →* Mat m ℂ where
  toFun w := ((gen r w).val).map ι.toRingHom
  map_one' := by
    have : gen r 1 = 1 := by
      have h := hr.1 1 (one_mem _) 1 (one_mem _)
      simpa using h.symm
    simp [this]
  map_mul' a b := by
    have ha := (weil.le x).2 a.2
    have hb := (weil.le x).2 b.2
    simp [hr.1 a ha b hb, Matrix.map_mul]

theorem of_neg {l m : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (x : Pt) (r : Rep m (Ol l)) (φ : Par x)
    (hrep : IsRep (Gal x.k) r) (hd : SymmetricPowerDeduction.Loc.parameterDim φ = m)
    (h : ∀ g ∈ x.W, deg x.k x.P g < 0 → ι (gen r g).val.trace = chP x φ g) :
    ∀ g ∈ x.W, ι (gen r g).val.trace = chP x φ g := by
  have := x.fd; have := x.max
  have hr : AutomorphicRepresentationsGL.IsRepQ x.D (gen r) := (AutomorphicRepresentationsGL.Wf.isRep_genericFibre_of_isRep hrep).mono inf_le_right
  obtain ⟨V, hV⟩ := LocalCoefficients.Det.ex_wd (n := m) φ hd
  have key := tr_all (weilGroupComplexHom ι x r hr) V.ρ (fun w hw => by
    have e := h w w.2 hw
    have c := congrFun (WeilDeligneTheory.P.character_par V) (w : G)
    rw [hV, ch, subgroupExtendByZero_coe] at c
    show (((gen r w).val).map ι.toRingHom).trace = _
    rw [tr_map, ← c]; exact e)
  intro g hg
  have c := congrFun (WeilDeligneTheory.P.character_par V) g
  rw [hV, ch, subgroupExtendByZero_of_mem₂ _ hg] at c
  have k := key ⟨g, hg⟩
  rw [c, ← k]
  show _ = ((((gen r g).val).map ι.toRingHom)).trace
  rw [tr_map]; rfl

end RegularReciprocity.RestrictedParameterSupport
end
end
section
open scoped NumberField Classical Polynomial
open NumberField Polynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
noncomputable section
namespace RegularReciprocity.RestrictedParameterSupport

def NegDeg : Prop := ∀ (l m : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l)) (P : Ideal Zb)
  (hP : P.IsMaximal), 0 < m → RegularReciprocity.Nice π.k → π.π.IsRegularAlgebraic → AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π l ι r → (l : Zb) ∉ P →
  ∀ g ∈ (π.pt P hP).W, deg π.k P g < 0 → ι (gen r g).val.trace = chP (π.pt P hP) (π.normalizedTwistParameter P hP) g

def FrobeniusFieldBaseChangeMembers (l m : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l)) (P : Ideal Zb) (hP : P.IsMaximal)
    (g : G) : Prop :=
  ∃ (K : Fld) (_ : NumberField K) (_ : IsCMField K) (E₀ : Fld) (w : Pl K) (v : UnitarySimilitudeShimura.Over K w) (I : Type) (_ : Fintype I)
    (N : I → ℕ) (Q : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (N i))) (wt : ∀ i, (K →+* ℂ) → Fin (N i) → ℤ) (S : I → Finset (Pl K))
    (σ : ∀ i, Rep (N i) (Ol l)) (α : ∀ i, Fin (N i) → ℂ),
    IsFrob K v.P g⁻¹ ∧ w ∉ UnitaryTraceFormula.ovP K l ∧ UnitarySimilitudeShimura.SplitE E₀ w ∧ UnitarySimilitudeShimura.Base K E₀ ∧
    (∀ i, 0 < N i ∧ UnitaryTraceFormula.IsLargeCMField K (2 * N i) ∧ (∀ u ∈ S i, cP u ≠ u ∧ cP u ∈ S i) ∧ UnitaryTraceFormula.ovP K l ⊆ S i ∧ (Q i).Wt (wt i) ∧
      (∀ u ∉ S i, ((Q i).loc u).Sph) ∧ IsRep (Gal K) (σ i) ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen (σ i)) ∧
      (∀ᶠ u in Filter.cofinite, ∀ v' : UnitarySimilitudeShimura.Over K u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v'.P (σ i) (UnitaryTraceFormula.NormalizedHeckePolynomial (N i) u (AutomorphicTensorProduct.sat ((Q i).loc u)))) ∧
      NonPolarizableAndCovers.HasIwahoriEigenvector ((Q i).loc w) (α i) ∧ AutomorphicRepresentationsGL.Fixes ((Q i).loc (cP w)) (AutomorphicRepresentationsGL.Iw (cP w) (N i))) ∧
    (gen r g).val.charpoly = ∏ i, (gen (σ i) g).val.charpoly ∧
    chP (π.pt P hP) (π.normalizedTwistParameter P hP) g =
      ∑ i, ((Finset.univ.val.map (α i)).map fun a => (SymplecticTransfer.qv w : ℂ) ^ (((N i : ℂ) - 1) / 2) * a).sum

def MemNeg : Prop := ∀ (l m : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l)) (P : Ideal Zb)
  (hP : P.IsMaximal), 0 < m → RegularReciprocity.Nice π.k → π.π.IsRegularAlgebraic → AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π l ι r → (l : Zb) ∉ P →
  ∀ g ∈ (π.pt P hP).W, deg π.k P g < 0 → FrobeniusFieldBaseChangeMembers l m ι π r P hP g

theorem trace_eq_sum_of_charpoly_eq_prod {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s : Multiset ℂ) (h : A.charpoly = (s.map (X - C ·)).prod) :
    A.trace = s.sum := by
  rw [Matrix.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _), h, roots_multiset_prod_X_sub_C]

theorem hp_eq {K : Fld} [NumberField K] [IsCMField K] (N : ℕ) (w : Pl K) (s : Multiset ℂ) :
    UnitaryTraceFormula.NormalizedHeckePolynomial N w s = ((s.map fun a => (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * a).map (X - C ·)).prod := by
  rw [UnitaryTraceFormula.NormalizedHeckePolynomial, Multiset.map_map]; rfl

theorem negDeg_of (iw : RegularReciprocity.LocalGlobal₂.IwahoriLocalGlobalSemisimple) (mn : MemNeg) : NegDeg := by
  intro l m _ ι π r P hP hm hn hra a hl g hg hd
  obtain ⟨K, _, _, E₀, w, v, I, _, N, Q, wt, S, σ, α, hF, hw, hsp, hb, hi, hcp, hch⟩ :=
    mn l m ι π r P hP hm hn hra a hl g hg hd
  set s : I → Multiset ℂ := fun i => (Finset.univ.val.map (α i)).map fun a => (SymplecticTransfer.qv w : ℂ) ^ (((N i : ℂ) - 1) / 2) * a
  have key : ∀ i, ((gen (σ i) g).val.charpoly).map ι.toRingHom = ((s i).map (X - C ·)).prod := fun i => by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hi i
    have e := (iw K l ι E₀ (N i) (Q i) (wt i) (S i) (σ i) h0 hb h1 h2 h3 h4 h5 h6 h7 h8 w v (α i) hw hsp h9 h10).1 g⁻¹ hF
    rw [inv_inv] at e
    rw [e, hp_eq]
  have cp : ((gen r g).val.map ι.toRingHom).charpoly = ((Finset.univ.val.bind s).map (X - C ·)).prod := by
    rw [Matrix.charpoly_map, hcp, Polynomial.map_prod, Multiset.map_bind, Multiset.prod_bind, Finset.prod_eq_multiset_prod]
    congr 1
    exact Multiset.map_congr rfl fun i _ => key i
  have tr := trace_eq_sum_of_charpoly_eq_prod _ _ cp
  rw [AutomorphyLifting.TrivialMonodromyCompatibility.WeilGroupTraceCharacter.tr_map, Multiset.sum_bind] at tr
  show ι.toRingHom _ = _
  rw [tr, hch, Finset.sum_eq_multiset_sum]

end RegularReciprocity.RestrictedParameterSupport
end
end
section
open scoped NumberField Classical Polynomial
open NumberField Polynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
noncomputable section
namespace RegularReciprocity.RestrictedParameterSupport

abbrev ptK (K : Fld) [NumberField K] (P : Ideal Zb) (hP : P.IsMaximal) : Pt := ptP K inferInstance P hP
abbrev plK (K : Fld) [NumberField K] (P : Ideal Zb) (hP : P.IsMaximal) : Pl K := (ptK K P hP).v

def IwahoriSphericalCharacter : Prop := ∀ (K : Fld) [NumberField K] [IsCMField K] (P : Ideal Zb) (hP : P.IsMaximal) (N : ℕ)
  (Q : AutomorphicRepresentationsGL.Cusp K (Fin N)) (α : Fin N → ℂ) (g : G), 0 < N → IsFrob K P g⁻¹ → NonPolarizableAndCovers.HasIwahoriEigenvector (Q.loc (plK K P hP)) α →
  chP (ptK K P hP) (SymmetricPowerDeduction.Loc.shift ((1 - (N : ℝ)) / 2) (AutomorphicRepresentationsGL.Cusp.par (ptK K P hP) Q)) g =
    ((Finset.univ.val.map α).map fun a => (SymplecticTransfer.qv (plK K P hP) : ℂ) ^ (((N : ℂ) - 1) / 2) * a).sum

def FrobeniusFieldExactBaseChange (l m : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l)) (P : Ideal Zb) (hP : P.IsMaximal)
    (g : G) : Prop :=
  ∃ (K : Fld) (_ : NumberField K) (_ : IsCMField K) (E₀ : Fld) (v : UnitarySimilitudeShimura.Over K (plK K P hP)) (I : Type)
    (_ : Fintype I) (N : I → ℕ) (Q : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (N i))) (wt : ∀ i, (K →+* ℂ) → Fin (N i) → ℤ)
    (S : I → Finset (Pl K)) (σ : ∀ i, Rep (N i) (Ol l)) (α : ∀ i, Fin (N i) → ℂ),
    π.k ≤ K ∧ v.P = P ∧ IsFrob K P g⁻¹ ∧ (plK K P hP) ∉ UnitaryTraceFormula.ovP K l ∧ UnitarySimilitudeShimura.SplitE E₀ (plK K P hP) ∧ UnitarySimilitudeShimura.Base K E₀ ∧
    (∀ i, 0 < N i ∧ UnitaryTraceFormula.IsLargeCMField K (2 * N i) ∧ (∀ u ∈ S i, cP u ≠ u ∧ cP u ∈ S i) ∧ UnitaryTraceFormula.ovP K l ⊆ S i ∧ (Q i).Wt (wt i) ∧
      (∀ u ∉ S i, ((Q i).loc u).Sph) ∧ IsRep (Gal K) (σ i) ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen (σ i)) ∧
      (∀ᶠ u in Filter.cofinite, ∀ v' : UnitarySimilitudeShimura.Over K u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v'.P (σ i) (UnitaryTraceFormula.NormalizedHeckePolynomial (N i) u (AutomorphicTensorProduct.sat ((Q i).loc u)))) ∧
      NonPolarizableAndCovers.HasIwahoriEigenvector ((Q i).loc (plK K P hP)) (α i) ∧
      AutomorphicRepresentationsGL.Fixes ((Q i).loc (cP (plK K P hP))) (AutomorphicRepresentationsGL.Iw (cP (plK K P hP)) (N i))) ∧
    (gen r g).val.charpoly = ∏ i, (gen (σ i) g).val.charpoly ∧
    ∑ i, SymmetricPowerDeduction.Loc.shift ((1 - (N i : ℝ)) / 2) (AutomorphicRepresentationsGL.Cusp.par (ptK K P hP) (Q i)) =
      AutomorphicRepresentationsGL.resP (π.pt P hP) (ptK K P hP) 1 (π.normalizedTwistParameter P hP)

def Mem2Neg : Prop := ∀ (l m : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l)) (P : Ideal Zb)
  (hP : P.IsMaximal), 0 < m → RegularReciprocity.Nice π.k → π.π.IsRegularAlgebraic → AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π l ι r → (l : Zb) ∉ P →
  ∀ g ∈ (π.pt P hP).W, deg π.k P g < 0 → FrobeniusFieldExactBaseChange l m ι π r P hP g

theorem memNeg_of (m2 : Mem2Neg) (ci : IwahoriSphericalCharacter) : MemNeg := by
  intro l m _ ι π r P hP hm hn hra a hl g hg hd
  obtain ⟨K, nK, cK, E₀, v, I, fI, N, Q, wt, S, σ, α, hkK, hvP, hF, hw, hsp, hb, hi, hcp, hsum⟩ :=
    m2 l m ι π r P hP hm hn hra a hl g hg hd
  have hgy : g ∈ (ptK K P hP).W := by
    have h1 : g⁻¹ ∈ (ptK K P hP).W := Subgroup.subset_closure hF
    simpa using inv_mem h1
  have ov : WeilDeligneTheory.Ov (π.pt P hP) (ptK K P hP) 1 := ⟨hkK, one_mem _, by simp [ptP, AutomorphicRepresentationsGL.FC.pt]⟩
  refine ⟨K, nK, cK, E₀, (plK K P hP), v, I, fI, N, Q, wt, S, σ, α, (by rw [hvP]; exact hF), hw, hsp, hb, hi, hcp, ?_⟩
  rw [← RegularReciprocity.ComplexConjugationOnCM.chP_resP_one ov _ hgy, ← hsum, Finset.sum_eq_multiset_sum, ← Finset.sum_eq_multiset_sum]
  rw [RegularReciprocity.ComplexConjugationOnCM.chP_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => ci K P hP (N i) (Q i) (α i) g (hi i).1 hF (hi i).2.2.2.2.2.2.2.2.2.1

end RegularReciprocity.RestrictedParameterSupport
end
end
section
open scoped NumberField Classical Polynomial Pointwise
open NumberField Polynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
noncomputable section
namespace RegularReciprocity.RestrictedParameterSupport

def FrobeniusCMFieldExists : Prop := ∀ (l m : ℕ) [Fact l.Prime] (π : AutomorphicRepresentationsGL.FC m) (P : Ideal Zb) (hP : P.IsMaximal), 0 < m → RegularReciprocity.Nice π.k →
  (l : Zb) ∉ P → ∀ g ∈ (π.pt P hP).W, deg π.k P g < 0 →
  ∃ (K : Fld) (_ : NumberField K) (_ : IsCMField K) (E₀ : Fld) (hkK : π.k ≤ K), IsFrob K P g⁻¹ ∧ UnitarySimilitudeShimura.Base K E₀ ∧
    (∀ n, 0 < n → n ≤ m → UnitaryTraceFormula.IsLargeCMField K (2 * n)) ∧ UnitarySimilitudeShimura.SplitE E₀ (plK K P hP) ∧ plK K P hP ∉ UnitaryTraceFormula.ovP K l ∧
    (∀ u : Pl K, (u ∈ UnitaryTraceFormula.ovP K l ∨ ¬ (π.π.loc (AutomorphicTensorProduct.und hkK u)).Sph) → cP u ≠ u) ∧
    SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.resP (π.pt P hP) (ptK K P hP) 1 (π.normalizedTwistParameter P hP))) ∧
    ∀ c, St.IsComplexConjugationElement c → ∀ hc : (c • P).IsMaximal,
      SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.resP (π.pt (c • P) hc) (ptK K (c • P) hc) 1 (π.normalizedTwistParameter (c • P) hc)))

def BaseChangeMembersAndReps : Prop := RegularReciprocity.St.GaloisRepExistsAlmostEverywhere → ∀ (l m : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l))
  (P : Ideal Zb) (hP : P.IsMaximal) (K : Fld) [NumberField K] [IsCMField K] (E₀ : Fld) (hkK : π.k ≤ K) (g : G),
  0 < m → RegularReciprocity.Nice π.k → π.π.IsRegularAlgebraic → AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π l ι r → (l : Zb) ∉ P → IsFrob K P g⁻¹ → UnitarySimilitudeShimura.Base K E₀ →
  (∀ n, 0 < n → n ≤ m → UnitaryTraceFormula.IsLargeCMField K (2 * n)) → UnitarySimilitudeShimura.SplitE E₀ (plK K P hP) → plK K P hP ∉ UnitaryTraceFormula.ovP K l →
  (∀ u : Pl K, (u ∈ UnitaryTraceFormula.ovP K l ∨ ¬ (π.π.loc (AutomorphicTensorProduct.und hkK u)).Sph) → cP u ≠ u) →
  SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.resP (π.pt P hP) (ptK K P hP) 1 (π.normalizedTwistParameter P hP))) →
  (∀ c, St.IsComplexConjugationElement c → ∀ hc : (c • P).IsMaximal,
    SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.resP (π.pt (c • P) hc) (ptK K (c • P) hc) 1 (π.normalizedTwistParameter (c • P) hc)))) →
  ∃ (v : UnitarySimilitudeShimura.Over K (plK K P hP)) (I : Type) (_ : Fintype I) (N : I → ℕ) (Q : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (N i)))
    (wt : ∀ i, (K →+* ℂ) → Fin (N i) → ℤ) (S : I → Finset (Pl K)) (σ : ∀ i, Rep (N i) (Ol l)) (α : ∀ i, Fin (N i) → ℂ),
    v.P = P ∧
    (∀ i, 0 < N i ∧ UnitaryTraceFormula.IsLargeCMField K (2 * N i) ∧ (∀ u ∈ S i, cP u ≠ u ∧ cP u ∈ S i) ∧ UnitaryTraceFormula.ovP K l ⊆ S i ∧ (Q i).Wt (wt i) ∧
      (∀ u ∉ S i, ((Q i).loc u).Sph) ∧ IsRep (Gal K) (σ i) ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen (σ i)) ∧
      (∀ᶠ u in Filter.cofinite, ∀ v' : UnitarySimilitudeShimura.Over K u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v'.P (σ i) (UnitaryTraceFormula.NormalizedHeckePolynomial (N i) u (AutomorphicTensorProduct.sat ((Q i).loc u)))) ∧
      NonPolarizableAndCovers.HasIwahoriEigenvector ((Q i).loc (plK K P hP)) (α i) ∧
      AutomorphicRepresentationsGL.Fixes ((Q i).loc (cP (plK K P hP))) (AutomorphicRepresentationsGL.Iw (cP (plK K P hP)) (N i))) ∧
    (gen r g).val.charpoly = ∏ i, (gen (σ i) g).val.charpoly ∧
    ∑ i, SymmetricPowerDeduction.Loc.shift ((1 - (N i : ℝ)) / 2) (AutomorphicRepresentationsGL.Cusp.par (ptK K P hP) (Q i)) =
      AutomorphicRepresentationsGL.resP (π.pt P hP) (ptK K P hP) 1 (π.normalizedTwistParameter P hP)

theorem mem2Neg_of (h3 : RegularReciprocity.St.GaloisRepExistsAlmostEverywhere) (fl : FrobeniusCMFieldExists) (bl : BaseChangeMembersAndReps) : Mem2Neg := by
  intro l m _ ι π r P hP hm hn hra a hl g hg hd
  obtain ⟨K, nK, cK, E₀, hkK, hF, hB, hBs, hsp, hw, hc, hu1, hu2⟩ := fl l m π P hP hm hn hl g hg hd
  obtain ⟨v, I, fI, N, Q, wt, S, σ, α, hvP, hi, hcp, hsum⟩ :=
    bl h3 l m ι π r P hP K E₀ hkK g hm hn hra a hl hF hB hBs hsp hw hc hu1 hu2
  exact ⟨K, nK, cK, E₀, v, I, fI, N, Q, wt, S, σ, α, hkK, hvP, hF, hw, hsp, hB, hi, hcp, hsum⟩

end RegularReciprocity.RestrictedParameterSupport
end
end
section
open scoped NumberField Classical Polynomial Pointwise
open NumberField Polynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
noncomputable section
namespace RegularReciprocity.RestrictedParameterSupport

def BaseChangeIwahoriMembers : Prop := ∀ (l m : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l))
  (P : Ideal Zb) (hP : P.IsMaximal) (K : Fld) [NumberField K] [IsCMField K] (E₀ : Fld) (hkK : π.k ≤ K) (g : G),
  0 < m → RegularReciprocity.Nice π.k → π.π.IsRegularAlgebraic → AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π l ι r → (l : Zb) ∉ P → IsFrob K P g⁻¹ → UnitarySimilitudeShimura.Base K E₀ →
  (∀ n, 0 < n → n ≤ m → UnitaryTraceFormula.IsLargeCMField K (2 * n)) → UnitarySimilitudeShimura.SplitE E₀ (plK K P hP) → plK K P hP ∉ UnitaryTraceFormula.ovP K l →
  (∀ u : Pl K, (u ∈ UnitaryTraceFormula.ovP K l ∨ ¬ (π.π.loc (AutomorphicTensorProduct.und hkK u)).Sph) → cP u ≠ u) →
  SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.resP (π.pt P hP) (ptK K P hP) 1 (π.normalizedTwistParameter P hP))) →
  (∀ c, St.IsComplexConjugationElement c → ∀ hc : (c • P).IsMaximal,
    SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.resP (π.pt (c • P) hc) (ptK K (c • P) hc) 1 (π.normalizedTwistParameter (c • P) hc)))) →
  ∃ (v : UnitarySimilitudeShimura.Over K (plK K P hP)) (I : Type) (_ : Fintype I) (N : I → ℕ) (Q : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (N i)))
    (wt : ∀ i, (K →+* ℂ) → Fin (N i) → ℤ) (S : I → Finset (Pl K)) (α : ∀ i, Fin (N i) → ℂ),
    v.P = P ∧
    (∀ i, 0 < N i ∧ (Q i).IsRegularAlgebraic ∧ UnitaryTraceFormula.IsLargeCMField K (2 * N i) ∧ (∀ u ∈ S i, cP u ≠ u ∧ cP u ∈ S i) ∧ UnitaryTraceFormula.ovP K l ⊆ S i ∧
      (Q i).Wt (wt i) ∧ (∀ u ∉ S i, ((Q i).loc u).Sph) ∧ NonPolarizableAndCovers.HasIwahoriEigenvector ((Q i).loc (plK K P hP)) (α i) ∧
      AutomorphicRepresentationsGL.Fixes ((Q i).loc (cP (plK K P hP))) (AutomorphicRepresentationsGL.Iw (cP (plK K P hP)) (N i))) ∧
    (∀ᶠ u in Filter.cofinite, ∀ v' : UnitarySimilitudeShimura.Over K u,
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v'.P r (∏ i, UnitaryTraceFormula.NormalizedHeckePolynomial (N i) u (AutomorphicTensorProduct.sat ((Q i).loc u)))) ∧
    ∑ i, SymmetricPowerDeduction.Loc.shift ((1 - (N i : ℝ)) / 2) (AutomorphicRepresentationsGL.Cusp.par (ptK K P hP) (Q i)) =
      AutomorphicRepresentationsGL.resP (π.pt P hP) (ptK K P hP) 1 (π.normalizedTwistParameter P hP)

def BaseChangeGaloisDecomposition : Prop := RegularReciprocity.St.GaloisRepExistsAlmostEverywhere → ∀ (K : Fld) [NumberField K] [IsCMField K] (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ)
  (m : ℕ) (r : Rep m (Ol l)) (I : Type) [Fintype I] (N : I → ℕ) (Q : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (N i)))
  (wt : ∀ i, (K →+* ℂ) → Fin (N i) → ℤ), IsRep (Gal K) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) →
  (∀ i, 0 < N i ∧ (Q i).IsRegularAlgebraic ∧ (Q i).Wt (wt i)) →
  (∀ᶠ u in Filter.cofinite, ∀ v' : UnitarySimilitudeShimura.Over K u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v'.P r (∏ i, UnitaryTraceFormula.NormalizedHeckePolynomial (N i) u (AutomorphicTensorProduct.sat ((Q i).loc u)))) →
  ∃ σ : ∀ i, Rep (N i) (Ol l),
    (∀ i, IsRep (Gal K) (σ i) ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen (σ i)) ∧
      ∀ᶠ u in Filter.cofinite, ∀ v' : UnitarySimilitudeShimura.Over K u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v'.P (σ i) (UnitaryTraceFormula.NormalizedHeckePolynomial (N i) u (AutomorphicTensorProduct.sat ((Q i).loc u)))) ∧
    ∀ g ∈ Gal K, (gen r g).val.charpoly = ∏ i, (gen (σ i) g).val.charpoly

theorem bcStep_of (cl : AutomorphicRepresentationsGL.T.Cliff) (ba : BaseChangeIwahoriMembers) (bg : BaseChangeGaloisDecomposition) : BaseChangeMembersAndReps := by
  intro h3 l m _ ι π r P hP K _ _ E₀ hkK g hm hn hra a hl hF hB hBs hsp hw hc hu1 hu2
  obtain ⟨v, I, fI, N, Q, wt, S, α, hvP, hi, hfr, hsum⟩ :=
    ba l m ι π r P hP K E₀ hkK g hm hn hra a hl hF hB hBs hsp hw hc hu1 hu2
  have fK : FiniteDimensional ℚ K := inferInstance
  have repK : IsRep (Gal K) r := a.1.1.mono (Gal_anti hkK)
  have ssK : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) := cl m l π.k K (gen r) fK hkK (AutomorphicRepresentationsGL.isRep_genericFibre a.1.1).1 a.2
  obtain ⟨σ, hσ, hcp⟩ := bg h3 K l ι m r I N Q wt repK ssK (fun i => ⟨(hi i).1, (hi i).2.1, (hi i).2.2.2.2.2.1⟩) hfr
  have hgK : g ∈ Gal K := by
    have h1 : g⁻¹ ∈ (ptK K P hP).W := Subgroup.subset_closure hF
    have h2 : g ∈ (ptK K P hP).W := by simpa using inv_mem h1
    exact (weilGroup_le_loc h2).2
  refine ⟨v, I, fI, N, Q, wt, S, σ, α, hvP, fun i => ?_, hcp g hgK, hsum⟩
  obtain ⟨h0, -, h1, h2, h3, h4, h5, h6, h7⟩ := hi i
  exact ⟨h0, h1, h2, h3, h4, h5, (hσ i).1, (hσ i).2.1, (hσ i).2.2, h6, h7⟩

end RegularReciprocity.RestrictedParameterSupport
end
end
section
open scoped NumberField Classical Polynomial
open NumberField Polynomial Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
noncomputable section
namespace RegularReciprocity.RestrictedParameterSupport

def GalMem : Prop := RegularReciprocity.St.GaloisRepExistsAlmostEverywhere → ∀ (K : Fld) [NumberField K] [IsCMField K] (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ)
  (I : Type) [Fintype I] (N : I → ℕ) (Q : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (N i))) (wt : ∀ i, (K →+* ℂ) → Fin (N i) → ℤ),
  (∀ i, 0 < N i ∧ (Q i).IsRegularAlgebraic ∧ (Q i).Wt (wt i)) →
  ∃ σ : ∀ i, Rep (N i) (Ol l), ∀ i, IsRep (Gal K) (σ i) ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen (σ i)) ∧
    ∀ᶠ u in cofinite, ∀ v' : UnitarySimilitudeShimura.Over K u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v'.P (σ i) (UnitaryTraceFormula.NormalizedHeckePolynomial (N i) u (AutomorphicTensorProduct.sat ((Q i).loc u)))

theorem ae_frobH_of_eventually_cofinite {K : Fld} [NumberField K] {n l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)}
    {H : Pl K → ℂ[X]} (h : ∀ᶠ u in cofinite, ∀ v' : UnitarySimilitudeShimura.Over K u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v'.P r (H u)) :
    AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => ∃ hP : P.IsMaximal, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K P r (H (PolarisedDeformation.pt K P hP).v) := by
  obtain ⟨B, hB⟩ := LocalLanglandsCorrespondence.pg.off_of_ev h
  exact ⟨B, fun P hP o => ⟨hP, hB P hP o ⟨P, hP, ((PolarisedDeformation.pt K P hP).ov).symm⟩⟩⟩

theorem ae_fin {I : Type} (s : Finset I) {p : I → Ideal Zb → Prop} (h : ∀ i ∈ s, AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ (p i)) :
    AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => ∀ i ∈ s, p i P := by
  induction s using Finset.induction_on with
  | empty => exact AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_all fun _ _ i hi => absurd hi (Finset.notMem_empty i)
  | insert a s ha ih =>
    refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_mono (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) fun P _ e i hi => ?_
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact e.1
    · exact e.2 i hi

theorem continuous_charpoly_eval {n l : ℕ} [Fact l.Prime] (t : Ql l) :
    Continuous fun A : Matrix (Fin n) (Fin n) (Ql l) => A.charpoly.eval t := by
  simp only [Matrix.eval_charpoly]
  exact Continuous.matrix_det (continuous_const.sub continuous_id)

theorem charpoly_eq_prod_of_chebotarev (hc : Chebotarev) {K : Fld} [NumberField K] {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) {m : ℕ}
    (r : Rep m (Ol l)) {I : Type} [Fintype I] {N : I → ℕ} (σ : ∀ i, Rep (N i) (Ol l)) (H : I → Pl K → ℂ[X])
    (hr : IsRep (Gal K) r) (hs : ∀ i, IsRep (Gal K) (σ i))
    (h0 : ∀ᶠ u in cofinite, ∀ v' : UnitarySimilitudeShimura.Over K u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v'.P r (∏ i, H i u))
    (h1 : ∀ i, ∀ᶠ u in cofinite, ∀ v' : UnitarySimilitudeShimura.Over K u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v'.P (σ i) (H i u)) :
    ∀ g ∈ Gal K, (gen r g).val.charpoly = ∏ i, (gen (σ i) g).val.charpoly := by
  intro g hg
  apply Polynomial.funext
  intro t
  have cf : ContinuousOn (fun g => ((gen r g).val.charpoly).eval t) (Gal K) :=
    (continuous_charpoly_eval t).comp_continuousOn hr.2
  have cf' : ContinuousOn (fun g => (∏ i, (gen (σ i) g).val.charpoly).eval t) (Gal K) := by
    simp only [Polynomial.eval_prod]
    exact continuousOn_finsetProd _ fun i _ => (continuous_charpoly_eval t).comp_continuousOn (hs i).2
  have ae0 := ae_frobH_of_eventually_cofinite h0
  have ae1 := ae_fin Finset.univ fun i _ => ae_frobH_of_eventually_cofinite (h1 i)
  have ae : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => ∀ φ, IsFrob K P φ → ((gen r φ⁻¹).val.charpoly).eval t =
      (∏ i, (gen (σ i) φ⁻¹).val.charpoly).eval t := by
    refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_mono (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and ae0 ae1) fun P hP e φ hφ => ?_
    obtain ⟨⟨hP0, f0⟩, f1⟩ := e
    have e0 := f0.2 φ hφ
    have e1 : ∀ i, ((gen (σ i) φ⁻¹).val.charpoly).map ι.toRingHom = H i (PolarisedDeformation.pt K P hP0).v := fun i => by
      obtain ⟨hP1, f⟩ := f1 i (Finset.mem_univ i)
      exact f.2 φ hφ
    have : (gen r φ⁻¹).val.charpoly = ∏ i, (gen (σ i) φ⁻¹).val.charpoly := by
      apply Polynomial.map_injective ι.toRingHom ι.injective
      rw [e0, Polynomial.map_prod]
      exact (Finset.prod_congr rfl fun i _ => e1 i).symm
    rw [this]
  exact AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob hc inferInstance cf cf' ae hg

theorem baseChangeGaloisDecomposition_of (hc : Chebotarev) (gm : GalMem) : BaseChangeGaloisDecomposition := by
  intro h3 K _ _ l _ ι m r I _ N Q wt hr hs hi hfr
  obtain ⟨σ, hσ⟩ := gm h3 K l ι I N Q wt hi
  exact ⟨σ, hσ, charpoly_eq_prod_of_chebotarev hc ι r σ (fun i u => UnitaryTraceFormula.NormalizedHeckePolynomial (N i) u (AutomorphicTensorProduct.sat ((Q i).loc u))) hr (fun i => (hσ i).1) hfr
    fun i => (hσ i).2.2⟩

end RegularReciprocity.RestrictedParameterSupport
end
end
section
open scoped NumberField Polynomial Classical
open NumberField Polynomial Filter
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace BaseChangeMemberGaloisRep
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)

theorem gen_inj {l n : ℕ} [Fact l.Prime] {A B : GL (Fin n) (Ol l)} (h : gen (fun _ => A) 1 = gen (fun _ => B) 1) :
    A = B := by
  ext i j
  have := congrArg (fun M : GL (Fin n) (Ql l) => M.val i j) h
  simpa [gen, Matrix.GeneralLinearGroup.map] using this

variable {l n : ℕ} [Fact l.Prime] {K : Fld} {X : GL (Fin n) (Ql l)} {r : Rep n (Ol l)} {ρ : DworkFamily.St.Rep l n}

theorem isRep_conj (hr : ∀ g ∈ Gal K, gen r g = X * ρ g * X⁻¹) (h : DworkFamily.St.IsRep K ρ) : IsRep (Gal K) r := by
  refine ⟨fun a ha b hb => gen_inj (A := r (a * b)) (B := r a * r b) ?_, ?_⟩
  · show gen r (a * b) = Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (r a * r b)
    rw [map_mul, hr _ ((Gal K).mul_mem ha hb), h.1 a ha b hb]
    change _ = gen r a * gen r b
    rw [hr a ha, hr b hb]
    group
  · have c : ContinuousOn (fun g => X.val * (ρ g).val * (X⁻¹).val) (Gal K) :=
      (continuousOn_const.mul h.2).mul continuousOn_const
    refine c.congr fun g hg => ?_
    show (gen r g).val = _
    rw [hr g hg]; rfl

theorem unram_conj (hr : ∀ g ∈ Gal K, gen r g = X * ρ g * X⁻¹) (P : Ideal Zb) (h : ∀ g ∈ Ine P ⊓ Gal K, ρ g = 1) :
    Unram K P r := fun g hg => gen_inj (A := r g) (B := 1) (by
  show gen r g = Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) 1
  rw [map_one, hr g hg.2, h g hg, mul_one, mul_inv_cancel])

theorem charpoly_conj (hr : ∀ g ∈ Gal K, gen r g = X * ρ g * X⁻¹) {g : G} (hg : g ∈ Gal K) :
    (gen r g).val.charpoly = (ρ g).val.charpoly := by
  rw [hr g hg, Units.val_mul, Units.val_mul]
  have := Matrix.charpoly_units_conj X (ρ g).val
  rwa [← Matrix.coe_units_inv] at this

end BaseChangeMemberGaloisRep
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Classical
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace BaseChangeMemberGaloisRep
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open Matrix

variable {l n : ℕ} [Fact l.Prime] {K : Fld} {X : GL (Fin n) (Ql l)} {r : Rep n (Ol l)} {ρ : DworkFamily.St.Rep l n}

theorem mulVec_conj (hr : ∀ g ∈ Gal K, gen r g = X * ρ g * X⁻¹) {g : G} (hg : g ∈ Gal K) (u : Fin n → Ql l) :
    (gen r g).val *ᵥ (X.val *ᵥ u) = X.val *ᵥ ((ρ g).val *ᵥ u) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, hr g hg]
  congr 2
  group

theorem semisimple_gen_of_conj (hr : ∀ g ∈ Gal K, gen r g = X * ρ g * X⁻¹) (h : RegularReciprocity.St.IsSemisimpleOver K ρ) : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) := by
  intro V hV
  let e : (Fin n → Ql l) ≃ₗ[Ql l] (Fin n → Ql l) := LinearEquiv.ofLinear (R := Ql l) (Matrix.mulVecLin X.val)
    (Matrix.mulVecLin (X⁻¹).val)
    (LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, LinearMap.id_apply]
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec])
    (LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, LinearMap.id_apply]
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec])
  have he : ∀ u, e u = X.val *ᵥ u := fun u => rfl
  obtain ⟨W, hW, hc⟩ := h (V.comap e.toLinearMap) (fun g hg v hv => by
    show e ((ρ g).val *ᵥ v) ∈ V
    rw [he, ← mulVec_conj hr hg]
    exact hV g hg _ hv)
  refine ⟨W.map e.toLinearMap, fun g hg v hv => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hv
    refine Submodule.mem_map.2 ⟨(ρ g).val *ᵥ u, hW g hg u hu, ?_⟩
    show e _ = _
    rw [he]
    exact (mulVec_conj hr hg u).symm
  · have e1 : V = (V.comap e.toLinearMap).map e.toLinearMap :=
      (Submodule.map_comap_eq_of_surjective e.surjective V).symm
    rw [e1]
    exact (Submodule.orderIsoMapComap e).isCompl_iff.1 hc

end BaseChangeMemberGaloisRep
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Classical
open NumberField Polynomial Filter
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace BaseChangeMemberGaloisRep
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open Matrix

def ExUnit : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (π : AutomorphicRepresentationsGL.Cusp k (Fin N)), 0 < N →
  ∃ (x : ℝ) (u : AutomorphicRepresentationsGL.Cusp k (Fin N)), u.Unitary ∧ π = u.twAbs x
def InfTw : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (X : AutomorphicRepresentationsGL.Cusp k (Fin N)) (y : ℂ) (τ : k →+* ℂ),
  (X.twAbs y).inf τ = (X.inf τ).map (· + y)
def UnitaryTwistExponentHalfIntegral : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (U : AutomorphicRepresentationsGL.Cusp k (Fin N)) (x : ℝ), St.IsTotallyRealOrCM k → 0 < N → U.Unitary →
  (U.twAbs x).IsRegularAlgebraic → ∃ m : ℤ, 2 * x = m

theorem inf_one {K : Fld} [NumberField K] {N : ℕ} (U : AutomorphicRepresentationsGL.Cusp K (Fin N)) (hN : 0 < N) (hU : U.Unitary) (j : Qb →+* ℂ) :
    World.isobaricInfinityType (W := W0) {ofUnitaryCuspForm U hN hU} j = U.inf (j.comp (algebraMap K Qb)) := by
  rw [World.isobaricInfinityType, Multiset.singleton_bind]; rfl

theorem sat_one {K : Fld} [NumberField K] {N : ℕ} (U : AutomorphicRepresentationsGL.Cusp K (Fin N)) (hN : 0 < N) (hU : U.Unitary) (P : Ideal Zb)
    (hP : P.IsMaximal) : World.satI (W := W0) {ofUnitaryCuspForm U hN hU} P = AutomorphicTensorProduct.sat (U.loc (ptP K inferInstance P hP).v) := by
  rw [World.satI, Multiset.singleton_bind]
  show (if hP : P.IsMaximal then _ else 0) = _
  rw [dif_pos hP]; rfl

theorem sph_one {K : Fld} [NumberField K] {N : ℕ} (U : AutomorphicRepresentationsGL.Cusp K (Fin N)) (hN : 0 < N) (hU : U.Unitary) (P : Ideal Zb)
    (hP : P.IsMaximal) (h : W0.sph (ofUnitaryCuspForm U hN hU) P) : (U.loc (ptP K inferInstance P hP).v).Sph := by
  obtain ⟨_, h⟩ := h
  exact h

theorem nodup_wt {K : Fld} [NumberField K] {N : ℕ} (a : (K →+* ℂ) → Fin N → ℤ) (τ : K →+* ℂ) (ha : Antitone (a τ)) :
    (Finset.univ.val.map fun i : Fin N => -((a τ i : ℂ) + AutomorphicRepresentationsGL.rhoB N i)).Nodup := by
  refine Multiset.Nodup.map (fun i j h => ?_) Finset.univ.nodup
  have h2 := congrArg Complex.re h
  simp [AutomorphicRepresentationsGL.rhoB] at h2
  have h3 : a τ i - (i : ℕ) = a τ j - (j : ℕ) := by exact_mod_cast (by linarith : (a τ i : ℝ) - (i : ℕ) = a τ j - (j : ℕ))
  rcases lt_trichotomy i j with c | c | c
  · have := ha c.le; have : (i : ℕ) < j := c; omega
  · exact c
  · have := ha c.le; have : (j : ℕ) < i := c; omega

theorem off_over {K : Fld} [NumberField K] {B : Finset ℕ} {P : Ideal Zb} (hP : P.IsMaximal) (o : Off B P)
    (v : UnitarySimilitudeShimura.Over K (ptP K inferInstance P hP).v) : Off B v.P := by
  intro p hp pp hv
  refine o p hp pp ?_
  have h1 : (p : 𝓞 K) ∈ (ptP K inferInstance P hP).v.asIdeal := by
    rw [v.ov]; show algebraMap (𝓞 K) Zb (p : 𝓞 K) ∈ v.P; rw [map_natCast]; exact hv
  have h2 : algebraMap (𝓞 K) Zb (p : 𝓞 K) ∈ P := h1
  rwa [map_natCast] at h2

end BaseChangeMemberGaloisRep
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Classical
open NumberField Polynomial Filter
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace BaseChangeMemberGaloisRep
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)

theorem galOne (GM : W0.GaloisRepOfForms False) (hB : W0.CuspFormBasicLaws) (LA : DworkFamily.T.StableLatticeExists₅) (hE : ExUnit) (hI : InfTw) (hH : UnitaryTwistExponentHalfIntegral)
    (hT : RegularAlgebraicPatching.TwAbsF) (K : Fld) [NumberField K] [IsCMField K] (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (N : ℕ)
    (Q : AutomorphicRepresentationsGL.Cusp K (Fin N)) (hN : 0 < N) (hQ : Q.IsRegularAlgebraic) :
    ∃ σ : Rep N (Ol l), IsRep (Gal K) σ ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen σ) ∧
      ∀ᶠ u in cofinite, ∀ v' : UnitarySimilitudeShimura.Over K u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v'.P σ (UnitaryTraceFormula.NormalizedHeckePolynomial N u (AutomorphicTensorProduct.sat (Q.loc u))) := by
  have hK : St.IsTotallyRealOrCM K := Or.inr inferInstance
  obtain ⟨x, U, hU, rfl⟩ := hE K N Q hN
  obtain ⟨m, hm⟩ := hH K N U x hK hN hU hQ
  have hw : (x : ℂ) = (m : ℂ) / 2 := by
    have := congrArg (fun t : ℝ => (t : ℂ)) hm
    push_cast at this
    linear_combination this / 2
  obtain ⟨a, ha⟩ := hQ
  have alg : World.Alg (W := W0) {ofUnitaryCuspForm U hN hU} ((N : ℤ) - 1 - m) := by
    intro j z hz
    rw [inf_one] at hz
    have h2 : z + (x : ℂ) ∈ (U.twAbs x).inf (j.comp (algebraMap K Qb)) := by
      rw [hI]; exact Multiset.mem_map_of_mem _ hz
    rw [(ha _).2] at h2
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h2
    refine ⟨a (j.comp (algebraMap K Qb)) i + N - 1 - (i : ℕ), ?_⟩
    rw [AutomorphicRepresentationsGL.rhoB] at hi
    push_cast
    linear_combination -hi - hw
  have reg : World.Reg (W := W0) {ofUnitaryCuspForm U hN hU} := by
    intro j
    rw [inf_one]
    have h3 := (ha (j.comp (algebraMap K Qb))).2
    rw [hI] at h3
    exact Multiset.Nodup.of_map (· + (x : ℂ)) (h3 ▸ nodup_wt a _ (ha _).1)
  obtain ⟨ρ, hρ, hss, ⟨B1, hB1⟩, ⟨B2, hB2⟩⟩ :=
    GM K ⟨inferInstance, hK⟩ l ι (ofUnitaryCuspForm U hN hU) ((N : ℤ) - 1 - m) N rfl alg reg (fun h => h.elim)
  obtain ⟨-, ⟨B3, hB3⟩, -⟩ := hB K ⟨inferInstance, hK⟩ (ofUnitaryCuspForm U hN hU)
  obtain ⟨X, r, hr⟩ := LA l N K inferInstance ρ hρ
  have key : ∀ (u : Pl K) (v' : UnitarySimilitudeShimura.Over K u), Off (B1 ∪ B2 ∪ B3) v'.P →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v'.P r (UnitaryTraceFormula.NormalizedHeckePolynomial N u (AutomorphicTensorProduct.sat ((U.twAbs x).loc u))) := by
    rintro u ⟨P', hP', ov⟩ o'
    have hv := RegularAlgebraicPatching.eq_placeUnderMaximalIdeal hP' ov
    subst hv
    have o1 : Off B1 P' := fun p hp => o' p (by simp [hp])
    have o2 : Off B2 P' := fun p hp => o' p (by simp [hp])
    have o3 : Off B3 P' := fun p hp => o' p (by simp [hp])
    have sph := sph_one U hN hU P' hP' (hB3 P' hP' o3)
    refine ⟨unram_conj hr P' (hB1 P' hP' o1), fun φ hφ => ?_⟩
    rw [charpoly_conj hr ((Gal K).inv_mem hφ.1), hB2 P' hP' o2 φ hφ, Polynomial.map_map]
    have hid : ι.toRingHom.comp ι.symm.toRingHom = RingHom.id _ := by ext z; simp
    rw [hid, Polynomial.map_id, sat_one U hN hU P' hP', (hT K N U _ (x : ℂ) hN sph).2, hw,
      RegularAlgebraicPatching.hp_eq N m _ _ (RegularAlgebraicPatching.q_eq _)]
    have hq : (RamanujanSelberg.q (RegularAlgebraicPatching.placeUnderMaximalIdeal K P' hP') : ℝ) = (DworkFamily.St.qN K P' : ℝ) := by
      rw [RegularAlgebraicPatching.q_eq, SymplecticTransfer.qv]; exact_mod_cast TensorDualLaws.absNorm_place_eq_qN P' hP'
    rw [St.heckePoly, hq]
  exact ⟨r, isRep_conj hr hρ, semisimple_gen_of_conj hr hss, LocalLanglandsCorrespondence.pg.ev_of_off (B := B1 ∪ B2 ∪ B3) fun P hP o v' =>
    key _ v' (off_over hP o v')⟩

theorem galMem_of (hB : W0.CuspFormBasicLaws) (LA : DworkFamily.T.StableLatticeExists₅) (hE : ExUnit) (hI : InfTw) (hH : UnitaryTwistExponentHalfIntegral) (hT : RegularAlgebraicPatching.TwAbsF)
    (hGF : St.GaloisRepExistsAlmostEverywhere → W0.GaloisRepOfForms False) : RestrictedParameterSupport.GalMem := by
  intro h3 K _ _ l _ ι I _ N Q wt hi
  choose σ hσ using fun i => galOne (hGF h3) hB LA hE hI hH hT K l ι (N i) (Q i) (hi i).1 (hi i).2.1
  exact ⟨σ, hσ⟩

end BaseChangeMemberGaloisRep
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
noncomputable section
namespace RegularReciprocity.RestrictedParameterSupport

theorem ovP_finite₂ (K : Fld) [NumberField K] (l : ℕ) [Fact l.Prime] : (UnitaryTraceFormula.ovP K l).Finite := by
  have h0 : Ideal.span {((l : ℕ) : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast (Fact.out : l.Prime).ne_zero
  refine (Ideal.finite_factors h0).subset fun w hw => ?_
  show w.asIdeal ∣ _
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hw

theorem galMem_of (hG : BaseChangeAndInduction.Glob) (hL : UnitaryTraceFormula.PlaceSplittingProperties) (gw : RegularReciprocity.St.GaloisRepExistsAlmostEverywhere → RegularReciprocity.RegularAlgebraicPatching.GaloisMatchingCMSpherical) : GalMem := by
  intro h3 K _ _ l _ ι I _ N Q wt hi
  have G := gw h3 K l ι
  choose σ hσ using fun i => G (N i) (Q i) (hi i).1 (hi i).2.1
  refine ⟨σ, fun i => ⟨(hσ i).1, (hσ i).2.1, ?_⟩⟩
  have fin : (UnitaryTraceFormula.ovP K l ∪ RegularReciprocity.RegularAlgebraicPatching.NonsphericalPlaces (Q i)).Finite :=
    (ovP_finite₂ K l).union (RegularReciprocity.RegularAlgebraicPatching.nonsphericalPlaces_finite hG hL (hi i).1 (Q i))
  refine Filter.eventually_cofinite.2 (fin.subset fun u hu => ?_)
  by_contra hn
  simp only [Set.mem_union, not_or] at hn
  obtain ⟨h1, h2⟩ := hn
  apply hu
  intro v'
  have hb : ((Q i).loc u).Sph ∧ ((Q i).loc (UnitaryLift.cP u)).Sph := by
    by_contra hc
    exact h2 hc
  exact (hσ i).2.2 u v' h1 hb.1 hb.2

end RegularReciprocity.RestrictedParameterSupport
end
end
section
open scoped NumberField Classical
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
noncomputable section
namespace RegularReciprocity.RestrictedParameterSupport

def IwahoriSphericalSupport : Prop := ∀ (K : Fld) [NumberField K] [IsCMField K] (P : Ideal Zb) (hP : P.IsMaximal) (N : ℕ)
  (Q : AutomorphicRepresentationsGL.Cusp K (Fin N)) (α : Fin N → ℂ), 0 < N → NonPolarizableAndCovers.HasIwahoriEigenvector (Q.loc (plK K P hP)) α →
  SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (SymmetricPowerDeduction.Loc.shift ((1 - (N : ℝ)) / 2) (AutomorphicRepresentationsGL.Cusp.par (ptK K P hP) Q))) ∧
  SymmetricPowerDeduction.Loc.sat (SymmetricPowerDeduction.Loc.sup (SymmetricPowerDeduction.Loc.shift ((1 - (N : ℝ)) / 2) (AutomorphicRepresentationsGL.Cusp.par (ptK K P hP) Q))) =
    (Finset.univ.val.map α).map fun a => (SymplecticTransfer.qv (plK K P hP) : ℂ) ^ (((N : ℂ) - 1) / 2) * a

theorem chP_eq_satake_sum {y : Pt} {φ : Par y} (h : SymmetricPowerDeduction.Loc.Unr φ) {g : G} (hg : g ∈ y.W) (hd : deg y.k y.P g = -1) :
    chP y φ g = (SymmetricPowerDeduction.Loc.sat φ).sum := by
  rw [DefiniteUnitaryGroup.sum_satake_eq_parameterCharacter_frobenius weil h]
  have hΦ := (weil.phi y).1
  have dΦ := (weil.phi y).2.1
  simp only [chP]
  rw [Pi.multiset_sum_apply, Pi.multiset_sum_apply, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a ha => ?_
  obtain ⟨h0, hu⟩ := h a ha
  simp only [Function.comp, Pi.mul_apply]
  rw [hu.val weil y hg, hu.val weil y hΦ, hd, dΦ, h0]
  simp [seg, nrm, hd, dΦ]

theorem iwahoriSphericalCharacter_of (s : IwahoriSphericalSupport) : IwahoriSphericalCharacter := by
  intro K _ _ P hP N Q α g hN hF hIw
  obtain ⟨hu, hs⟩ := s K P hP N Q α hN hIw
  have hgy : g ∈ (ptK K P hP).W := by
    have h1 : g⁻¹ ∈ (ptK K P hP).W := Subgroup.subset_closure hF
    simpa using inv_mem h1
  have hd : deg (ptK K P hP).k (ptK K P hP).P g = -1 := by
    have := (ptK K P hP).fd; have := (ptK K P hP).max
    have e := deg_inv (mem_weilGroup_of_isFrob (k := K) (P := P) hF)
    rw [inv_inv] at e
    show deg K P g = -1
    rw [e, deg_frob hF]
  rw [← LocalLanglandsCorrespondence.recs.paramChar_support, chP_eq_satake_sum hu hgy hd, hs]

end RegularReciprocity.RestrictedParameterSupport
end
end
