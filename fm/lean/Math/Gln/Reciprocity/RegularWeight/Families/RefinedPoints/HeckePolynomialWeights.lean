import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.BasePoint
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.ThorneLifting
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.ConjugationConditions
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
section

open NumberField Filter Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Classical Matrix

noncomputable section
namespace NonPolarizableAndCovers.HeckePolynomialCoefficients

theorem hp_eq (N : ℕ) {k : Fld} [NumberField k] (w : Pl k) (s : Multiset ℂ) :
    UnitaryTraceFormula.NormalizedHeckePolynomial N w s = ((s.map fun α => (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α).map fun a => X - C a).prod := by
  simp only [UnitaryTraceFormula.NormalizedHeckePolynomial, Multiset.map_map, Function.comp_def]

theorem natDegree_multisetProd_X_sub_C {R : Type} [CommRing R] [Nontrivial R] (t : Multiset R) :
    ((t.map fun a => X - C a).prod).natDegree = Multiset.card t :=
  natDegree_multiset_prod_X_sub_C_eq_card t

theorem coeff_card_multisetProd_X_sub_C {R : Type} [CommRing R] [Nontrivial R] (t : Multiset R) :
    ((t.map fun a => X - C a).prod).coeff (Multiset.card t) = 1 := by
  have hm : ((t.map fun a => X - C a).prod).Monic := monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  rw [← natDegree_multisetProd_X_sub_C t]; exact hm.coeff_natDegree

theorem coeff_zero_multisetProd_X_sub_C {R : Type} [CommRing R] (t : Multiset R) :
    ((t.map fun a => X - C a).prod).coeff 0 = (-1) ^ Multiset.card t * t.prod := by
  rw [coeff_zero_eq_eval_zero, eval_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, eval_sub, eval_X, eval_C, zero_sub]
  rw [Multiset.prod_map_neg]

theorem map_multisetProd_X_sub_C {R S : Type} [CommRing R] [CommRing S] (e : R →+* S) (t : Multiset R) :
    ((t.map fun a => X - C a).prod).map e = ((t.map e).map fun a => X - C a).prod := by
  rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
  simp


section rep
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

theorem finiteRep_pullback {k : Fld} [NumberField k] {P : Ideal Zb} {j : Qb →+* Ql p} {r : Rep N (Ol p)}
    (hj : LocalLiftingRing.Induces j P) (h : IsRep (Gal k) r) : Classicality.IsIntegralRepOverFiniteExt (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j r) := by
  have hL := NonPolarizableAndCovers.GenericFibreOfIntegralRep.isRep_local_pullback hj h
  obtain ⟨E, hE, hm⟩ := AutomorphicRepresentationsGL.LB.def_fld (k := k) (ρ := gen r) ⟨NonPolarizableAndCovers.GenericFibreOfIntegralRep.gen_mul h, h.2⟩
  refine ⟨hL, fun g hg s t => ⟨NonPolarizableAndCovers.GenericFibreOfIntegralRep.gen_le r _ s t, ?_⟩, E, hE, fun g hg s t => hm _ (NonPolarizableAndCovers.GenericFibreOfIntegralRep.mem_gal hg) s t⟩
  rw [← NonPolarizableAndCovers.RefinedPointConjugation.rho_inv hL.2.1 hg]
  exact NonPolarizableAndCovers.GenericFibreOfIntegralRep.gen_le r _ s t

end rep

theorem annihilatingCoeffs_const_mul {p : ℕ} [Fact p.Prime] {n : ℕ} {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n} {f E : ℕ} {a : ℕ → Ql p}
    (κ : Ql p) (h : EichlerShimuraIwahori.ScalarFrobeniusSumKills H ρ f E a) : EichlerShimuraIwahori.ScalarFrobeniusSumKills H ρ f E fun e => κ * a e := fun x hx => by
  simp only [mul_smul]
  rw [← Finset.smul_sum, h x hx, smul_zero]

theorem htW_eq {p : ℕ} [Fact p.Prime] {L : Fld} [NumberField L] (ι : Ql p ≃+* ℂ) {n : ℕ}
    (wt : (L →+* ℂ) → Fin (n + 1) → ℤ) (j : Qb →+* Ql p) (δ : PadicHodge.Γ p) :
    Classicality.htW ι wt j δ = NonPolarizableAndCovers.exW (wt (NonPolarizableAndCovers.emb ι L ((δ : Ql p →+* Ql p).comp j))) ∘ Fin.revPerm := by
  funext l
  simp only [Classicality.htW, NonPolarizableAndCovers.exW, Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
  congr 1
  have := l.isLt
  omega

theorem deRhamBasis_pullback {p : ℕ} [Fact p.Prime] {L : Fld} [NumberField L] (ι : Ql p ≃+* ℂ) {n : ℕ}
    (wt : (L →+* ℂ) → Fin (n + 1) → ℤ) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) {P : Ideal Zb} {r : Rep (n + 1) (Ol p)} {j : Qb →+* Ql p}
    (hr : IsRep (Gal L) r) (hj : LocalLiftingRing.Induces j P)
    (hdR : ∀ j', LocalLiftingRing.Induces j' P → ∃ w, NonPolarizableAndCovers.DRj j' r w ∧
      Finset.univ.val.map (NonPolarizableAndCovers.exW (wt (NonPolarizableAndCovers.emb ι L j'))) = Finset.univ.val.map w) (δ : PadicHodge.Γ p) :
    PhiModuleTheory.T.DBs (PadicHodge.localPullbackRep j r) δ (Classicality.htW ι wt j δ) := by
  obtain ⟨w, hw, he⟩ := hdR _ (NonPolarizableAndCovers.GenericFibreOfIntegralRep.ind_conj δ hj)
  obtain ⟨π, hπ⟩ := PeriodModule.LinearWeightUniqueness.exists_perm_of_multiset_eq w _ he.symm
  have h1 := PeriodModule.LinearWeightUniqueness.deRhamBasis_comp_perm _ _ w π hw
  rw [← hπ] at h1
  have h2 := PeriodModule.LinearWeightUniqueness.deRhamBasis_comp_perm _ _ _ Fin.revPerm h1
  rw [htW_eq]
  exact NonPolarizableAndCovers.GenericFibreOfIntegralRep.deRhamBasis_conj_embedding hD δ (NonPolarizableAndCovers.GenericFibreOfIntegralRep.isRep_local_pullback (NonPolarizableAndCovers.GenericFibreOfIntegralRep.ind_conj δ hj) hr) h2

section hp
variable {p : ℕ} [Fact p.Prime] {k : Fld} [NumberField k]

theorem hp_natDeg (ι : Ql p ≃+* ℂ) (N : ℕ) (w : Pl k) {s : Multiset ℂ} (hs : Multiset.card s = N) :
    ((UnitaryTraceFormula.NormalizedHeckePolynomial N w s).map ι.symm.toRingHom).natDegree = N := by
  rw [hp_eq, map_multisetProd_X_sub_C, natDegree_multisetProd_X_sub_C, Multiset.card_map, Multiset.card_map, hs]

theorem hp_lead (N : ℕ) (w : Pl k) {s : Multiset ℂ} (hs : Multiset.card s = N) : (UnitaryTraceFormula.NormalizedHeckePolynomial N w s).coeff N = 1 := by
  have := coeff_card_multisetProd_X_sub_C (s.map fun α => (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α)
  rw [Multiset.card_map, hs] at this
  rw [hp_eq]; exact this

theorem hp_zero (N : ℕ) (w : Pl k) {s : Multiset ℂ} (hs : Multiset.card s = N) :
    (UnitaryTraceFormula.NormalizedHeckePolynomial N w s).coeff 0 = (-1) ^ N * (s.map fun α => (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α).prod := by
  rw [hp_eq, coeff_zero_multisetProd_X_sub_C, Multiset.card_map, hs]

theorem kilC_coeff_of_kil_heckePolynomial {n : ℕ} {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n} {f : ℕ} (ι : Ql p ≃+* ℂ) (N : ℕ) (w : Pl k)
    {s : Multiset ℂ} (hs : Multiset.card s = N) (κ : Ql p) (h : EichlerShimuraIwahori.PolynomialKillsDcris H ρ f ((UnitaryTraceFormula.NormalizedHeckePolynomial N w s).map ι.symm.toRingHom)) :
    EichlerShimuraIwahori.ScalarFrobeniusSumKills H ρ f (N + 1) fun e => κ * ι.symm ((UnitaryTraceFormula.NormalizedHeckePolynomial N w s).coeff e) := by
  unfold EichlerShimuraIwahori.PolynomialKillsDcris at h
  rw [hp_natDeg ι N w hs] at h
  have := annihilatingCoeffs_const_mul κ h
  simp only [coeff_map] at this
  exact this

theorem det_hp (ι : Ql p ≃+* ℂ) (N : ℕ) (w : Pl k) {s : Multiset ℂ} (hs : Multiset.card s = N) (κ d : Ql p)
    (hd : ι d = (s.map fun α => (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α).prod) :
    κ * d = (-1) ^ N * (κ * ι.symm ((UnitaryTraceFormula.NormalizedHeckePolynomial N w s).coeff 0)) := by
  rw [hp_zero N w hs, map_mul, ← hd, ι.symm_apply_apply, map_pow, map_neg, map_one]
  have : ((-1 : Ql p) ^ N) * ((-1) ^ N) = 1 := by rw [← mul_pow]; simp
  linear_combination (-(κ * d)) * this

end hp

end NonPolarizableAndCovers.HeckePolynomialCoefficients

end
end
section

open NumberField Filter Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl

namespace Classicality

theorem memC_of (hGal : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) (hConjugateSelfDualPolarisation : UnitaryTraceFormula.ConjugateSelfDualPolarisation) (hPLC : UnitaryTraceFormula.PlaceSplittingProperties) (hEs : EichlerShimuraIwahori.EsW) (hDet : EichlerShimuraIwahori.CrystallineFrobeniusDeterminant) (hRD : EichlerShimuraIwahori.RDw)
    (hModuleSystemLawsStatement : ∀ (l : ℕ) [Fact l.Prime], EichlerShimuraIwahori.Laws l) (hGeo : NonPolarizableAndCovers.GeoPol) (hLPolynomialBoundOfNewton : NonPolarizableAndCovers.Glue) (hLoc : NonPolarizableAndCovers.LocalDeRhamSenInputs) : Classicality.T.CuspFormRepAtSphericalPlace := by
  intro L _ _ p _ ι U S v V j f hU hS hv hj hf n wt κ P hCoh hanti hsph hκ
  have hRA : P.IsRegularAlgebraicConjSelfDual := ⟨⟨wt, hCoh.2.2⟩, hCoh.2.1⟩
  obtain ⟨r, hrep, hss, -, hFr⟩ := hGal L p ι (n + 1) P n.succ_pos hRA
  have hcof : ∀ᶠ w in cofinite, ∀ W : UnitarySimilitudeShimura.Over L w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L W.P r (UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w))) := by
    filter_upwards [(hConjugateSelfDualPolarisation L p ι (n + 1) P r n.succ_pos hRA).1,
      (UnitarySimilitudeShimura.E.finite_over (k := L) p Fact.out).compl_mem_cofinite] with w h1 h2 W
    exact hFr w W h2 h1
  have hp : (p : Zb) ∈ V.P := ((hPLC.2.2.1 L).2.2.2.1 v V p).1 hv
  obtain ⟨hcris, hES⟩ := hEs L p ι n P r hRA hrep hss hcof v V hv hsph
  obtain ⟨A, hA⟩ := NonPolarizableAndCovers.FrobeniusMatrixRankOne.exists_frobeniusMatrix_of_crystalline hRD (hModuleSystemLawsStatement p) V hp hcris
  have hdet := (hDet L p ι n P r hRA hrep hss hcof v V hv hsph).2 j hj f hf
  have hcard := (hdet A (hA j hj f hf)).1
  have hExD := hGeo L p ι n P wt r hRA hCoh.2.2 ⟨hrep, hss, hcof⟩ v V hv
  have hdR := ((hLPolynomialBoundOfNewton p (n + 1) L V.P r V.max hp hrep).1 _).1 hExD
  refine ⟨r, hrep, hFr, NonPolarizableAndCovers.HeckePolynomialCoefficients.finiteRep_pullback hj hrep, hcris.2 j hj,
    fun δ => NonPolarizableAndCovers.HeckePolynomialCoefficients.deRhamBasis_pullback ι wt (hLoc p).1 hrep hj hdR δ, NonPolarizableAndCovers.HeckePolynomialCoefficients.kilC_coeff_of_kil_heckePolynomial ι (n + 1) v hcard κ (hES j hj f hf), ?_, hκ,
    fun A' hA' => NonPolarizableAndCovers.HeckePolynomialCoefficients.det_hp ι (n + 1) v hcard κ _ (hdet A' hA').2⟩
  dsimp only
  rw [NonPolarizableAndCovers.HeckePolynomialCoefficients.hp_lead (n + 1) v hcard, map_one, mul_one]

theorem refinedPointConjStable_holds : Classicality.T.RefinedPointConjStable := by
  intro p _ H f N W α ρ X h hi
  obtain ⟨hF, hC, hW, hα, A, hA, hch⟩ := h
  exact ⟨NonPolarizableAndCovers.RefinedPointConjugation.finiteRep_conjugateRep X hF hi, NonPolarizableAndCovers.RefinedPointConjugation.crystalline_conjugateRep X hC, fun δ => ⟨(hW δ).1, NonPolarizableAndCovers.RefinedPointConjugation.deRhamBasis_conj X (hW δ).2⟩, hα, A,
    NonPolarizableAndCovers.RefinedPointConjugation.frobeniusMatrix_conjugateRep X hA, hch⟩

end Classicality
end
