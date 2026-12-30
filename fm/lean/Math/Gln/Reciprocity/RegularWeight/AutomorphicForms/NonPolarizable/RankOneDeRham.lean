import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.DeterminantNormalisations
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.InverseFrobeniusDensity
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.ArtinReciprocity
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.NonSplitPlaces
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.CyclotomicPeriod
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers

theorem one_holds : RankOneImplication₂ := by
  intro hIn hGW hEX hGa hPL hR1 hLM hG k _ _ p _ ι P a r hU hC hA w v hw
  obtain ⟨hr, hss, hF⟩ := hA
  obtain ⟨ω, hω⟩ := P.exists_cc
  have al : LocalCoefficients.Alg (EichlerShimuraIwahori.SphericalCentralCharacter.ccN (0 + 1) ω) _ := LocalCoefficients.Det.alg_twistByAbsTriangularPower (π := ⟨k, inferInstance, P⟩) hC.2.2 hω
  obtain ⟨ν, hν⟩ := LocalCoefficients.rChar _ _ al ι
  have hp : (p : Zb) ∈ v.P := by
    have : ((p : 𝓞 k) : 𝓞 k) ∈ w.asIdeal := hw
    rw [v.ov] at this
    simpa using this
  have dn := EichlerShimuraIwahori.HeckePolynomialDeterminant.det_nu ι P r hr hF hω hν
  have d1 := (LocalCoefficients.rChar_at_l hν v.P v.max hp).1
  have i1 : IsRep (Gal k) (r1 ν) := TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => hν.ch
  have fd : FiniteDimensional ℚ k := inferInstance
  have G1 := hG p 1 k v.P (r1 ν) v.max hp i1
  have G2 := hG p 1 k v.P r v.max hp hr
  have e : ∀ g ∈ Gal k, gen r g = 1 * gen (r1 ν) g * 1⁻¹ := by
    intro g hg
    simp only [one_mul, inv_one, mul_one]
    refine Units.ext ?_
    ext i j
    rw [show i = 0 from Subsingleton.elim (α := Fin 1) _ _, show j = 0 from Subsingleton.elim (α := Fin 1) _ _, LocalCoefficients.Gal.gen_r1, dn g hg, Matrix.det_fin_one]
  have hM : ∀ j, ({∑ i, a (emb ι k j) i + ∑ i : Fin (0 + 1), ((i : ℕ) : ℤ)} : Multiset ℤ) =
      Finset.univ.val.map (exW (a (emb ι k j))) := by
    intro j; simp [exW]
  refine (G2.1 _).2 fun j hj => ?_
  obtain ⟨u, hu, hm⟩ := (G1.1 _).1 d1 j hj
  exact ⟨u, (G1.2.2.2 k r 1 fd e j hj).1 u hu, (hM j).symm.trans hm⟩

end NonPolarizableAndCovers
end
end
section
open scoped NumberField Matrix Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.DeterminantFrobeniusRelation
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

theorem digitWord_qq_eq_qv (u : Pl k) (v : UnitarySimilitudeShimura.Over k u) : (GaloisComparison.qq k v.P : ℂ) = (SymplecticTransfer.qv u : ℂ) := by
  have h : v.P.under (𝓞 k) = u.asIdeal := v.ov.symm
  rw [ClassFieldsTheory.R.residueCard_eq_absNorm₄ h]
  simp [SymplecticTransfer.qv]

theorem eps_inv (φ : G) : AutomorphyLiftingStatement.eps p φ⁻¹ * AutomorphyLiftingStatement.eps p φ = 1 := by
  rw [← LocalLiftingRing.B.eps_mul, inv_mul_cancel]
  have e : (1 : G).toRingEquiv = 1 := rfl
  simp [AutomorphyLiftingStatement.eps, e]

theorem r1_frob {u : Pl k} (v : UnitarySimilitudeShimura.Over k u) (r1 : Rep 1 (Ol p)) (x : ℂ) (h : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r1 (NormalizedHeckePolynomial 1 u {x}))
    {φ : G} (hφ : IsFrob k v.P φ) : ι ((gen r1 φ⁻¹).val 0 0) = x := by
  have d := EichlerShimuraIwahori.HeckePolynomialDeterminant.det_hp ι _ u _ (h.2 φ hφ)
  rw [Matrix.det_unique] at d
  simpa using d

theorem pow_q (n : ℕ) (u : Pl k) :
    ((SymplecticTransfer.qv u : ℂ) ^ ((((n + 1 : ℕ) : ℂ) - 1) / 2)) ^ (n + 1) = (SymplecticTransfer.qv u : ℂ) ^ (∑ i : Fin (n + 1), (i : ℕ)) := by
  rw [← Complex.cpow_nat_mul, ← Complex.cpow_natCast]
  congr 1
  have := EichlerShimuraIwahori.SphericalCentralCharacter.sum_fin (n + 1)
  push_cast at this ⊢
  exact this

theorem r_frob {n : ℕ} {u : Pl k} (v : UnitarySimilitudeShimura.Over k u) (r : Rep (n + 1) (Ol p)) (s : Multiset ℂ) (hs : s.card = n + 1)
    (h : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) u s)) {φ : G} (hφ : IsFrob k v.P φ) :
    ι (gen r φ⁻¹).val.det = (SymplecticTransfer.qv u : ℂ) ^ (∑ i : Fin (n + 1), (i : ℕ)) * s.prod := by
  rw [EichlerShimuraIwahori.HeckePolynomialDeterminant.det_hp ι _ u s (h.2 φ hφ), Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    Multiset.map_id', hs, pow_q]

theorem frob_rel {n : ℕ} {u : Pl k} (v : UnitarySimilitudeShimura.Over k u) (r : Rep (n + 1) (Ol p)) (r1 : Rep 1 (Ol p)) (s : Multiset ℂ)
    (hs : s.card = n + 1) (hr : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) u s)) (hr1 : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r1 (NormalizedHeckePolynomial 1 u {s.prod}))
    (hpu : (p : Zb) ∉ v.P) {φ : G} (hφ : IsFrob k v.P φ) :
    (gen r1 φ⁻¹).val 0 0 = AutomorphyLiftingStatement.eps p φ⁻¹ ^ (∑ i : Fin (n + 1), (i : ℕ)) * (gen r φ⁻¹).val.det := by
  apply ι.injective
  rw [map_mul, map_pow, r1_frob ι v r1 _ hr1 hφ, r_frob ι v r s hs hr hφ]
  have e1 : ι (AutomorphyLiftingStatement.eps p φ⁻¹) * (SymplecticTransfer.qv u : ℂ) = 1 := by
    have := congrArg ι (eps_inv (p := p) φ)
    rwa [map_mul, map_one, LocalLiftingRing.B.eps_frob v.max hpu hφ, map_natCast, digitWord_qq_eq_qv] at this
  calc s.prod = (ι (AutomorphyLiftingStatement.eps p φ⁻¹) * (SymplecticTransfer.qv u : ℂ)) ^ (∑ i : Fin (n + 1), (i : ℕ)) * s.prod := by
        rw [e1, one_pow, one_mul]
    _ = _ := by ring

theorem det_glob {n : ℕ} (r : Rep n (Ol p)) (r1 : Rep 1 (Ol p)) (m : ℕ) (hr : IsRep (Gal k) r)
    (hr1 : IsRep (Gal k) r1) {B : Set (Pl k)} (fB : B.Finite)
    (h : ∀ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u) (φ : G), (u ∉ B ∧ cP u ≠ u) → IsFrob k v.P φ →
      (gen r1 φ⁻¹).val 0 0 = AutomorphyLiftingStatement.eps p φ⁻¹ ^ m * (gen r φ⁻¹).val.det) :
    ∀ g ∈ Gal k, (gen r1 g).val 0 0 = AutomorphyLiftingStatement.eps p g ^ m * (gen r g).val.det := by
  intro g hg
  refine Set.EqOn.of_subset_closure (s := FramedDeformation.CrystallineBox.InverseFrobeniusTraces.FrS k B) (t := (Gal k : Set G))
    (f := fun g => (gen r1 g).val 0 0) (g := fun g => AutomorphyLiftingStatement.eps p g ^ m * (gen r g).val.det) ?_ ?_ ?_
    FramedDeformation.CrystallineBox.InverseFrobeniusTraces.inverseFrobenii_subset_gal (FramedDeformation.CrystallineBox.InverseFrobeniusTraces.gal_subset_closure_inverseFrobenii fB) hg
  · rintro _ ⟨u, v, φ, hu, hφ, rfl⟩
    exact h u v φ hu hφ
  · exact (continuous_id.matrix_elem 0 0).comp_continuousOn hr1.2
  · exact ((LocalLiftingRing.B.eps_cont.pow m).continuousOn).mul (continuous_id.matrix_det.comp_continuousOn hr.2)

end NonPolarizableAndCovers.DeterminantFrobeniusRelation
end
end
section
open scoped NumberField Matrix Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.DeterminantGlobalComparison
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime]

theorem mem_ovP_of_natCast_mem {u : Pl k} (v : UnitarySimilitudeShimura.Over k u) (h : (p : Zb) ∈ v.P) : u ∈ ovP k p := by
  show ((p : 𝓞 k)) ∈ u.asIdeal
  rw [v.ov]
  simpa using h

theorem natCast_mem_of_mem_ovP {u : Pl k} (v : UnitarySimilitudeShimura.Over k u) (h : u ∈ ovP k p) : (p : Zb) ∈ v.P := by
  have : ((p : 𝓞 k)) ∈ u.asIdeal := h
  rw [v.ov] at this
  simpa using this

theorem glob (I : SpectralInputs) (hG : WeakGaloisRepresentationsOfCuspForms) (hC : ConjugateSelfDualPolarisation) (hCD : CentralCharacterForm₂) (ι : Ql p ≃+* ℂ) {n : ℕ} {l : AlgebraicWeight₂ (A0 k n)} {D : DefiniteUnitaryForms₂ l}
    {S T : Finset (Pl k)} {Y : Submodule ℂ D.M.Y} {lam : Pl k → Multiset ℂ} {α : Pl k → Fin (n + 1) → ℂ}
    {r : Rep (n + 1) (Ol p)} (gf : IsGoodField k p ι (n + 1)) (pt : PointWithGaloisRep ι D S T Y lam α r) :
    ∃ (P₁ : Cusp k (Fin (0 + 1))) (r₁ : Rep (0 + 1) (Ol p)), Coh (fun τ _ => ∑ i, l.a τ i) P₁ ∧
      (∀ w, cP w ≠ w → ∀ ρ, IsSplitLocalComponent D.q D.M Y w ρ → ρ.Sph → (P₁.loc w).Sph ∧ AutomorphicTensorProduct.sat (P₁.loc w) = {(AutomorphicTensorProduct.sat ρ).prod}) ∧
      IsAttachedAlmostEverywhere ι P₁ r₁ ∧ ∀ g ∈ Gal k, (gen r₁ g).val 0 0 = AutomorphyLiftingStatement.eps p g ^ (∑ i : Fin (n + 1), (i : ℕ)) * (gen r g).val.det := by
  obtain ⟨P₁, hcoh, hsat⟩ := hCD k n gf.bs l D Y pt.pt.irr pt.pt.sph
  have rc : P₁.IsRegularAlgebraicConjSelfDual := ⟨⟨_, hcoh.2.2⟩, hcoh.2.1⟩
  obtain ⟨r₁, h1, h2, h3, h4⟩ := hG k p ι (0 + 1) P₁ (Nat.succ_pos 0) rc
  have hs := (hC k p ι (0 + 1) P₁ r₁ (Nat.succ_pos 0) rc).1
  have hov : ∀ᶠ u in cofinite, u ∉ ovP k p :=
    eventually_cofinite.2 (by simp only [not_not, Set.ofPred_mem_eq]; exact AttachedGaloisRepresentation.finite_placesOver₄)
  have at1 : IsAttachedAlmostEverywhere ι P₁ r₁ := ⟨h1, h2, by
    filter_upwards [hs, hov] with w hw hwo
    exact fun v => h4 w v hwo hw⟩
  refine ⟨P₁, r₁, hcoh, hsat, at1, ?_⟩
  set B : Set (Pl k) := ((S : Set (Pl k)) ∪ ovP k p ∪
    {u | ¬ (cP u ≠ u → ∀ v : UnitarySimilitudeShimura.Over k u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) u (lam u)))}) ∪
    {u | ¬ ∀ v : UnitarySimilitudeShimura.Over k u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r₁ (NormalizedHeckePolynomial (0 + 1) u (AutomorphicTensorProduct.sat (P₁.loc u)))} with hB
  have fB : B.Finite := ((S.finite_toSet.union AttachedGaloisRepresentation.finite_placesOver₄).union (eventually_cofinite.1 pt.att.2.2)).union
    (eventually_cofinite.1 at1.2.2)
  refine DeterminantFrobeniusRelation.det_glob r r₁ _ pt.att.1 h1 fB fun u v φ ⟨hu, hc⟩ hφ => ?_
  have uS : u ∉ (S : Set (Pl k)) := fun h => hu (Or.inl (Or.inl (Or.inl h)))
  have uo : u ∉ ovP k p := fun h => hu (Or.inl (Or.inl (Or.inr h)))
  have ur : cP u ≠ u → ∀ v : UnitarySimilitudeShimura.Over k u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) u (lam u)) :=
    not_not.1 fun h => hu (Or.inl (Or.inr h))
  have ur1 : ∀ v : UnitarySimilitudeShimura.Over k u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r₁ (NormalizedHeckePolynomial (0 + 1) u (AutomorphicTensorProduct.sat (P₁.loc u))) :=
    not_not.1 fun h => hu (Or.inr h)
  obtain ⟨ρ, loc, sph, e⟩ := pt.pt.off u uS hc
  have card := ((AttachedGaloisRepresentation.i_lr I (AttachedGaloisRepresentation.localOrbitalIntegralBasics_holds I) (AttachedGaloisRepresentation.heckePreservesSpherical_holds I) k (n + 1) u (Nat.succ_pos n) ρ loc.1).2.2.2.2.2.2.2 sph).1
  have s1 := (hsat u hc ρ loc sph).2
  rw [e] at s1 card
  have f1 := ur1 v
  rw [s1] at f1
  exact DeterminantFrobeniusRelation.frob_rel ι v r r₁ (lam u) card (ur hc v) f1 (fun h => uo (mem_ovP_of_natCast_mem v h)) hφ

end NonPolarizableAndCovers.DeterminantGlobalComparison
end
end
section
open scoped NumberField Matrix Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.RankOneCrystallineCharacter
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {n : ℕ}

def detRankOneRep (ρ : PadicHodge.LRep p n) : PadicHodge.LRep p 1 := fun g =>
  Units.map (Matrix.scalar (Fin 1) : PadicHodge.Qp p →+* Matrix (Fin 1) (Fin 1) (PadicHodge.Qp p)).toMonoidHom
    (Matrix.GeneralLinearGroup.det (ρ g))

theorem detRankOneRep_val (ρ : PadicHodge.LRep p n) (g : PadicHodge.Γ p) : (detRankOneRep ρ g).val 0 0 = (ρ g).val.det := by
  simp [detRankOneRep]

theorem natCast_qw_eq_qv (w : Pl k) : ((UnitarySimilitudeShimura.qw w : ℕ) : ℂ) = (SymplecticTransfer.qv w : ℂ) := by
  have : (UnitarySimilitudeShimura.qw w : ℝ) = SymplecticTransfer.qv w := by simp [UnitarySimilitudeShimura.qw, SymplecticTransfer.qv, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [← this]
  simp

theorem prod_q {n : ℕ} (w : Pl k) (s : Multiset ℂ) (hs : s.card = n + 1) :
    (s.map fun z => (SymplecticTransfer.qv w : ℂ) ^ ((((n + 1 : ℕ) : ℂ) - 1) / 2) * z).prod =
      (SymplecticTransfer.qv w : ℂ) ^ (∑ i : Fin (n + 1), (i : ℕ)) * s.prod := by
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id', hs, DeterminantFrobeniusRelation.pow_q]

theorem frob_loc (hRD : EichlerShimuraIwahori.RDw) (L : EichlerShimuraIwahori.Laws p) (hDW : EichlerShimuraIwahori.CrystallineFrobeniusDeterminant) (ι : Ql p ≃+* ℂ) {P₁ : Cusp k (Fin (0 + 1))}
    {r₁ : Rep (0 + 1) (Ol p)} {r : Rep (n + 1) (Ol p)} (rc : P₁.IsRegularAlgebraicConjSelfDual) (at1 : IsAttachedAlmostEverywhere ι P₁ r₁)
    (rel : ∀ g ∈ Gal k, (gen r₁ g).val 0 0 = AutomorphyLiftingStatement.eps p g ^ (∑ i : Fin (n + 1), (i : ℕ)) * (gen r g).val.det)
    {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p) {s : Multiset ℂ} (hs : s.card = n + 1) (sph : (P₁.loc w).Sph)
    (hsat : AutomorphicTensorProduct.sat (P₁.loc w) = {s.prod}) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Ql p)) (hA : EichlerShimuraIwahori.HasFrobeniusMatrixAt v r A) :
    ι A.det = (s.map fun z => (SymplecticTransfer.qv w : ℂ) ^ ((((n + 1 : ℕ) : ℂ) - 1) / 2) * z).prod := by
  have hp := DeterminantGlobalComparison.natCast_mem_of_mem_ovP v hw
  obtain ⟨⟨f, hf⟩, -⟩ := hRD p k w v hp
  obtain ⟨j, hj⟩ := LarsenPink.exists_ind v.max hp
  set m := ∑ i : Fin (n + 1), (i : ℕ) with hm
  have F1 := L.det (n + 1) _ _ (detRankOneRep (PadicHodge.localPullbackRep j r)) f A (fun g _ => detRankOneRep_val _ g) (hA j hj f hf)
  have U2 := EichlerShimuraIwahori.RankOneUnitPeriod.hasUnitPeriodEigenvalue_cyclotomic_twist (m : ℤ) (EichlerShimuraIwahori.CyclotomicPeriodFrobenius.hasFrobeniusMatrix_scalar_iff.1 F1) (χ' := PadicHodge.localPullbackRep j r₁) fun g hg => by
    rw [detRankOneRep_val, zpow_natCast, Units.val_pow_eq_pow_val, ← PadicHodge.eps_res j g]
    exact rel _ hg.2
  have D := ((hDW k p ι 0 P₁ r₁ rc at1.1 at1.2.1 at1.2.2 w v hw sph).2 j hj f hf _ (EichlerShimuraIwahori.CyclotomicPeriodFrobenius.hasFrobeniusMatrix_scalar_iff.2 U2)).2
  set c : PadicHodge.Qp p := (((EichlerShimuraIwahori.RankOneUnitPeriod.pUnit (p := p) ^ f) ^ (-(m : ℤ)) : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) with hc
  have e0 : ι (A.det * c) = s.prod := by
    rw [hsat] at D
    simpa [Matrix.det_unique] using D
  have ep : ι c * (SymplecticTransfer.qv w : ℂ) ^ m = 1 := by
    rw [← natCast_qw_eq_qv, hf, hc]
    have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    simp [EichlerShimuraIwahori.RankOneUnitPeriod.pUnit, zpow_neg, p0]
  calc ι A.det = ι A.det * (ι c * (SymplecticTransfer.qv w : ℂ) ^ m) := by rw [ep, mul_one]
    _ = ι (A.det * c) * (SymplecticTransfer.qv w : ℂ) ^ m := by rw [map_mul]; ring
    _ = _ := by rw [e0, prod_q w s hs]; ring

theorem cris_one {P : Ideal Zb} (r r₁ : Rep 1 (Ol p)) (hr : IsRep (Gal k) r)
    (e : ∀ g ∈ Gal k, (gen r₁ g).val 0 0 = (gen r g).val 0 0) (cr : PadicHodge.cris 1 p k P r₁) : PadicHodge.cris 1 p k P r := by
  refine ⟨⟨cr.1.1, cr.1.2.1, cr.1.2.2.1, fun a ha b hb => hr.1 a ha.2 b hb.2, hr.2.mono fun _ h => h.2⟩,
    fun j hj => EichlerShimuraIwahori.CrystallineDeterminantScalar.crys_congr (fun g hg => ?_) (cr.2 j hj)⟩
  refine Units.ext ?_
  ext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  exact e _ hg.2

end NonPolarizableAndCovers.RankOneCrystallineCharacter
end
end
section
open scoped NumberField Matrix Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.DeRhamEigenbasisDeterminant
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem zpow_sum' {Gr ι : Type} [CommGroup Gr] [DecidableEq ι] (a : Gr) (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  refine Finset.induction_on s (by simp) fun x s hx ih => ?_
  rw [Finset.sum_insert hx, Finset.prod_insert hx, zpow_add, ih]

theorem detRankOneRep_deRham_eigenbasis (ρ : PadicHodge.LRep p n) (δ : PadicHodge.Γ p) (w : Fin n → ℤ) (h : PhiModuleTheory.T.DBs ρ δ w) :
    PhiModuleTheory.T.DBs (RankOneCrystallineCharacter.detRankOneRep ρ) δ (fun _ => ∑ l, w l) := by
  obtain ⟨U, M, hU, hM⟩ := h
  let F : PadicHodge.Qp p →+* PadicHodge.BdRPlus p := (PadicHodge.G.fD p).comp (δ⁻¹ : PadicHodge.Γ p).toRingEquiv.toRingHom
  refine ⟨U, Units.map (Matrix.scalar (Fin 1) : PadicHodge.BdRPlus p →+* Matrix (Fin 1) (Fin 1) (PadicHodge.BdRPlus p)).toMonoidHom
    (Matrix.GeneralLinearGroup.det M), hU, fun g hg => ?_⟩
  have e := congrArg Matrix.det (hM g hg)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at e
  have e1 : ((ρ g).val.map fun x => PadicHodge.G.fD p (δ⁻¹ x)).det = PadicHodge.G.fD p (δ⁻¹ (ρ g).val.det) :=
    (RingHom.map_det F _).symm
  have e2 : (M.val.map (PadicHodge.σDp g)).det = PadicHodge.σDp g M.val.det := (RingHom.map_det (PadicHodge.σDp g) _).symm
  have e3 : ∏ l, PadicHodge.G.fD p ((PadicHodge.epsL g ^ w l : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) =
      PadicHodge.G.fD p ((PadicHodge.epsL g ^ (∑ l, w l) : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) := by
    rw [zpow_sum', Units.coe_prod, map_prod]
  rw [e1, e2, e3] at e
  ext a b
  fin_cases a; fin_cases b
  simp [RankOneCrystallineCharacter.detRankOneRep, Matrix.mul_apply]
  simpa using e

theorem sum_exW_eq_sum_add (a : Fin (n + 1) → ℤ) :
    ∑ i, exW a i = ∑ i, a i + ((∑ i : Fin (n + 1), (i : ℕ) : ℕ) : ℤ) := by
  simp only [exW, Finset.sum_add_distrib]
  congr 1
  push_cast
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by rw [Fin.revPerm_apply, Fin.val_rev]; omega

theorem polynomialUnipotentMatrix_one {a b : ℤ} (h : PhiModuleTheory.T.wPol (p := p) (fun _ : Fin 1 => a) = PhiModuleTheory.T.wPol (fun _ : Fin 1 => b)) : a = b := by
  simp only [PhiModuleTheory.T.wPol, Fin.prod_univ_one] at h
  have h2 := Polynomial.C_inj.1 (sub_right_injective h)
  exact_mod_cast h2

end NonPolarizableAndCovers.DeRhamEigenbasisDeterminant
end
end
section
open scoped NumberField Matrix Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.HodgeTateWeightSum
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem sum_hodgeTateWeights_eq (hGl : Glue) (hOne : One) (hLM : LocalDeRhamSenInputs) (ι : Ql p ≃+* ℂ) {l : AlgebraicWeight₂ (A0 k n)} {P₁ : Cusp k (Fin (0 + 1))}
    {r₁ : Rep (0 + 1) (Ol p)} {r : Rep (n + 1) (Ol p)} (unr : UnitaryLift.Unr k) (coh : Coh (fun τ _ => ∑ i, l.a τ i) P₁)
    (at1 : IsAttachedAlmostEverywhere ι P₁ r₁)
    (rel : ∀ g ∈ Gal k, (gen r₁ g).val 0 0 = AutomorphyLiftingStatement.eps p g ^ (∑ i : Fin (n + 1), (i : ℕ)) * (gen r g).val.det)
    {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p) (j : Qb →+* Ql p) (hj : LocalLiftingRing.Induces j v.P) (wt : Fin (n + 1) → ℤ)
    (hd : DRj j r wt) : ∑ i, wt i = ∑ i, exW (l.a (emb ι k j)) i := by
  have hp := DeterminantGlobalComparison.natCast_mem_of_mem_ovP v hw
  set m := ∑ i : Fin (n + 1), (i : ℕ) with hm
  have ex1 := hOne k p ι P₁ _ r₁ unr coh at1 w v hw
  have G1 := hGl p (0 + 1) k v.P r₁ v.max hp at1.1
  obtain ⟨w1, d1, e1⟩ := (G1.1 _).1 ex1 j hj
  have hU : IsOpen (PadicHodge.localGaloisComap j k v.P : Set (PadicHodge.Γ p)) := (ex1.2 j hj).1.1.1
  have dd := DeRhamEigenbasisDeterminant.detRankOneRep_deRham_eigenbasis (PadicHodge.localPullbackRep j r) 1 wt hd
  have tw := (hLM p).1.twist 1 _ (RankOneCrystallineCharacter.detRankOneRep (PadicHodge.localPullbackRep j r)) (PadicHodge.localPullbackRep j r₁) (m : ℤ) 1 _ hU (fun g hg => by
    ext a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, Matrix.smul_apply, smul_eq_mul, RankOneCrystallineCharacter.detRankOneRep_val, zpow_natCast,
      Units.val_pow_eq_pow_val, ← PadicHodge.eps_res j g]
    exact rel _ hg.2) dd
  have s1 := G1.2.1 j w1 hj d1
  have s2 := G1.2.1 j _ hj tw
  have u := (G1.2.2.1 j hj).unique s1 s2
  have w10 : w1 0 = ∑ i, l.a (emb ι k j) i := by
    have hm0 : w1 0 ∈ Finset.univ.val.map (exW ((fun τ (_ : Fin (0 + 1)) => ∑ i, l.a τ i) (emb ι k j))) := by
      rw [e1]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 hm0
    rw [← hi]
    fin_cases i
    simp [exW]
  have hw1 : w1 = fun _ => w1 0 := funext fun i => by fin_cases i; rfl
  rw [hw1] at u
  have := DeRhamEigenbasisDeterminant.polynomialUnipotentMatrix_one u
  rw [DeRhamEigenbasisDeterminant.sum_exW_eq_sum_add, ← w10, this]
  ring

end NonPolarizableAndCovers.HodgeTateWeightSum
end
end
section
open scoped NumberField Matrix Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.RankOneDeRhamWeight
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime]

theorem exD_of_rankOne_entry_eq (hGl : Glue) (hOne : One) (ι : Ql p ≃+* ℂ) {l : AlgebraicWeight₂ (A0 k 0)} {P₁ : Cusp k (Fin (0 + 1))}
    {r₁ r : Rep (0 + 1) (Ol p)} (unr : UnitaryLift.Unr k) (coh : Coh (fun τ _ => ∑ i, l.a τ i) P₁) (at1 : IsAttachedAlmostEverywhere ι P₁ r₁)
    (hr : IsRep (Gal k) r) (e : ∀ g ∈ Gal k, (gen r₁ g).val 0 0 = (gen r g).val 0 0) {w : Pl k} (v : UnitarySimilitudeShimura.Over k w)
    (hw : w ∈ ovP k p) : ExD ι l.a v.P r := by
  have hp := DeterminantGlobalComparison.natCast_mem_of_mem_ovP v hw
  have ex1 := hOne k p ι P₁ _ r₁ unr coh at1 w v hw
  have G := hGl p (0 + 1) k v.P r v.max hp hr
  have G1 := hGl p (0 + 1) k v.P r₁ v.max hp at1.1
  have hX : ∀ g ∈ Gal k, gen r g = 1 * gen r₁ g * 1⁻¹ := fun g hg => by
    rw [one_mul, inv_one, mul_one]
    refine Units.ext ?_
    ext a b
    fin_cases a; fin_cases b
    exact (e g hg).symm
  have ea : ∀ τ : k →+* ℂ, exW ((fun τ (_ : Fin (0 + 1)) => ∑ i, l.a τ i) τ) = exW (l.a τ) := fun τ => by
    funext i
    fin_cases i
    simp [exW]
  refine (G.1 _).2 fun j hj => ?_
  obtain ⟨w1, d1, e1⟩ := (G1.1 _).1 ex1 j hj
  refine ⟨w1, (G1.2.2.2 k r 1 inferInstance hX j hj).1 w1 d1, ?_⟩
  rw [← e1, ea]

theorem determinantWeightsOfRankOne_holds₂ : DeterminantWeightsOfRankOne := by
  intro I hG hC hPL hLF hDW hLM hGl hCD hOne k _ _ p _ ι n l D S T Y lam α r gf pl pt w v hw
  obtain ⟨P₁, r₁, coh, hsat, at1, rel⟩ := DeterminantGlobalComparison.glob I hG hC hCD ι gf pt
  have rc : P₁.IsRegularAlgebraicConjSelfDual := ⟨⟨_, coh.2.2⟩, coh.2.1⟩
  have unr : UnitaryLift.Unr k := gf.bs.1.1
  refine ⟨fun j wt hj hd => HodgeTateWeightSum.sum_hodgeTateWeights_eq hGl hOne hLM ι unr coh at1 rel v hw j hj wt hd, fun hn => ?_,
    fun ρ loc sph => ?_⟩
  · subst hn
    exact exD_of_rankOne_entry_eq hGl hOne ι unr coh at1 pt.att.1 (fun g hg => by rw [rel g hg]; simp [Matrix.det_unique]) v hw
  · obtain ⟨sph1, s1⟩ := hsat w (gf.spl w hw) ρ loc sph
    have card := ((AttachedGaloisRepresentation.i_lr I (AttachedGaloisRepresentation.localOrbitalIntegralBasics_holds I) (AttachedGaloisRepresentation.heckePreservesSpherical_holds I) k (n + 1) w (Nat.succ_pos n) ρ loc.1).2.2.2.2.2.2.2 sph).1
    refine ⟨fun hn => ?_, fun A hA => RankOneCrystallineCharacter.frob_loc hLF.1 (hLF.2 p).1 hDW ι rc at1 rel v hw card sph1 s1 A hA⟩
    subst hn
    exact RankOneCrystallineCharacter.cris_one r r₁ pt.att.1 (fun g hg => by rw [rel g hg]; simp [Matrix.det_unique])
      ((hDW k p ι 0 P₁ r₁ rc at1.1 at1.2.1 at1.2.2 w v hw sph1).1 rfl)

end NonPolarizableAndCovers.RankOneDeRhamWeight
end
end
section

theorem NonPolarizableAndCovers.determinantWeightsOfRankOne_holds : NonPolarizableAndCovers.DeterminantWeightsOfRankOne := NonPolarizableAndCovers.RankOneDeRhamWeight.determinantWeightsOfRankOne_holds₂
end
