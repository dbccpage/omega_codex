import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.ParabolicSubgroups
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.Statements
import Gln.Functoriality.SmallRank.TraceFormula.DivisionAlgebraLattices.HarmonicCochains
import Gln.Functoriality.SmallRank.RealGroups.RelativeLieCohomology.HarmonicCochain
import Gln.Reciprocity.RegularWeight.RealGroups.ComplexPlace.MatrixCoefficients
import Gln.Functoriality.SmallRank.RealGroups.UnitaryCohomology.ProductLaplacians
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.Products
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.UnitaryQuotient
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.IsobaricSums
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.SpectralLocalisation
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.ProductAtInfinity
section
open scoped NumberField Matrix Topology Classical InnerProductSpace
open ContinuousLinearMap (adjoint)
open NumberField MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicCohomology.HarmonicModuleWeights
open UnitaryBaseChange UnitaryBaseChange.FlathDecompositionLemmas LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange.HarmonicDataCorrespondence
section
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {g : Glob G Gf}
  {S : Sym G A ι κ} {w : S.CoefficientSystem δ} {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)}
theorem co_of (h : AutomorphicCohomology.Harm w g M i) (y) : i y ∈ w.RelativeLieCochains g.π1 := ((h.range _).1 ⟨y, rfl⟩).1
theorem mem_smooth_of_harmonic (h : AutomorphicCohomology.Harm w g M i) (y p) : i y p ∈ OpenFixedVectors g.π g.j2 := (((h.range _).1 ⟨y, rfl⟩).2 p).1
theorem adj_ne (h : AutomorphicCohomology.Harm w g M i) (lg : HasCompactOpenSubgroupBasis Gf) {Z} (hZ : g.π.IrrSub Z) {X} (o : IsArchComponent g X Z) {y} (hy : ∀ p, i y p ∈ Z) {p}
    (h0 : i y p ≠ 0) : ∃ T : JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2, adjoint (lf hZ T) (i y p) ≠ 0 := by
  obtain ⟨ip, P⟩ := pk' g lg hZ o
  obtain ⟨m, e, he⟩ := expand hZ P lg (i y) hy (mem_smooth_of_harmonic h y)
  by_contra! hc
  refine h0 ?_
  rw [← he p]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [hc (e a), map_zero]
theorem closedH (h : AutomorphicCohomology.Harm w g M i) (lg : HasCompactOpenSubgroupBasis Gf) {Z} (hZ : g.π.IrrSub Z) {X} (o : IsArchComponent g X Z)
    (hy : ∃ y, y ≠ 0 ∧ ∀ p, i y p ∈ Z) {c} (hc : c ∈ w.RelativeLieCochains (ur X)) (sm : ∀ p, S.SmV (ur X) (c p)) :
    w.d (ur X) c = 0 := by
  obtain ⟨ip, P⟩ := pk' g lg hZ o
  have := P.irr.1
  obtain ⟨T, T0⟩ := exists_ne (0 : JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2)
  have cl := (h.closed Z hZ hy _ (lf_comp_mem_chevalleyEilenbergAlgebra hZ T hc) fun p => ⟨lift_apply_mem hZ T _, (lift_eventually_fixed hZ T).mono fun _ e => e _⟩).2
  have dm := d_map (π := ur X) (π' := g.π1) w (lf hZ T) (fun x v => lf_mem_HomG hZ T x v) (c := c) sm
  funext p
  exact eq_zero_of_lf_eq_zero hZ P T0 (by have := congrFun (dm.symm.trans cl) p; simpa using this)
theorem cochains_archComponent_ne_bot (h : AutomorphicCohomology.Harm w g M i) (lg : HasCompactOpenSubgroupBasis Gf) {Z} (hZ : g.π.IrrSub Z) {X} (o : IsArchComponent g X Z) {y} (y0 : y ≠ 0) (hy : ∀ p, i y p ∈ Z) :
    w.RelativeLieCochains (ur X) ≠ ⊥ := by
  obtain ⟨p, hp⟩ : ∃ p, i y p ≠ 0 := by
    by_contra! c
    exact y0 (h.inj ((funext c).trans (map_zero _).symm))
  obtain ⟨T, hT⟩ := adj_ne h lg hZ o hy hp
  exact (Submodule.ne_bot_iff _).2 ⟨_, adj_co hZ T (co_of h y), fun e => hT (congrFun e p)⟩
theorem trans_H (h : AutomorphicCohomology.Harm w g M i) (lg : HasCompactOpenSubgroupBasis Gf) {Z} (hZ : g.π.IrrSub Z) {X} (T : JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2) (T0 : T ≠ 0)
    {c} (hc : c ∈ w.RelativeLieCochains (ur X)) (c0 : c ≠ 0) (sm : ∀ p, S.SmV (ur X) (c p))
    (ca : ∀ p, ∑ j, S.DL (ur X) (S.Y j) (S.DL (ur X) (S.Y j) (c p)) - ∑ a, S.DL (ur X) (S.X a) (S.DL (ur X) (S.X a) (c p)) = (w.cas : ℂ) • c p) :
    ∃ y, y ≠ 0 ∧ ∀ p, i y p ∈ Z := by
  have o := LocallySymmetricDeRham.CommutingSl2Cochains.isArchComponent_of_ne_zero T0
  obtain ⟨ip, P⟩ := pk' g lg hZ o
  have hT : ∀ a u, lf hZ T ((ur X).ρ a u) = g.π1.ρ a (lf hZ T u) := fun a u => lf_mem_HomG hZ T a u
  obtain ⟨y, hy⟩ := (h.range _).2 ⟨lf_comp_mem_chevalleyEilenbergAlgebra hZ T hc, fun p => ⟨(lift_eventually_fixed hZ T).mono fun _ e => e _,
    smoothVector_map (S := S) (π := ur X) (π' := g.π1) (lf hZ T) hT (sm p),
    casimir_eigenvector_map_intertwiner (S := S) (π := ur X) (π' := g.π1) (lf hZ T) hT (sm p) (ca p)⟩⟩
  refine ⟨y, fun e => c0 (funext fun p => ?_), fun p => ?_⟩
  · refine eq_zero_of_lf_eq_zero hZ P T0 ?_
    have := congrFun hy p
    rw [e, map_zero] at this
    simpa using this.symm
  · rw [hy]; exact lift_apply_mem hZ T _
end
end AutomorphicCohomology.HarmonicModuleWeights
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker InnerProductSpace Matrix.Norms.Operator
open ContinuousLinearMap (adjoint)
open NumberField MeasureTheory Filter
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
namespace AutomorphicCohomology.WeightValuesAtPlace
open UnitaryBaseChange.FlathDecompositionLemmas UnitaryBaseChange.SP
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)] {l : GeneralLinearWeight E (n + 1)}
theorem place (hP : CuspFormPurity) (hL : TemperedPrincipalSeriesCochains) (u : GeneralLinearDatum l) (i : (A0 E n).I) {Y : SymplecticTransfer.URep (GL (Fin (n + 1)) ℂ)} {u₀ : Y.E} {φ} (u0 : u₀ ≠ 0)
    (hφ : AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ) (bd : ∀ p ∈ φ, |p.2.re| < 1 / 2)
    (hp : AutomorphicRepresentationsGL.pz φ = entryMultiset (fun j => -((l.a (AutomorphicRepresentationsGL.coE i) j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + ((l.ex / 2 : ℝ) : ℂ)))
    (hq : AutomorphicRepresentationsGL.antiholomorphicExponents φ = entryMultiset (fun j => -((l.a (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + ((l.ex / 2 : ℝ) : ℂ))) :
    (u.c i).RelativeLieCochains (LocalHarmonicAnalysis.ur Y) ≠ ⊥ ∧ (complexGLSymmetricSpace (n + 1)).CasimirActsByScalar (LocalHarmonicAnalysis.ur Y) (u.c i).cas ∧
      ∀ x ∈ (u.c i).RelativeLieCochains (LocalHarmonicAnalysis.ur Y), ∀ p, x p ≠ 0 → (n + 1) * (n + 1 - 1) / 2 ≤ p.1.card ∧ p.1.card ≤ (n + 1) * (n + 1 + 1) / 2 := by
  obtain ⟨h1, h2⟩ := hP (n + 1) Y u₀ φ _ _ (l.ex / 2) u0 (l.anti _) (l.anti _) hφ bd hp hq (Nat.succ_pos n)
  refine hL (n + 1) (l.dN i) (l.dN' i) _ _ (l.ξ i) (l.ξ' i) l.ex (u.c i) Y u₀ (l.anti _) (l.anti _) (l.hw i) (l.hw' i) (u.cW i) (fun j => ?_) u0 (h2 ▸ hφ)
  rw [h1 j]; ring
theorem vals (u : GeneralLinearDatum l) {Zs Pi y} (cor : u.d.cor Zs Pi) (y0 : y ≠ 0) (hy : ∀ p, u.i y p ∈ Zs) {X} (o : IsArchComponent u.d.g X Zs)
    (i : (A0 E n).I) {Y} (oY : OccursAlongFactor₂ X i Y) {u₀ : Y.E} (u0 : u₀ ≠ 0) {φ} (hφ : AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ) :
    AutomorphicRepresentationsGL.pz φ = entryMultiset (fun j => -((l.a (AutomorphicRepresentationsGL.coE i) j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + ((l.ex / 2 : ℝ) : ℂ)) ∧
    AutomorphicRepresentationsGL.antiholomorphicExponents φ = entryMultiset (fun j => -((l.a (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + ((l.ex / 2 : ℝ) : ℂ)) := by
  have hZ := (u.comparisonCondition.irr _ _ cor).1
  haveI := complexGL_haar_isMulRightInvariant (n + 1) (Measure.haar : Measure (GL (Fin (n + 1)) ℂ))
  obtain ⟨T, hT, T0⟩ := oY
  obtain ⟨c1, c2⟩ := UnitaryBaseChange.Sw.wt_gen (fun _ : (A0 E n).I => (Measure.haar : Measure (GL (Fin (n + 1)) ℂ))) (Measure.pi fun _ : (A0 E n).I => Measure.haar)
    (w := u.c) X (HarmonicModuleWeights.cochains_archComponent_ne_bot u.harm u.finiteAdelicGLGroupData hZ o y0 hy) (fun c hc sm => HarmonicModuleWeights.closedH u.harm u.finiteAdelicGLGroupData hZ o ⟨y, y0, hy⟩ hc sm) i Y hT T0
  have := GelfandInvariantValues.w3N (l.hw i) (l.hw' i) (u.c i) (u.cW i) Y c1 c2 u₀ u0 φ hφ
  simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using this
end AutomorphicCohomology.WeightValuesAtPlace
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker InnerProductSpace Matrix.Norms.Operator
open ContinuousLinearMap (adjoint)
open NumberField MeasureTheory Filter
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
namespace AutomorphicCohomology.InfinityTypeDegree
open UnitaryBaseChange.FlathDecompositionLemmas UnitaryBaseChange.SP AutomorphicCohomology.WeightValuesAtPlace
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)] {l : GeneralLinearWeight E (n + 1)}
theorem inf_twAbs_real {N : ℕ} (Pi : Cusp E (Fin N)) (t : ℝ) (τ : E →+* ℂ) :
    (Pi.twAbs (t : ℂ)).inf τ = (Pi.inf τ).map (· + (t : ℂ)) := by
  let w : AutomorphicRepresentationsGL.CP E := ⟨InfinitePlace.mk τ, IsTotallyComplex.isComplex _⟩
  have a1 : ∀ τ', τ' = w.1.embedding → (Pi.twAbs (t : ℂ)).inf τ' = (Pi.inf τ').map (· + (t : ℂ)) := by
    rintro _ rfl
    rw [RankinSelbergTheory.UnitaryExponents.inf_emb, RankinSelbergTheory.UnitaryExponents.inf_emb, TotallyRealFunctoriality.complexParameter_twAbs]
    simp only [AutomorphicRepresentationsGL.pz, Multiset.map_map, Function.comp]
    exact Multiset.map_congr rfl fun a _ => by ring
  have a2 : ∀ τ', τ' = ComplexEmbedding.conjugate w.1.embedding → (Pi.twAbs (t : ℂ)).inf τ' = (Pi.inf τ').map (· + (t : ℂ)) := by
    rintro _ rfl
    rw [RankinSelbergTheory.UnitaryExponents.inf_conj, RankinSelbergTheory.UnitaryExponents.inf_conj, TotallyRealFunctoriality.complexParameter_twAbs]
    simp only [AutomorphicRepresentationsGL.antiholomorphicExponents, Multiset.map_map, Function.comp]
    exact Multiset.map_congr rfl fun a _ => by ring
  rcases InfinitePlace.embedding_mk_eq τ with e | e
  · exact a1 τ e.symm
  · refine a2 τ ?_
    show τ = ComplexEmbedding.conjugate (InfinitePlace.mk τ).embedding
    rw [e]
    exact (star_star τ).symm
theorem inf_val (u : GeneralLinearDatum l) {Zs Pi y} (cor : u.d.cor Zs Pi) (y0 : y ≠ 0) (hy : ∀ p, u.i y p ∈ Zs) (τ : E →+* ℂ) :
    Pi.inf τ = entryMultiset (fun j => -((l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + ((l.ex / 2 : ℝ) : ℂ)) := by
  have hZ := (u.comparisonCondition.irr _ _ cor).1
  obtain ⟨X, o⟩ := FlathDecompositionLemmas.exX u.d.g u.finiteAdelicGLGroupData hZ
  let i : (A0 E n).I := ⟨InfinitePlace.mk τ, IsTotallyComplex.isComplex _⟩
  obtain ⟨Y, oY, u₀, u0, φ, hφ⟩ := u.comparisonCondition.occ _ _ cor X o i
  obtain ⟨b1, b2, -⟩ := u.comparisonCondition.inf _ _ cor X o i Y oY u₀ u0 φ hφ
  obtain ⟨v1, v2⟩ := vals u cor y0 hy o i oY u0 hφ
  have k1 : ∀ τ', τ' = AutomorphicRepresentationsGL.coE i → Pi.inf τ' = entryMultiset (fun j => -((l.a τ' j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + ((l.ex / 2 : ℝ) : ℂ)) := by
    rintro _ rfl; exact b1.trans v1
  have k2 : ∀ τ', τ' = ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) → Pi.inf τ' = entryMultiset (fun j => -((l.a τ' j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + ((l.ex / 2 : ℝ) : ℂ)) := by
    rintro _ rfl; exact b2.trans v2
  rcases InfinitePlace.embedding_mk_eq τ with e | e
  · exact k1 τ e.symm
  · refine k2 τ ?_
    show τ = ComplexEmbedding.conjugate (InfinitePlace.mk τ).embedding
    rw [e]
    exact (star_star τ).symm
theorem wt_of (u : GeneralLinearDatum l) {Zs Pi y} (cor : u.d.cor Zs Pi) (y0 : y ≠ 0) (hy : ∀ p, u.i y p ∈ Zs) : (Pi.twAbs (-l.ex / 2)).Wt l.a := fun τ => by
  refine ⟨l.anti τ, ?_⟩
  rw [show (-(l.ex : ℂ) / 2) = ((-l.ex / 2 : ℝ) : ℂ) by push_cast; ring, inf_twAbs_real, inf_val u cor y0 hy τ]
  simp only [entryMultiset, Multiset.map_map, Function.comp]
  exact Multiset.map_congr rfl fun j _ => by push_cast; ring
section gen
variable {N : ℕ} {I : Type} [Fintype I] [LinearOrder I] {f : I → Type} [∀ i, Fintype (f i)] [∀ i, DecidableEq (f i)]
theorem deg_gen (c : ∀ i, (complexGLSymmetricSpace N).CoefficientSystem (f i)) (X : SymplecticTransfer.URep (I → GL (Fin N) ℂ)) {x}
    (hx : x ∈ (Sym.CoefficientSystem.pi (fun _ => complexGLSymmetricSpace N) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign N _) c).RelativeLieCochains (ur X)) {P e} (h0 : x (P, e) ≠ 0) (b1 b2 : ℕ)
    (key : ∀ i, ∃ Y : SymplecticTransfer.URep (GL (Fin N) ℂ), (∃ T ∈ UnitaryBaseChange.Sw.FactorIntertwiners X (i := i) Y, T ≠ 0) ∧
      ∀ z ∈ (c i).RelativeLieCochains (ur Y), ∀ p, z p ≠ 0 → b1 ≤ p.1.card ∧ p.1.card ≤ b2) :
    Fintype.card I * b1 ≤ P.card ∧ P.card ≤ Fintype.card I * b2 := by
  have hsl := (Sym.CoefficientSystem.pi_mem_Co _ _ _ _ c (ur X) x).1 hx
  have k2 : ∀ i, b1 ≤ (fe P i).card ∧ (fe P i).card ≤ b2 := fun i => by
    obtain ⟨Y, ⟨T0, hT0, n0⟩, hY⟩ := key i
    have v0 : slc x (fe P) e i (fe P i, e i) ≠ 0 := by rw [SP.slc_fe_self]; exact h0
    obtain ⟨T', hT', h'⟩ : ∃ T' ∈ UnitaryBaseChange.Sw.FactorIntertwiners X Y, adjoint T' (slc x (fe P) e i (fe P i, e i)) ≠ 0 := by
      by_contra! q
      exact v0 (UnitaryBaseChange.Sw.sep X hT0 n0 q)
    have hm := co_map (c i) (π := πi (ur X) i) (π' := ur Y) (adjoint T').toLinearMap
      (fun g z => adj_tw T' _ _ (fun t => hT' g t) z) (hsl i (fe P) e)
    exact hY _ hm _ h'
  have c1 := Finset.card_nsmul_le_sum Finset.univ (fun i => (fe P i).card) _ fun i _ => (k2 i).1
  have c2 := Finset.sum_le_card_nsmul Finset.univ (fun i => (fe P i).card) _ fun i _ => (k2 i).2
  rw [← card_eq_sum_card_sigmaFinsetEquiv, Finset.card_univ, smul_eq_mul] at c1 c2
  exact ⟨c1, c2⟩
end gen
set_option maxHeartbeats 1600000 in
theorem deg (hP : CuspFormPurity) (hL : TemperedPrincipalSeriesCochains) (u : GeneralLinearDatum l) {Zs Pi y} (cor : u.d.cor Zs Pi) (y0 : y ≠ 0) (hy : ∀ p, u.i y p ∈ Zs) (p) (hp : u.i y p ≠ 0) :
    cohomologyBottomDegree E (n + 1) ≤ p.1.card ∧ p.1.card ≤ cohomologyBottomDegree E (n + 1) + lz E (n + 1) + 1 := by
  have hZ := (u.comparisonCondition.irr _ _ cor).1
  obtain ⟨X, o⟩ := FlathDecompositionLemmas.exX u.d.g u.finiteAdelicGLGroupData hZ
  obtain ⟨P, e⟩ := p
  obtain ⟨T, hT⟩ := HarmonicModuleWeights.adj_ne u.harm u.finiteAdelicGLGroupData hZ o hy hp
  have hc := adj_co (w := u.w) hZ T (HarmonicModuleWeights.co_of u.harm y)
  obtain ⟨c1, c2⟩ := deg_gen u.c X hc (P := P) (e := e) hT ((n + 1) * (n + 1 - 1) / 2) ((n + 1) * (n + 1 + 1) / 2) fun i => by
    obtain ⟨Y, oY, u₀, u0, φ, hφ⟩ := u.comparisonCondition.occ _ _ cor X o i
    obtain ⟨-, -, bd⟩ := u.comparisonCondition.inf _ _ cor X o i Y oY u₀ u0 φ hφ
    obtain ⟨v1, v2⟩ := vals u cor y0 hy o i oY u0 hφ
    exact ⟨Y, oY, (place hP hL u i u0 hφ bd v1 v2).2.2⟩
  have e2 : (n + 1) * (n + 1 + 1) / 2 = (n + 1) * (n + 1 - 1) / 2 + (n + 1) := by
    have : (n + 1) * (n + 1 + 1) = (n + 1) * (n + 1 - 1) + (n + 1) * 2 := by simp only [Nat.add_sub_cancel]; ring
    rw [this, Nat.add_mul_div_right _ _ (by norm_num)]
  have ec : Fintype.card (A0 E n).I = Fintype.card (AutomorphicRepresentationsGL.CP E) := Fintype.card_congr (Equiv.refl _)
  rw [ec] at c1 c2
  rw [e2, mul_add] at c2
  simp only [cohomologyBottomDegree, lz]
  refine ⟨c1, ?_⟩
  show P.card ≤ _
  omega
end AutomorphicCohomology.InfinityTypeDegree
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker InnerProductSpace Matrix.Norms.Operator
open ContinuousLinearMap (adjoint)
open NumberField MeasureTheory Filter
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
namespace AutomorphicCohomology.HalfSumEmbeddings
section iso
variable {I : Type} [DecidableEq I] {G : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)]
theorem iso_of (X : SymplecticTransfer.URep (∀ i, G i)) (i : I) (Y : SymplecticTransfer.URep (G i)) {T₀} (h₀ : T₀ ∈ BoundedIntertwiners Y (ur X) (MonoidHom.mulSingle G i)) (n₀ : T₀ ≠ 0) :
    (⨆ T ∈ BoundedIntertwiners Y ((ur X).comp (MonoidHom.mulSingle G i) (continuous_mulSingle (A := G) i)) (MonoidHom.id _),
      LinearMap.range T.toLinearMap).topologicalClosure = ⊤ := by
  set S : Submodule ℂ X.E := ⨆ T ∈ BoundedIntertwiners Y ((ur X).comp (MonoidHom.mulSingle G i) (continuous_mulSingle (A := G) i)) (MonoidHom.id _),
      LinearMap.range T.toLinearMap with hS
  have inv : ∀ g, ∀ v ∈ S, X.ρ g v ∈ S := fun g v hv => by
    have hle : S ≤ S.comap (X.ρ g).toLinearEquiv.toLinearMap := iSup₂_le fun T hT => by
      rintro _ ⟨u, rfl⟩
      let g' : ∀ i, G i := Function.update g i 1
      have eg : g = g' * Pi.mulSingle i (g i) := by
        funext j
        by_cases e : j = i
        · subst e; simp [g']
        · simp [g', e]
      have cm : ∀ x : G i, g' * Pi.mulSingle i x = Pi.mulSingle i x * g' := fun x => by
        funext j
        by_cases e : j = i
        · subst e; simp [g']
        · simp [g', e]
      let T' : Y.E →L[ℂ] X.E := (X.ρ g').toContinuousLinearEquiv.toContinuousLinearMap ∘L T
      have hT' : T' ∈ BoundedIntertwiners Y ((ur X).comp (MonoidHom.mulSingle G i) (continuous_mulSingle (A := G) i)) (MonoidHom.id _) := fun x z => by
        show X.ρ g' (T (Y.ρ x z)) = X.ρ (Pi.mulSingle i x) (X.ρ g' (T z))
        have := hT x z
        rw [show T (Y.ρ x z) = X.ρ (Pi.mulSingle i x) (T z) from this]
        have mm : ∀ (a b : ∀ i, G i) (v : X.E), X.ρ a (X.ρ b v) = X.ρ (a * b) v := fun a b v => by rw [map_mul]; rfl
        rw [mm, mm, cm]
      have e1 : X.ρ g (T u) = T' (Y.ρ (g i) u) := by
        show _ = X.ρ g' (T (Y.ρ (g i) u))
        rw [show T (Y.ρ (g i) u) = X.ρ (Pi.mulSingle i (g i)) (T u) from hT (g i) u]
        conv_lhs => rw [eg, map_mul]
        rfl
      show X.ρ g (T u) ∈ S
      rw [e1]
      exact Submodule.mem_iSup_of_mem T' (Submodule.mem_iSup_of_mem hT' ⟨_, rfl⟩)
    exact hle hv
  have inv2 : ∀ g, ∀ v ∈ S.topologicalClosure, X.ρ g v ∈ S.topologicalClosure := fun g v hv =>
    map_mem_closure (X.ρ g).continuous hv fun x hx => inv g x hx
  rcases X.irr _ (Submodule.isClosed_topologicalClosure _) inv2 with e | e
  · exfalso
    apply n₀
    ext u
    have h1 : T₀ u ∈ S := by
      have hT : T₀ ∈ BoundedIntertwiners Y ((ur X).comp (MonoidHom.mulSingle G i) (continuous_mulSingle (A := G) i)) (MonoidHom.id _) := h₀
      exact Submodule.mem_iSup_of_mem T₀ (Submodule.mem_iSup_of_mem hT ⟨_, rfl⟩)
    have h2 := Submodule.le_topologicalClosure _ h1
    rw [e] at h2
    simpa using h2
  · exact e
end iso
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem rho_sum (q : ℕ) : ∑ a : Fin q, AutomorphicRepresentationsGL.rhoB q a = 0 := by
  have h : ∀ q : ℕ, ∑ a : Fin q, ((a : ℕ) : ℂ) = (q : ℂ) * ((q : ℂ) - 1) / 2 := fun q => by
    induction q with
    | zero => simp
    | succ q ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; push_cast; ring
  simp only [AutomorphicRepresentationsGL.rhoB, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h]
  ring
theorem sum_emb {M : Type} [AddCommMonoid M] (f : (E →+* ℂ) → M) :
    ∑ τ, f τ = ∑ w : AutomorphicRepresentationsGL.CP E, (f w.1.embedding + f (ComplexEmbedding.conjugate w.1.embedding)) := by
  let σ : AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → (E →+* ℂ) := Sum.elim (fun w => w.1.embedding) (fun w => ComplexEmbedding.conjugate w.1.embedding)
  have key : ∀ w w' : AutomorphicRepresentationsGL.CP E, w.1.embedding ≠ ComplexEmbedding.conjugate w'.1.embedding := fun w w' e => by
    have h1 : w.1 = w'.1 := by
      have := congrArg InfinitePlace.mk e
      rwa [InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding, InfinitePlace.mk_embedding] at this
    have h2 : w = w' := Subtype.ext h1
    subst h2
    exact InfinitePlace.not_isReal_iff_isComplex.2 w.2 (InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 e.symm))
  have bij : Function.Bijective σ := by
    refine ⟨?_, fun τ => ?_⟩
    · rintro (a | a) (b | b) e
      · exact congrArg _ (Subtype.ext (by simpa [σ] using congrArg InfinitePlace.mk e))
      · exact (key a b e).elim
      · exact (key b a e.symm).elim
      · have h := congrArg InfinitePlace.mk e
        simp only [σ, Sum.elim_inr, InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding] at h
        exact congrArg _ (Subtype.ext h)
    · let w : AutomorphicRepresentationsGL.CP E := ⟨InfinitePlace.mk τ, IsTotallyComplex.isComplex _⟩
      rcases InfinitePlace.embedding_mk_eq τ with e | e
      · exact ⟨Sum.inl w, e⟩
      · refine ⟨Sum.inr w, ?_⟩
        show ComplexEmbedding.conjugate (InfinitePlace.mk τ).embedding = τ
        rw [e]
        exact star_star τ
  rw [← (Equiv.ofBijective σ bij).sum_comp, Fintype.sum_sum_type, Finset.sum_add_distrib]
  rfl
end AutomorphicCohomology.HalfSumEmbeddings
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker InnerProductSpace Matrix.Norms.Operator
open ContinuousLinearMap (adjoint)
open NumberField MeasureTheory Filter
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
namespace AutomorphicCohomology.ArchimedeanComponent
open UnitaryBaseChange.FlathDecompositionLemmas UnitaryBaseChange.SP AutomorphicCohomology.WeightValuesAtPlace AutomorphicCohomology.InfinityTypeDegree AutomorphicCohomology.HalfSumEmbeddings
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} {l : GeneralLinearWeight E (n + 1)}
theorem inf_arch {Pi : Cusp E (Fin (n + 1))} (hw : Pi.Wt l.a) (τ : E →+* ℂ) :
    (Pi.twAbs ((l.ex : ℂ) / 2)).inf τ = entryMultiset (fun j => -((l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + ((l.ex / 2 : ℝ) : ℂ)) := by
  rw [show ((l.ex : ℂ) / 2) = ((l.ex / 2 : ℝ) : ℂ) by push_cast; rfl, inf_twAbs_real, (hw τ).2]
  simp only [entryMultiset, Multiset.map_map, Function.comp]
theorem triv_arch {Pi : Cusp E (Fin (n + 1))} (hw : Pi.Wt l.a) : SimpleTraceFormula.Triv (Real.log 2) (Pi.twAbs ((l.ex : ℂ) / 2)) := by
  obtain ⟨s, hs⟩ := (Pi.twAbs ((l.ex : ℂ) / 2)).2.1
  have e := TwistedTraceFormula.S.IsobaricInfinityTypes.cen_sum _ hs
  haveI : IsEmpty (AutomorphicRepresentationsGL.RP E) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  have s1 : ∀ τ, ((Pi.twAbs ((l.ex : ℂ) / 2)).inf τ).sum = -∑ j, (l.a τ j : ℂ) + ((n + 1 : ℕ) : ℂ) * ((l.ex / 2 : ℝ) : ℂ) := fun τ => by
    rw [inf_arch hw]
    show ∑ j, (-((l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + ((l.ex / 2 : ℝ) : ℂ)) = _
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, rho_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [s1, Finset.univ_eq_empty, Finset.sum_empty, zero_add, Finset.sum_add_distrib, Finset.sum_neg_distrib] at e
  have e2 := sum_emb (E := E) fun τ => ∑ j, (l.a τ j : ℂ)
  have hc : (0 : ℝ) < Fintype.card (AutomorphicRepresentationsGL.CP E) := by
    haveI : Nonempty (AutomorphicRepresentationsGL.CP E) := by
      obtain ⟨v⟩ : Nonempty (InfinitePlace E) := inferInstance
      exact ⟨⟨v, IsTotallyComplex.isComplex v⟩⟩
    exact_mod_cast Fintype.card_pos
  have hR : (∑ τ, ∑ j, (l.a τ j : ℝ)) = l.ex * (((n + 1 : ℕ) : ℝ) * Fintype.card (AutomorphicRepresentationsGL.CP E)) := by
    rw [GeneralLinearWeight.ex, div_mul_cancel₀]
    positivity
  have hR' : (∑ τ, ∑ j, (l.a τ j : ℂ)) = (l.ex : ℂ) * (((n + 1 : ℕ) : ℂ) * Fintype.card (AutomorphicRepresentationsGL.CP E)) := by
    have := congrArg (fun x : ℝ => (x : ℂ)) hR
    simpa using this
  have s0 : s = 0 := by
    rw [e]
    rw [Finset.sum_add_distrib] at e2
    rw [hR'] at e2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast at e2 ⊢
    linear_combination e2
  exact ⟨s, hs, by rw [s0]; simp⟩
theorem exists_smooth_cochain_ne_zero {δ : Type} [Fintype δ] [DecidableEq δ] {N : ℕ} (w : (complexGLSymmetricSpace N).CoefficientSystem δ) (Y : SymplecticTransfer.URep (GL (Fin N) ℂ)) (h : w.RelativeLieCochains (ur Y) ≠ ⊥) :
    ∃ x ∈ w.RelativeLieCochains (ur Y), x ≠ 0 ∧ ∀ p, (complexGLSymmetricSpace N).SmV (ur Y) (x p) := by
  haveI := complexGL_haar_isMulRightInvariant N (Measure.haar : Measure (GL (Fin N) ℂ))
  obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).1 h
  by_contra hn
  have hn' : ∀ y ∈ SmoothVectorEstimates.SmoothInvariantCochains (ur Y) w, y = 0 := fun y hy => by
    by_contra y0
    exact hn ⟨_, hy, fun e => y0 (funext fun p => Subtype.ext (congrFun e p)), fun p => (y p).2⟩
  have e : (((SmoothVectorEstimates.SmoothInvariantCochains (ur Y) w).map SmoothVectorEstimates.val : Submodule ℂ _) : Set (Finset (Sy.ιP N) × δ → (ur Y).E)) ⊆ {0} := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hn' y hy]; exact map_zero SmoothVectorEstimates.val
  have := closure_mono e (SmoothVectorEstimates.Co_dense w (Measure.haar : Measure (GL (Fin N) ℂ)) hx)
  rw [closure_singleton] at this
  exact x0 this
variable [LG (GiN E n)] [LG (GfN E n)]
set_option maxHeartbeats 1600000 in
theorem fac (hP : CuspFormPurity) (hL : TemperedPrincipalSeriesCochains) (u : GeneralLinearDatum l) {Pi : Cusp E (Fin (n + 1))} (hw : Pi.Wt l.a) {Zs} (cor : u.d.cor Zs (Pi.twAbs ((l.ex : ℂ) / 2)))
    {X} (o : IsArchComponent u.d.g X Zs) (i : (A0 E n).I) : ∃ Y : SymplecticTransfer.URep (GL (Fin (n + 1)) ℂ), OccursAlongFactor₂ X i Y ∧
      (∃ x ∈ (u.c i).RelativeLieCochains (ur Y), x ≠ 0 ∧ ∀ p, (complexGLSymmetricSpace (n + 1)).SmV (ur Y) (x p)) ∧ (complexGLSymmetricSpace (n + 1)).CasimirActsByScalar (ur Y) (u.c i).cas := by
  obtain ⟨Y, oY, u₀, u0, φ, hφ⟩ := u.comparisonCondition.occ _ _ cor X o i
  obtain ⟨b1, b2, bd⟩ := u.comparisonCondition.inf _ _ cor X o i Y oY u₀ u0 φ hφ
  obtain ⟨c0, cs, -⟩ := place hP hL u i u0 hφ bd (b1.symm.trans (inf_arch hw _)) (b2.symm.trans (inf_arch hw _))
  exact ⟨Y, oY, exists_smooth_cochain_ne_zero _ _ c0, cs⟩
set_option maxHeartbeats 1600000 in
theorem arch (hP : CuspFormPurity) (hL : TemperedPrincipalSeriesCochains) (u : GeneralLinearDatum l) {Pi : Cusp E (Fin (n + 1))} (hw : Pi.Wt l.a) :
    ∃ Zs y, u.d.cor Zs (Pi.twAbs ((l.ex : ℂ) / 2)) ∧ y ≠ 0 ∧ ∀ p, u.i y p ∈ Zs := by
  have cor : u.d.cor (u.d.Zs (Pi.twAbs ((l.ex : ℂ) / 2))) (Pi.twAbs ((l.ex : ℂ) / 2)) := ⟨triv_arch hw, rfl⟩
  have hZ := (u.comparisonCondition.irr _ _ cor).1
  obtain ⟨X, T, T0⟩ := LocallySymmetricDeRham.CommutingSl2Cochains.exJ u.finiteAdelicGLGroupData hZ
  have o := LocallySymmetricDeRham.CommutingSl2Cochains.isArchComponent_of_ne_zero T0
  choose Y oY hx hC using fun i => fac hP hL u hw cor o i
  have iso := fun i => (oY i).elim fun T' h => iso_of X i (Y i) h.1 h.2
  obtain ⟨x, hx1, x0, hsm⟩ := nvp _ _ _ _ _ (fun _ => complexGLSymmetricSpace (n + 1)) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign (n + 1) _) _ u.c X Y (ArchimedeanProductCochain.irr X)
    (fun i => ArchimedeanProductCochain.irr (Y i)) iso hx
  obtain ⟨y, y0, hy⟩ := HarmonicModuleWeights.trans_H u.harm u.finiteAdelicGLGroupData hZ T T0 hx1 x0 hsm fun p =>
    Sym.pi_casimirActsByScalar _ (-1) _ (generalLinearSymmetricSpace_sign (n + 1) _) (ur X) (fun i => (u.c i).cas) (fun i => isotypic_casimir_eigenvalue _ _ _ _ (complexGLSymmetricSpace (n + 1)) (Y i) _ _ (hC i) (iso i)) _ (hsm p)
  exact ⟨_, y, cor, y0, hy⟩
end AutomorphicCohomology.ArchimedeanComponent
end
end
section
noncomputable section
namespace AutomorphicCohomology
theorem wtN_holds : WtN := fun hP hL E _ _ n _ _ l u Zs Pi y cor y0 hy =>
  ⟨InfinityTypeDegree.wt_of u cor y0 hy, fun p hp => InfinityTypeDegree.deg hP hL u cor y0 hy p hp⟩
theorem archN_holds : GeneralLinearArchimedeanComponent := fun hP hL E _ _ n _ _ l u Pi hw => ArchimedeanComponent.arch hP hL u hw
end AutomorphicCohomology
end
end
