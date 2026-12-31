import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.ProPIwahori
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.DoubleCosetPushforward
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.IntegralEigenvalues
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Substatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.ConjugateIwahori
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Vandermonde
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.SphericalLine
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CuspFormGaloisPoint
theorem qPt : QPt := by
  intro hG _ E _ _ p _ ι E₀ S Pi hp hc hsph
  have hN : 0 < 2 * IwahoriModel.Rank.r := by have := IwahoriModel.Rank.pos; omega
  have rc : Pi.IsRegularAlgebraicConjSelfDual := ⟨⟨_, hc.2.2⟩, hc.2.1⟩
  obtain ⟨r, h1, h2, h3, h4⟩ := hG E p ι (2 * IwahoriModel.Rank.r) Pi hN rc
  have Lc := fun w (sph : (Pi.loc w).Sph) =>
    (UnitaryTraceFormula.localTraceProperties_holds UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 E (2 * IwahoriModel.Rank.r) w hN (Pi.loc w) (LocalHarmonicAnalysis.locAll.1 E _ Pi w).1.1).2.2.2.2.2.2.2 sph
  have nov : ∀ w, w ∉ S → w ∉ UnitaryTraceFormula.ovP E p := fun w hw q => hw (hp q)
  have key : ∀ i : UnitaryTraceFormula.Ix (2 * IwahoriModel.Rank.r) S, ∃ b : Ol p,
      ι (b : Ql p) = UnitaryTraceFormula.ev i.1.1 (2 * IwahoriModel.Rank.r) i.2 (AutomorphicTensorProduct.sat (Pi.loc i.1.1)) :=
    fun i => AutomorphicCohomology.HeckeEigenvalueIntegrality.ldpInt E p ι _ r i.1.1 _ (nov _ i.1.2.1) (Lc _ (hsph _ i.1.2.1)).1
      (fun v => h4 i.1.1 v (nov _ i.1.2.1) (hsph _ i.1.2.1)) i.2 (Nat.lt_succ_iff.1 i.2.2)
  choose b hb using key
  refine ⟨⟨b, fun w => AutomorphicTensorProduct.sat (Pi.loc w), r, fun x => ⟨(Lc _ (hsph _ x.1.2.1)).1, hb x⟩,
    ⟨h1, h2, fun w v hw _ => h4 w v (nov w hw) (hsph w hw)⟩⟩, fun i y hy => ?_, rc, h1, h2, h3,
    fun v o hv hs => h4 v o hv hs, fun v P hv hP => (h4 v ⟨P, hP.1, hP.2.symm⟩ (nov v hv) (hsph v hv)).1⟩
  have hf : (UnitaryTraceComparison.dc (SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin (2 * IwahoriModel.Rank.r))) (UnitaryTraceFormula.tk i.1.1 (2 * IwahoriModel.Rank.r) i.2)).Finite :=
    (UnitaryTraceFormula.hL0 UnitaryTraceFormula.os0 E i.1.1 _ (UnitaryTraceFormula.tk i.1.1 _ i.2)).1
  rw [AutomorphicCohomology.TypeVectorHeckePoint.complexify_eq_mapRingHom, AutomorphicCohomology.TypeVectorHeckePoint.map_dbl ι _ _ hf, AutomorphicCohomology.DoubleCosetOrbitIsotypic.act_dbl _ _ _ hf,
    (Lc _ (hsph _ i.1.2.1)).2.2.2.2.1 y ((Representation.mem_invariants _ _).2 fun u => hy u u.2) i.2
      (Nat.lt_succ_iff.1 i.2.2)]
  show _ = ι (b i : Ql p) • y
  rw [hb i]
end CuspFormGaloisPoint
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel.VH (UUa unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace GaloisPointGeneric
variable [IwahoriModel.Rank]
section gen
variable {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime] {S₀ : Finset (Pl E)} {J : AutomorphicCohomology.LocalLevelFamily E} {σ : Type}
  (a : (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).Act (MvPolynomial σ (Ol p)))
theorem off_of (hX : ∀ n : σ, ∃ (v : Pl E) (z : MonoidAlgebra (Ol p) (GLv (Fin (2 * IwahoriModel.Rank.r)) v)),
    v ∉ S₀ ∧ cP v ∉ S₀ ∧ AutomorphicCohomology.LocOp a v z (MvPolynomial.X n)) : AutomorphicCohomology.IsSupportedAwayFrom a S₀ := by
  intro t
  refine MvPolynomial.induction_on (motive := fun t => ∃ x, a.op t - x ∈ (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).ideal ∧ AutomorphicCohomology.GenericElementExistence₂.Good S₀ x) t ?_ ?_ ?_
  · intro c
    refine ⟨algebraMap (Ol p) _ c, ?_, AutomorphicCohomology.GenericElementExistence₂.good_alg c⟩
    rw [← MvPolynomial.algebraMap_eq]
    exact a.alg c
  · intro s t hs ht
    obtain ⟨x, hx, gx⟩ := hs
    obtain ⟨y, hy, gy⟩ := ht
    refine ⟨x + y, ?_, AutomorphicCohomology.GenericElementExistence₂.good_add gx gy⟩
    have e : a.op (s + t) - (x + y) = (a.op (s + t) - (a.op s + a.op t)) + ((a.op s - x) + (a.op t - y)) := by abel
    rw [e]
    exact Ideal.add_mem _ (a.add s t) (Ideal.add_mem _ hx hy)
  · intro s n hs
    obtain ⟨x, hx, gx⟩ := hs
    obtain ⟨v, z, hv, hcv, hc, j, hj, hy⟩ := hX n
    refine ⟨x * MonoidAlgebra.mapDomain j z, ?_, AutomorphicCohomology.GenericElementExistence₂.good_mul gx (AutomorphicCohomology.GenericElementExistence₂.good_map hj hv hcv _)⟩
    have hk : ∀ z ∈ (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).ideal, z * a.op (MvPolynomial.X n) ∈ (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).ideal :=
      fun z hz => a.mem _ z hz
    have e : ∀ y : MonoidAlgebra (Ol p) (UUa E), a.op (s * MvPolynomial.X n) - x * y =
        (a.op (s * MvPolynomial.X n) - a.op s * a.op (MvPolynomial.X n)) +
        ((a.op s - x) * a.op (MvPolynomial.X n) + x * (a.op (MvPolynomial.X n) - y)) := fun y => by noncomm_ring
    rw [e]
    exact Ideal.add_mem _ (a.mul _ _) (Ideal.add_mem _ (hk _ hx) (Ideal.mul_mem_left _ _ hy))
end gen
theorem fin_over {E : Fld} [NumberField E] {ℓ : ℕ} (hℓ : ℓ.Prime) : {w : Pl E | (ℓ : 𝓞 E) ∈ w.asIdeal}.Finite := by
  have h0 : Ideal.span {(ℓ : 𝓞 E)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hℓ.ne_zero
  refine (Ideal.finite_factors h0).subset fun w hw => ?_
  show w.asIdeal ∣ _
  rw [Ideal.dvd_span_singleton]; exact hw
theorem genN_map {T T' : Type} [CommRing T] [CommRing T'] (f : T →+* T') (N ℓ : ℕ) (t : ℕ → T) :
    f (heckeResultantGenericElement N ℓ t) = heckeResultantGenericElement N ℓ (f ∘ t) := by
  unfold heckeResultantGenericElement
  rw [map_mul, map_prod, MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_sub, map_pow, map_natCast, map_one]
  · congr 1
    exact RingHom.ext_int _ _
theorem qGen : GenericElementAndOperatorSupport₂ := by
  intro _ E _ _ p _ S
  refine ⟨S.biUnion fun w => (Ideal.absNorm w.asIdeal).primeFactors, ?_⟩
  intro ℓ hℓ hb hspl S₀ q w ϖ u J a hIQ hS hw hcj hop
  have sub : ∀ v ∈ S₀, v ∈ addTaylorWilesPlaces S₀ w := fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ hv)
  refine ⟨⟨fun v => (MvPolynomial.rename Sum.inl : _ →ₐ[Ol p] HeckeRingUnitaryTaylorWiles p (2 * IwahoriModel.Rank.r) q IwahoriModel.Rank.r (addTaylorWilesPlaces S₀ w)) ∘
    tu p (2 * IwahoriModel.Rank.r) (addTaylorWilesPlaces S₀ w) v, ?_, fun v hv => ⟨?_, fun i h1 h2 => ?_⟩⟩, off_of a ?_⟩
  · unfold genericElementTaylorWiles gen
    rw [← AlgHom.coe_toMonoidHom, MonoidHom.map_finprod_mem _ _ (fin_over hℓ)]
    refine finprod_congr fun v => finprod_congr fun _ => ?_
    exact genN_map (MvPolynomial.rename Sum.inl : _ →ₐ[Ol p] HeckeRingUnitaryTaylorWiles p (2 * IwahoriModel.Rank.r) q IwahoriModel.Rank.r (addTaylorWilesPlaces S₀ w)).toRingHom _ _ _
  · simp [tu]
  · have hS' : v ∉ addTaylorWilesPlaces S₀ w := hS ▸ AutomorphicCohomology.GenericElementExistence₂.not_mem_of S hℓ hb hv
    have hc : cP v ≠ v := AutomorphicCohomology.splitC_ne _ ℓ hℓ hspl v hv
    have e : tu p (2 * IwahoriModel.Rank.r) (addTaylorWilesPlaces S₀ w) v i = MvPolynomial.X (⟨v, hS', hc⟩, ⟨i, by omega⟩) := by
      unfold tu
      rw [if_neg (by omega), dif_pos ⟨hS', hc, h2⟩]
    show AutomorphicCohomology.LocOp a v _ (MvPolynomial.rename Sum.inl (tu p (2 * IwahoriModel.Rank.r) (addTaylorWilesPlaces S₀ w) v i))
    rw [e, MvPolynomial.rename_X]
    exact hop.1 (⟨v, hS', hc⟩, ⟨i, by omega⟩)
  · rintro (x | z | z | z)
    · exact ⟨x.1.1, _, fun h => x.1.2.1 (sub _ h), fun h => x.1.2.1 (sub _ ((hcj _).1 h)), hop.1 x⟩
    · exact ⟨w z.1, _, hw z.1, fun h => hw z.1 ((hcj _).1 h), hop.2.1 z⟩
    · exact ⟨w z.1, _, hw z.1, fun h => hw z.1 ((hcj _).1 h), hop.2.2.1 z⟩
    · exact ⟨w z.1, _, hw z.1, fun h => hw z.1 ((hcj _).1 h), hop.2.2.2 z⟩
end GaloisPointGeneric
end WeightedShifting
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CuspidalDecomposition
open AutomorphicCohomology.WeightZeroAndLevelComponent
variable [IwahoriModel.Rank]
theorem levU_lev {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} {S₀ S : Finset (Pl E)} {J : AutomorphicCohomology.LocalLevelFamily E} (hJ : AutomorphicCohomology.LevelShape p S₀ S J)
    {w₀ : Pl E} (hw : w₀ ∈ S) {n : ℕ} (lam : J w₀ →* Multiplicative (ZMod n)) (ψ : Multiplicative (ZMod n) →* ℂˣ) (r₁ : ℕ)
    (hdeep : ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ (2 * IwahoriModel.Rank.r) r₁, ∃ h : g ∈ J w₀, lam ⟨g, h⟩ = 1) :
    AutomorphicCohomology.UnitaryProductLevel (lev J w₀ lam ψ) S := by
  refine ⟨⟨J, hJ.lev, rfl, hJ.off⟩, ⟨Function.update J w₀ (J w₀ ⊓ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ (2 * IwahoriModel.Rank.r) r₁), ⟨fun w => ?_, ?_⟩,
    fun w hw' => ?_, fun x hx => ?_⟩, hJ.split⟩
  · by_cases h : w = w₀
    · subst h
      rw [Function.update_self]
      exact ⟨(hJ.lev.1 w).1.inter (UnitaryTraceFormula.LocalRepresentationTraces.isOpen_principalCongruenceSubgroup₃ UnitaryTraceFormula.os0 r₁), inf_le_left.trans (hJ.lev.1 w).2⟩
    · rw [Function.update_of_ne h]; exact hJ.lev.1 w
  · refine (hJ.lev.2.insert w₀).subset fun w hw' => ?_
    by_cases h : w = w₀
    · exact Or.inl h
    · right; simpa [Function.update_of_ne h] using hw'
  · have : w ≠ w₀ := fun h => hw' (h ▸ hw)
    rw [Function.update_of_ne this]; exact hJ.off w hw'
  · have h1 := mem_cmp hx w₀
    rw [Function.update_self] at h1
    obtain ⟨h2, h3⟩ := hdeep _ h1.2
    show ψ (lam (prj J w₀ x)) = 1
    have : prj J w₀ x = ⟨unitaryLocalComponent w₀ x.1, h2⟩ := Subtype.ext rfl
    rw [this, h3, map_one]
theorem crDec : IwahoriLiftingStatements.DecompositionForSubsetOfPlaces := by
  intro hPart hloc E _ _ p _ S₀ S J ι k r₀ w₀ lam X lam' ρ hJ hw₀ hF hc hlam hρ
  have hw0 : w₀ ∈ S₀ := hJ.ov hw₀
  have hwS : w₀ ∈ S := hJ.sub hw0
  have hcP : cP w₀ ≠ w₀ := (hJ.split w₀ hwS).1
  obtain ⟨r₁, hr₁⟩ := hF.deep
  refine ⟨Fin (p ^ k - 1), inferInstance, fun _ => wt0 E,
    fun i => lev J w₀ lam (AutomorphicCohomology.CyclotomicBaseChangeEquivariance.psi p k i), fun i => AutomorphicCohomology.CyclotomicBaseChangeEquivariance.uu p ι k (∀ c : AutomorphicRepresentationsGL.CP E, Fin 1) i,
    ⟨fun i => rfl, fun i => ⟨levU_lev hJ hwS lam _ r₁ hr₁, w₀, hwS,
      AutomorphicCohomology.LocalTypeLevel.typeAt_lev hloc hcP hc lam _ (AutomorphicCohomology.CyclotomicBaseChangeEquivariance.psi_ne p k i) hF.cusp⟩, ?_, ?_, ?_⟩, fun i => rfl⟩
  · intro i x hx
    show AutomorphicCohomology.CyclotomicBaseChangeEquivariance.psi p k i (lam (prj J w₀ x)) = 1
    have : prj J w₀ x = 1 := Subtype.ext (hx w₀ hw0)
    rw [this, map_one, map_one]
  · intro i γ x hx v
    have hm : unitaryLocalComponent w₀ (rationalToAdelicUnitary₂ E γ.1) ∈ J w₀ := hx w₀ hw0 ▸ (prj J w₀ x).2
    have hl : lam (prj J w₀ x) = lam' γ := by
      rw [hlam γ hm]; exact congrArg lam (Subtype.ext (hx w₀ hw0))
    show AutomorphicCohomology.CyclotomicBaseChangeEquivariance.uu p ι k _ i (ρ γ v) = ((AutomorphicCohomology.CyclotomicBaseChangeEquivariance.psi p k i (lam (prj J w₀ x)))⁻¹ : ℂˣ) •
      ((wt0 E).ρ γ.1 *ᵥ AutomorphicCohomology.CyclotomicBaseChangeEquivariance.uu p ι k _ i v)
    rw [trivialWeight_mulVec, hρ γ v, hl]
    exact AutomorphicCohomology.CyclotomicBaseChangeEquivariance.uu_root_pow_mul p ι k _ i _ v
  · intro m b
    exact AutomorphicCohomology.CyclotomicBaseChangeEquivariance.uu_linearIndependent_span_top p ι k _ b
end CuspidalDecomposition
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open IwahoriModel.VH (UUa unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CuspidalIsotypicVectors
variable [IwahoriModel.Rank]
theorem crIso : IwahoriLiftingStatements.IsotypicVectorsLevelFixed := by
  intro E _ _ S₀ J L w e σ y hK hχ hw hcw hc hJc he hy z hz
  have m1 : e z ∈ L.K := by
    rw [hK]
    refine Subgroup.mem_iInf.2 fun t => ?_
    show unitaryLocalComponent t (e z) ∈ J t
    by_cases e1 : t = w
    · subst e1; rw [he.self]; exact hz
    by_cases e2 : t = cP w
    · subst e2; exact hJc z hz
    rw [he.other z t e1 e2]; exact one_mem _
  rw [hy z m1, hχ ⟨e z, m1⟩ (fun u hu => he.other z u (fun h => hw (h ▸ hu)) (fun h => hcw (h ▸ hu)))]
  simp
end CuspidalIsotypicVectors
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CuspidalEigenline
variable [IwahoriModel.Rank]
theorem crLine : IwahoriLiftingStatements.SphericalVectorsAtMostLine := by
  intro E _ w N ρ hN g n y hy hli
  by_contra hn
  push_neg at hn
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have y0 : y i0 ≠ 0 := hli.ne_zero i0
  obtain ⟨c, hc⟩ := UnitaryBaseChange.UQ.sph_line ρ g (y i0) (y i1) y0 (hy i0) (hy i1)
  have hinj : Function.Injective ![i0, i1] := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [i0, i1, Fin.ext_iff]
  have h2 : LinearIndependent ℂ ![y i0, y i1] := by
    have := hli.comp _ hinj
    convert this using 1
    ext j; fin_cases j <;> rfl
  have := (LinearIndependent.pair_iff.1 h2) c (-1) (by rw [hc]; simp)
  exact absurd this.2 (by norm_num)
end CuspidalEigenline
end WeightedShifting
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
theorem qPt_holds : QPt := CuspFormGaloisPoint.qPt
theorem qGen_holds : GenericElementAndOperatorSupport₂ := GaloisPointGeneric.qGen
theorem crDec_holds [IwahoriModel.Rank] : IwahoriLiftingStatements.DecompositionForSubsetOfPlaces := CuspidalDecomposition.crDec
theorem crIso_holds [IwahoriModel.Rank] : IwahoriLiftingStatements.IsotypicVectorsLevelFixed := CuspidalIsotypicVectors.crIso
theorem crLine_holds [IwahoriModel.Rank] : IwahoriLiftingStatements.SphericalVectorsAtMostLine := CuspidalEigenline.crLine
end WeightedShifting
end
end
