import Gln.Reciprocity.RegularWeight.Families.WeightSteps.AntitoneWeights
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.StepRingBasePoints
import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.EndpointWeights
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace PeriodModule
namespace UniformUnitExponent

theorem unit_pow_of_fin {R : Type} [CommRing R] (a : R) (h : Finite (R ⧸ Ideal.span {a})) :
    ∃ M : ℕ, 0 < M ∧ ∀ u : Rˣ, a ∣ ((u ^ M : Rˣ) : R) - 1 := by
  have := Fintype.ofFinite (R ⧸ Ideal.span {a})
  refine ⟨Fintype.card (R ⧸ Ideal.span {a})ˣ, Fintype.card_pos, fun u => ?_⟩
  have h1 : (Units.map (Ideal.Quotient.mk (Ideal.span {a})).toMonoidHom u) ^ Fintype.card (R ⧸ Ideal.span {a})ˣ = 1 :=
    pow_card_eq_one
  have h4 := congrArg Units.val h1
  rw [Units.val_pow_eq_pow_val, Units.coe_map, Units.val_one] at h4
  have h2 : Ideal.Quotient.mk (Ideal.span {a}) ((u ^ Fintype.card (R ⧸ Ideal.span {a})ˣ : Rˣ) : R) =
      Ideal.Quotient.mk (Ideal.span {a}) 1 := by
    rw [Units.val_pow_eq_pow_val, map_pow, map_one]
    exact h4
  rw [← Ideal.mem_span_singleton]
  exact Ideal.Quotient.eq.1 h2

theorem fin_span_pow {l : ℕ} [Fact l.Prime] {E : Cf l} (fd : FiniteDimensional ℚ_[l] E)
    [IsDiscreteValuationRing (OE E)] {w : OE E} (hw : w ≠ 0) (N : ℕ) :
    Finite (OE E ⧸ Ideal.span {w ^ N}) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (OE E)
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hw hπ
  have hle : maximalIdeal (OE E) ^ (n * N) ≤ Ideal.span {w ^ N} := by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton, pow_mul]
    exact (hn.pow_pow (n := N)).dvd
  have : Finite (OE E ⧸ maximalIdeal (OE E) ^ (n * N)) := PolarisedDeformation.ca2.fin_pow fd (integersCompleteLocal E fd) (n * N)
  exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective hle)

end UniformUnitExponent

theorem UniformUnitExponent.unitExp : UnitaryCusps.EmbeddingCoverWeights.UnitExp := by
  intro L _ _ n₀ mC l _ ι E I r b e δ₀ c₀ hc ε₀ Td hA hR
  let _ := I.rk
  obtain ⟨-, E₀, A₀, R', rad, K0, R, rt, x₀, y₀, y₁, β, CA, -, hOA, -⟩ := hA.base
  obtain ⟨hdvr, -⟩ := hOA.dvr
  have hne : b.ϖ' ≠ 0 := by
    let _ := b.lO
    exact (hOA.rad 1 le_rfl).1.ne
  set w := (ChangeOfWeight.WeightChangeSteps.chainNumbersOf I e δ₀ c₀ hc ε₀).ϖ with hwdef
  have hw : w ≠ 0 := by
    intro h0
    apply hne
    rw [hOA.uni, h0, map_zero]
  obtain ⟨M, hM, hU⟩ := UniformUnitExponent.unit_pow_of_fin (w ^ ((ChangeOfWeight.WeightChangeSteps.chainNumbersOf I e δ₀ c₀ hc ε₀).c₁ + 1 + (ChangeOfWeight.WeightChangeSteps.chainNumbersOf I e δ₀ c₀ hc ε₀).dk))
    (UniformUnitExponent.fin_span_pow hA.fd hw _)
  refine ⟨M, hM, fun u => ?_⟩
  obtain ⟨c, hc'⟩ := hU (Units.map b.W.D.oe.symm.toMonoidHom u)
  refine ⟨b.W.D.oe c, ?_⟩
  have h2 := congrArg b.W.D.oe hc'
  simp only [Units.val_pow_eq_pow_val, Units.coe_map, map_sub, map_pow, map_mul, map_one] at h2 ⊢
  rw [hOA.uni]
  simpa using h2

end PeriodModule
end
end
section

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.WeightChangeSteps

theorem weightsAndDirectionsExist_of_kap (hK : UnitaryCusps.EmbeddingCoverWeights.KapOf) : T.WeightsAndDirectionsExist :=
  UnitaryCusps.EmbeddingCoverWeights.weightsAndDirectionsExist_of hK UnitaryCusps.EmbeddingCoverWeights.emCovHolds UnitaryCusps.EmbeddingCoverWeights.emSepHolds PeriodModule.UniformUnitExponent.unitExp

end ChangeOfWeight.WeightChangeSteps
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps ChangeOfWeight.WeightChangeSteps.T

namespace ChangeOfWeight
namespace ProductProximityBound

theorem coe_sub_prod {l : ℕ} [Fact l.Prime] {E : Cf l} {O : Subring E} {ι : Type} [Fintype ι] (u : ι → Oˣ)
    (n : ι → ℤ) : (((((∏ i, u i ^ n i : Oˣ) : O) - 1 : O) : E) : Ql l) = ∏ i, (((u i : O) : E) : Ql l) ^ n i - 1 := by
  let g : O →+* Ql l := (algebraMap E (Ql l)).comp O.subtype
  have hc : ∀ w : Oˣ, (((w : O) : E) : Ql l) = ((Units.map g.toMonoidHom w : (Ql l)ˣ) : Ql l) := fun _ => rfl
  have e : (((((∏ i, u i ^ n i : Oˣ) : O) - 1 : O) : E) : Ql l) = (((∏ i, u i ^ n i : Oˣ) : O) : E) - 1 := by
    push_cast; rfl
  rw [e, hc, map_prod, Units.coe_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  rfl

theorem key_bound {p m : ℕ} [Fact p.Prime] {R Em Tp : Type} [CommRing R] [Fintype Em]
    (Pd : PlacesOverPData p m R Em Tp) (hrep : ∀ v δ, ∃! δ', δ' ∈ Pd.T v ∧ SameFixedFieldEmbedding (Pd.H v) δ δ')
    (hsame : ∀ v δ δ', SameFixedFieldEmbedding (Pd.H v) δ δ' → Pd.em v δ = Pd.em v δ')
    (hcov : ∀ ε, ∃ v δ, Pd.em v δ = ε)
    (hsep : ∀ v δ v' δ', Pd.em v δ = Pd.em v' δ' → v = v' ∧ SameFixedFieldEmbedding (Pd.H v) δ δ') {n : ℕ}
    (Sv : Finset Em) (f : Em → Fin n → PadicHodge.Qp p) (hoff : ∀ ε ∉ Sv, ∀ j, f ε j = 1) {r : ℝ}
    (h : ‖∏ v, ∏ δ ∈ Pd.T v, ∏ j, f (Pd.em v δ) j - 1‖ ≤ r) :
    ‖∏ z : Sv × Fin n, f z.1 z.2 - 1‖ ≤ r := by
  rw [Fintype.prod_prod_type]
  rw [Finset.prod_coe_sort Sv (fun ε => ∏ j, f ε j)]
  rw [Finset.prod_subset (Finset.subset_univ Sv) (fun ε _ hε => by simp [hoff ε hε])]
  rw [prod_places Pd hrep hsame hcov hsep (fun ε => ∏ j, f ε j)]
  exact h

end ProductProximityBound
end ChangeOfWeight

namespace UnitaryCusps
namespace EmbeddingCoverWeights

theorem kapOfHolds (hCov : EmCov) (hSep : EmSep) : KapOf := by
  intro L _ _ n₀ mC l _ ι E I r b e δ₀ c₀ hc ε₀ T
  dsimp only
  intro hA hR hTau k
  dsimp only [StepWeightCongruenceAtDirection]
  intro Sv ν₀ ν₁ hanti h0 h1 hSv β hβ
  letI := I.rk
  haveI := hA.fd
  haveI : Fintype b.LM.Emb := b.LM.ft
  obtain ⟨hU, E₀, A₀, R', rad, K0, R, rt, x₀, y₀, y₁, β', CA, -, -, hyp235, -, -⟩ := hA.base
  have hOk : b.Pd.Ok E := hyp235.ok
  have hd2 : 2 ≤ T.d := by have := hR.dep.1; omega
  obtain ⟨w, hw⟩ := hR.ram
  have hcov := hCov I r b e δ₀ c₀ hc ε₀ T hA hR
  have hsep := hSep I r b e δ₀ c₀ hc ε₀ T hA hR
  have hdir := ChangeOfWeight.ProductProximityBound.dir_eq b.Pd hOk (by omega) (hR.rdy k) h0 h1
  choose kk hkk using hβ
  choose y hy1 hyfix hyval using fun (v : b.Pd.V) (j : Fin Rank.r) =>
    ChangeOfWeight.ProductProximityBound.upart_tau b hA hTau v (β j) (kk j) (hkk j)
  refine ChangeOfWeight.ProductProximityBound.dvd_O b hU hA.hϖ _ _ ?_
  refine le_trans ?_ (ChangeOfWeight.ProductProximityBound.nrm_bound hU w hw hR.dep.1 hR.dep.2)
  rw [ChangeOfWeight.ProductProximityBound.coe_sub_prod]
  refine ChangeOfWeight.ProductProximityBound.key_bound b.Pd (fun v => (hOk.emb v).rep) hOk.same hcov hsep Sv
    (fun ε j => ((((ChangeOfWeight.LoFn.upart (b.LocalRingAtRank.τ ε b.LocalRingAtRank.ϖp) ((b.LocalRingAtRank.τ ε (β j) : b.O') : E)) : b.O') : E) : Ql l) ^
      (ν₁ ε j.rev - ν₀ ε j.rev)) ?_ ?_
  · intro ε hε j
    obtain ⟨v, δ, rfl⟩ := hcov ε
    have hB : ¬ (T.S v k).IsB δ := fun h => hε ((hSv v δ).1 h)
    beta_reduce
    rw [hdir v δ j, (((hR.plc v).1.ok k).th _).2 δ hB, zpow_zero]
  · have e1 : ∀ v, ∏ δ ∈ b.Pd.T v, ∏ j, ((((ChangeOfWeight.LoFn.upart (b.LocalRingAtRank.τ (b.Pd.em v δ) b.LocalRingAtRank.ϖp)
        ((b.LocalRingAtRank.τ (b.Pd.em v δ) (β j) : b.O') : E)) : b.O') : E) : Ql l) ^
          (ν₁ (b.Pd.em v δ) j.rev - ν₀ (b.Pd.em v δ) j.rev) =
        ∏ j, ∏ δ ∈ b.Pd.T v, (δ (y v j)) ^ (T.S v k).dθ ((T.S v k).blk j) δ := by
      intro v
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun δ _ => ?_
      rw [hyval v j δ, hdir v δ j]
    beta_reduce
    rw [Finset.prod_congr rfl (fun v _ => e1 v)]
    refine ChangeOfWeight.ProductProximityBound.prod_near _ _ (pow_nonneg (norm_nonneg _) _)
      (pow_le_one₀ (norm_nonneg _) ChangeOfWeight.ProductProximityBound.nrm_l.le) fun v _ => ?_
    refine ChangeOfWeight.ProductProximityBound.prod_near _ _ (pow_nonneg (norm_nonneg _) _)
      (pow_le_one₀ (norm_nonneg _) ChangeOfWeight.ProductProximityBound.nrm_l.le) fun j _ => ?_
    exact ChangeOfWeight.ProductProximityBound.kap_place ((hR.plc v).1.ok k) (hR.plc v).2 ((hR.rdy k) v).2.1 hd2 (hOk.emb v) (y v j)
      (hy1 v j) (hyfix v j) _

end EmbeddingCoverWeights
end UnitaryCusps
end
section
namespace ChangeOfWeight.WeightChangeSteps
theorem weightsAndDirectionsExist_of₂ : T.WeightsAndDirectionsExist := weightsAndDirectionsExist_of_kap (UnitaryCusps.EmbeddingCoverWeights.kapOfHolds UnitaryCusps.EmbeddingCoverWeights.emCovHolds UnitaryCusps.EmbeddingCoverWeights.emSepHolds)
end ChangeOfWeight.WeightChangeSteps
end
