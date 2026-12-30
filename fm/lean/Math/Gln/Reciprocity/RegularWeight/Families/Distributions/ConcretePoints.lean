import Gln.Reciprocity.RegularWeight.Families.Distributions.WeightedDegrees
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.AnalyticKernels
import Gln.Reciprocity.RegularWeight.Analysis.PowerSeries.MonomialExpansion
import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.IwahoriLocalRing
import Gln.Reciprocity.RegularWeight.Families.AnalyticFunctions.WeightedBounds
import Gln.Reciprocity.RegularWeight.Families.Distributions.AdicSums
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.IwahoriCoordinates
import Gln.Reciprocity.RegularWeight.Families.Distributions.TorusContraction
section

namespace PhiModuleTheory.D.PositiveRootVariablesFinite
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D.WeightedCoefficientBounds PhiModuleTheory.D.SeriesLiftLimit PhiModuleTheory.D.KernelRepresentation PhiModuleTheory.D.RestrictedLimitIdentity

noncomputable def posRootFintype (m : ℕ) : Fintype (ChangeOfWeight.UnipotentCoordinates.PositiveRoot m) := inferInstanceAs (Fintype {p : Fin m × Fin m // p.1 < p.2})

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)

theorem finite_variables : Finite (PositiveRootVariables L S) := by
  let _ := posRootFintype L.m
  unfold PositiveRootVariables; infer_instance

theorem variableWeight_pos (v : PositiveRootVariables L S) : 0 < wv L S v :=
  Nat.sub_pos_of_lt (show (v.2.1.1 : ℕ) < v.2.1.2 from v.2.2)

theorem finite_setOf_wdeg_wv_le (n : ℕ) : {m : PositiveRootVariables L S →₀ ℕ | weightedDegree (wv L S) m ≤ n}.Finite :=
  haveI := finite_variables L S
  finite_setOf_wdeg_le _ (variableWeight_pos L S) n

theorem evm_eq_evGen (B : Type) [CommRing B] [Algebra O B] :
    cosetMonomialValue L s S B = evGen (fun p : Pt L s S => p.1) (fun p v => algebraMap O B (p.2 v.1 v.2)) := by
  funext j p; rfl

theorem ident_c {B : Type} [CommRing B] [IsDomain B] [Algebra O B] {π : B}
    (hcpl : IsAdicComplete (Ideal.span {π}) B) (hπ0 : π ≠ 0) {ϖO : O} (hϖO : algebraMap O B ϖO = π)
    (cf : CosetMonomialIndex L s S → B) (hcf : IsNull (Ideal.span {π}) cf)
    (h : ∀ p, IsLimSum (Ideal.span {π}) (fun l => cf l * cosetMonomialValue L s S B l p) 0) : cf = 0 := by
  have := hcpl
  haveI := finite_variables L S
  rw [evm_eq_evGen] at h
  refine ident (fun p : Pt L s S => p.1) (fun p v => algebraMap O B (p.2 v.1 v.2))
    (Q := Set.range (algebraMap O B)) (fun k => ?_) (fun c a ha => ?_) cf hcf h
  · refine ⟨π ^ k, ⟨ϖO ^ k, by rw [map_pow, hϖO]⟩, pow_ne_zero k hπ0, ?_⟩
    rw [span_pow_eq]; exact Ideal.mem_span_singleton_self _
  · choose o ho using fun v => Set.mem_range.mp (ha v)
    exact ⟨(c, fun e α => o (e, α)), rfl, funext fun v => ho v⟩
end
end PhiModuleTheory.D.PositiveRootVariablesFinite
end
section

namespace PhiModuleTheory.D.IwahoriCosetSeries
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D.WeightedCoefficientBounds PhiModuleTheory.D.SeriesLiftLimit PhiModuleTheory.D.KernelRepresentation

theorem positiveRoot_fin (m n : ℕ) : {j : UnipotentCoordinates.PositiveRoot m →₀ ℕ | weightedDegree UnipotentCoordinates.PositiveRoot.ht j ≤ n}.Finite := by
  let _ := PositiveRootVariablesFinite.posRootFintype m
  exact finite_setOf_wdeg_le _ (fun x : UnipotentCoordinates.PositiveRoot m => Nat.sub_pos_of_lt (show (x.1.1 : ℕ) < x.1.2 from x.2)) n

theorem concretePoints_iwahori_expansion {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)
    {A : Type} [CommRing A] (ϖ : A) {B : Type} [CommRing B] [Algebra A B] [Algebra O B] (ϖO : O)
    {β : Type} (d : β → ℕ) (W : L.IntegralMatrix₂ → Pt L s S → Matrix β β B) (hyp : Hyp L s)
    (hcpl : IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B) (hϖO : algebraMap O B ϖO = algebraMap A B ϖ)
    (hdiv : ∀ e, ϖO ∣ L.τ e L.ϖp) (γ : L.IntegralMatrix₂)
    (hco : ∀ (c : Cos L s) (e : S), ∃ y : UnipotentCoordinates.PositiveRoot L.m → MvPowerSeries (UnipotentCoordinates.PositiveRoot L.m) O,
      (∀ α, HasWeightedBound (L.τ e L.ϖp) UnipotentCoordinates.PositiveRoot.ht α.ht (y α)) ∧
      ∀ p : Pt L s S, p.1 = c → ∀ α, xNew γ p e α = evF (Ideal.span {L.τ e L.ϖp}) (y α) (p.2 e))
    (hG : ∀ c : Cos L s, ∃ G : β → β → MvPowerSeries (PositiveRootVariables L S) B,
      (∀ b' b l, MvPowerSeries.coeff l (G b' b) ∈
        Ideal.span {algebraMap A B ϖ ^ (weightedDegree (wv L S) l + d b' - d b)}) ∧
      ∀ p : Pt L s S, p.1 = c → ∀ b' b, W γ p b' b =
        evF (Ideal.span {algebraMap A B ϖ}) (G b' b) fun v => algebraMap O B (p.2 v.1 v.2)) :
    ∃ K₀ : CosetMonomialIndex L s S × β → CosetMonomialIndex L s S × β → B,
      (∀ j l, K₀ j l ∈ Ideal.span {algebraMap A B ϖ ^ ((monomialWeightedDegree₂ L s S l.1 + d l.2) - (monomialWeightedDegree₂ L s S j.1 + d j.2))}) ∧
      Repr (algebraMap A B ϖ) (cosetMonomialValue L s S B) (ptAct γ) (W γ) K₀ := by
  choose G hGb hGe using hG
  choose y hyb hye using hco
  have hπd : ∀ e : S, algebraMap A B ϖ ∣ algebraMap O B (L.τ e L.ϖp) := fun e => by
    rw [← hϖO]; exact map_dvd _ (hdiv e)
  let Y : Cos L s → PositiveRootVariables L S → MvPowerSeries (PositiveRootVariables L S) B := fun c v =>
    renameMapSeries (fun x : UnipotentCoordinates.PositiveRoot L.m => ((v.1, x) : PositiveRootVariables L S)) (algebraMap O B) (y c v.1 v.2)
  have hinj : ∀ e : S, Function.Injective (fun x : UnipotentCoordinates.PositiveRoot L.m => ((e, x) : PositiveRootVariables L S)) :=
    fun e x x' h => (Prod.mk.inj h).2
  have hYb : ∀ c v, CoBd (algebraMap A B ϖ) (wv L S) 0 (wv L S v) (Y c v) := fun c v =>
    coeffBound_renameMapSeries (hinj v.1) _ _ (hπd v.1) (wv L S) (hyb c v.1 v.2)
  have := hcpl
  refine ⟨kerOf (cosAct L s γ) G Y, fun j l => kerOf_wt _ (wv L S) d _ G Y (fun c b' b l => hGb c b' b l) hYb j l, ?_⟩
  rw [PositiveRootVariablesFinite.evm_eq_evGen]
  refine kerOf_repr _ _ _ _ G Y (ptAct γ) (W γ)
    (fun c b' b => coBd_null (PositiveRootVariablesFinite.finite_setOf_wdeg_wv_le L S) (fun l => hGb c b' b l))
    (fun c v => coBd_null (PositiveRootVariablesFinite.finite_setOf_wdeg_wv_le L S) (hYb c v)) (fun p => rfl)
    (fun p b' b => hGe p.1 p rfl b' b) (fun p v => ?_)
  have := hyp.cpl v.1
  have hres : IsRes (Ideal.span {L.τ v.1 L.ϖp}) (y p.1 v.1 v.2) :=
    coBd_null (positiveRoot_fin L.m) (a := 0) fun l => by rw [Nat.add_zero]; exact hyb p.1 v.1 v.2 l
  change algebraMap O B (xNew γ p v.1 v.2) = _
  rw [hye p.1 v.1 p rfl v.2]
  exact (restrictedEval_renameMapSeries (hinj v.1) (algebraMap O B) (y p.1 v.1 v.2) (pow_map _ (hπd v.1)) (p.2 v.1) _
    (fun x => rfl) (isLimSum_nsum (hres.isNull_terms (p.2 v.1)))).symm
end PhiModuleTheory.D.IwahoriCosetSeries
end
section

namespace PhiModuleTheory.D.TorusChartWeights
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D.WeightedCoefficientBounds PhiModuleTheory.D.SeriesLiftLimit PhiModuleTheory.D.KernelRepresentation PhiModuleTheory.D.AffineSubstitutionBounds

noncomputable local instance instFintypePositiveRoot (m : ℕ) : Fintype (ChangeOfWeight.UnipotentCoordinates.PositiveRoot m) := PositiveRootVariablesFinite.posRootFintype m

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)
  (B : Type) [CommRing B] [Algebra O B]

noncomputable def torusAffineCoordinateChange (k : S → UnipotentCoordinates.PositiveRoot L.m → O) (M : S → UnipotentCoordinates.PositiveRoot L.m → UnipotentCoordinates.PositiveRoot L.m → O) (v : PositiveRootVariables L S) :
    MvPowerSeries (PositiveRootVariables L S) B :=
  affineSeries (fun x : UnipotentCoordinates.PositiveRoot L.m => ((v.1, x) : PositiveRootVariables L S)) (algebraMap O B (k v.1 v.2))
    fun x => algebraMap O B (M v.1 v.2 x)

variable {L s S B}
variable {β : Type} (π : B) (d : β → ℕ) (k : Cos L s → S → UnipotentCoordinates.PositiveRoot L.m → O)
  (M : Cos L s → S → UnipotentCoordinates.PositiveRoot L.m → UnipotentCoordinates.PositiveRoot L.m → O) (W₀ : Cos L s → Matrix β β B)

theorem tor_repr [IsAdicComplete (Ideal.span {π}) B] (γ : L.IntegralMatrix₂) (W : L.IntegralMatrix₂ → Pt L s S → Matrix β β B)
    (hxn : ∀ (c : Cos L s) (e : S) (p : Pt L s S), p.1 = c → ∀ α,
      xNew γ p e α = k c e α + ∑ᶠ x, M c e α x * p.2 e x)
    (hW : ∀ (c : Cos L s) (p : Pt L s S), p.1 = c → W γ p = W₀ c) :
    Repr π (cosetMonomialValue L s S B) (ptAct γ) (W γ)
      (kerOf (cosAct L s γ) (fun c b' b => MvPowerSeries.C (W₀ c b' b)) fun c => torusAffineCoordinateChange L S B (k c) (M c)) := by
  rw [PositiveRootVariablesFinite.evm_eq_evGen]
  refine kerOf_repr _ _ _ _ _ _ (ptAct γ) (W γ) (fun c b' b => isRes_C _) (fun c v => affineSeries_isRestricted _ _ _)
    (fun p => rfl) (fun p b' b => by rw [hW p.1 p rfl, restricted_eval_C]) (fun p v => ?_)
  change algebraMap O B (xNew γ p v.1 v.2) = _
  rw [hxn p.1 v.1 p rfl v.2, torusAffineCoordinateChange, restrictedEval_affineSeries, finsum_eq_sum_of_fintype, map_add, map_sum]
  simp only [map_mul]

theorem mem_pow_zero {x : B} {n : ℕ} (h : n = 0) : x ∈ Ideal.span {π ^ n} := by
  subst h; rw [pow_zero, Ideal.span_singleton_one]; exact Submodule.mem_top

theorem tor_wt (hW₀ : ∀ c b' b, W₀ c b' b ∈ Ideal.span {π ^ (d b' - d b)})
    (hM0 : ∀ c e (α x : UnipotentCoordinates.PositiveRoot L.m), α.ht < x.ht → M c e α x = 0) (γ : L.IntegralMatrix₂) (j l : CosetMonomialIndex L s S × β) :
    kerOf (cosAct L s γ) (fun c b' b => MvPowerSeries.C (W₀ c b' b)) (fun c => torusAffineCoordinateChange L S B (k c) (M c)) j l ∈
      Ideal.span {π ^ ((monomialWeightedDegree₂ L s S l.1 + d l.2) - (monomialWeightedDegree₂ L s S j.1 + d j.2))} := by
  refine kerOf_wt π (wv L S) d _ _ _ (fun c b' b => coBd_C (hW₀ c b' b)) (fun c v => ?_) j l
  refine coBd_add (coBd_C (mem_pow_zero π (Nat.zero_sub _))) (coBd_sum _ _ fun x => coeffBound_C_mul_X ((v.1, x)) ?_)
  by_cases h : v.2.ht < x.ht
  · beta_reduce; rw [hM0 c v.1 v.2 x h, map_zero]; exact Ideal.zero_mem _
  · exact mem_pow_zero π (show x.ht + 0 - v.2.ht = 0 by omega)

theorem tor_lo (hW₀ : ∀ c b' b, W₀ c b' b ∈ Ideal.span {π ^ d b'} ∧ (d b < d b' → W₀ c b' b = 0))
    (hM0 : ∀ c e (α x : UnipotentCoordinates.PositiveRoot L.m), α.ht < x.ht → M c e α x = 0)
    (hMb : ∀ c e (α x : UnipotentCoordinates.PositiveRoot L.m), algebraMap O B (M c e α x) ∈ Ideal.span {π ^ x.ht})
    (γ : L.IntegralMatrix₂) (j l : CosetMonomialIndex L s S × β) :
    kerOf (cosAct L s γ) (fun c b' b => MvPowerSeries.C (W₀ c b' b)) (fun c => torusAffineCoordinateChange L S B (k c) (M c)) j l ∈
      Ideal.span {π ^ (monomialWeightedDegree₂ L s S l.1 + d l.2)} ∧
    (monomialWeightedDegree₂ L s S j.1 + d j.2 < monomialWeightedDegree₂ L s S l.1 + d l.2 →
      kerOf (cosAct L s γ) (fun c b' b => MvPowerSeries.C (W₀ c b' b)) (fun c => torusAffineCoordinateChange L S B (k c) (M c)) j l = 0) := by
  refine kerOf_lo π (wv L S) d _ _ _ (fun c b' b => coLo_C (hW₀ c b' b).1 (hW₀ c b' b).2) (fun c v => ?_) j l
  refine coLo_add (coLo_C (mem_pow_zero π rfl) fun h => absurd h (Nat.not_lt_zero _))
    (coLo_sum _ _ fun x => lowCoeffBound_C_mul_X ((v.1, x)) (hMb c v.1 v.2 x) fun h => ?_)
  beta_reduce; rw [hM0 c v.1 v.2 x (by simpa [wv] using h), map_zero]
end
end PhiModuleTheory.D.TorusChartWeights
end
section

namespace PhiModuleTheory.D
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D.WeightedCoefficientBounds PhiModuleTheory.D.KernelRepresentation

theorem conK_of_cosetActions (hC : IwahoriCosetAnalyticAction) (hT : TorusCosetAffineAction) : MatrixCocycleKernels := by
  intro F _ O _ L s S A _ ϖ 𝔪 B _ _ _ _ ϖO β _ _ d W hyp hcm hϖO hdiv hmem hcpl hfin hπ0 hW1 hWco hIw hTp ht0
  have hcocy := ChangeOfWeight.UnipotentCoordinates.monoid_action_lower_cocycle hyp.hJ hyp.hϖ hyp.hτ hyp.hτu (s := s) (S := S)
  have hπd : ∀ e : S, algebraMap A B ϖ ∣ algebraMap O B (L.τ e L.ϖp) := fun e => by
    rw [← hϖO]; exact map_dvd _ (hdiv e)
  have := hcpl
  have := hyp.fin
  have hlev : ∀ n, {jb : CosetMonomialIndex L s S × β | monomialWeightedDegree₂ L s S jb.1 + d jb.2 ≤ n}.Finite := fun n =>
    RestrictedLimitIdentity.deg_fin (C := Cos L s) (wv L S) d (PositiveRootVariablesFinite.finite_setOf_wdeg_wv_le L S) n
  have htor : ∀ g ∈ L.TpS, ∃ K₀ : CosetMonomialIndex L s S × β → CosetMonomialIndex L s S × β → B,
      (∀ j l, K₀ j l ∈ Ideal.span {algebraMap A B ϖ ^ ((monomialWeightedDegree₂ L s S l.1 + d l.2) - (monomialWeightedDegree₂ L s S j.1 + d j.2))}) ∧
      Repr (algebraMap A B ϖ) (cosetMonomialValue L s S B) (ptAct g) (W g) K₀ := by
    rintro g ⟨a, n, ha, han, rfl⟩
    choose c' k M hM hM0 hpt using fun c e => hT F O L s S a n hyp ha han c e
    choose W₀ hW₀ hW₀p using hTp _ ⟨a, n, ha, han, rfl⟩
    exact ⟨_, fun j l => TorusChartWeights.tor_wt _ d k M W₀ hW₀ hM0 _ j l,
      TorusChartWeights.tor_repr _ k M W₀ _ W (fun c e p hp α => (hpt c e p hp).2.1 α) (fun c p hp => hW₀p c p hp)⟩
  have hiw : ∀ γ ∈ L.IwahoriSet₂, ∃ K₀ : CosetMonomialIndex L s S × β → CosetMonomialIndex L s S × β → B,
      (∀ j l, K₀ j l ∈ Ideal.span {algebraMap A B ϖ ^ ((monomialWeightedDegree₂ L s S l.1 + d l.2) - (monomialWeightedDegree₂ L s S j.1 + d j.2))}) ∧
      Repr (algebraMap A B ϖ) (cosetMonomialValue L s S B) (ptAct γ) (W γ) K₀ := fun γ hγ =>
    IwahoriCosetSeries.concretePoints_iwahori_expansion L s S ϖ ϖO d W hyp hcpl hϖO hdiv γ (fun c e => by
      obtain ⟨c', y, u, v, hy, hv, hp⟩ := hC F O L s S hyp hcm γ hγ c e
      exact ⟨y, hy, fun p hp' α => (hp p hp').2.1 α⟩) (hIw γ hγ)
  obtain ⟨K, hK, hKr, hKu⟩ := ptK A L.IntegralMatrix₂ (L.IwahoriSet₂ ∪ L.TpS) ϖ 𝔪 B (CosetMonomialIndex L s S) (Pt L s S) β
    (fun jb => monomialWeightedDegree₂ L s S jb.1 + d jb.2) (cosetMonomialValue L s S B) (fun γ => ptAct γ) W hlev hcpl hmem hfin
    (fun c hc h => PositiveRootVariablesFinite.ident_c L s S hcpl hπ0 hϖO c hc h) (fun p => ⟨hcocy.1 p, hW1 p⟩)
    (fun γ hγ γ' hγ' p => ⟨(hcocy.2.1 γ hγ γ' hγ' p).1, hWco γ hγ γ' hγ' p⟩)
    (fun γ hγ => hγ.elim (hiw γ) (htor γ))
  refine ⟨K, hK, hKr, hKu, ?_⟩
  choose c' k M hM hM0 hpt using fun c e => hT F O L s S (fun i : Fin L.m => L.ϖp ^ (L.m - 1 - (i : ℕ)))
    (L.m - 1) hyp (fun i j h => pow_dvd_pow _ (Nat.sub_le_sub_left h _)) (fun i => pow_dvd_pow _ (Nat.sub_le _ _)) c e
  choose W₀ hW₀ hW₀p using ht0
  have hMb : ∀ c e (α x : UnipotentCoordinates.PositiveRoot L.m), algebraMap O B (M c e α x) ∈ Ideal.span {algebraMap A B ϖ ^ x.ht} := by
    intro c e α x
    have h1 : ((x.1.1 : ℕ)) < x.1.2 := x.2
    have h2 := x.1.2.isLt
    have h := hM c e α x (L.ϖp ^ x.ht) (by
      show L.ϖp ^ (L.m - 1 - (x.1.2 : ℕ)) * L.ϖp ^ x.ht = L.ϖp ^ (L.m - 1 - (x.1.1 : ℕ))
      rw [← pow_add]; congr 1; unfold UnipotentCoordinates.PositiveRoot.ht; omega)
    rw [map_pow, Ideal.mem_span_singleton] at h
    rw [Ideal.mem_span_singleton]
    exact dvd_trans (pow_dvd_pow_of_dvd (hπd e) _) (by rw [← map_pow]; exact map_dvd _ h)
  have hlo := TorusChartWeights.tor_lo _ d k M W₀ hW₀ hM0 hMb L.t0
  have e := hKu ⟨L.t0, L.t0_mem⟩ _ (fun j => ProductIndexAdicSums.null_of_deg (fun jb : CosetMonomialIndex L s S × β => monomialWeightedDegree₂ L s S jb.1 + d jb.2)
      hlev _ (monomialWeightedDegree₂ L s S j.1 + d j.2) fun l => by
        rw [span_pow_eq]; exact span_mono _ (by omega) (hlo j l).1)
    (TorusChartWeights.tor_repr _ k M W₀ L.t0 W (fun c e p hp α => (hpt c e p hp).2.1 α) (fun c p hp => hW₀p c p hp))
  intro j l
  exact (congrFun (congrFun e j) l) ▸ hlo j l

end PhiModuleTheory.D
end
section

noncomputable section
namespace PhiModuleTheory.GoodMatrixSubmonoid
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.PowerSeriesDecay PhiModuleTheory.DecayInverseElimination PhiModuleTheory.RestrictedSeriesMatrixEvaluation PhiModuleTheory.RootHeightWeights PhiModuleTheory.IwahoriGenerators Classicality PhiModuleTheory.UnitriangularExtension

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [IsLocalRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[p] E] (L : Classicality.LocalDataAtPrime p O E) {N : ℕ} (ϖ : O) (c : ℕ) [IsAdicComplete (Ideal.span {ϖ}) O]

def embeddedIntegralMatrix (e : L.Emb) (g : L.G N) : Matrix (Fin N) (Fin N) O := fun i j => integralEmbeddingValue L e ((g (L.pl e)).val i j)

omit [IsLocalRing O] [IsAdicComplete (Ideal.span {ϖ}) O] in
theorem tauOMul (hinj : Function.Injective (algebraMap O E)) {e : L.Emb} {x y : L.K (L.pl e)}
    (hx : x ∈ L.Ov (L.pl e)) (hy : y ∈ L.Ov (L.pl e)) : integralEmbeddingValue L e (x * y) = integralEmbeddingValue L e x * integralEmbeddingValue L e y :=
  hinj (by rw [map_mul, tauOSpec L hx, tauOSpec L hy, tauOSpec L (Subring.mul_mem _ hx hy), map_mul])

omit [IsLocalRing O] [IsAdicComplete (Ideal.span {ϖ}) O] in
theorem uniDecay {Y : PositiveRoot N → MvPowerSeries (L.Var N) O}
    (hY : ∀ α, Decay ϖ (wtVar L) c (htInt α) (Y α)) (m j : Fin N) :
    Decay ϖ (wtVar L) c ((j : ℤ) - m) (upperUnipotentMatrix Y m j) := by
  unfold upperUnipotentMatrix
  simp only [Matrix.of_apply]
  split_ifs with h1 h2
  · have := hY ⟨(m, j), h1⟩
    exact this
  · subst h2; simpa using (dcOne : Decay ϖ (wtVar L) c 0 (1 : MvPowerSeries (L.Var N) O))
  · exact decay_zero _

theorem good_of_mem_iwahoriGen (hc : 0 < c) (hNc : N ≤ c) (hϖ : ϖ ∈ IsLocalRing.maximalIdeal O)
    (hinj : Function.Injective (algebraMap O E)) (hmax : ∀ y : O, ¬ IsUnit y → ϖ ∣ y) (e : L.Emb)
    {g : L.G N} (hg : g ∈ IwahoriGeneratorSet L) : Good L ϖ c e g := by
  intro Y hY
  have hw := wtVarPos L (N := N)
  have hv := fun i j => hg (L.pl e) i j
  set M := embeddedIntegralMatrix L e g with hM
  have hMmap : M.map (algebraMap O E) = (g (L.pl e)).val.map (L.τ e) := by
    ext i j; exact tauOSpec L (hv i j).1
  set Mi : Matrix (Fin N) (Fin N) O := Matrix.of fun i j => integralEmbeddingValue L e ((g (L.pl e))⁻¹.val i j) with hMi
  have hMinv : M * Mi = 1 := by
    apply Matrix.map_injective hinj
    show (M * Mi).map (algebraMap O E) = (1 : Matrix (Fin N) (Fin N) O).map (algebraMap O E)
    rw [mapMulH, Matrix.map_one _ (map_zero _) (map_one _), hMmap]
    have h2 : Mi.map (algebraMap O E) = (g (L.pl e))⁻¹.val.map (L.τ e) := by
      ext i j; exact tauOSpec L (hv i j).2.1
    rw [h2, ← mapMulH, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have hdet : IsUnit M.det := Matrix.isUnit_det_of_right_inverse hMinv
  have hϖv : ϖ ∣ integralEmbeddingValue L e (L.ϖ (L.pl e) : L.K (L.pl e)) := hmax _ (L.τϖ e _ (tauOSpec L (L.mem _).1))
  have hbel : ∀ i j, j < i → ϖ ∣ M i j := by
    intro i j hji
    have h1 := (hv i j).2.2 hji
    have e1 : (g (L.pl e)).val i j = (L.ϖ (L.pl e) : L.K (L.pl e)) *
        ((g (L.pl e)).val i j * (((L.ϖ (L.pl e))⁻¹ : (L.K (L.pl e))ˣ) : L.K (L.pl e))) := by
      rw [mul_comm, mul_assoc, Units.inv_mul, mul_one]
    show ϖ ∣ integralEmbeddingValue L e ((g (L.pl e)).val i j)
    rw [e1, tauOMul L hinj (L.mem _).1 h1]
    exact dvd_mul_of_dvd_left hϖv _
  have hJ : ∀ y : O, IsUnit (ϖ * y + 1) := fun y => by
    have := unitSub isUnit_one ((Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right y _ hϖ))
    rwa [sub_neg_eq_add, add_comm] at this
  have hdiag : ∀ i, IsUnit (M i i) :=
    ChangeOfWeight.GoodLowerTriangular.diag_unit_jac hJ (fun i j h => Ideal.mem_span_singleton.2 (hbel i j h)) hdet
  set X : Matrix (Fin N) (Fin N) (MvPowerSeries (L.Var N) O) := M.map MvPowerSeries.C * upperUnipotentMatrix Y with hX
  have hK : IsOffsetDecayMatrix ϖ (wtVar L) c X := by
    intro i j
    refine ⟨?_, fun hij => ?_⟩
    · simp only [hX, Matrix.mul_apply, Matrix.map_apply]
      refine Decay.sum _ _ fun m _ => ?_
      rcases le_or_gt i m with him | him
      · refine ((uniDecay L ϖ c hY m j).cmul' _).mono ?_
        have : (i : ℤ) ≤ m := by exact_mod_cast him
        linarith
      · obtain ⟨t, ht⟩ := hbel i m him
        rw [ht, show ϖ * t = ϖ ^ 1 * t by ring]
        refine ((uniDecay L ϖ c hY m j).decay_C_pow_mul t 1).mono ?_
        have h1 : (i : ℕ) < N := i.2
        have h2 : (m : ℕ) < i := him
        have : (N : ℤ) ≤ c := by exact_mod_cast hNc
        push_cast; omega
    · subst hij
      simp only [hX, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, MvPowerSeries.constantCoeff_C]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hii : MvPowerSeries.constantCoeff (upperUnipotentMatrix Y i i) = 1 := by simp [upperUnipotentMatrix]
      rw [hii, mul_one]
      have hrest : ∑ m ∈ Finset.univ.erase i, M i m * MvPowerSeries.constantCoeff (upperUnipotentMatrix Y m i) ∈
          IsLocalRing.maximalIdeal O := by
        refine Ideal.sum_mem _ fun m hm => ?_
        rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hm) with h | h
        · obtain ⟨t, ht⟩ := hbel i m h
          rw [ht, mul_assoc]; exact Ideal.mul_mem_right _ _ hϖ
        · have : upperUnipotentMatrix Y m i = 0 := by simp [upperUnipotentMatrix, not_lt.2 h.le, h.ne']
          rw [this, map_zero, mul_zero]; exact Ideal.zero_mem _
      have := unitSub (hdiag i) ((Ideal.neg_mem_iff _).2 hrest)
      rwa [sub_neg_eq_add] at this
  obtain ⟨Z', B, hZ', hBl, hBD, hBu, hXe⟩ := elim hc hϖ N X hK
  refine ⟨fun α => Z' α.1.1 α.1.2, 0, fun i => B i i, fun α => hZ' _ _ α.2,
    fun i => ⟨by simpa using hBD i i, hBu i⟩, fun y => ?_⟩
  have resU : ∀ m j, IsRes (Ideal.span {ϖ}) (upperUnipotentMatrix Y m j) := fun m j => (uniDecay L ϖ c hY m j).isRes hw
  have resC : ∀ i j, IsRes (Ideal.span {ϖ})
      ((M.map (MvPowerSeries.C : O →+* MvPowerSeries (L.Var N) O)) i j) := fun i j => isRes_C _
  have resUp : ∀ i j, IsRes (Ideal.span {ϖ}) (UpMat (1 : O) 0 Z' i j) := fun i j => by
    unfold UpMat
    split_ifs with h1 h2
    · simpa using (isRes_C (I := Ideal.span {ϖ}) (ι := L.Var N) (1 : O))
    · exact (isRes_C _).mul ((hZ' i j h2).isRes hw)
    · simpa using (isRes_C (I := Ideal.span {ϖ}) (ι := L.Var N) (0 : O))
  have resB : ∀ i j, IsRes (Ideal.span {ϖ}) (B i j) := fun i j => (hBD i j).isRes hw
  have h1 : X.map (fun f => evF (Ideal.span {ϖ}) f y) = M * (upperUnipotentMatrix fun α => evF (Ideal.span {ϖ}) (Y α) y) := by
    rw [hX, evMat _ _ resC resU]
    congr 1
    · ext i j; simp [restricted_eval_C]
    · ext i j
      simp only [Matrix.map_apply, upperUnipotentMatrix, Matrix.of_apply]
      split_ifs <;> simp [evOne, evZero]
  have h2 : X.map (fun f => evF (Ideal.span {ϖ}) f y) =
      (upperUnipotentMatrix fun α => evF (Ideal.span {ϖ}) (Z' α.1.1 α.1.2) y) * B.map (fun f => evF (Ideal.span {ϖ}) f y) := by
    rw [hXe, evMat _ _ resUp resB]
    congr 1
    ext i j
    simp only [Matrix.map_apply, upperUnipotentMatrix, Matrix.of_apply, UpMat]
    by_cases h3 : i = j
    · subst h3; simp [evOne]
    · by_cases h4 : i < j
      · rw [if_neg h3, if_pos h4, dif_pos h4, restrictedEval_C_mul _ ((hZ' i j h4).isRes hw)]; simp
      · rw [if_neg h3, if_neg h4, dif_neg h4, if_neg h3, evZero]
  refine ⟨(B.map fun f => evF (Ideal.span {ϖ}) f y).map (algebraMap O E), fun i j hij => ?_, fun i => ?_, ?_⟩
  · simp only [Matrix.map_apply]
    rw [hBl hij, evZero, map_zero]
  · simp
  · rw [← hMmap, ← mapMulH, ← h1, h2, mapMulH]

def goodSub (hc : 0 < c) (e : L.Emb) : Submonoid (L.G N) where
  carrier := {δ | Good L ϖ c e δ}
  mul_mem' := fun h1 h2 => goodMul L ϖ c hc h1 h2
  one_mem' := goodOne L ϖ c e

theorem good_of_mem_delta (hc : 0 < c) (hNc : N ≤ c) (hϖ : ϖ ∈ IsLocalRing.maximalIdeal O)
    (hinj : Function.Injective (algebraMap O E)) (hmax : ∀ y : O, ¬ IsUnit y → ϖ ∣ y) (e : L.Emb)
    {δ : L.G N} (hδ : δ ∈ L.IwahoriDominantMonoid N) : Good L ϖ c e δ := by
  have hle : L.IwahoriDominantMonoid N ≤ goodSub L ϖ c hc e := by
    refine sup_le (fun g hg => good_of_mem_iwahoriGen L ϖ c hc hNc hϖ hinj hmax e (iwahori_le_iwahoriGenSubgroup L hg)) ((Submonoid.closure_le).2 ?_)
    rintro t ⟨a, ha, rfl⟩
    exact goodTor L ϖ c e a ha
  exact hle hδ
end

end PhiModuleTheory.GoodMatrixSubmonoid

end
end
section

noncomputable section
namespace PhiModuleTheory.O.CosetChartExistence
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D PhiModuleTheory.D.WeightedCoefficientBounds PhiModuleTheory.D.SeriesLiftLimit

section
variable {B : Type} [CommRing B] {π : B} {V : Type} {w : V → ℕ}

theorem coBd_substF [IsAdicComplete (Ideal.span {π}) B] {d : ℕ} {f : MvPowerSeries V B}
    (hf : CoBd π w 0 d f) (hfr : IsRes (Ideal.span {π}) f) {Y : V → MvPowerSeries V B}
    (hY : ∀ v, CoBd π w 0 (w v) (Y v)) : CoBd π w 0 d (substF (Ideal.span {π}) Y f) := by
  intro l
  rw [coeff_substF]
  refine NullFamilyProducts.nullSum_mem_of_pow_le (Ideal.span {π}) (isNull_subst_terms hfr Y l)
    (i := weightedDegree w l + 0 - d) (span_pow_eq π _).le fun j => ?_
  have h1 := hf j
  have h2 := coBd_fprod hY j l
  exact span_mono π (by omega) (span_mul π h1 h2)
end

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)
  {B : Type} [CommRing B] [Algebra O B] (π : B)

def HasChartOnCosets (γ : L.IntegralMatrix₂) : Prop := ∀ c : Cos L s, ∃ Y : PositiveRootVariables L S → MvPowerSeries (PositiveRootVariables L S) B,
  (∀ v, CoBd π (wv L S) 0 (wv L S v) (Y v)) ∧ ∀ p : Pt L s S, p.1 = c → ∀ v,
    algebraMap O B ((ptAct γ p).2 v.1 v.2) =
      evF (Ideal.span {π}) (Y v) fun w => algebraMap O B (p.2 w.1 w.2)

theorem one_mem_iwahori : (1 : L.IntegralMatrix₂) ∈ L.IwahoriSet₂ := by
  show IsUnit (1 : L.IntegralMatrix₂).det ∧ _
  refine ⟨by rw [Matrix.det_one]; exact isUnit_one, fun i j h => ?_⟩
  rw [Matrix.one_apply_ne (ne_of_lt h).symm]; exact Ideal.zero_mem _

variable {L s S π}

theorem hasChartOnCosets_mul [IsLocalRing O] [IsAdicComplete (Ideal.span {π}) B] (hyp : Hyp L s) {γ γ' : L.IntegralMatrix₂}
    (hγ : γ ∈ L.IwahoriTorusMonoid) (hγ' : γ' ∈ L.IwahoriTorusMonoid) (h : HasChartOnCosets L s S π γ) (h' : HasChartOnCosets L s S π γ') :
    HasChartOnCosets L s S π (γ * γ') := by
  intro c
  obtain ⟨Y', hY'b, hY'e⟩ := h' c
  obtain ⟨Y, hYb, hYe⟩ := h (cosAct L s γ' c)
  have hres : ∀ Z : PositiveRootVariables L S → MvPowerSeries (PositiveRootVariables L S) B, (∀ v, CoBd π (wv L S) 0 (wv L S v) (Z v)) →
      ∀ v, IsRes (Ideal.span {π}) (Z v) := fun Z hZ v => coBd_null (PositiveRootVariablesFinite.finite_setOf_wdeg_wv_le L S) (hZ v)
  refine ⟨fun v => substF (Ideal.span {π}) Y' (Y v), fun v => coBd_substF (hYb v) (hres Y hYb v) hY'b,
    fun p hp v => ?_⟩
  have hm := (ChangeOfWeight.UnipotentCoordinates.monoid_action_lower_cocycle hyp.hJ hyp.hϖ hyp.hτ hyp.hτu (s := s) (S := S)).2.1 γ hγ γ' hγ' p
  rw [hm.1, hYe (ptAct γ' p) (by rw [← hp]; rfl) v, evF_substF (hres Y' hY'b) (hres Y hYb v)]
  congr 1
  funext w
  exact hY'e p hp w
end
end PhiModuleTheory.O.CosetChartExistence
end
end
section

noncomputable section
namespace PhiModuleTheory.O.CosetChartExistence
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D PhiModuleTheory.D.WeightedCoefficientBounds PhiModuleTheory.D.SeriesLiftLimit

noncomputable local instance PositiveRootFintype.fintype_positiveRoot (m : ℕ) : Fintype (ChangeOfWeight.UnipotentCoordinates.PositiveRoot m) := PositiveRootVariablesFinite.posRootFintype m

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
  {B : Type} [CommRing B] [Algebra O B] {π : B}

theorem hasChartOnCosets_of_mem_iwS [IsLocalRing O] [IsAdicComplete (Ideal.span {π}) B] (hyp : Hyp L s) (hcm : T.ClaimMat)
    {ϖO : O} (hϖO : algebraMap O B ϖO = π) (hdiv : ∀ e, ϖO ∣ L.τ e L.ϖp) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriSet₂) :
    HasChartOnCosets L s S π γ := by
  intro c
  have hπd : ∀ e : S, π ∣ algebraMap O B (L.τ e L.ϖp) := fun e => by
    rw [← hϖO]; exact map_dvd _ (hdiv e)
  choose c' y u v' hy hv hp using fun e : S => iwahoriCosetAnalyticAction_holds F O L s S hyp hcm γ hγ c e
  have hinj : ∀ e : S, Function.Injective (fun x : UnipotentCoordinates.PositiveRoot L.m => ((e, x) : PositiveRootVariables L S)) :=
    fun e x x' h => (Prod.mk.inj h).2
  refine ⟨fun v => renameMapSeries (fun x : UnipotentCoordinates.PositiveRoot L.m => ((v.1, x) : PositiveRootVariables L S)) (algebraMap O B) (y v.1 v.2),
    fun v => coeffBound_renameMapSeries (hinj v.1) _ _ (hπd v.1) (wv L S) (hy v.1 v.2), fun p hp' v => ?_⟩
  have := hyp.cpl v.1
  have hres : IsRes (Ideal.span {L.τ v.1 L.ϖp}) (y v.1 v.2) :=
    coBd_null (IwahoriCosetSeries.positiveRoot_fin L.m) (a := 0) fun l => by rw [Nat.add_zero]; exact hy v.1 v.2 l
  change algebraMap O B (xNew γ p v.1 v.2) = _
  rw [(hp v.1 p hp').2.1 v.2]
  exact (restrictedEval_renameMapSeries (hinj v.1) (algebraMap O B) (y v.1 v.2) (pow_map _ (hπd v.1)) (p.2 v.1) _
    (fun x => rfl) (isLimSum_nsum (hres.isNull_terms (p.2 v.1)))).symm

theorem hasChartOnCosets_of_mem_tpS [IsLocalRing O] [IsAdicComplete (Ideal.span {π}) B] (hyp : Hyp L s) {g : L.IntegralMatrix₂}
    (hg : g ∈ L.TpS) : HasChartOnCosets L s S π g := by
  obtain ⟨a, n, ha, han, rfl⟩ := hg
  intro c
  choose c' k M hM hM0 hpt using fun e : S => torAn F O L s S a n hyp ha han c e
  refine ⟨fun v => TorusChartWeights.torusAffineCoordinateChange L S B k M v, fun v => ?_, fun p hp v => ?_⟩
  · refine AffineSubstitutionBounds.coBd_add (AffineSubstitutionBounds.coBd_C (TorusChartWeights.mem_pow_zero π (Nat.zero_sub _)))
      (AffineSubstitutionBounds.coBd_sum _ _ fun x => AffineSubstitutionBounds.coeffBound_C_mul_X ((v.1, x)) ?_)
    by_cases h : v.2.ht < x.ht
    · beta_reduce; rw [hM0 v.1 v.2 x h, map_zero]; exact Ideal.zero_mem _
    · exact TorusChartWeights.mem_pow_zero π (show x.ht + 0 - v.2.ht = 0 by omega)
  · change algebraMap O B (xNew (Matrix.diagonal a) p v.1 v.2) = _
    dsimp only
    rw [(hpt v.1 p hp).2.1 v.2, TorusChartWeights.torusAffineCoordinateChange, AffineSubstitutionBounds.restrictedEval_affineSeries, finsum_eq_sum_of_fintype, map_add, map_sum]
    simp only [map_mul]

theorem hasChartOnCosets_of_mem_dl [IsLocalRing O] [IsAdicComplete (Ideal.span {π}) B] (hyp : Hyp L s) (hcm : T.ClaimMat)
    {ϖO : O} (hϖO : algebraMap O B ϖO = π) (hdiv : ∀ e, ϖO ∣ L.τ e L.ϖp) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) :
    HasChartOnCosets L s S π γ := by
  induction hγ using Submonoid.closure_induction with
  | mem x hx => exact hx.elim (hasChartOnCosets_of_mem_iwS hyp hcm hϖO hdiv) (hasChartOnCosets_of_mem_tpS hyp)
  | one => exact hasChartOnCosets_of_mem_iwS hyp hcm hϖO hdiv (one_mem_iwahori L)
  | mul x y hx hy ihx ihy => exact hasChartOnCosets_mul hyp hx hy ihx ihy
end
end PhiModuleTheory.O.CosetChartExistence
end
end
section

noncomputable section
namespace PhiModuleTheory.O.CosetChartExistence
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.D.WeightedCoefficientBounds

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
  {B : Type} [CommRing B] [Algebra O B] {π : B}

theorem t0_chart [IsLocalRing O] [Fintype (PositiveRootVariables L S)] [IsAdicComplete (Ideal.span {π}) B] (hyp : Hyp L s)
    {ϖO : O} (hϖO : algebraMap O B ϖO = π) (hdiv : ∀ e, ϖO ∣ L.τ e L.ϖp) (c : Cos L s) :
    ∃ (k₀ : PositiveRootVariables L S → B) (M' : PositiveRootVariables L S → PositiveRootVariables L S → B),
      (∀ v, CoBd π (wv L S) 0 (wv L S v) (MvPowerSeries.C (k₀ v) +
        ∑ w, MvPowerSeries.C (π * M' v w) * MvPowerSeries.X w)) ∧
      ∀ p : Pt L s S, p.1 = c → ∀ v, algebraMap O B ((ptAct L.t0 p).2 v.1 v.2) =
        evF (Ideal.span {π}) (MvPowerSeries.C (k₀ v) + ∑ w, MvPowerSeries.C (π * M' v w) * MvPowerSeries.X w)
          fun w => algebraMap O B (p.2 w.1 w.2) := by
  choose c' k M hM hM0 hpt using fun e : S => torAn F O L s S (fun i : Fin L.m => L.ϖp ^ (L.m - 1 - (i : ℕ)))
    (L.m - 1) hyp (fun i j h => pow_dvd_pow _ (Nat.sub_le_sub_left h _)) (fun i => pow_dvd_pow _ (Nat.sub_le _ _)) c e
  have hMb : ∀ (e : S) (α x : UnipotentCoordinates.PositiveRoot L.m), ∃ b : B, algebraMap O B (M e α x) = π * b := by
    intro e α x
    have h1 : ((x.1.1 : ℕ)) < x.1.2 := x.2
    have h2 := x.1.2.isLt
    have h := hM e α x (L.ϖp ^ x.ht) (by
      show L.ϖp ^ (L.m - 1 - (x.1.2 : ℕ)) * L.ϖp ^ x.ht = L.ϖp ^ (L.m - 1 - (x.1.1 : ℕ))
      rw [← pow_add]; congr 1; unfold UnipotentCoordinates.PositiveRoot.ht; omega)
    rw [map_pow, Ideal.mem_span_singleton] at h
    have hd : ϖO ∣ M e α x := dvd_trans (hdiv e) (dvd_trans (dvd_pow_self _ (by unfold UnipotentCoordinates.PositiveRoot.ht; omega)) h)
    obtain ⟨q, hq⟩ := hd
    exact ⟨algebraMap O B q, by rw [hq, map_mul, hϖO]⟩
  choose mb hmb using hMb
  refine ⟨fun v => algebraMap O B (k v.1 v.2), fun v w => if w.1 = v.1 then mb v.1 v.2 w.2 else 0,
    fun v => ?_, fun p hp v => ?_⟩
  · refine AffineSubstitutionBounds.coBd_add (AffineSubstitutionBounds.coBd_C (TorusChartWeights.mem_pow_zero π (Nat.zero_sub _)))
      (AffineSubstitutionBounds.coBd_sum _ _ fun w => AffineSubstitutionBounds.coeffBound_C_mul_X w ?_)
    by_cases h : v.2.ht < w.2.ht
    · have : π * (if w.1 = v.1 then mb v.1 v.2 w.2 else 0) = 0 := by
        split_ifs
        · rw [← hmb, hM0 v.1 v.2 w.2 h, map_zero]
        · rw [mul_zero]
      beta_reduce; rw [this]; exact Ideal.zero_mem _
    · exact TorusChartWeights.mem_pow_zero π (show wv L S w + 0 - wv L S v = 0 by unfold wv; omega)
  · have := PositiveRootVariablesFinite.posRootFintype L.m
    change algebraMap O B (xNew (Matrix.diagonal fun i : Fin L.m => L.ϖp ^ (L.m - 1 - (i : ℕ))) p v.1 v.2) = _
    rw [show (MvPowerSeries.C (algebraMap O B (k v.1 v.2)) + ∑ w, MvPowerSeries.C
        (π * (if w.1 = v.1 then mb v.1 v.2 w.2 else 0)) * MvPowerSeries.X w : MvPowerSeries (PositiveRootVariables L S) B) =
        AffineSubstitutionBounds.affineSeries id (algebraMap O B (k v.1 v.2)) (fun w => π * (if w.1 = v.1 then mb v.1 v.2 w.2 else 0))
        from rfl, AffineSubstitutionBounds.restrictedEval_affineSeries, (hpt v.1 p hp).2.1 v.2, finsum_eq_sum_of_fintype, map_add, map_sum]
    congr 1
    refine Fintype.sum_of_injective (fun x : UnipotentCoordinates.PositiveRoot L.m => ((v.1, x) : PositiveRootVariables L S))
      (fun x x' h => (Prod.mk.inj h).2) _ _ (fun w hw => ?_) (fun x => ?_)
    · have hne : w.1 ≠ v.1 := fun h => hw ⟨w.2, Prod.ext h.symm rfl⟩
      rw [if_neg hne, mul_zero, zero_mul]
    · simp only [id, if_true, map_mul, ← hmb]
end
end PhiModuleTheory.O.CosetChartExistence
end
end
