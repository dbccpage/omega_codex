import Gln.Reciprocity.RegularWeight.Algebra.PowerSeriesVariables.RegularParameters
import Gln.Reciprocity.RegularWeight.Algebra.PowerSeriesVariables.NilpotentEvaluation
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalBase
import Mathlib.RingTheory.AdicCompletion.Topology
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.GaloisDatum
import Gln.Reciprocity.RegularWeight.Families.Patching.GeneratingSets
section

noncomputable section
namespace ChangeOfWeight
namespace ShiftedParameterIdeal
open MvPowerSeries ChangeOfWeight.ShiftedPointRestriction

def wS {O : Type} [CommRing O] {r k : ℕ} (a : Fin r → O) (v : Fin k → O) : Fin k → O := fun i =>
  (if h : (i : ℕ) < r then a ⟨i, h⟩ else 0) + v i

theorem wS_apply_eq_add {O : Type} [CommRing O] {r k : ℕ} (a : Fin r → O) (v : Fin k → O) (i : Fin r) (hi : (i : ℕ) < k) :
    wS a v ⟨i, hi⟩ = a i + v ⟨i, hi⟩ := by
  simp [wS]

theorem shiftedValue_mem {O : Type} [CommRing O] {r k : ℕ} (a : Fin r → O) (v : Fin k → O) (P : Ideal O)
    (ha : ∀ i, a i ∈ P) (hv : ∀ i, v i ∈ P) (i : Fin k) : wS a v i ∈ P := by
  unfold wS
  refine P.add_mem ?_ (hv i)
  split_ifs
  · exact ha _
  · exact P.zero_mem

theorem parameterIdeal_shifted_eq_span {O : Type} [CommRing O] {N r : ℕ} (j : Fin r → Fin N) (hj : Function.Injective j) (k : ℕ)
    (a : Fin r → O) (p : Fin k → MvPowerSeries (Fin N) O) (v : Fin k → O) (hp : ∀ i, p i = C (v i)) :
    parI (fun i => (X (j i) : MvPowerSeries (Fin N) O) - C (a i)) k p =
      Ideal.span ((fun s => (X s : MvPowerSeries (Fin N) O) - C (bVal j k (wS a v) s)) ''
        (vSet j k : Set (Fin N))) := by
  unfold parI
  congr 1
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨j i, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hi, rfl⟩), ?_⟩
    simp only
    rw [bVal_j j hj k _ i hi, wS_apply_eq_add, hp, map_add]
    ring
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨i, hi, rfl⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).2
    refine ⟨i, hi, ?_⟩
    simp only
    rw [bVal_j j hj k _ i hi, wS_apply_eq_add, hp, map_add]
    ring

end ShiftedParameterIdeal
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
open MvPowerSeries IsLocalRing ChangeOfWeight.ShiftedPointRestriction ChangeOfWeight.ShiftedParameterIdeal

theorem shiftedPowerSeries_holds : ChangeOfWeight.T.ShiftedPowerSeriesVariables := by
  classical
  intro O O' _ _ _ _ oe N r c₁ ϖ j a _ _ hcomp hϖ hc hj ha halg
  let _ : WithIdeal O := ⟨maximalIdeal O⟩
  have hadic : IsAdic (maximalIdeal O) := rfl
  obtain ⟨hcs, ht2⟩ := (IsAdic.isAdicComplete_iff hadic).1 hcomp
  have hvm : ∀ (k : ℕ) (n : Fin k → ℕ) (i : Fin k), oe.symm (ϖ ^ c₁ * (n i : O')) ∈ maximalIdeal O := by
    intro k n i
    simp only [map_mul, map_pow, map_natCast]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hϖ _ (by omega))
  have hbm : ∀ (k : ℕ) (n : Fin k → ℕ) (s : Fin N),
      bVal j k (wS a fun i => oe.symm (ϖ ^ c₁ * (n i : O'))) s ∈ maximalIdeal O := fun k n s =>
    bVal_mem j k _ _ (shiftedValue_mem a _ _ ha (hvm k n)) s
  have hb : ∀ (k : ℕ) (n : Fin k → ℕ) (s : Fin N),
      IsTopologicallyNilpotent (bVal j k (wS a fun i => oe.symm (ϖ ^ c₁ * (n i : O'))) s) := fun k n s =>
    WithIdeal.isTopologicallyNilpotent_of_mem (hbm k n s)
  have hb' : ∀ (k : ℕ) (n : Fin k → ℕ) (s : Fin N),
      IsTopologicallyNilpotent ((-bVal j k (wS a fun i => oe.symm (ϖ ^ c₁ * (n i : O')))) s) := fun k n s =>
    WithIdeal.isTopologicallyNilpotent_of_mem
      (show (-bVal j k _) s ∈ maximalIdeal O from (maximalIdeal O).neg_mem_iff.2 (hbm k n s))
  have heq : ∀ (k : ℕ) (n : Fin k → ℕ),
      parI (fun i => (X (j i) : MvPowerSeries (Fin N) O) - C (a i)) k (parameterValues (MvPowerSeries (Fin N) O) ϖ c₁ n) =
        Ideal.span ((fun s => (X s : MvPowerSeries (Fin N) O) -
          C (bVal j k (wS a fun i => oe.symm (ϖ ^ c₁ * (n i : O'))) s)) '' (vSet j k : Set (Fin N))) :=
    fun k n => parameterIdeal_shifted_eq_span j hj k a _ _ (fun i => halg _)
  refine ⟨fun k n => ?_, fun n => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := regCore (vSet j k) _ (hb k n) (hb' k n) (bVal_out j k _)
    rw [heq k n]
    refine ⟨h1, ?_, ?_⟩
    · rw [injective_iff_map_eq_zero (algebraMap O' _)]
      intro x hx
      rw [← Ideal.Quotient.mk_algebraMap, halg, Ideal.Quotient.eq_zero_iff_mem] at hx
      have := h2 _ hx
      simpa using this
    · intro hk j'
      rw [halg]
      have hre : (X (j ⟨k, hk⟩) : MvPowerSeries (Fin N) O) - C (a ⟨k, hk⟩) - C (oe.symm (ϖ ^ c₁ * (j' : O'))) =
          X (j ⟨k, hk⟩) - C (a ⟨k, hk⟩ + oe.symm (ϖ ^ c₁ * (j' : O'))) := by
        rw [map_add]; ring
      show (X (j ⟨k, hk⟩) : MvPowerSeries (Fin N) O) - C (a ⟨k, hk⟩) - C (oe.symm (ϖ ^ c₁ * (j' : O'))) ∉ _
      rw [hre]
      apply h3
      intro hm
      obtain ⟨i, hi, hji⟩ := (Finset.mem_filter.1 hm).2
      have := hj hji
      rw [this] at hi
      simp at hi
  · have hV : vSet j r = Finset.univ.image j := by
      ext s; simp [vSet]
    have hcard : Fintype.card {s // s ∉ vSet j r} = N - r := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hV, Finset.card_image_of_injective _ hj]
      simp
    rw [heq r n]
    exact quoCore (vSet j r) _ (Fintype.equivFinOfCardEq hcard).symm (hb r n) (hb' r n) (bVal_out j r _)

end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight

theorem surOfHolds : ChangeOfWeight.T.HeckeSurjectivityOfLevelwise := by
  intro l _ E m q k D U ex Q Dn A Δ Tp _ _ _ _ _ Wt V J Ref x₀ r W thn hS hm hN hfA hcA hlA hI hD hA hTh
    hgen _hpow hfin
  have := hN
  have hl : l.Prime := Fact.out
  have hα : W.α = (algebraMap _ _).comp (NullIdealFibreSum.evP W.𝒜.𝔇 Dn m thn) :=
    NullIdealFibreSum.alpha_eq W.𝒜.𝔇 Dn m thn l W.𝒜.Th (fun γ e hγ => hTh γ e hγ)
  have hgen' : ∀ n (h : W.𝒜.𝔇.H n), ∃ h' ∈ Subring.closure (Set.range (W.𝒜.𝔇.s n) ∪
      NullIdealFibreSum.levelGeneratingSet W.𝒜.𝔇 Dn m thn W.tY n ∪ {y | ∃ x ∈ NullIdealFibreSum.levelGeneratingSet W.𝒜.𝔇 Dn m thn W.tY n, x * y = 1}),
      ∀ (a : FiniteCoefficientModule A Δ), (W.𝒜.𝔇.I ^ W.𝒜.𝔇.κ n • ⊤ : Submodule A a.X) = ⊥ →
        ∀ j (v : (W.𝒜.𝔇.D n a).X j), h • v = h' • v := fun n h => hgen n h
  refine ⟨fun M₁ M₂ h₁ h₂ f => ?_, fun j a' ha => ?_⟩
  · obtain ⟨hsur, -⟩ := NullIdealFibreSum.core hS l hl hfA hcA hlA W.𝒜.𝔇 hI W.𝒜.t W.𝒜.u W.𝒜.𝒦 hA Dn m hm thn W.tY hD
      hgen' (Fin 2) ![M₁, M₂] (by
        intro i
        fin_cases i
        · exact hfin _ h₁
        · exact hfin _ h₂)
    obtain ⟨⟨F, ⟨_, kk, rfl⟩⟩, hFk⟩ :=
      IsLocalization.surj (Submonoid.powers ((l : ℕ) : ∀ n, W.𝒜.𝔇.H n)) f
    obtain ⟨g, hg⟩ := hsur F
    refine ⟨g, kk, ?_⟩
    have key : ((l : ℕ) : W.𝒜.𝔇.Tr l) ^ kk * f - W.α g ∈
        NullIdealFibreSum.deltaFunctorAnnihilator W.𝒜.𝔇 l W.𝒜.𝒦 (fun M => ∃ i, M = ![M₁, M₂] i) := by
      rw [hα, RingHom.comp_apply]
      convert hg using 2
      rw [← hFk, map_pow, map_natCast, mul_comm]
    exact ⟨fun j v => key M₁ ⟨0, rfl⟩ j v, fun j v => key M₂ ⟨1, rfl⟩ j v⟩
  · obtain ⟨-, s, hs⟩ := NullIdealFibreSum.core hS l hl hfA hcA hlA W.𝒜.𝔇 hI W.𝒜.t W.𝒜.u W.𝒜.𝒦 hA Dn m hm thn W.tY hD
      hgen' (Fin 1) ![W.L.Dp j a'] (by
        intro i
        fin_cases i
        exact hfin _ (Or.inr (Or.inr ⟨j, a', ha, rfl⟩)))
    refine ⟨s, fun g => ?_⟩
    obtain ⟨c, hc'⟩ := hs g
    refine ⟨c, fun i v => ?_⟩
    rw [hα]
    exact hc' _ ⟨0, rfl⟩ i v

end ChangeOfWeight
end
end
