import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.CosetRepresentatives
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.Statements
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL dbl)
open NormFunctor (GQ IwahoriPowerSubgroupPi IwahoriPowerSubgroup)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UOperatorCosetSums
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] {m q M : ℕ} {w : Fin q → Pl L}

theorem finite_orbit_iwahoriPowerSubgroup (v : Pl L) (δ : TameTaylorWilesSystems.Gv v m) :
    (MulAction.orbit (IwahoriPowerSubgroup v m M) (δ : TameTaylorWilesSystems.Gv v m ⧸ IwahoriPowerSubgroup v m M)).Finite := by
  obtain ⟨X, hX⟩ := ArithmeticGroupCohomology.LevelIdealQuotient.reps_ex (IwahoriPowerSubgroup v m M) δ (NormFunctor.IwahoriNormalityHecke.fin_k (M := M) δ)
  exact ArithmeticGroupCohomology.LevelIdealQuotient.orbit_fin (Level.triv ℂ (IwahoriPowerSubgroup v m M)) hX

theorem mulSingle_mem_iwahoriPowerSubgroupPi (i : Fin q) {k : TameTaylorWilesSystems.Gv (w i) m} (hk : k ∈ IwahoriPowerSubgroup (w i) m M) :
    (Pi.mulSingle i k : GQ w m) ∈ IwahoriPowerSubgroupPi w m M := by
  refine NormFunctor.AntitoneHeckeRelation.pi_mem.2 fun i' => ?_
  by_cases e : i' = i
  · subst e; simpa using hk
  · rw [Pi.mulSingle_eq_of_ne e]; exact one_mem _

def zs (i : Fin q) (δ : TameTaylorWilesSystems.Gv (w i) m) : Finset (GQ w m) :=
  (finite_orbit_iwahoriPowerSubgroup (M := M) (w i) δ).toFinset.image fun h => Pi.mulSingle i h.out

theorem out_eq_of_orb {v : Pl L} {δ : TameTaylorWilesSystems.Gv v m} {h : TameTaylorWilesSystems.Gv v m ⧸ IwahoriPowerSubgroup v m M}
    (hh : h ∈ MulAction.orbit (IwahoriPowerSubgroup v m M) (δ : TameTaylorWilesSystems.Gv v m ⧸ IwahoriPowerSubgroup v m M)) :
    ∃ k ∈ IwahoriPowerSubgroup v m M, ∃ k' ∈ IwahoriPowerSubgroup v m M, h.out = k * δ * k' := by
  obtain ⟨k, rfl⟩ := hh
  have e : ((k.1 * δ : TameTaylorWilesSystems.Gv v m) : TameTaylorWilesSystems.Gv v m ⧸ IwahoriPowerSubgroup v m M) = ((k • (δ : TameTaylorWilesSystems.Gv v m ⧸ IwahoriPowerSubgroup v m M)).out : TameTaylorWilesSystems.Gv v m) := by
    rw [QuotientGroup.out_eq']; rfl
  have := QuotientGroup.eq.1 e
  exact ⟨k.1, k.2, _, this, by group⟩
end UOperatorCosetSums
end WeightedShifting

namespace WeightedShifting
namespace UOperatorCosetSums
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] {m q M : ℕ} {w : Fin q → Pl L}
variable (hw : Function.Injective w) (J : ∀ u : Pl L, Subgroup (GL (Fin m) (Fv L u))) (hJ : ∀ i, J (w i) = TameTaylorWilesSystems.Kx (w i) m)

theorem dc_iwahoriPowerSubgroupPi_zs (i : Fin q) (δ : TameTaylorWilesSystems.Gv (w i) m) :
    (NormFunctor.LocalProductEmbedding.productLevelFactors hw J hJ).IsDoubleCosetList (IwahoriPowerSubgroupPi w m M) (Pi.mulSingle i δ) ((zs (M := M) i δ).val.map (NormFunctor.LocalProductEmbedding.productLevelFactors hw J hJ).j) := by
  refine ⟨zs (M := M) i δ, rfl, fun z hz => ?_, fun c hc => ?_⟩
  · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨k, hk, k', hk', e⟩ := out_eq_of_orb ((Set.Finite.mem_toFinset _).1 hh)
    refine ⟨_, mulSingle_mem_iwahoriPowerSubgroupPi i hk, _, mulSingle_mem_iwahoriPowerSubgroupPi i hk', ?_⟩
    rw [e, Pi.mulSingle_mul, Pi.mulSingle_mul]
  · have hci : c i ∈ IwahoriPowerSubgroup (w i) m M := NormFunctor.AntitoneHeckeRelation.pi_mem.1 hc i
    set h : TameTaylorWilesSystems.Gv (w i) m ⧸ IwahoriPowerSubgroup (w i) m M := ((c i * δ : TameTaylorWilesSystems.Gv (w i) m) : TameTaylorWilesSystems.Gv (w i) m ⧸ IwahoriPowerSubgroup (w i) m M) with hhd
    have horb : h ∈ MulAction.orbit (IwahoriPowerSubgroup (w i) m M) (δ : TameTaylorWilesSystems.Gv (w i) m ⧸ IwahoriPowerSubgroup (w i) m M) := ⟨⟨c i, hci⟩, rfl⟩
    have key : ∀ h' : TameTaylorWilesSystems.Gv (w i) m ⧸ IwahoriPowerSubgroup (w i) m M,
        (Pi.mulSingle i h'.out : GQ w m)⁻¹ * (c * Pi.mulSingle i δ) ∈ IwahoriPowerSubgroupPi w m M ↔ h' = h := by
      intro h'
      constructor
      · intro hm
        have := NormFunctor.AntitoneHeckeRelation.pi_mem.1 hm i
        simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same] at this
        rw [hhd, ← QuotientGroup.out_eq' h', QuotientGroup.eq]
        exact this
      · rintro rfl
        refine NormFunctor.AntitoneHeckeRelation.pi_mem.2 fun i' => ?_
        by_cases e : i' = i
        · subst e
          simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same]
          have : ((h.out : TameTaylorWilesSystems.Gv (w i') m) : TameTaylorWilesSystems.Gv (w i') m ⧸ IwahoriPowerSubgroup (w i') m M) = h := QuotientGroup.out_eq' h
          rw [hhd, QuotientGroup.eq] at this
          exact this
        · simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_of_ne e, inv_one, one_mul, mul_one]
          exact NormFunctor.AntitoneHeckeRelation.pi_mem.1 hc i'
    refine ⟨Pi.mulSingle i h.out, ⟨Finset.mem_image.2 ⟨h, (Set.Finite.mem_toFinset _).2 horb, rfl⟩, (key h).2 rfl⟩, ?_⟩
    rintro z ⟨hz, hz'⟩
    obtain ⟨h', -, rfl⟩ := Finset.mem_image.1 hz
    rw [(key h').1 hz']

theorem operator_diamond_aux (A : Type) [CommRing A] (i : Fin q) (δ : TameTaylorWilesSystems.Gv (w i) m) :
    NormFunctor.opS A ((zs (M := M) i δ).val.map (NormFunctor.LocalProductEmbedding.productLevelFactors hw J hJ).j) = dbl A (localToAdelicGL (w i)) (IwahoriPowerSubgroup (w i) m M) δ := by
  have inj : Function.Injective fun h : TameTaylorWilesSystems.Gv (w i) m ⧸ IwahoriPowerSubgroup (w i) m M => (Pi.mulSingle i h.out : GQ w m) := by
    intro a b e
    have := congrFun e i
    simp only [Pi.mulSingle_eq_same] at this
    rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, this]
  rw [NormFunctor.opS, dbl, finsum_mem_eq_finite_toFinset_sum _ (finite_orbit_iwahoriPowerSubgroup (M := M) (w i) δ), Multiset.map_map]
  show (Multiset.map _ (Finset.image _ _).val).sum = _
  rw [← Finset.sum_eq_multiset_sum, Finset.sum_image fun a _ b _ e => inj e]
  refine Finset.sum_congr rfl fun h _ => ?_
  show MonoidAlgebra.single (NormFunctor.LocalProductEmbedding.localProductEmbeddingGL hw (Pi.mulSingle i h.out)) 1 = _
  rw [NormFunctor.LocalProductEmbedding.localProductEmbedding_mulSingle]
end UOperatorCosetSums
end WeightedShifting
