import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.PolarisedStatement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.EmbeddingClasses
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.PlacesOverPrime
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.Transport
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.NormalisedFrobeniusValue
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.CrystallineCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.BlockDiagonalBasis
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink

noncomputable section
namespace EichlerShimuraIwahori.DecompositionGroupTupleTwist
variable {l : ℕ} [Fact l.Prime] {n₀ m : ℕ}

theorem stage1 {R R' : AutomorphyLiftingStatement.Rep (n₀ * m) (Ol l)} (base : SemistableCompatibility.StBase R' R) (K : Fld) [FiniteDimensional ℚ K]
    {P : Ideal Zb} {j : Qb →+* Ql l} (hP : Ind j P) :
    ∃ (H₁ : Subgroup (Γ l)) (C : LRep l m) (J : Matrix (Fin m) (Fin m) ℤ) (G : ℕ) (χ χ' : Fin n₀ → Γ l → (Qp l)ˣ),
      IsOpen (H₁ : Set (Γ l)) ∧ H₁ ≤ localGaloisComap j K P ∧ SemistableCompatibility.IsRealisedByMonodromyDatum H₁ C J G ∧ SemistableCompatibility.IsAdmissibleCharacterTuple H₁ m G χ' ∧ SemistableCompatibility.IsAdmissibleCharacterTuple H₁ m G χ ∧
      SemistableCompatibility.OrbitConnected (SemistableCompatibility.reindexedKronecker₂ 1 J) (localPullbackRep j R) (SemistableCompatibility.sumCharTensor χ fun _ => C) ∧
      SemistableCompatibility.OrbitConnected (SemistableCompatibility.reindexedKronecker₂ 1 J) (localPullbackRep j R') (SemistableCompatibility.sumCharTensor χ' fun _ => C) := by
  obtain ⟨H₀, C, J, G, χ, χ', gC, t, t', rel⟩ := base P j hP.max (Ind.mem hP) hP
  have o₀ : IsOpen (H₀ : Set (Γ l)) := gC.1.1.1
  have o : IsOpen ((H₀ ⊓ localGaloisComap j K P : Subgroup (Γ l)) : Set (Γ l)) := o₀.inter (isOpen_localGaloisSubgroup hP K)
  have two : ∀ ψ : Fin n₀ → Γ l → (Qp l)ˣ, SemistableCompatibility.IsClusteredCrystallineTuple H₀ m G ψ → SemistableCompatibility.IsAdmissibleCharacterTuple (H₀ ⊓ localGaloisComap j K P) m G ψ := fun ψ h => by
    obtain ⟨a, h1, h2, h3, h4, h5⟩ := CrystallineRestrictionMonotone.isClusteredCrystallineTuple_mono h inf_le_left o
    exact ⟨a, h1, h2, h3, h4, Or.inr h5⟩
  exact ⟨_, C, J, G, χ, χ', o, inf_le_right, CrystallineRestrictionMonotone.goodC_restrict_openSubgroup gC inf_le_left o, two _ t', two _ t,
    (rel _ _ (CharacterTupleTensor.sumCharTensor_ten χ C) (CharacterTupleTensor.sumCharTensor_ten χ' C)).1, (rel _ _ (CharacterTupleTensor.sumCharTensor_ten χ C) (CharacterTupleTensor.sumCharTensor_ten χ' C)).2⟩

theorem sumCharTensor_tw {χ χ' : Fin n₀ → Γ l → (Qp l)ˣ} (C : Fin n₀ → LRep l m) (κ : Γ l → (Qp l)ˣ) {g : Γ l}
    (h : ∀ a, χ' a g = κ g * χ a g) : SemistableCompatibility.sumCharTensor χ' C g = GenericClauseScalars.scU (κ g) * SemistableCompatibility.sumCharTensor χ C g := by
  ext i j
  obtain ⟨⟨a, x⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨b, y⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp [SemistableCompatibility.sumCharTensor, GenericClauseScalars.scU, Matrix.reindex_apply, Matrix.blockDiagonal'_apply, Matrix.scalar_apply, h,
    mul_assoc]

end EichlerShimuraIwahori.DecompositionGroupTupleTwist
end
end
section

open scoped Matrix Pointwise
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink

noncomputable section
namespace EichlerShimuraIwahori.TupleBaseAssembly

theorem assemble (hY : ∀ (p : ℕ) [Fact p.Prime] (n₀ m : ℕ), SemistableCompatibility.T.LocalDataAtPlaceWithRelations p (n₀ := n₀) (m := m))
    (hF : SemistableCompatibility.T.FamSt) (hT : SemistableCompatibility.T.TanAtS) (hG : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.GenericEigenvalueElement p) (hL : SemistableCompatibility.T.SemistableLocalLaws)
    (hTw : ∀ (p : ℕ) [Fact p.Prime] (n₀ m : ℕ), SemistableCompatibility.T.TwU p (n₀ := n₀) (m := m))
    (hFar : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.UnramifiedCharLargePrimeDegree p) (hGen : GenericClauseScalars.GenClOf) : SemistableCompatibility.T.SemistableLocalConditionsAtP := by
  intro l n₀ m _ ι K μ μ' R R' lo hi h1 fdK repR repR' drR drR' pure base box
  have := fdK
  obtain ⟨T, hT1, hT2, hT3⟩ := PlacesOverPrimeRepresentatives.places (Fact.out : l.Prime) K fdK
  have hj : ∀ w : T, ∃ j : Qb →+* Ql l, Ind j w.1 := fun w => exists_ind (hT1 _ w.2).1 (hT1 _ w.2).2
  choose j hj using hj
  have s1 := fun w : T => DecompositionGroupTupleTwist.stage1 (n₀ := n₀) (m := m) base K (hj w)
  choose H₁ C J G χ χ' o₁ le₁ gC t' t rR rR' using s1
  let Ks := 1 + ∑ w : T, Nat.card (Γ l ⧸ H₁ w)
  have hcard : ∀ w, Nat.card (Γ l ⧸ H₁ w) ≤ Ks := fun w => by
    have := Finset.single_le_sum (f := fun w : T => Nat.card (Γ l ⧸ H₁ w)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ w)
    simp only [Ks]; omega
  have hKs : 0 < Ks := by simp only [Ks]; omega
  choose cls hc1 hc2 using fun w => EmbeddingClassesFinite.cls_ex (o₁ w) Ks (hcard w)
  obtain ⟨P₁, hP₁, hl₁⟩ := PlacesOverPrimeRepresentatives.max_over (Fact.out : l.Prime)
  obtain ⟨P₂, hP₂T, -⟩ := hT3 P₁ hP₁ hl₁
  have ne : Nonempty T := ⟨⟨P₂, hP₂T⟩⟩
  have hlh : lo ≤ hi := by
    obtain ⟨w⟩ := ne
    have hh := (drR' w.1 (hT1 _ w.2).1 (hT1 _ w.2).2).2 (j w) (hj w)
    have card := hh.2.card ((PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ hh.1)
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (by rw [card]; omega)
    exact (fun z => le_trans z.1 z.2) (box (j w) x (Multiset.mem_add.2 (Or.inr hx)))
  refine ⟨Ks, fun c => ?_⟩
  have y2 : ∀ w, ∃ H' S, H' ≤ H₁ w ∧ SemistableCompatibility.LocalWeightChangeConclusion H' (C w) (fun _ => C w) (J w) (χ' w) (χ w) c Ks (cls w) S := fun w => by
    obtain ⟨H', C', S, rfl, le, rest⟩ :=
      hY l n₀ m (H₁ w) (C w) (J w) (G w) (χ' w) (χ w) c Ks (cls w) hKs (gC w) (t' w) (t w) (hc1 w) (hc2 w)
    exact ⟨H', S, le, rest⟩
  choose H' S le' yo using y2
  have pts : ∀ i : T × Fin Ks × Fin 2, IsRepL (H' i.1) ((S i.1 i.2.1).pt (fun _ => C i.1) i.2.2.val) := by
    rintro ⟨w, k, e⟩
    have pr := (yo w).2.2.2.2.2.2.2.2.2.2 k
    fin_cases e
    · exact (pr _ (Set.mem_insert _ _)).1.1
    · exact (pr _ (Set.mem_insert_of_mem _ rfl)).1.1
  obtain ⟨E₁, fdE, hE⟩ := FixedFieldOpenSubgroup.fld_ex (fun i : T × Fin Ks × Fin 2 => H' i.1)
    (fun i => (S i.1 i.2.1).pt (fun _ => C i.1) i.2.2.val) pts
  obtain ⟨κ, u, hκ1, hκ2, hκ3, hκ4⟩ := hFar l ((n₀ * m) ^ 2 * Module.finrank ℚ_[l] E₁)
  have yo2 : ∀ w, SemistableCompatibility.LocalWeightChangeConclusion (H' w) (C w) (fun _ => C w) (J w) (χ' w) (χ w) c Ks (cls w) fun k => (S w k).tw κ u :=
    fun w => by
      have g := CrystallineRestrictionMonotone.goodC_restrict_openSubgroup (gC w) (le' w) (yo w).1
      exact hTw l n₀ m (H' w) (C w) (J w) (χ' w) (χ w) c Ks (cls w) (S w) κ u hκ1 hκ2 g.1 g.2.1 g.2.2.1 (yo w)
  have s2 := fun w : T => LocalOutputExistence.stage2 hL (hj w) (hT1 _ w.2).1 (hT1 _ w.2).2 drR drR'
    (pure w.1 (j w) (hT1 _ w.2).1 (hT1 _ w.2).2 (hj w)) ((le' w).trans (le₁ w)) ⟨rR w, rR' w⟩ (yo2 w)
  choose X ok using s2
  obtain ⟨fam1, fam2, Ncl⟩ := GlobalisationOfLocalData.semistableBox_and_tangentDim hF hT fdK repR repR' drR' box hlh (fun w : T => w.1) j hj _ ok
  let k0 : Fin Ks := ⟨0, hKs⟩
  let χu : T → Fin (Ks + 1) → Fin n₀ → Γ l → (Qp l)ˣ := fun w s =>
    Fin.cases ((S w k0).chi 0) (fun k => (S w k).chi 1) s
  have tw : ∀ w (k : Fin Ks) (e : ℕ), ∀ h ∈ H' w, ((S w k).tw κ u).pt (fun _ => C w) e h =
      GenericClauseScalars.scU (κ h) * (S w k).pt (fun _ => C w) e h := fun w k e h _ =>
    DecompositionGroupTupleTwist.sumCharTensor_tw _ κ fun a => by
      simp only [SemistableCompatibility.WeightChangeStepData.chi, SemistableCompatibility.WeightChangeStepData.tw]; rw [mul_comm (κ h), mul_assoc, mul_assoc, mul_comm (κ h)]
  have n0 : 0 < n₀ := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
  have gen := hGen l n₀ m T (fun w : T => w.1) j Ks X H' C χu κ u E₁ n0 (hG l)
    (fun w => ⟨hj w, (hT1 _ w.2).1, (yo w).1⟩)
    (fun w s => Fin.cases ((yo w).2.2.2.2.2.2.2.2.2.1 k0).1 (fun k => ((yo w).2.2.2.2.2.2.2.2.2.1 k).2) s)
    (fun w s => Fin.cases (fun h hh => ((ok w).2.1.1 k0 rfl h hh).trans (tw w k0 0 h hh))
      (fun k h hh => ((ok w).2.1.2 k h hh).trans (tw w k 1 h hh)) s)
    fdE (fun w s => Fin.cases (fun h hh a b => hE ⟨w, k0, 0⟩ h hh a b) (fun k h hh a b => hE ⟨w, k, 1⟩ h hh a b) s)
    hκ1 hκ3 hκ4
  exact ⟨T, inferInstance, fun w => w.1, j, H', fun w _ => C w, fun w k => (S w k).tw κ u, X,
    fun w => ⟨(hT1 _ w.2).1, hj w, (ok w).1.2.1, (ok w).1.2.2⟩, fun P' hm hl => PlacesOverPrimeRepresentatives.uniq hT2 (hT3 P' hm hl),
    fun w => (ok w).2.1, fun w δ => (ok w).2.2.1 δ, fam1, fam2, Ncl, gen⟩

end EichlerShimuraIwahori.TupleBaseAssembly
end
end
section

namespace SemistableCompatibility

theorem atPW_semistable_of_localData (hY : ∀ (p : ℕ) [Fact p.Prime] (n₀ m : ℕ), T.LocalDataAtPlaceWithRelations p (n₀ := n₀) (m := m)) (hF : T.FamSt)
    (hT : T.TanAtS) (hG : ∀ (p : ℕ) [Fact p.Prime], T.GenericEigenvalueElement p) (hL : T.SemistableLocalLaws)
    (hTw : ∀ (p : ℕ) [Fact p.Prime] (n₀ m : ℕ), T.TwU p (n₀ := n₀) (m := m))
    (hFar : ∀ (p : ℕ) [Fact p.Prime], T.UnramifiedCharLargePrimeDegree p) (hGen : EichlerShimuraIwahori.GenericClauseScalars.GenClOf) : T.SemistableLocalConditionsAtP :=
  EichlerShimuraIwahori.TupleBaseAssembly.assemble hY hF hT hG hL hTw hFar hGen

end SemistableCompatibility

end
section

open scoped Matrix Classical
open PadicHodge

noncomputable section
namespace SemistableCompatibility
namespace T
variable (p : ℕ) [Fact p.Prime]
def TupleGenericOfChainMonodromy : Prop := ∀ (n₀ m : ℕ) (H : Subgroup (Γ p)) (C : LRep p m) (J : Matrix (Fin m) (Fin m) ℤ) (G : ℕ)
  (γ : Fin m → Qp p) (β : ℕ → Qp p) (blk lev : Fin m → ℕ) (χ : Fin n₀ → Γ p → (Qp p)ˣ) (b : Fin n₀ → Qp p)
  (a : Fin n₀ → Γ p → ℤ), SemistableLocalLaws → IsOpen (H : Set (Γ p)) → IsRealisedByMonodromyDatum H C J G →
  (∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → ∀ f, PeriodModule.RDx H' f → ChainC H' f C γ blk lev) →
  (∀ j, γ j = β (blk j) * (p : Qp p) ^ lev j) → Monotone blk → (∀ j j', blk j = blk j' → j < j' → lev j < lev j') →
  (∀ x, IsIntegralCrystallineCharacter H (χ x) (b x) (a x)) → IsGenericFrobeniusValues b β →
  ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → IsWeilDeligneGeneric H' (sumCharTensor χ fun _ => C)
def AdjacentSwapOrders : Prop := ∀ (n₀ m : ℕ) (γ : Fin m → Qp p) (β : ℕ → Qp p) (blk lev : Fin m → ℕ) (b : Fin n₀ → Qp p)
  (o o' : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (f : ℕ), 0 < f → (∀ j, γ j = β (blk j) * (p : Qp p) ^ lev j) →
  (∀ j j', blk j = blk j' → j < j' → lev j < lev j') → (∀ x, b x ≠ 0) → (∀ i, β i ≠ 0) → IsGenericFrobeniusValues b β → OrdMono o → OrdMono o' →
  SwapPath ((p : Qp p) ^ f) (fun l => (b (o l).1 * γ (o l).2) ^ f) fun l => (b (o' l).1 * γ (o' l).2) ^ f
def GenEps : Prop := ∀ (n₀ : ℕ) (H : Subgroup (Γ p)) (χ : Fin n₀ → Γ p → (Qp p)ˣ) (b : Fin n₀ → Qp p)
  (a : Fin n₀ → Γ p → ℤ) (β : ℕ → Qp p), T.CrystallineCharacterLaws₂ p → IsOpen (H : Set (Γ p)) → (∀ x, IsIntegralCrystallineCharacter H (χ x) (b x) (a x)) → IsGenericFrobeniusValues b β →
  ∀ (x y : Fin n₀) (e : ℤ), (x ≠ y ∨ e ≠ 0) → ∀ U' : Subgroup (Γ p), IsOpen (U' : Set (Γ p)) →
    ∃ g ∈ U', g ∈ H ∧ χ x g ≠ epsL g ^ e * χ y g
def GenDat : Prop := ∀ (n₀ m : ℕ) (H : Subgroup (Γ p)) (C : LRep p m) (J : Matrix (Fin m) (Fin m) ℤ) (G : ℕ)
  (χ : Fin n₀ → Γ p → (Qp p)ˣ) (b : Fin n₀ → Qp p) (a : Fin n₀ → Γ p → ℤ) (β : ℕ → Qp p), T.CrystallineCharacterLaws₂ p → T.MonodromyDatumPoints p →
  IsOpen (H : Set (Γ p)) → IsRealisedByMonodromyDatum H C J G → (∀ x, IsIntegralCrystallineCharacter H (χ x) (b x) (a x)) → IsGenericFrobeniusValues b β →
  (∀ δ, Function.Injective fun x => a x δ) →
  (∀ δ, m = 1 ∨ ∃ S : Finset (Fin n₀), 2 * S.card = n₀ ∧ (∀ x y, (x ∈ S ↔ y ∈ S) → |a x δ - a y δ| + 4 * n₀ * m < G) ∧
    ∀ x ∈ S, ∀ y ∉ S, a x δ + m * G < a y δ) → GenData H C χ
def AdmConj : Prop := ∀ (N f : ℕ) (H : Subgroup (Γ p)) (ρ ρ' : LRep p N) (Y : GL (Fin N) (Qp p)) (α : Fin N → Qp p),
  (∀ g ∈ H, ρ' g = Y * ρ g * Y⁻¹) → IsStableFlagFrobeniusEigenvalues H f ρ α → IsStableFlagFrobeniusEigenvalues H f ρ' α
def StepPropertiesOfData : Prop := ∀ (n₀ m : ℕ) (S : WeightChangeStepData p n₀ m) (H : Subgroup (Γ p)) (C : LRep p m) (J : Matrix (Fin m) (Fin m) ℤ)
  (G c : ℕ) (γ : Fin m → Qp p) (β : ℕ → Qp p) (blk lev : Fin m → ℕ) (b : Fin n₀ → Qp p) (a : Fin n₀ → Γ p → ℤ)
  (Eθ : PadicCoeffField p), FiniteDimensional ℚ_[p] Eθ →
  SemistableLocalLaws → T.TupleTensorBasePointSingle p (n₀ := n₀) (m := m) → T.TuplePeriodsTwistInvariant p (n₀ := n₀) (m := m) → T.TupleSortedAdmissible p (n₀ := n₀) (m := m) →
  T.BasePointConjInvariant p → T.AdmConj p →
  IsOpen (H : Set (Γ p)) → IsRealisedByMonodromyDatum H C J G → HasGoodDatumOnOpenSubgroups H C J G γ →
  (∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → ∀ f, PeriodModule.RDx H' f → ChainC H' f C γ blk lev) →
  (∀ j, γ j = β (blk j) * (p : Qp p) ^ lev j) → Monotone blk → (∀ j j', blk j = blk j' → j < j' → lev j < lev j') →
  Classicality.EmbeddingRepresentatives H S.f S.T S.π →
  (∀ x, IsIntegralCrystallineCharacter H (S.χ x) (b x) (a x)) → (∀ x, IsIntegralCrystallineCharacter H (S.θ x) (S.bθ x) (S.dθ x)) → (∀ x δ, ¬ S.IsB δ → S.dθ x δ = 0) →
  (∀ x, ∀ g ∈ H, ((S.θ x g : (Qp p)ˣ) : Qp p) ∈ OE Eθ ∧ (((S.θ x g)⁻¹ : (Qp p)ˣ) : Qp p) ∈ OE Eθ) →
  (∀ x, (∀ h ∈ H, ‖((S.θ x h : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖) ∧
    ‖S.bθ x ^ S.f / ∏ δ ∈ S.T, S.π δ ^ S.dθ x δ - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖) →
  IsGenericFrobeniusValues b β → IsGenericFrobeniusValues (fun x => b x * S.bθ x) β →
  OrdMono S.ord → (∀ δ, S.IsB δ → ∀ k : ℕ, k ≤ 1 → OrdSort S.ord (fun x => a x δ + k * S.dθ x δ) G) →
  (∀ δ, ¬ S.IsB δ → Function.Injective fun l : Fin (n₀ * m) => a (S.ord l).1 δ + (S.ord l).2.val * G) →
  (∀ l, S.β l = b (S.ord l).1 * γ (S.ord l).2) → (∀ δ l, S.w δ l = a (S.ord l).1 δ + (S.ord l).2.val * G) →
  (∀ i ≤ n₀ * m, IsIntegralCrystallineCharacter H (S.η i) (∏ l : Fin (n₀ * m), if l.val < i then S.β l else 1) (S.ew i)) →
  (∀ δ, ∀ s ∈ H, (S.IsB (δ * s) ↔ S.IsB δ) ∧ (∀ x, a x (δ * s) = a x δ ∧ S.dθ x (δ * s) = S.dθ x δ) ∧
    (∀ i, S.ew i (δ * s) = S.ew i δ ∧ S.kB i (δ * s) = S.kB i δ) ∧ S.lo (δ * s) = S.lo δ ∧ S.hi (δ * s) = S.hi δ) →
  (∀ k ≤ 1, ∀ i δ, 1 ≤ i → i ≤ n₀ * m → S.IsB δ → (S.kB i δ : ℤ) = S.g + PeriodModule.partialWeightSum (S.wt k δ) i - S.shiftedStepWeight k i δ) →
  (∀ k ≤ 1, ∀ i δ (T' : Finset (Fin (n₀ * m))), 1 ≤ i → T'.card = i → S.shiftedStepWeight k i δ ≤ S.g + ∑ l ∈ T', S.wt k δ l) →
  (∀ i δ, ¬ S.IsB δ → S.kB i δ = 0) →
  (∀ i δ, 1 ≤ i → i ≤ n₀ * m → ¬ S.IsB δ → S.ew i δ ≤ S.g + i * S.lo δ) →
  (∀ δ l, ¬ S.IsB δ → S.lo δ + (n₀ * m : ℕ) ≤ S.w δ l ∧ S.w δ l + (n₀ * m : ℕ) ≤ S.hi δ) →
  (m = 1 → ∀ k ≤ 1, ∀ f, 0 < f → ∀ x y, x ≠ y → S.twistedFrobeniusEigenvalue k x ^ f ≠ (p : Qp p) ^ f * S.twistedFrobeniusEigenvalue k y ^ f) →
  S.Ok H (fun _ => C) c
end T
end SemistableCompatibility
end
end
