import Mathlib
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.CrystallineCharacterSlope
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LocalDataOverP
import Gln.Reciprocity.RegularWeight.Families.WeightChange.StepData
section

namespace UnitaryCusps
namespace EmbeddingCoverWeights

theorem sort_step {s : Multiset ℤ} (hs : s.Nodup) (n : ℕ) (hn : n + 1 < (s.sort (· ≤ ·)).length) :
    (s.sort (· ≤ ·))[n] + 1 ≤ (s.sort (· ≤ ·))[n + 1] := by
  have hp := Multiset.pairwise_sort s (· ≤ ·)
  have hnd : (s.sort (· ≤ ·)).Nodup := by
    rw [← Multiset.coe_nodup, Multiset.sort_eq]; exact hs
  have h1 := (List.pairwise_iff_getElem.1 hp) n (n + 1) (by omega) hn (by omega)
  have h2 : (s.sort (· ≤ ·))[n] ≠ (s.sort (· ≤ ·))[n + 1] := fun h =>
    absurd ((List.Nodup.getElem_inj_iff hnd).1 h) (by omega)
  omega

theorem sort_gap {s : Multiset ℤ} (hs : s.Nodup) (i j : ℕ) (hij : i ≤ j) (hj : j < (s.sort (· ≤ ·)).length) :
    (s.sort (· ≤ ·))[i] + ((j - i : ℕ) : ℤ) ≤ (s.sort (· ≤ ·))[j] := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h1 := ih (by omega)
    have h2 := sort_step hs n hj
    have e : ((n + 1 - i : ℕ) : ℤ) = ((n - i : ℕ) : ℤ) + 1 := by omega
    omega

noncomputable def weightOfMultiset (m : ℕ) (s : Multiset ℤ) (a : Fin m) : ℤ :=
  (s.sort (· ≤ ·)).getD (m - 1 - a.val) 0 - ((m - 1 - a.val : ℕ) : ℤ)

theorem weightOfMultiset_anti {m : ℕ} {s : Multiset ℤ} (hs : s.Nodup) (hc : s.card = m) : Antitone (weightOfMultiset m s) := by
  intro a b hab
  have hl : (s.sort (· ≤ ·)).length = m := by rw [Multiset.length_sort, hc]
  have ha := a.isLt; have hb := b.isLt
  have hab' : a.val ≤ b.val := hab
  obtain ⟨i, hi⟩ : ∃ i, i = m - 1 - b.val := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = m - 1 - a.val := ⟨_, rfl⟩
  have h := sort_gap hs i j (by omega) (by omega)
  show (s.sort (· ≤ ·)).getD (m - 1 - b.val) 0 - ((m - 1 - b.val : ℕ) : ℤ) ≤
    (s.sort (· ≤ ·)).getD (m - 1 - a.val) 0 - ((m - 1 - a.val : ℕ) : ℤ)
  rw [← hi, ← hj, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  have e : ((j - i : ℕ) : ℤ) = (j : ℤ) - (i : ℤ) := by omega
  omega

theorem map_weightOfMultiset_rev_add_eq {m : ℕ} {s : Multiset ℤ} (hc : s.card = m) :
    Finset.univ.val.map (fun l : Fin m => weightOfMultiset m s l.rev + (l.val : ℤ)) = s := by
  have hl : (s.sort (· ≤ ·)).length = m := by rw [Multiset.length_sort, hc]
  have e : (fun l : Fin m => weightOfMultiset m s l.rev + (l.val : ℤ)) = fun l => (s.sort (· ≤ ·)).getD l.val 0 := by
    funext l
    have hl' := l.isLt
    simp only [weightOfMultiset, Fin.val_rev, show m - 1 - (m - (l.val + 1)) = l.val by omega]
    have : ((m - (l.val + 1) : ℕ) : ℤ) = ((m - 1 - l.val : ℕ) : ℤ) := by congr 1; omega
    omega
  rw [e, Fin.univ_val_map]
  conv_rhs => rw [← Multiset.sort_eq s (· ≤ ·)]
  congr 1
  apply List.ext_getElem (by simp [hl])
  intro n h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : n < (s.sort (· ≤ ·)).length)]

theorem weightOfMultiset_bd {m : ℕ} {s : Multiset ℤ} (hc : s.card = m) {A : ℤ} (hA : ∀ x ∈ s, |x| + (m : ℤ) ≤ A) (a : Fin m) :
    |weightOfMultiset m s a| ≤ A := by
  have hl : (s.sort (· ≤ ·)).length = m := by rw [Multiset.length_sort, hc]
  have ha := a.isLt
  obtain ⟨j, hj⟩ : ∃ j, j = m - 1 - a.val := ⟨_, rfl⟩
  have hmem : (s.sort (· ≤ ·))[j]'(by omega) ∈ s := by
    rw [← Multiset.mem_sort (r := (· ≤ ·))]; exact List.getElem_mem _
  have h := hA _ hmem
  show |(s.sort (· ≤ ·)).getD (m - 1 - a.val) 0 - ((m - 1 - a.val : ℕ) : ℤ)| ≤ A
  rw [← hj, List.getD_eq_getElem _ _ (by omega)]
  have : (j : ℤ) ≤ m := by omega
  rw [abs_le]
  cases abs_cases ((s.sort (· ≤ ·))[j]'(by omega)) <;> constructor <;> omega

end EmbeddingCoverWeights
end UnitaryCusps
end
section

namespace UnitaryCusps
namespace EmbeddingCoverWeights

theorem chain_lo {α : Type} {K : ℕ} (W0 W1 : Fin K → α) (B : Fin K → Prop) (A' : α)
    (hoff : ∀ k, ¬ B k → W0 k = W1 k) (h0 : ∀ k : Fin K, k.val = 0 → W0 k = A')
    (hm : ∀ k k' : Fin K, k'.val = k.val + 1 → W0 k' = W1 k) (j : Fin K) (hj : ∀ k, B k → k = j) :
    ∀ n (k : Fin K), k.val = n → k.val ≤ j.val → W0 k = A' := by
  intro n
  induction n with
  | zero => intro k hk _; exact h0 k hk
  | succ n ih =>
    intro k hk hkj
    have hn : n < K := by omega
    have hne : ¬ B ⟨n, hn⟩ := fun h => by have := hj _ h; rw [Fin.ext_iff] at this; simp at this; omega
    rw [hm ⟨n, hn⟩ k (by simp; omega), ← hoff _ hne]
    exact ih ⟨n, hn⟩ rfl (by simp; omega)

theorem chain_hi {α : Type} {K : ℕ} (W0 W1 : Fin K → α) (B : Fin K → Prop) (A : α)
    (hoff : ∀ k, ¬ B k → W0 k = W1 k) (h1 : ∀ k : Fin K, k.val + 1 = K → W1 k = A)
    (hm : ∀ k k' : Fin K, k'.val = k.val + 1 → W0 k' = W1 k) (j : Fin K) (hj : ∀ k, B k → k = j) :
    ∀ n (k : Fin K), k.val + n + 1 = K → j.val ≤ k.val → W1 k = A := by
  intro n
  induction n with
  | zero => intro k hk _; exact h1 k (by omega)
  | succ n ih =>
    intro k hk hkj
    have hn : k.val + 1 < K := by omega
    have hne : ¬ B ⟨k.val + 1, hn⟩ := fun h => by have := hj _ h; rw [Fin.ext_iff] at this; simp at this; omega
    rw [← hm k ⟨k.val + 1, hn⟩ rfl, hoff _ hne]
    exact ih ⟨k.val + 1, hn⟩ (by simp; omega) (by simp; omega)

theorem chain_ends {α : Type} {K : ℕ} (W0 W1 : Fin K → α) (B : Fin K → Prop) (A' A : α)
    (hoff : ∀ k, ¬ B k → W0 k = W1 k) (h0 : ∀ k : Fin K, k.val = 0 → W0 k = A')
    (h1 : ∀ k : Fin K, k.val + 1 = K → W1 k = A)
    (hm : ∀ k k' : Fin K, k'.val = k.val + 1 → W0 k' = W1 k) (hB : ∃! j, B j) (k : Fin K) :
    (W0 k = A' ∨ W0 k = A) ∧ (W1 k = A' ∨ W1 k = A) := by
  obtain ⟨j, -, hj⟩ := hB
  have lo := chain_lo W0 W1 B A' hoff h0 hm j hj
  have hi := chain_hi W0 W1 B A hoff h1 hm j hj
  have hK : k.val < K := k.isLt
  by_cases hkj : k.val ≤ j.val
  · refine ⟨Or.inl (lo _ k rfl hkj), ?_⟩
    by_cases hk : k = j
    · subst hk; exact Or.inr (hi (K - k.val - 1) k (by omega) le_rfl)
    · have hne : ¬ B k := fun h => hk (hj k h)
      rw [← hoff k hne]; exact Or.inl (lo _ k rfl hkj)
  · refine ⟨?_, Or.inr (hi (K - k.val - 1) k (by omega) (by omega))⟩
    have hne : ¬ B k := fun h => by have := hj k h; subst this; omega
    rw [hoff k hne]; exact Or.inr (hi (K - k.val - 1) k (by omega) (by omega))

end EmbeddingCoverWeights
end UnitaryCusps
end
section

open PadicHodge

namespace UnitaryCusps
namespace EmbeddingCoverWeights
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

theorem step_same {S : SemistableCompatibility.WeightChangeStepData p n₀ m} {Hv H : Subgroup (Γ p)} {C : Fin n₀ → LRep p m} {c : ℕ}
    (hOk : S.Ok Hv C c) (hH : H ≤ Hv) (hop : IsOpen (H : Set (Γ p))) {δ δ' : Γ p} (h : Classicality.SameFixedFieldEmbedding H δ δ') :
    (S.IsB δ ↔ S.IsB δ') ∧ ∀ k, S.wt k δ = S.wt k δ' := by
  have hs : δ⁻¹ * δ' ∈ Hv := hH (SemistableCompatibility.CrystallineCharacterWeights.inv_mul_mem_of_sameK hop h)
  have e : δ' = δ * (δ⁻¹ * δ') := by group
  obtain ⟨hB, hw, hd, -⟩ := hOk.inv δ _ hs
  rw [← e] at hB hw hd
  refine ⟨hB.symm, fun k => ?_⟩
  funext l
  simp only [SemistableCompatibility.WeightChangeStepData.wt, hw, hd]

theorem step_off {S : SemistableCompatibility.WeightChangeStepData p n₀ m} {Hv : Subgroup (Γ p)} {C : Fin n₀ → LRep p m} {c : ℕ}
    (hOk : S.Ok Hv C c) {δ : Γ p} (hB : ¬ S.IsB δ) : S.wt 0 δ = S.wt 1 δ := by
  funext l
  simp only [SemistableCompatibility.WeightChangeStepData.wt, (hOk.th _).2 δ hB]
  simp

end EmbeddingCoverWeights
end UnitaryCusps
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
namespace EmbeddingCoverWeights
variable {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}

theorem step_ends_distinct_bounded_weights (I : ChangeOfWeight.PatchingInputRecord L n₀ mC l ι E) {r : ℕ} (b : I.Base r)
    (Td : StD (n₀ := n₀) (mC := mC) (@WeightChangeBaseData.Pd I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) E I.Ks) {e : ℕ}
    (hR : WeightChangeCompatibility I b Td e) (v : (@WeightChangeBaseData.Pd I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b).V) (δ : PadicHodge.Γ l)
    (k : Fin I.Ks) (j : ℕ) (hj : j ≤ 1) :
    (Finset.univ.val.map ((Td.S v k).wt j δ)).Nodup ∧
      ∀ z ∈ Finset.univ.val.map ((Td.S v k).wt j δ), |z| + ((n₀ * mC : ℕ) : ℤ) ≤ I.A₀ := by
  obtain ⟨hplc, -⟩ := hR.plc v
  obtain ⟨h0, h1, hm⟩ := hR.wts v δ
  have hc := chain_ends (fun k => Finset.univ.val.map ((Td.S v k).wt 0 δ))
    (fun k => Finset.univ.val.map ((Td.S v k).wt 1 δ)) (fun k => (Td.S v k).IsB δ) _ _
    (fun k hk => by simp only [step_off (hplc.ok k) hk]) h0 h1 (fun k k' h => hm k k' h) (hplc.part δ) k
  have key : ∀ s, (s = I.ν' ((δ : Ql l →+* Ql l).comp (ChangeOfWeight.PlaceGaloisData.jj (@WeightChangeBaseData.Gl I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) v)) ∨
      s = I.ν ((δ : Ql l →+* Ql l).comp (ChangeOfWeight.PlaceGaloisData.jj (@WeightChangeBaseData.Gl I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) v))) →
      s.Nodup ∧ ∀ z ∈ s, |z| + ((n₀ * mC : ℕ) : ℤ) ≤ I.A₀ := by
    rintro s (rfl | rfl)
    · exact ⟨(I.reg' _).1, I.bdν' _⟩
    · exact ⟨(I.reg _).1, I.bdν _⟩
  interval_cases j
  · exact key _ hc.1
  · exact key _ hc.2

end EmbeddingCoverWeights
end UnitaryCusps
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps ChangeOfWeight.WeightChangeSteps.T

set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
namespace EmbeddingCoverWeights
variable {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}

section
variable (I : ChangeOfWeight.PatchingInputRecord L n₀ mC l ι E) {r : ℕ} (b : I.Base r) (x : Cx I.D I.Λ)
  (Td : StD (n₀ := n₀) (mC := mC) (@WeightChangeBaseData.Pd I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) E I.Ks)
def StepWeightCongruenceAtDirection (k : Fin I.Ks) : Prop :=
  letI := I.rk
  ∀ (Sv : Finset b.LM.Emb) (ν₀ ν₁ : b.LM.Emb → Fin (n₀ * mC) → ℤ),
    (∀ ε, Antitone (ν₀ ε) ∧ Antitone (ν₁ ε)) →
    PeriodModule.HasHodgeTateWeightsOfStep b.Pd (fun v => Td.S v k) 0 ν₀ → PeriodModule.HasHodgeTateWeightsOfStep b.Pd (fun v => Td.S v k) 1 ν₁ →
    (∀ v δ, (Td.S v k).IsB δ ↔ b.Pd.em v δ ∈ Sv) →
    ∀ β : Fin b.LocalRingAtRank.m → b.LM.Op, (∀ j, ∃ k : ℕ, β j ∣ b.LM.ϖp ^ k) → b.ϖ' ^ (x.c₁ + 1 + x.dk) ∣
      ((∏ z : Sv × Fin b.LocalRingAtRank.m, ChangeOfWeight.LoFn.upart (b.LocalRingAtRank.τ z.1 b.LocalRingAtRank.ϖp) ((b.LocalRingAtRank.τ z.1 (β z.2) : b.O') : E) ^
        (ν₁ z.1.1 z.2.rev - ν₀ z.1.1 z.2.rev) : b.O'ˣ) : b.O') - 1
end

def KapOf : Prop := AllR fun I r b x Td => TauAt I b → ∀ k, StepWeightCongruenceAtDirection I b x Td k
def EmCov : Prop := AllR fun I r b x Td => letI := I.rk; ∀ ε : b.LM.Emb, ∃ v δ, b.Pd.em v δ = ε
def EmSep : Prop := AllR fun I r b x Td => letI := I.rk; ∀ v δ v' δ', b.Pd.em v δ = b.Pd.em v' δ' →
  v = v' ∧ Classicality.SameFixedFieldEmbedding (b.Pd.H v) δ δ'
def UnitExp : Prop := AllR fun I r b x Td => letI := I.rk; ∃ M' : ℕ, 0 < M' ∧
  ∀ u : b.O'ˣ, b.ϖ' ^ (x.c₁ + 1 + x.dk) ∣ ((u ^ M' : b.O'ˣ) : b.O') - 1

end EmbeddingCoverWeights
end UnitaryCusps
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
namespace EmbeddingCoverWeights

theorem weightsAndDirectionsExist_of (hK : KapOf) (hC : EmCov) (hS : EmSep) (hU : UnitExp) : ChangeOfWeight.WeightChangeSteps.T.WeightsAndDirectionsExist := by
  intro L _ _ n₀ mC l _ ι E I r b e δ₀ c₀ hc ε₀ Td hA hR hτ k M l₀ hM hl₀
  let _ := I.rk
  have : Fintype b.LM.Emb := b.LM.ft
  have : DecidableEq b.LM.Emb := b.LM.de
  obtain ⟨M', hM', hMU⟩ := hU I r b e δ₀ c₀ hc ε₀ Td hA hR
  have hkap := hK I r b e δ₀ c₀ hc ε₀ Td hA hR hτ k
  have hsep := hS I r b e δ₀ c₀ hc ε₀ Td hA hR
  choose gv gd hg using hC I r b e δ₀ c₀ hc ε₀ Td hA hR
  have hfd := hA.fd
  have hopen : ∀ v, IsOpen ((b.Pd.H v : Subgroup (PadicHodge.Γ l)) : Set (PadicHodge.Γ l)) := fun v => (hA.pd.emb v).op
  have hsame : ∀ v δ v' δ', b.Pd.em v δ = b.Pd.em v' δ' →
      ((Td.S v k).IsB δ ↔ (Td.S v' k).IsB δ') ∧ ∀ j, (Td.S v k).wt j δ = (Td.S v' k).wt j δ' := by
    intro v δ v' δ' h
    obtain ⟨rfl, hs⟩ := hsep v δ v' δ' h
    exact step_same ((hR.plc v).1.ok k) (hR.plc v).2 (hopen v) hs
  let W : b.LM.Emb → ℕ → Multiset ℤ := fun ε j => Finset.univ.val.map ((Td.S (gv ε) k).wt j (gd ε))
  have hcard : ∀ ε j, (W ε j).card = n₀ * mC := by intro ε j; simp [W]
  have hok : ∀ ε j, j ≤ 1 → (W ε j).Nodup ∧ ∀ z ∈ W ε j, |z| + ((n₀ * mC : ℕ) : ℤ) ≤ I.A₀ :=
    fun ε j hj => step_ends_distinct_bounded_weights I b Td hR (gv ε) (gd ε) k j hj
  let ν₀ : b.LM.Emb → Fin (n₀ * mC) → ℤ := fun ε => weightOfMultiset (n₀ * mC) (W ε 0)
  let ν₁ : b.LM.Emb → Fin (n₀ * mC) → ℤ := fun ε => weightOfMultiset (n₀ * mC) (W ε 1)
  let Sv : Finset b.LM.Emb := Finset.univ.filter fun ε => (Td.S (gv ε) k).IsB (gd ε)
  let dir : Fin r → b.LM.Emb → Fin (n₀ * mC) → ℤ := fun i ε a =>
    if i = l₀ then ν₁ ε a - ν₀ ε a else if ε ∈ Sv then ((M * (n₀ * mC - 1 - a.val) * M' : ℕ) : ℤ) else 0
  have hanti : ∀ ε, Antitone (ν₀ ε) ∧ Antitone (ν₁ ε) := fun ε =>
    ⟨weightOfMultiset_anti (hok ε 0 (by omega)).1 (hcard ε 0), weightOfMultiset_anti (hok ε 1 le_rfl).1 (hcard ε 1)⟩
  have hwtN : ChangeOfWeight.wtN ν₀ dir (Pi.single l₀ 1) = ν₁ := by
    funext ε a
    simp only [ChangeOfWeight.wtN]
    rw [Finset.sum_eq_single l₀ (fun i _ hi => by simp [hi]) (by simp)]
    simp only [dir, if_pos rfl, Pi.single_eq_same, Nat.cast_one, one_mul]
    ring
  have hpl : ∀ j, j ≤ 1 → PeriodModule.HasHodgeTateWeightsOfStep b.Pd (fun v => Td.S v k) j (fun ε => weightOfMultiset (n₀ * mC) (W ε j)) := by
    intro j hj v δ
    refine ⟨weightOfMultiset_anti (hok _ j hj).1 (hcard _ j), ?_⟩
    show Finset.univ.val.map (fun l' : Fin (n₀ * mC) => weightOfMultiset (n₀ * mC) (W (b.Pd.em v δ) j) l'.rev + (l'.val : ℤ)) = _
    rw [map_weightOfMultiset_rev_add_eq (hcard _ j)]
    simp only [W, (hsame _ _ _ _ (hg (b.Pd.em v δ))).2 j]
  have hB : ∀ v δ, (Td.S v k).IsB δ ↔ b.Pd.em v δ ∈ Sv := by
    intro v δ
    simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ((hsame _ _ _ _ (hg (b.Pd.em v δ))).1).symm
  have hd0 : dir l₀ = fun ε a => ν₁ ε a - ν₀ ε a := by funext ε a; simp [dir]
  refine ⟨Sv, ν₀, dir, ?_⟩
  dsimp only [ChangeOfWeight.WeightChangeSteps.MatchesStepWeights]
  rw [hwtN]
  refine ⟨hanti, hpl 0 (by omega), hpl 1 le_rfl, hB, ?_, ?_, ?_, ?_, ?_⟩
  · intro i ε hε
    funext a
    by_cases hi : i = l₀
    · subst hi
      have hnb : ¬ (Td.S (gv ε) k).IsB (gd ε) := by simpa [Sv] using hε
      have hw := step_off ((hR.plc (gv ε)).1.ok k) hnb
      simp only [dir, if_pos rfl, ν₁, ν₀, W, hw, sub_self]; rfl
    · exact (by simp only [dir, if_neg hi, if_neg hε] : dir i ε a = 0)
  · intro i hi ε a
    simp only [dir, if_neg hi]
    split_ifs
    · exact Int.natCast_dvd_natCast.2 (Dvd.intro (n₀ * mC - 1 - a.val) (by ring) |>.mul_right M')
    · exact dvd_zero _
  · intro i hi ε hε a a' haa'
    have hne : i ≠ l₀ := fun h => by subst h; have := hR.two; omega
    simp only [dir, if_neg hne, if_pos hε]
    have h1 : n₀ * mC - 1 - a'.val < n₀ * mC - 1 - a.val := by
      have := a'.isLt; have : a.val < a'.val := haa'; omega
    have h2 : M * (n₀ * mC - 1 - a'.val) * M' < M * (n₀ * mC - 1 - a.val) * M' :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h1 hM) hM'
    exact_mod_cast h2
  · intro i β hβ
    by_cases hi : i = l₀
    · subst hi
      simp only [hd0]
      exact hkap Sv ν₀ ν₁ hanti (hpl 0 (by omega)) (hpl 1 le_rfl) hB β hβ
    · have hz : ∀ z : Sv × Fin b.LocalRingAtRank.m, dir i z.1.1 z.2.rev = ((M * (n₀ * mC - 1 - z.2.rev.val) * M' : ℕ) : ℤ) :=
        fun z => by simp only [dir, if_neg hi, if_pos z.1.2] <;> rfl
      simp only [hz, zpow_natCast, pow_mul, Finset.prod_pow]
      exact hMU _
  · intro ε a
    exact ⟨weightOfMultiset_bd (hcard ε 0) (hok ε 0 (by omega)).2 a, weightOfMultiset_bd (hcard ε 1) (hok ε 1 le_rfl).2 a⟩

end EmbeddingCoverWeights
end UnitaryCusps
end
end
