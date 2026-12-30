import Gln.Reciprocity.LocalLanglands.Compatibility.Propositions
import Gln.Reciprocity.LocalLanglands.Characters.ArtinReciprocity

open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace LocalLanglandsTheory.RankOneCase
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction LocalLanglandsCorrespondence
open CharactersWithLocalConditions (Fld Gal G Zb)
open AutomorphyLiftingStatement (Off)
open AutomorphicTensorProduct (CF Isob satI SphI twI cf und)
variable {k : Fld} [NumberField k]

theorem real_of (K : CompatibilityPrerequisites) {F : Family} (L : F.Laws k) {A : Isob k} (u : AutomorphicTensorProduct.Unit A) {Θ : Ideal Zb → G → ℂ} (h : ∀ i, F.Θ k A i = Θ (F.P i)) :
    LocalLanglandsCorrespondence.Real A Θ := by
  obtain ⟨B, hB⟩ := off_of_ev (sph_ev K.inn A)
  refine ⟨u, B, fun P hP o g hg => ?_⟩
  obtain ⟨i, rfl⟩ := F.onto P hP
  rw [← h i]
  exact L.sph A i u (hB _ hP o) g hg
theorem unit_isobaric_zero : AutomorphicTensorProduct.Unit (0 : Isob k) := fun _ m => absurd m (Multiset.notMem_zero _)
theorem unit_isobaricOfHecke_of_prerequisites (C : St_chars) (K : CompatibilityPrerequisites) {χ : Hecke k} (u : UH χ) : AutomorphicTensorProduct.Unit (isobaricOfHecke χ) := ((C K).1 k χ 0 u unit_isobaric_zero).1
theorem unr (C : St_chars) (Br : ∀ v : AutomorphicTensorProduct.Pl k, RamanujanSelberg.q v = (ptV k v).q) (K : CompatibilityPrerequisites) {χ : Hecke k} (u : UH χ) {P : Ideal Zb} (hP : P.IsMaximal) {z : ℂ}
    (e : lch χ (PolarisedDeformation.pt k P hP).v = nu _ z) : SphI (isobaricOfHecke χ) (PolarisedDeformation.pt k P hP).v ∧ ∀ g ∈ (PolarisedDeformation.pt k P hP).W,
      hq χ P g = ((satI (isobaricOfHecke χ) (PolarisedDeformation.pt k P hP).v).map (· ^ (-deg k P g))).sum := by
  obtain ⟨s, t⟩ := (((C K).1 k χ 0 u unit_isobaric_zero).2.2.2.2.2 (PolarisedDeformation.pt k P hP).v).2.2.2.2 z e
  refine ⟨s, fun g hg => ?_⟩
  have e' : χ.loc (PolarisedDeformation.pt k P hP).v = nu (PolarisedDeformation.pt k P hP) z := e.trans (nu_pt P hP z).symm
  have c : hq χ P = WeilDeligneTheory.triv (PolarisedDeformation.pt k P hP).W * nrm k P z :=
    (hq_eq_chQ_loc χ hP).trans ((congrArg _ e').trans (((C K).2.2.2 (PolarisedDeformation.pt k P hP)).2 z))
  have q : ((RamanujanSelberg.q (F := k) (PolarisedDeformation.pt k P hP).v : ℝ) : ℂ) = ((PolarisedDeformation.pt k P hP).q : ℂ) :=
    (congrArg Complex.ofReal (Br _)).trans ((Complex.ofReal_natCast _).trans (congrArg Nat.cast (q_pt P hP).symm))
  exact (congrFun c g).trans (nrm_val (PolarisedDeformation.pt k P hP) z hg q t)
theorem q_eq (v : AutomorphicTensorProduct.Pl k) : RamanujanSelberg.q v = (ptV k v).q := congrArg Nat.cast (LocalCoefficients.wlf.weil.phi (ptV k v)).2.2.2.symm
theorem split (C : St_chars) (K : CompatibilityPrerequisites) (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) : ∃ (η : Hecke k) (z : ℂ), UH η ∧ IsOfFinOrder η.χ ∧ lch (χ.mul η) v = nu _ z := by
  obtain ⟨ξ, z, cξ, fξ, e⟩ := ((C K).2.2.2 (ptV k v)).1 (lch χ v) (χ.loc_cont v)
  obtain ⟨η, uη, fη, lη⟩ := (C K).2.2.1 k {v} (ch1 v ξ⁻¹) fun w _ => continuous_ch1_and_isOfFinOrder (c := ξ⁻¹) cξ.inv fξ.inv w
  have l1 : lch η v = ξ⁻¹ := (lη _ (Finset.mem_singleton_self _)).trans (ch1_self _ _)
  have l2 : lch (χ.mul η) v = lch χ v * lch η v := loc_mul χ η v
  exact ⟨η, z, uη, fη, by rw [l2, l1, e, mul_inv_cancel_comm]⟩
theorem fin (C : St_chars) (K : CompatibilityPrerequisites) {F : Family} (L : F.Laws k) {χ : Hecke k} (u : UH χ) (f : IsOfFinOrder χ.χ) (i : F.I) :
    F.Θ k (isobaricOfHecke χ) i = hq χ (F.P i) := by
  obtain ⟨l, N, fN, hN, a⟩ := artin χ f
  obtain ⟨X, uX, hX⟩ := L.gal l N fN hN
  have e : ∀ i, F.Θ k X i = hq χ (F.P i) := fun i => (hX i).trans (a _ (F.max i))
  obtain ⟨B, hB⟩ := off_of_ev ((C K).2.1 k χ)
  have r : LocalLanglandsCorrespondence.Real (isobaricOfHecke χ) (hq χ) := ⟨unit_isobaricOfHecke_of_prerequisites C K u, B, fun P hP o => by
    obtain ⟨z, hz⟩ := hB P hP o
    exact (unr C q_eq K u hP hz).2⟩
  rw [real_unique K.inn r (real_of K L uX e)]
  exact e i
theorem rank_one (C : St_chars) (K : CompatibilityPrerequisites) {F : Family} (L : F.Laws k) (χ : Hecke k) (i : F.I) (u : UH χ) : F.Θ k (isobaricOfHecke χ) i = hq χ (F.P i) := by
  have hP := F.max i
  obtain ⟨η, z, uη, fη, l3⟩ := split C K χ (F.pt k i).v
  have um := unitary_hecke_mul₂ u uη
  obtain ⟨s, t⟩ := unr C q_eq K um hP l3
  obtain ⟨-, u2, -, w, tw1, -⟩ := (C K).1 k η (isobaricOfHecke χ) uη (unit_isobaricOfHecke_of_prerequisites C K u)
  have m := (L.ten _ _ (unit_isobaricOfHecke_of_prerequisites C K u) (unit_isobaricOfHecke_of_prerequisites C K uη)).2 _ i u2 w
  rw [tw1 χ, fin C K L uη fη i] at m
  funext g
  by_cases hg : g ∈ (F.pt k i).W
  · have a := (congrFun m g).symm.trans ((L.sph _ i (unit_isobaricOfHecke_of_prerequisites C K um) s g hg).trans (t g hg).symm)
    exact mul_right_cancel₀ (hq_ne η hP hg) (a.trans (heckeCharacterValue_mul χ η hP g))
  · exact (((K.galA _ _ 0 _ 0).1 (L.ic _ i (unit_isobaricOfHecke_of_prerequisites C K u))).2.1 g hg).trans (hq_eq_zero_of_notMem χ hP hg).symm
theorem ind (C : St_chars) (K : CompatibilityPrerequisites) {F : Family} (L : F.All F.Laws) (c : UnitaryHeckeCharacterOver k) : ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ ∀ i, F.Θ k A i = c.R (F.P i) := by
  obtain ⟨A, u, h⟩ := (L k).ind c
  refine ⟨A, u, fun i => funext fun g => ?_⟩
  obtain ⟨y, a, b⟩ := h i
  rw [b g]
  refine finsum_congr fun t => ?_
  rw [rank_one C K (L c.K) c.χ (y t) c.u, a t]
theorem sum (C : St_chars) (K : CompatibilityPrerequisites) {F : Family} (L : F.All F.Laws) (M : Multiset (UnitaryHeckeCharacterOver k)) : ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ ∀ i, F.Θ k A i = RR M (F.P i) := by
  induction M using Multiset.induction_on with
  | empty =>
    refine ⟨0, unit_isobaric_zero, fun i => ?_⟩
    have := (L k).add 0 0 i unit_isobaric_zero unit_isobaric_zero
    exact left_eq_add.1 this
  | cons c M ih =>
    obtain ⟨A, u, h⟩ := ind C K L c
    obtain ⟨A', u', h'⟩ := ih
    refine ⟨A + A', fun π m => (Multiset.mem_add.1 m).elim (u π) (u' π), fun i => ?_⟩
    rw [(L k).add A A' i u u', h i, h' i, RR, RR, Multiset.map_cons, Multiset.sum_cons]
end LocalLanglandsTheory.RankOneCase

theorem LocalLanglandsTheory.rankOneCompatibility_holds : LocalLanglandsTheory.RankOneCompatibility := fun C _ K _ L k _ =>
  ⟨RankOneCase.rank_one C K (L k), fun c => (RankOneCase.ind C K L c).imp fun _ h => RankOneCase.real_of K (L k) h.1 h.2, fun A M r i => by
    obtain ⟨A', u, h⟩ := RankOneCase.sum C K L M
    rw [RankOneCase.real_unique K.inn r (RankOneCase.real_of K (L k) u h)]
    exact h i⟩
