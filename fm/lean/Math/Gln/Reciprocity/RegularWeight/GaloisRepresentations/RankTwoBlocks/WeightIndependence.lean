import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.TraceDifference
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.CrystallineTensorChain
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.NilpotentConjugacy
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.AwayFromP
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.BlockWeights.ProductInductionLaws
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.BlockWeights
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.BlockWeights.BlockSums
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace WeightChoice
namespace InducedWeightsIndependence
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂ LastTowerStatements

theorem comp_mul {p : ℕ} [Fact p.Prime] (j : Qb →+* Ql p) (g h : G) :
    j.comp ((g * h : G) : Qb →+* Qb) = (j.comp (g : Qb →+* Qb)).comp (h : Qb →+* Qb) := by
  ext x; rfl

theorem chain_le {K M : Fld} (h : Chain K M) : K ≤ M := by
  induction h with
  | refl => exact le_rfl
  | tail _ hb ih => exact ih.trans hb.1

theorem weight_comp_gal_eq_of_admissible {p : ℕ} [Fact p.Prime] {M : Fld} {w : ℤ} {a : (Qb →+* Ql p) → ℤ}
    (hw : AutomorphyLifting.X.IsConjugateSymmetricWeights M w (fun j => {a j})) (τ : Qb →+* Ql p) (h : G) (hh : h ∈ Gal M) :
    a (τ.comp (h : Qb →+* Qb)) = a τ :=
  Multiset.singleton_inj.mp ((hw τ).1 h hh)

theorem pair_cases {a b a' b' : ℤ} (hs : ({a', b'} : Multiset ℤ) = {a, b}) (h1 : a + b = 1) (h2 : a' + b' = 1) :
    (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) := by
  have hm : a' ∈ ({a, b} : Multiset ℤ) := hs ▸ Multiset.mem_cons_self _ _
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
  rcases hm with h | h
  · left; exact ⟨h, by omega⟩
  · right; exact ⟨h, by omega⟩

theorem symPowerProductWeights₂_congr {p s : ℕ} [Fact p.Prime] (aθ : (Qb →+* Ql p) → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ)
    (k : Fin s → ℕ) (τ τ' : Qb →+* Ql p) (h0 : aθ τ' = aθ τ)
    (ht : ∀ t, (a t τ' = a t τ ∧ b t τ' = b t τ) ∨ (a t τ' = b t τ ∧ b t τ' = a t τ)) :
    symPowerProductWeights₂ aθ a b k τ' = symPowerProductWeights₂ aθ a b k τ := by
  classical
  let e : (∀ t, Fin (k t + 1)) ≃ (∀ t, Fin (k t + 1)) :=
    Equiv.piCongrRight fun t => if a t τ' = a t τ ∧ b t τ' = b t τ then Equiv.refl _ else Fin.revPerm
  unfold symPowerProductWeights₂
  conv_lhs => rw [← Multiset.map_univ_val_equiv e, Multiset.map_map]
  refine Multiset.map_congr rfl fun x _ => ?_
  simp only [Function.comp]
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have hx : (x t : ℕ) ≤ k t := Nat.lt_succ_iff.mp (x t).2
  by_cases hs : a t τ' = a t τ ∧ b t τ' = b t τ
  · have hv : e x t = x t := by simp [e, hs]
    rw [hv, hs.1, hs.2]
  · have hr : e x t = Fin.rev (x t) := by
      change ((if a t τ' = a t τ ∧ b t τ' = b t τ then Equiv.refl (Fin (k t + 1)) else Fin.revPerm) (x t) :
        Fin (k t + 1)) = _
      rw [if_neg hs]; rfl
    have hv : ((e x t : Fin (k t + 1)) : ℕ) = k t - x t := by rw [hr, Fin.val_rev]; omega
    rcases ht t with h | h
    · exact absurd h hs
    rw [hv, h.1, h.2]
    push_cast [Nat.cast_sub hx]
    ring

theorem inducedWeights_congr {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] (σ σ₀ : I → G) (F : HodgeTateWeightFamily p) (M : Fld)
    (hσ : ∀ i, (σ₀ i)⁻¹ * σ i ∈ Gal M) (hF : ∀ τ : Qb →+* Ql p, ∀ h ∈ Gal M, F (τ.comp (h : Qb →+* Qb)) = F τ) :
    inducedWeights σ F = inducedWeights σ₀ F := by
  funext j
  unfold inducedWeights
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show σ i = σ₀ i * ((σ₀ i)⁻¹ * σ i) by group, comp_mul]
  exact hF _ _ (hσ i)

theorem weightsIndependentOfRepresentatives_holds : WeightsIndependentOfRepresentatives := by
  intro p n _ ι K Y e μ r c T
  have hKM : Gal c.q.M ≤ Gal K := IntermediateField.fixingSubgroup_antitone (chain_le c.q.extM₀.chain)
  have hF : ∀ τ : Qb →+* Ql p, ∀ h ∈ Gal c.q.M,
      symPowerProductWeights₂ c.q.aθ c.q.an c.q.bn (fun t => t.val + 1) (τ.comp (h : Qb →+* Qb)) =
        symPowerProductWeights₂ c.q.aθ c.q.an c.q.bn (fun t => t.val + 1) τ := fun τ h hh =>
    symPowerProductWeights₂_congr _ _ _ _ _ _ (weight_comp_gal_eq_of_admissible c.q.wt.2.2.2.1 τ h hh) fun t =>
      pair_cases (((c.q.wy t).2.2 τ).1 h (hKM hh)) ((c.q.wy t).2.1 τ) ((c.q.wy t).2.1 _)
  refine ⟨fun j => ?_, fun j => ?_⟩
  · rw [inducedWeights_congr T.σ c.q.σ _ c.q.M T.σc hF]
    exact c.q.wt.2.1 j
  · rw [c.q.wt.2.2.1 j]
    refine Multiset.map_congr rfl fun i _ => ?_
    rw [show T.σ' i = c.q.σ' i * ((c.q.σ' i)⁻¹ * T.σ' i) by group, comp_mul]
    exact (weight_comp_gal_eq_of_admissible c.q.wt.2.2.2.2 _ _ (T.σc' i)).symm

end InducedWeightsIndependence
end WeightChoice
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace WeightChoice
namespace ClusterConditionOverTower
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂ LastTowerStatements InducedWeightsIndependence FillerHypotheses ClusteredWeightChoice InducedCharacterWeights

theorem symPowerProductWeights₂_inv {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)}
    (c : FieldWeightCharacterData ι K Y e μ r) (τ : Qb →+* Ql p) (h : G) (hh : h ∈ Gal c.q.M) :
    symPowerProductWeights₂ c.q.aθ c.q.an c.q.bn (fun t => t.val + 1) (τ.comp (h : Qb →+* Qb)) =
      symPowerProductWeights₂ c.q.aθ c.q.an c.q.bn (fun t => t.val + 1) τ := by
  have hKM : Gal c.q.M ≤ Gal K := IntermediateField.fixingSubgroup_antitone (chain_le c.q.extM₀.chain)
  exact symPowerProductWeights₂_congr _ _ _ _ _ _ (weight_comp_gal_eq_of_admissible c.q.wt.2.2.2.1 τ h hh) fun t =>
    pair_cases (((c.q.wy t).2.2 τ).1 h (hKM hh)) ((c.q.wy t).2.1 τ) ((c.q.wy t).2.1 _)

theorem weight_clusters_lastTower {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)}
    (c : ClusteredFieldWeightData ι K Y e μ r) (T : LastTowerData c.toFieldWeightCharacterData) : ClR μ T.σ T.σ' c.q.aθ c.q.a' c.q.an c.q.bn := by
  have hB : (fun (j : Qb →+* Ql p) (i : Fin (2 * n)) =>
      symPowerProductWeights₂ c.q.aθ c.q.an c.q.bn (fun t => t.val + 1) (j.comp (T.σ i : Qb →+* Qb))) =
      fun j i => symPowerProductWeights₂ c.q.aθ c.q.an c.q.bn (fun t => t.val + 1) (j.comp (c.q.σ i : Qb →+* Qb)) := by
    funext j i
    rw [show T.σ i = c.q.σ i * ((c.q.σ i)⁻¹ * T.σ i) by group, comp_mul]
    exact symPowerProductWeights₂_inv c.toFieldWeightCharacterData _ _ (T.σc i)
  have hA : (fun (j : Qb →+* Ql p) (i : Fin (2 * Nat.factorial n)) =>
      multisetSumset (μ j) {c.q.a' (j.comp (T.σ' i : Qb →+* Qb))}) =
      fun j i => multisetSumset (μ j) {c.q.a' (j.comp (c.q.σ' i : Qb →+* Qb))} := by
    funext j i
    rw [show T.σ' i = c.q.σ' i * ((c.q.σ' i)⁻¹ * T.σ' i) by group, comp_mul]
    rw [weight_comp_gal_eq_of_admissible c.q.wt.2.2.2.2 _ _ (T.σc' i)]
  intro P hP hp
  obtain ⟨j₁, j₂, S, S', h1, h2, h3, h4⟩ := c.cl P hP hp
  exact ⟨j₁, j₂, S, S', h1, h2, hB ▸ h3, hA ▸ h4⟩

theorem towerBaseChangeClustered_of (hT : LastTowerExists) (hK : CharactersOverTower) (hR : RestrictionJordanTypesOverTower) (hY : BlocksCrystallineOverTower) : TowerBaseChangeClustered := by
  intro hH p n _ ι K Y e μ r b hn hKd hmu hav hr hu hpc hreg hwok hih hsym polarization_condition c
  obtain ⟨T⟩ := hT hH p n ι K Y e μ r hn hKd hmu hav hr hih c.toFieldWeightCharacterData c.x
  obtain ⟨χ, χ', hA, hPc, hP, hRp, hJ, hS, hA', hS', hC', hR', hPo', hU', hJ'⟩ := hK hH p n ι K Y e μ r c.toFieldWeightCharacterData T
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hR hH p n ι K Y e μ r b c.toFieldWeightCharacterData T hn hKd hr hu hpc polarization_condition
  obtain ⟨w1, w2⟩ := weightsIndependentOfRepresentatives_holds p n ι K Y e μ r c.toFieldWeightCharacterData T
  have hpY := hY hH p n ι K Y e μ r c.toFieldWeightCharacterData T c.x
  have hcl := weight_clusters_lastTower c T
  have := T.nL; have := T.nM; have := T.nM'
  exact ⟨{ potCrystalline_blocks := hpY, potCrystalline_character := hPc, polθ' := hPo', unrθ' := hU', spl' := T.spl', cl := hcl, toSt4 := {
    L := T.L, M := T.M, M' := T.M', σ := T.σ, B₀ := c.q.B₀, U := c.q.U, Yb := c.q.Yb, «πY» := T.«πY»,
    «an» := c.q.an, «bn» := c.q.bn, θ := c.θ, χ := χ, wθ := c.q.wθ, aθ := c.q.aθ, eZ := eZ n hn, eB := eB n,
    σ' := T.σ', θ' := c.θ', a' := c.q.a', χ' := χ', ν := c.q.ν,
    core := {
      fdL := T.fdL, fdM := T.fdM, gal := T.gal, gal' := T.galoisOverBase, cosetRepresentatives := T.cosetRepresentatives, cyc := T.cyc,
      aut := fun t => (T.blk t).aut, big := fun t => (T.blk t).big, sep := T.sep, autθ := hA,
      pure := fun P hP hp => ⟨fun t => (T.blk t).pure P hP hp, (hJ P hP hp).2, r5 P hP hp⟩ },
    blk := T.blk, hw := c.q.wt.1, wt := w1, polθ := hP, repθ := hRp, jtθ := fun P hP hp => (hJ P hP hp).1,
    extL := T.extL, extM := T.extM, fd' := T.fd', secondTower := T.secondTower, gal' := T.gal', galL' := T.galL',
    mem' := T.mem', reps' := T.reps', aut' := hA', sph' := hS', potCrystallineCharacter := hC', wt' := w2, repθ' := hR',
    jtθ' := hJ', rep := r1, unr := r2, pcr := r3, irr := T.irr, polarisedCondition := r4, jt := r6,
    inertiaConditionAtP := fun P hP hp g hg => ⟨(T.inertiaConditionAtP P hP hp g hg).1, hS P hP hp g hg, (T.inertiaConditionAtP P hP hp g hg).2⟩ } }⟩

end ClusterConditionOverTower
end WeightChoice
end DeRhamReciprocity.F
end
end
section

namespace DeRhamReciprocity.F
namespace WeightChoice
namespace RepresentativeChangeAssembly

theorem weightsIndependentOfRepresentatives_holds' : LastTowerStatements.WeightsIndependentOfRepresentatives := InducedWeightsIndependence.weightsIndependentOfRepresentatives_holds

theorem towerBaseChangeClustered_of' (hT : LastTowerStatements.LastTowerExists) (hK : LastTowerStatements.CharactersOverTower) (hR : LastTowerStatements.RestrictionJordanTypesOverTower) (hY : LastTowerStatements.BlocksCrystallineOverTower) :
    ClusteredWeightChoice.TowerBaseChangeClustered := ClusterConditionOverTower.towerBaseChangeClustered_of hT hK hR hY

end RepresentativeChangeAssembly
end WeightChoice
end DeRhamReciprocity.F

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace DeRhamReciprocity.F
namespace WeightChoice
namespace LastTowerStatements
namespace JordanTypeUpChain

variable {p : ℕ} [Fact p.Prime]

theorem fd_of {K : Fld} (h : PolarisedDeformation.Fd K) : FiniteDimensional ℚ K := h.1.fd

theorem le_of_chain {K L : Fld} (h : Chain K L) : K ≤ L := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans hs.1

theorem nz_up {m : ℕ} {K K' : Fld} {P : Ideal Zb} {Y : Rep m (Ol p)} (hK' : FiniteDimensional ℚ K')
    (h : InertiaImageInfinite K P Y) : InertiaImageInfinite K' P Y := by
  intro N hN
  obtain ⟨g, hg, hY⟩ := h (N ⊔ K') inferInstance
  exact ⟨g, ⟨⟨hg.1.1, Gal_anti le_sup_right hg.2⟩, Gal_anti le_sup_left hg.2⟩, hY⟩

theorem nz_fd {m : ℕ} {K K' : Fld} {P : Ideal Zb} {Y : Rep m (Ol p)} (hK : FiniteDimensional ℚ K)
    (hK' : FiniteDimensional ℚ K') : InertiaImageInfinite K P Y ↔ InertiaImageInfinite K' P Y :=
  ⟨nz_up hK', nz_up hK⟩

theorem hom_one {m : ℕ} {H : Subgroup G} {Y : Rep m (Ol p)} (hY : IsHom H Y) : Y 1 = 1 := by
  have h := hY 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at h
  exact mul_left_cancel (a := Y 1) (by rw [mul_one]; exact h.symm)

theorem apply_conj_eq_one_iff {m : ℕ} {H : Subgroup G} {Y : Rep m (Ol p)} (hY : IsHom H Y) {s g : G} (hs : s ∈ H)
    (hg : g ∈ H) : Y (s⁻¹ * g * s) = 1 ↔ Y g = 1 := by
  have h1 : Y (s⁻¹ * g * s) = Y s⁻¹ * Y g * Y s := by
    rw [hY _ (mul_mem (inv_mem hs) hg) _ hs, hY _ (inv_mem hs) _ hg]
  have h2 : Y s⁻¹ * Y s = 1 := by
    rw [← hY _ (inv_mem hs) _ hs, inv_mul_cancel, hom_one hY]
  have h3 : Y s⁻¹ = (Y s)⁻¹ := eq_inv_of_mul_eq_one_left h2
  rw [h1, h3]
  constructor
  · intro h
    have := congrArg (fun z => Y s * z * (Y s)⁻¹) h
    simpa [mul_assoc] using this
  · intro h
    rw [h]
    simp

theorem inertiaImageInfinite_smul_iff {m : ℕ} {M : Fld} {P : Ideal Zb} {Y : Rep m (Ol p)} (hY : IsHom (Gal M) Y) {s : G}
    (hs : s ∈ Gal M) : InertiaImageInfinite M (s⁻¹ • P) Y ↔ InertiaImageInfinite M P Y := by
  have hs' : ∀ g, g ∈ Gal M ↔ s⁻¹ * g * s ∈ Gal M := fun g =>
    ⟨fun hg => mul_mem (mul_mem (inv_mem hs) hg) hs, fun hg => by
      have := mul_mem (mul_mem hs hg) (inv_mem hs)
      simpa [mul_assoc] using this⟩
  rw [JordanTypeRanks.JordanTypeConjugation.nz_iff hs' Y]
  constructor
  · intro h N hN
    obtain ⟨g, hg, hr⟩ := h N hN
    exact ⟨g, hg, fun e => hr ((apply_conj_eq_one_iff hY hs hg.1.2).2 e)⟩
  · intro h N hN
    obtain ⟨g, hg, hr⟩ := h N hN
    exact ⟨g, hg, fun e => hr ((apply_conj_eq_one_iff hY hs hg.1.2).1 e)⟩

theorem nz_move {m : ℕ} {M M' : Fld} {P : Ideal Zb} {Y : Rep m (Ol p)} (fM : FiniteDimensional ℚ M)
    (fM' : FiniteDimensional ℚ M') (hY : IsHom (Gal M) Y) {a b : G} (hab : a⁻¹ * b ∈ Gal M) :
    InertiaImageInfinite M' (b⁻¹ • P) Y ↔ InertiaImageInfinite M (a⁻¹ • P) Y := by
  have e : b⁻¹ • P = (a⁻¹ * b)⁻¹ • (a⁻¹ • P) := by
    rw [← mul_smul]
    congr 1
    group
  rw [e, ← inertiaImageInfinite_smul_iff hY hab]
  exact nz_fd fM' fM

theorem dite_exists_choose_congr {s : ℕ} (A B : Fin s → Prop) (e : A = B) (f : Fin s → Multiset ℕ) (c : Multiset ℕ) :
    (if h : ∃ t, A t then f (Classical.choose h) else c) = (if h : ∃ t, B t then f (Classical.choose h) else c) := by
  subst e
  rfl

theorem symPowerProductJordanType_congr {s : ℕ} {M M' : Fld} {P P' : Ideal Zb} (Y : Fin s → Rep 2 (Ol p)) (k : Fin s → ℕ) (D : ℕ)
    (h : ∀ t, InertiaImageInfinite M P (Y t) ↔ InertiaImageInfinite M' P' (Y t)) : symPowerProductJordanType M P Y k D = symPowerProductJordanType M' P' Y k D := by
  unfold symPowerProductJordanType
  exact dite_exists_choose_congr _ _ (funext fun t => propext (h t)) (fun t => (D / (k t + 1)) • {k t + 1}) _

theorem hasJordanType_up {m : ℕ} {K L : Fld} {P : Ideal Zb} {r : Rep m (Ol p)} {β : Multiset ℕ}
    (fK : FiniteDimensional ℚ K) (fL : FiniteDimensional ℚ L) (KL : K ≤ L) (h : HasJordanType K P r β) : HasJordanType L P r β := by
  refine ⟨fun hz => ?_, fun hz => h.2 fun hz' => hz (nz_up fL hz')⟩
  obtain ⟨N, hN, e⟩ := h.1 (nz_up fK hz)
  exact ⟨N, hN, fun g hg => e g ⟨⟨hg.1.1, Gal_anti KL hg.1.2⟩, hg.2⟩⟩

end JordanTypeUpChain
end LastTowerStatements
end WeightChoice
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace DeRhamReciprocity.F
namespace WeightChoice
namespace LastTowerStatements
namespace JordanTypeOverTower
open JordanTypeUpChain

theorem core {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p}
    {r : Rep n (Ol p)} {b : Prop} (c : FieldWeightCharacterData ι K Y e μ r) (T : LastTowerData c) (hKd : PolarisedDeformation.Fd K) (hr : IsRep (Gal K) r)
    (hu : AutomorphyLifting.UnrAe K r) (hpc : IsPotCrystallineWithWeights K μ r) (polarization_condition : b → IsSymmetricallyPolarised K e r) :
    IsRep (Gal T.L) r ∧ AutomorphyLifting.UnrAe T.L r ∧ IsPotCrystallineWithWeights T.L μ r ∧ (b → IsSymmetricallyPolarised T.L e r) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ t t', InertiaImageInfinite T.M P (c.q.Yb t) → InertiaImageInfinite T.M P (c.q.Yb t') → t = t') ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∃ β : Multiset ℕ, HasJordanType T.L P r β ∧
      (∀ i t t', InertiaImageInfinite T.M ((T.σ i)⁻¹ • P) (c.q.Yb t) → InertiaImageInfinite T.M ((T.σ i)⁻¹ • P) (c.q.Yb t') → t = t') ∧
      (2 * Nat.factorial n) • β = ∑ i, symPowerProductJordanType T.M ((T.σ i)⁻¹ • P) c.q.Yb (fun t => t.val + 1) (Nat.factorial n) := by
  have := c.q.nM
  have fK : FiniteDimensional ℚ K := fd_of hKd
  have fL : FiniteDimensional ℚ T.L := T.nL.to_finiteDimensional
  have fM : FiniteDimensional ℚ T.M := T.nM.to_finiteDimensional
  have fqL : FiniteDimensional ℚ c.q.L := c.q.nL.to_finiteDimensional
  have fqM : FiniteDimensional ℚ c.q.M := c.q.nM.to_finiteDimensional
  have KL : K ≤ T.L := le_of_chain T.extL.chain
  have hY : ∀ t, IsHom (Gal c.q.M) (c.q.Yb t) := fun t => (c.q.blk t).aut.att.1.1
  have mv : ∀ P : Ideal Zb, ∀ i t, InertiaImageInfinite T.M ((T.σ i)⁻¹ • P) (c.q.Yb t) ↔ InertiaImageInfinite c.q.M ((c.q.σ i)⁻¹ • P) (c.q.Yb t) :=
    fun P i t => nz_move fqM fM (hY t) (T.σc i)
  refine ⟨CrystallineTensorStep.isRep_mono hr (Gal_anti KL), ?_, CrystallineTensorStep.isPotCrystallineWithWeights_res fK fL KL hr hpc, ?_, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := hu
    exact ⟨B, fun P hP hoff g hg => hB P hP hoff g ⟨hg.1, Gal_anti KL hg.2⟩⟩
  · intro hb cc hcc
    obtain ⟨J, h1, h2, h3⟩ := polarization_condition hb cc hcc
    exact ⟨J, h1, h2, fun g hg => h3 g (Gal_anti KL hg)⟩
  · intro P hP hp t t' ht ht'
    obtain ⟨i0, h0, -⟩ := c.q.cosetRepresentatives.2 1 (one_mem _)
    have e : ∀ s, InertiaImageInfinite T.M P (c.q.Yb s) ↔ InertiaImageInfinite c.q.M ((c.q.σ i0)⁻¹ • P) (c.q.Yb s) := fun s => by
      have := nz_move (P := P) fqM fM (hY s) h0
      rwa [inv_one, one_smul] at this
    obtain ⟨β, -, hu', -⟩ := c.q.jt P hP hp
    exact hu' i0 t t' ((e t).1 ht) ((e t').1 ht')
  · intro P hP hp
    obtain ⟨β, hJ, hu', hs⟩ := c.q.jt P hP hp
    refine ⟨β, hasJordanType_up fqL fL T.leL hJ, fun i t t' ht ht' => hu' i t t' ((mv P i t).1 ht) ((mv P i t').1 ht'), ?_⟩
    rw [hs]
    exact Finset.sum_congr rfl fun i _ => symPowerProductJordanType_congr _ _ _ fun t => (mv P i t).symm

end JordanTypeOverTower

theorem restrictionJordanTypesOverTower_holds : RestrictionJordanTypesOverTower := by
  intro _ p n _ ι K Y e μ r b c T _ hKd hr hu hpc polarization_condition
  exact JordanTypeOverTower.core c T hKd hr hu hpc polarization_condition

end LastTowerStatements
end WeightChoice
end DeRhamReciprocity.F

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

namespace DeRhamReciprocity.F.WeightChoice.LastTowerStatements
theorem blocksCrystallineOverTower_holds : BlocksCrystallineOverTower := by
  intro _ p n _ ι K Y e μ r c T x t
  have := c.q.nM
  have := T.nM
  exact DeRhamReciprocity.CrystallineTensorStep.isPotCrystallineWithWeights_res inferInstance inferInstance (DeRhamReciprocity.F.BlockFamilyStatements.GaloisCompositumLemmas.twrLe T.twM) (c.q.blk t).aut.att.1 (x.pcr t)
end DeRhamReciprocity.F.WeightChoice.LastTowerStatements
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace TensorPotCrystallineParts
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂ InducedCharacterWeights

def TensorPotCrystallineFromParts : Prop := Hyp → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop) (d : St4 ι K Y e μ r b) (Z : Rep (Nat.factorial n) (Ol p))
  (B : Rep (n * (2 * Nat.factorial n)) (Ol p)) (W : Rep (2 * Nat.factorial n) (Ol p)), Cl d →
  IsPotCrystallineWithWeights d.M (fun j => {d.aθ j}) (c1 d.θ) → 1 < n → DworkFamily.IsRegularHodgeTate n μ →
  IsPrd (Gal d.M) d.θ d.Yb (fun t => t.val + 1) d.eZ Z → IsRep (Gal d.M) Z → IsInducedInBasis d.L d.M d.σ d.eB Z B →
  IsRep (Gal d.L) B → TensorProductLifting.IsInd d.L d.M' d.σ' d.θ' W → IsRep (Gal d.L) W →
  IsRep (Gal d.L) (tn r W) ∧ AutomorphyLifting.UnrAe d.L (tn r W) ∧
  IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) (tn r W) ∧ IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) B ∧ IsConnectedOverP B (tn r W)

theorem tensorPotCrystallineFromParts_of (hp : XWp) (hz : ProductCrystallineReduction.SymProductPotCrystalline) (hi : ProductCrystallineReduction.InductionPotCrystalline) (hr : PotentiallyCrystallineClusters.BlockWeightProductLaw) : TensorPotCrystallineFromParts := by
  intro hH p n _ ι K Y e μ r b d Z B W hcl hθ hn hreg hprd hZ hind hB hI hW
  have := d.nM
  have fdL : Fd d.L := d.extL.fd
  have hZp : IsPotCrystallineWithWeights d.M (symPowerProductWeights₂ d.aθ d.an d.bn fun t => t.val + 1) Z :=
    hz p (n - 1) (Nat.factorial n) d.M d.θ d.Yb (fun t => t.val + 1) d.eZ Z d.aθ d.an d.bn inferInstance hprd hZ
      d.repθ (fun t => (d.blk t).aut.att.1) hθ (fun t => ProductCrystallineReduction.potCrystalline_blocks_holds hH p n ι K Y e μ r b d t)
  have hpb := ProductCrystallineReduction.inducedSymProduct_of_product_of_induction hz hi hH p n ι K Y e μ r b d Z B hθ hn hreg hprd hZ hind hB
  have hWu := InducedUnramifiedConjugation.unr_W d W hI
  have hWp := hp hH p n ι K Y e μ r b d W hn hI hW
  have ht := hH.auxiliaryHypothesis₃ p n (2 * Nat.factorial n) d.L r r W fdL d.rep d.rep hW
  have hrr : IsConnectedOverP r r := fun _ _ _ _ _ => Relation.ReflTransGen.refl
  have hpc := ((hH.potentiallyCrystallineAwayFromP p n d.L r r μ fdL d.rep d.rep d.pcr d.pcr hrr).2.1 _ W d.ν hW hWp).1
  exact ⟨ht.1, ht.2.2.2.1 d.unr hWu, hpc, hpb,
    hr hH.loc p n ι K Y e μ r b d Z B W hcl hn hreg hprd hZ hZp hind hB hI hW hpc hpb⟩

end TensorPotCrystallineParts
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace InducedWeightsTower
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂ InducedCharacterWeights FillerHypotheses

def InducedCharacterPotCrystallineWeights : Prop := HypT → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop) (d : St4T ι K Y e μ r b) (W : Rep (2 * Nat.factorial n) (Ol p)), 1 < n →
  TensorProductLifting.IsInd d.L d.M' d.σ' d.θ' W → IsRep (Gal d.L) W → IsPotCrystallineWithWeights d.L d.ν W

theorem inducedPotentiallyCrystalline_of (h : InducedCharacterPotCrystallineWeights) : InducedPotentiallyCrystalline := fun hH p n _ ι K Y e μ r b d W hn hI hW =>
  ⟨InducedUnramifiedConjugation.unr_W d.toSt4 W hI, h hH p n ι K Y e μ r b d W hn hI hW⟩

theorem weightClusterArgument_of (hz : ProductCrystallineReduction.SymProductPotCrystalline) (h : CrystallineProductTransfer.BlockWeightStatement) : WeightClusterArgument := by
  intro hH p n _ ι K Y e μ r b d Z B W hcl hn hreg hprd hZ hind hB hI hW hpc hpb
  have := d.nM
  have hZp : IsPotCrystallineWithWeights d.M (symPowerProductWeights₂ d.aθ d.an d.bn fun t => t.val + 1) Z :=
    hz p (n - 1) (Nat.factorial n) d.M d.θ d.Yb (fun t => t.val + 1) d.eZ Z d.aθ d.an d.bn inferInstance hprd hZ
      d.repθ (fun t => (d.blk t).aut.att.1) d.potCrystalline_character d.potCrystalline_blocks
  exact h hH p n ι K Y e μ r b d Z B W hcl hn hreg hprd hZ hZp hind hB hI hW hpc hpb

theorem ind_W {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}
    (d : St4 ι K Y e μ r b) (W : Rep (2 * Nat.factorial n) (Ol p)) (hI : TensorProductLifting.IsInd d.L d.M' d.σ' d.θ' W) :
    IsInducedInBasis d.L d.M' d.σ' (Equiv.prodUnique (Fin (2 * Nat.factorial n)) (Fin 1)).symm (c1 d.θ') W := by
  intro g hg s t
  rw [hI g hg s t]
  simp [TensorProductLifting.dg]

theorem inducedWeights_singleton_eq {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}
    (d : St4 ι K Y e μ r b) : inducedWeights d.σ' (fun j => {d.a' j}) = d.ν := by
  funext j
  rw [d.wt' j]
  show (∑ i, ({d.a' (j.comp (d.σ' i : Qb →+* Qb))} : Multiset ℤ)) = _
  rw [Finset.sum_eq_multiset_sum]
  have h := Multiset.sum_map_singleton (Multiset.map (fun i => d.a' (j.comp (d.σ' i : Qb →+* Qb))) Finset.univ.val)
  rw [Multiset.map_map] at h
  exact h

theorem inducedPotCrystallineTower_of (hi : ProductCrystallineReduction.InductionPotCrystalline) : InducedCharacterPotCrystallineWeights := by
  intro hH p n _ ι K Y e μ r b d W hn hI hW
  have := d.nL
  have := d.nM'
  have h := hi p (2 * Nat.factorial n) 1 d.L d.M' (Fin (2 * Nat.factorial n)) d.σ'
    (Equiv.prodUnique (Fin (2 * Nat.factorial n)) (Fin 1)).symm (fun j => {d.a' j}) (c1 d.θ') W inferInstance
    inferInstance d.galL' ⟨fun i => (d.mem' i).1, d.reps'⟩ (ind_W d.toSt4 W hI) d.repθ' hW d.potCrystallineCharacter
  rwa [inducedWeights_singleton_eq d.toSt4] at h

end InducedWeightsTower
end DeRhamReciprocity.F

end
end
section

namespace DeRhamReciprocity.F
namespace TensorCrystallineAssembly
open InducedCharacterWeights

theorem tensorPotCrystallineClustered_of_parts (hp : XWp) (hb : InducedRepPotCrystalline) (hr : ClusterRelationForBlocks) : TensorPotCrystallineClustered := tensorPotCrystallineClustered_of (InducedUnramifiedConjugation.xw_of hp) hb hr

theorem tensorPotCrystallineFromParts_of_parts (hp : XWp) (hz : ProductCrystallineReduction.SymProductPotCrystalline) (hi : ProductCrystallineReduction.InductionPotCrystalline) (hr : PotentiallyCrystallineClusters.BlockWeightProductLaw) : TensorPotCrystallineParts.TensorPotCrystallineFromParts :=
  TensorPotCrystallineParts.tensorPotCrystallineFromParts_of hp hz hi hr

theorem inducedPotentiallyCrystalline_holds : FillerHypotheses.InducedPotentiallyCrystalline := InducedWeightsTower.inducedPotentiallyCrystalline_of (InducedWeightsTower.inducedPotCrystallineTower_of ProductCrystallineReduction.inductionPotCrystalline_holds)

theorem weightClusterArgument_of_xrzt (h : CrystallineProductTransfer.BlockWeightStatement) : FillerHypotheses.WeightClusterArgument := InducedWeightsTower.weightClusterArgument_of ProductCrystallineReduction.symProductPotCrystalline_holds h

end TensorCrystallineAssembly
end DeRhamReciprocity.F

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace TensorBlockClusters
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂ InducedCharacterWeights PotentiallyCrystallineClusters

def BlockSumHasTwoWeightClusters : Prop := ∀ (p : ℕ) [Fact p.Prime] (n c : ℕ) (H : Subgroup (PadicHodge.Γ p)) (τ : PadicHodge.LRep p (n * c))
  (X : GL (Fin (n * c)) (PadicHodge.Qp p)) (ρ : Fin c → PadicHodge.LRep p n) (w : PadicHodge.Γ p → Fin c → Multiset ℤ) (S : Finset (Fin c))
  (γ₁ γ₂ : PadicHodge.Γ p), IsOpen (H : Set (PadicHodge.Γ p)) → 0 < n →
  (∀ g ∈ H, (τ g).val = X.val * PadicHodge.blk (fun i => (ρ i g).val) * X⁻¹.val) →
  (∀ i, PadicHodge.Crys H (ρ i) ∧ PadicHodge.IsIntegralRepOn H (ρ i) ∧ ∀ γ, PadicHodge.HasHT H (ρ i) γ (w γ i)) →
  (∃ i, i ∈ S) → (∃ i, i ∉ S) → (∀ i ∈ S, ∀ i' ∉ S, ∀ x ∈ w γ₁ i, ∀ y ∈ w γ₁ i', x < y) →
  (∀ i ∈ S, ∀ i' ∉ S, ∀ x ∈ w γ₂ i, ∀ y ∈ w γ₂ i', y < x) →
  ∃ (n₁ n₂ : ℕ) (h : n * c = n₁ + n₂) (ρ₁ : PadicHodge.LRep p n₁) (ρ₂ : PadicHodge.LRep p n₂), HasTwoWeightClusters H (h ▸ τ) ρ₁ ρ₂
def TensorConjugateToCrystallineBlockSum : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop) (d : St4 ι K Y e μ r b) (W : Rep (2 * Nat.factorial n) (Ol p)), 1 < n →
  TensorProductLifting.IsInd d.L d.M' d.σ' d.θ' W → IsRep (Gal d.L) W → IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) (tn r W) →
  ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
  ∃ (H₀ : Subgroup (PadicHodge.Γ p)) (X : GL (Fin (n * (2 * Nat.factorial n))) (PadicHodge.Qp p))
    (ρ : Fin (2 * Nat.factorial n) → PadicHodge.LRep p n), IsOpen (H₀ : Set (PadicHodge.Γ p)) ∧ H₀ ≤ PadicHodge.localGaloisComap j d.L P ∧
    (∀ g ∈ H₀, (PadicHodge.localPullbackRep j (tn r W) g).val = X.val * PadicHodge.blk (fun i => (ρ i g).val) * X⁻¹.val) ∧
    ∀ H : Subgroup (PadicHodge.Γ p), IsOpen (H : Set (PadicHodge.Γ p)) → H ≤ H₀ → ∀ i, PadicHodge.Crys H (ρ i) ∧ PadicHodge.IsIntegralRepOn H (ρ i) ∧
      ∀ γ, PadicHodge.HasHT H (ρ i) γ (wW d ((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j) i)

theorem tensorHasTwoClusters_of (hc : BlockSumHasTwoWeightClusters) (hb : TensorConjugateToCrystallineBlockSum) : TensorHasTwoClusters := by
  intro p n _ ι K Y e μ r b d Z B W hcl hn hreg hprd hZ hind hB hI hW hpc hpb P j hP hp hj
  obtain ⟨H₀, X, ρ, o₀, l₀, e₀, c₀⟩ := hb p n ι K Y e μ r b d W hn hI hW hpc P j hP hp hj
  obtain ⟨j₁, j₂, S, S', i₁, i₂, _, ⟨m, m', lo, hi⟩⟩ := hcl P hP hp
  obtain ⟨γ₁, e₁⟩ := LarsenPink.exists_gal hP hj i₁
  obtain ⟨γ₂, e₂⟩ := LarsenPink.exists_gal hP hj i₂
  have f₁ : (γ₁ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j = j₁ := RingHom.ext e₁
  have f₂ : (γ₂ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j = j₂ := RingHom.ext e₂
  refine ⟨H₀, o₀, l₀, fun H o le => ?_⟩
  have c := c₀ H o le
  exact hc p n _ H _ X ρ (fun γ i => wW d ((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j) i) S' γ₁ γ₂ o (by omega)
    (fun g hg => e₀ g (le hg)) c m m' (by rw [f₁]; exact lo) (by rw [f₂]; exact hi)

end TensorBlockClusters
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink TensorProductLifting PadicHodge

noncomputable section
namespace DeRhamReciprocity.F.PotentiallyCrystallineWeights
namespace PotCrystallineDescent

theorem fd_of_le {K L : Fld} (h : K ≤ L) (fL : FiniteDimensional ℚ L) : FiniteDimensional ℚ K :=
  Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).injective

theorem potentiallyCrystallineDescent_aux {p n : ℕ} [Fact p.Prime] (K L : Fld) (μ : LocalLiftingRing.HodgeTateWeightFamily p) (r : Rep n (Ol p)) (hKL : K ≤ L)
    (fL : FiniteDimensional ℚ L) (hr : IsRep (Gal K) r) (h : IsPotCrystallineWithWeights L μ r) : IsPotCrystallineWithWeights K μ r := by
  have fK : FiniteDimensional ℚ K := fd_of_le hKL fL
  intro P hP hp
  obtain ⟨pc, dr⟩ := h P hP hp
  refine ⟨?_, ?_⟩
  · obtain ⟨k', h1, h2, h3⟩ := pc
    exact ⟨k', hKL.trans h1, h2, h3⟩
  · refine dR_of_forall_deR_hasHT ⟨fK, hP, hp⟩ fun j hj => ?_
    have d := dr.2 j hj
    have le : localGaloisComap j L P ≤ localGaloisComap j K P := Subgroup.comap_mono (loc_mono hKL)
    have rB : IsRepL (localGaloisComap j K P) (localPullbackRep j r) := ((trans p).rep n P j K r hj fK).1
      ⟨fun a ha b hb => hr.1 a ha.2 b hb.2, hr.2.mono fun g hg => hg.2⟩
    have ds := (local_admissibility_laws p).desc n _ _ _ le rB
    have ht := (local_properties_restrict_iso (local_admissibility_laws p) (isOpen_localGaloisSubgroup hj L) le (ρ := localPullbackRep j r) (ρ' := localPullbackRep j r) (X := 1)
      (by simp)).2.2.2.1 (ds.2 ((local_admissibility_laws p).hodgeTateOfDeRham _ _ _ d.1))
    exact ⟨ds.1 d.1, (ht.2 1 _).2 d.2⟩

end PotCrystallineDescent

end DeRhamReciprocity.F.PotentiallyCrystallineWeights
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink TensorProductLifting PadicHodge

noncomputable section
namespace DeRhamReciprocity.F.PotentiallyCrystallineWeights
namespace CyclotomicPowerCharacter
variable {p : ℕ} [Fact p.Prime]

def thK (p : ℕ) [Fact p.Prime] (k : ℕ) (g : G) : (Ol p)ˣ := WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g ^ (-(k : ℤ))

theorem coe_cyclotomicInvPow (k : ℕ) (g : G) : ((thK p k g : Ol p) : Ql p) = eps p g ^ (-(k : ℤ)) := by
  rw [thK, ← WeilDeligneTheory.A.coe_integralUnit_inclusion, map_zpow, Units.val_zpow_eq_zpow_val, WeilDeligneTheory.A.coe_integralUnit_inclusion, WeilDeligneTheory.A.coe_integralCyclotomicCharacter]

theorem entry (θ : G → (Ol p)ˣ) (g : G) : (gen (PolarisedDeformation.c1 θ) g).val 0 0 = ((θ g : Ol p) : Ql p) := by
  simp [AutomorphyLiftingStatement.gen, PolarisedDeformation.c1, TensorProductLifting.dg]

theorem isRep_cyclotomicInvPow (H : Subgroup G) (k : ℕ) : IsRep H (PolarisedDeformation.c1 (thK p k)) :=
  WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 (WeilDeligneTheory.A.isWeilCharacter_zpow WeilDeligneTheory.A.isWeilCharacter_integralCyclotomicCharacter _)

theorem pull_tw (k : ℕ) (j : Qb →+* Ql p) (g : Γ p) :
    (localPullbackRep j (PolarisedDeformation.c1 (thK p k)) g).val = ((epsL g ^ (-(k : ℤ)) : (Qp p)ˣ) : Qp p) • (1 : LRep p 1) g := by
  ext x y
  rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
  simp [WeilDeligneTheory.A.pullback_rankOne_val, WeilDeligneTheory.A.coe_integralUnit_inclusion, thK, WeilDeligneTheory.A.coe_integralCyclotomicCharacter, (trans p).eps]

theorem loc_crys (k : ℕ) (M : Fld) [FiniteDimensional ℚ M] {P : Ideal Zb} {j : Qb →+* Ql p} (hj : Ind j P) :
    Crys (localGaloisComap j M P) (localPullbackRep j (PolarisedDeformation.c1 (thK p k))) ∧ DeR (localGaloisComap j M P) (localPullbackRep j (PolarisedDeformation.c1 (thK p k))) ∧
      HasHT (localGaloisComap j M P) (localPullbackRep j (PolarisedDeformation.c1 (thK p k))) 1 {(k : ℤ)} := by
  have o := isOpen_localGaloisSubgroup hj M
  have tr := (local_admissibility_laws p).triv 1 _ o
  have tw := (local_admissibility_laws p).twist 1 (localGaloisComap j M P) 1 (localPullbackRep j (PolarisedDeformation.c1 (thK p k))) (-(k : ℤ)) fun g _ => pull_tw k j g
  have ht := hasHT_of_epsL_zpow_twist (local_admissibility_laws p) (-(k : ℤ)) (fun g _ => pull_tw k j g) (tr.2 1)
  refine ⟨tw.1 tr.1, tw.2.2.1 ((local_admissibility_laws p).cris_dR _ _ _ tr.1), ?_⟩
  simpa using ht

theorem crystalline_cyclotomicInvPow (k : ℕ) (M : Fld) (fd : FiniteDimensional ℚ M) {P : Ideal Zb} (hP : P.IsMaximal)
    (hp : (p : Zb) ∈ P) : PadicHodge.cris 1 p M P (PolarisedDeformation.c1 (thK p k)) :=
  cris_mk ⟨fd, hP, hp⟩ fun _ hj => (loc_crys k M hj).1

theorem dR_c1_thK (k : ℕ) (M : Fld) (fd : FiniteDimensional ℚ M) {P : Ideal Zb} (hP : P.IsMaximal)
    (hp : (p : Zb) ∈ P) : PadicHodge.deRhamWithHodgeTateWeights 1 p M P (PolarisedDeformation.c1 (thK p k)) fun _ => {(k : ℤ)} :=
  dR_of_forall_deR_hasHT ⟨fd, hP, hp⟩ fun _ hj => (loc_crys k M hj).2

theorem isPotCrystallineWithWeights_thK (k : ℕ) (M : Fld) (fd : FiniteDimensional ℚ M) :
    IsPotCrystallineWithWeights M (fun _ => {(k : ℤ)}) (PolarisedDeformation.c1 (thK p k)) := fun _ hP hp =>
  ⟨⟨M, le_rfl, fd, crystalline_cyclotomicInvPow k M fd hP hp⟩, dR_c1_thK k M fd hP hp⟩

end CyclotomicPowerCharacter
end DeRhamReciprocity.F.PotentiallyCrystallineWeights
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.PotentiallyCrystallineWeights
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace CyclotomicPowerPolarisation
open CyclotomicPowerCharacter
variable {p : ℕ} [Fact p.Prime]

theorem complexConj_mul_self₃ {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  exact AlgEquiv.ext fun z => φ.injective (by rw [AlgEquiv.mul_apply, hφ, hφ, Complex.conj_conj]; rfl)

theorem cyclotomicUnit_conj_involution {c : G} (hc : c * c = 1) (g : G) : WeilDeligneTheory.A.integralCyclotomicCharacter₂ p (c * g * c) = WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g := by
  rw [map_mul, map_mul, mul_comm (WeilDeligneTheory.A.integralCyclotomicCharacter₂ p c), mul_assoc, ← map_mul, hc, map_one, mul_one]

theorem cyclotomicUnit_conj (s g : G) : WeilDeligneTheory.A.integralCyclotomicCharacter₂ p (s * g * s⁻¹) = WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g := by
  simp only [map_mul, map_inv]; rw [mul_comm, inv_mul_cancel_left]

theorem pair (m : ℤ) (g : G) : eps p g ^ (m + m) * (eps p g ^ (-m) * eps p g ^ (-m)) = 1 := by
  rw [← zpow_add₀ (AutomorphyLiftingStatement.eps_ne g), ← zpow_add₀ (AutomorphyLiftingStatement.eps_ne g)]
  convert zpow_zero (eps p g) using 2; ring

theorem cyclotomicInvPow_conj (k : ℕ) (s g : G) : thK p k (s * g * s⁻¹) = thK p k g := by
  simp only [thK, cyclotomicUnit_conj]

theorem cyclotomicInvPow_conj_involution (k : ℕ) {c : G} (hc : c * c = 1) (g : G) : thK p k (c * g * c) = thK p k g := by
  simp only [thK, cyclotomicUnit_conj_involution hc]

theorem cyclotomic_pow_mul_cyclotomicInvPow_conj (K : Fld) (k : ℕ) : ∀ s ∈ Gal (kp K), s ∉ Gal K → ∀ g ∈ Gal K,
    eps p g ^ (2 * (k : ℤ)) * (((thK p k g : Ol p) : Ql p) * ((thK p k (s * g * s⁻¹) : Ol p) : Ql p)) = 1 := by
  intro s _ _ g _
  rw [cyclotomicInvPow_conj, coe_cyclotomicInvPow, two_mul]
  exact pair _ g

theorem polarised_cyclotomicInvPow (M : Fld) (k : ℕ) : IsSymmetricallyPolarised M ((k + k : ℕ) : ℤ) (PolarisedDeformation.c1 (thK p k)) := by
  intro c hc
  refine ⟨1, Matrix.isSymm_one, by simp, fun g _ => ?_⟩
  ext x y
  rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
  have e1 := entry (thK p k) g
  have e2 := entry (thK p k) (c * g * c)
  rw [cyclotomicInvPow_conj_involution k (complexConj_mul_self₃ hc)] at e2
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_one,
    e1, e2, coe_cyclotomicInvPow, smul_eq_mul, if_true, mul_one]
  have := pair (p := p) (k : ℤ) g
  convert this using 2
  push_cast
  ring_nf

end CyclotomicPowerPolarisation
end DeRhamReciprocity.F.PotentiallyCrystallineWeights
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.PotentiallyCrystallineWeights
open DeRhamReciprocity.F

theorem evenCyclotomicPowers_holds (hPu : DeRhamReciprocity.F.AlgebraicCharacterPure) (hA : AutomorphyLifting.E.At) (hC : PolarisedDeformation.K.Ch) : EvenCyclotomicPowers := by
  intro p _ ι M _ d hFd hd
  obtain ⟨k, rfl⟩ := hd
  have fd : FiniteDimensional ℚ M := inferInstance
  obtain ⟨χ, hcsd, hatt, hinf, hloc, -⟩ := hC p M ι (k : ℤ) (CyclotomicPowerCharacter.thK p k) (fun _ => (k : ℤ)) hFd
    (CyclotomicPowerCharacter.isRep_cyclotomicInvPow _ k) (CyclotomicPowerPolarisation.cyclotomic_pow_mul_cyclotomicInvPow_conj M k) fun P hP hp => CyclotomicPowerCharacter.dR_c1_thK k M fd hP hp
  have aut : DeRhamReciprocity.Aut M ι ((k + k : ℕ) : ℤ) (fun _ => {(k : ℤ)}) (PolarisedDeformation.c1 (CyclotomicPowerCharacter.thK p k)) χ :=
    { conjSelfDual₂ := hcsd
      att := ((hA p 1 M ι χ ((k + k : ℕ) : ℤ) (PolarisedDeformation.c1 (CyclotomicPowerCharacter.thK p k))).1 (k : ℤ)
        (by push_cast; ring)).2 hatt
      reg := fun _ => ⟨Multiset.nodup_singleton _, rfl⟩
      inf := fun j => by
        rw [hinf j, Multiset.map_singleton]
        congr 1
        push_cast
        ring }
  refine ⟨fun _ => (k : ℤ), CyclotomicPowerCharacter.thK p k, χ, aut, CyclotomicPowerPolarisation.polarised_cyclotomicInvPow M k, fun P hP hp => ?_,
    fun P hP hp => ?_, CyclotomicPowerCharacter.isPotCrystallineWithWeights_thK k M fd⟩
  · exact ((hloc P hP).2 hp).2 (CyclotomicPowerCharacter.crystalline_cyclotomicInvPow k M fd hP hp)
  · exact (hPu p ι M ((k + k : ℕ) : ℤ) (fun _ => (k : ℤ)) (CyclotomicPowerCharacter.thK p k) hFd).1 χ aut P hP hp

theorem potentiallyCrystallineDescent_holds : PotentiallyCrystallineDescent := fun _ _ _ K L μ r hKL fL hr h => PotCrystallineDescent.potentiallyCrystallineDescent_aux K L μ r hKL fL hr h

end DeRhamReciprocity.F.PotentiallyCrystallineWeights

end
end
