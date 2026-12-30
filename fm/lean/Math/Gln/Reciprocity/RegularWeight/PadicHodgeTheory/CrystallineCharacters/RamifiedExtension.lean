import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeRhamRestriction
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.CharacterLimits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LocalStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DworkArgument
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.BlockCompoundMatrix
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.SortedMultisets
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.NoCompanionPoint
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.KernelsAndMinors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
section

open PadicHodge Polynomial

namespace PeriodModule
namespace UniformizerRootExpansion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mem_poly (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (α : Qp p) {x : Qp p}
    (hx : x ∈ K ⊔ IntermediateField.adjoin ℚ_[p] {α}) : ∃ q : K[X], aeval α q = x := by
  have hs := IntermediateField.sup_toSubalgebra_of_left K (IntermediateField.adjoin ℚ_[p] {α})
  have hx' : x ∈ (K ⊔ IntermediateField.adjoin ℚ_[p] {α}).toSubalgebra := hx
  rw [hs] at hx'
  let S : Subalgebra ℚ_[p] (Qp p) := (Algebra.adjoin K {α}).restrictScalars ℚ_[p]
  have h1 : K.toSubalgebra ≤ S := fun y hy => by
    change y ∈ Algebra.adjoin K {α}
    have : y = algebraMap K (Qp p) ⟨y, hy⟩ := rfl
    rw [this]; exact Subalgebra.algebraMap_mem _ _
  have hαS : α ∈ S := by
    change α ∈ Algebra.adjoin K {α}
    exact Algebra.subset_adjoin (Set.mem_singleton α)
  have h2 : (IntermediateField.adjoin ℚ_[p] {α}).toSubalgebra ≤ S := by
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic α)]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.2 hαS)
  have hS : x ∈ Algebra.adjoin K {α} := sup_le h1 h2 hx'
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hS
  obtain ⟨q, hq⟩ := hS
  exact ⟨q, hq⟩

theorem mem_sum (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] {ϖ α : Qp p} (hϖ : ϖ ∈ K) {b : ℕ} (hb : 0 < b)
    (hα : α ^ b = ϖ) {x : Qp p} (hx : x ∈ K ⊔ IntermediateField.adjoin ℚ_[p] {α}) :
    ∃ c : Fin b → Qp p, (∀ i, c i ∈ K) ∧ x = ∑ i : Fin b, c i * α ^ (i : ℕ) := by
  obtain ⟨q, rfl⟩ := mem_poly K α hx
  set m : K[X] := X ^ b - C (⟨ϖ, hϖ⟩ : K) with hm
  have mon : m.Monic := monic_X_pow_sub_C _ hb.ne'
  have hmα : aeval α m = 0 := by simp [hm, hα]
  have hr : aeval α q = aeval α (q %ₘ m) := by
    conv_lhs => rw [← modByMonic_add_div q m]
    rw [map_add, map_mul, hmα, zero_mul, add_zero]
  have hdeg : (q %ₘ m).natDegree < b := by
    have := natDegree_modByMonic_lt q mon (by
      intro h1; rw [hm] at h1
      have := congrArg natDegree h1
      rw [natDegree_X_pow_sub_C, natDegree_one] at this; omega)
    rwa [hm, natDegree_X_pow_sub_C] at this
  refine ⟨fun i => algebraMap K (Qp p) ((q %ₘ m).coeff i), fun i => (((q %ₘ m).coeff i) : K).2, ?_⟩
  rw [hr, aeval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range (fun i => (q %ₘ m).coeff i • α ^ i)]
  simp [Algebra.smul_def]

end
end UniformizerRootExpansion
end PeriodModule
end
section

open PadicHodge

namespace PeriodModule
namespace UniformizerRootResidueDegree
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {K : PadicCoeffField p} {ϖ α : Qp p} (h0 : ϖ ≠ 0) (h1 : ‖ϖ‖ < 1)
  (hd : ∀ x ∈ K, ‖x‖ < 1 → ∃ y ∈ K, ‖y‖ ≤ 1 ∧ x = ϖ * y) {b : ℕ} (hα : α ^ b = ϖ)
include h0 h1 hd hα

theorem nb {c : Qp p} (hc : c ∈ K) (hc0 : c ≠ 0) (i : ℕ) : ∃ k : ℤ, ‖c * α ^ i‖ ^ b = ‖ϖ‖ ^ (k * b + i) := by
  obtain ⟨k, hk⟩ := UniformizerPowerApproximation.exists_norm_eq_uniformiser_zpow h0 h1 hd hc hc0
  have hn : (0 : ℝ) < ‖ϖ‖ := norm_pos_iff.2 h0
  refine ⟨k, ?_⟩
  rw [norm_mul, norm_pow, mul_pow, hk, ← pow_mul, mul_comm i b, pow_mul, ← norm_pow, hα,
    zpow_add₀ hn.ne', zpow_mul, zpow_natCast, zpow_natCast]

theorem ne_one {c : Qp p} (hc : c ∈ K) {i : ℕ} (hi : 0 < i) (hib : i < b) : ‖c * α ^ i‖ ≠ 1 := by
  intro he
  have hc0 : c ≠ 0 := by rintro rfl; simp at he
  obtain ⟨k, hk⟩ := nb h0 h1 hd hα hc hc0 i
  have hn : (0 : ℝ) < ‖ϖ‖ := norm_pos_iff.2 h0
  rw [he, one_pow, ← zpow_zero ‖ϖ‖] at hk
  have := zpow_right_injective₀ hn h1.ne hk
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · nlinarith
  · subst hk0; omega
  · nlinarith

theorem dist {c : Fin b → Qp p} (hc : ∀ i, c i ∈ K) (i j : Fin b) (hij : i ≠ j)
    (hv : c i * α ^ (i : ℕ) ≠ 0) : ‖c i * α ^ (i : ℕ)‖ ≠ ‖c j * α ^ (j : ℕ)‖ := by
  intro he
  have hn : (0 : ℝ) < ‖ϖ‖ := norm_pos_iff.2 h0
  by_cases hj : c j = 0
  · rw [hj, zero_mul, norm_zero] at he; exact hv (norm_eq_zero.1 he)
  have hi : c i ≠ 0 := fun h => hv (by rw [h, zero_mul])
  obtain ⟨k, hk⟩ := nb h0 h1 hd hα (hc i) hi i
  obtain ⟨k', hk'⟩ := nb h0 h1 hd hα (hc j) hj j
  rw [he, hk'] at hk
  have := zpow_right_injective₀ hn h1.ne hk
  have hi' := i.2
  have hj' := j.2
  have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  rcases lt_trichotomy k' k with hk0 | hk0 | hk0
  · nlinarith
  · subst hk0; omega
  · nlinarith

end

theorem residueDegree_adjoin_root {H H' : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f : ℕ} (hf : RDx H f) {ϖ α : Qp p}
    (hϖ : ϖ ∈ IntermediateField.fixedField H) (h0 : ϖ ≠ 0) (h1 : ‖ϖ‖ < 1)
    (hd : ∀ x ∈ IntermediateField.fixedField H, ‖x‖ < 1 → ∃ y ∈ IntermediateField.fixedField H, ‖y‖ ≤ 1 ∧ x = ϖ * y)
    {b : ℕ} (hb : 0 < b) (hα : α ^ b = ϖ) (hle : H' ≤ H)
    (hfix : ∀ x : Qp p, (∀ g ∈ H', g x = x) → x ∈ IntermediateField.fixedField H ⊔ IntermediateField.adjoin ℚ_[p] {α}) :
    RDx H' f := by
  have := PadicHodge.fin_fixed H hH
  refine ⟨⟨hf.1.1, fun x hx hx1 => ?_⟩, fun f' h' => hf.2 f' ⟨h'.1, fun x hx hx1 => h'.2 x (fun g hg => hx g (hle hg)) hx1⟩⟩
  obtain ⟨c, hc, rfl⟩ := UniformizerRootExpansion.mem_sum _ hϖ hb hα (hfix x hx)
  have hle' := UniformizerPowerApproximation.le_sum Finset.univ (fun i : Fin b => c i * α ^ (i : ℕ))
    (fun i _ j _ hij hv => dist h0 h1 hd hα hc i j hij hv)
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  set x := ∑ i : Fin (b' + 1), c i * α ^ (i : ℕ) with hx_def
  have hsplit : x = c 0 + ∑ i : Fin b', c i.succ * α ^ ((i : ℕ) + 1) := by
    rw [hx_def, Fin.sum_univ_succ]; simp
  have hc0 : ‖c 0‖ ≤ 1 := by
    have := hle' 0 (Finset.mem_univ _); simp only [Fin.val_zero, pow_zero, mul_one] at this
    exact this.trans hx1
  have hR : ‖∑ i : Fin b', c i.succ * α ^ ((i : ℕ) + 1)‖ < 1 := by
    rcases (Finset.univ : Finset (Fin b')).eq_empty_or_nonempty with he | hne
    · rw [he, Finset.sum_empty, norm_zero]; exact one_pos
    obtain ⟨j, -, hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
      (fun i : Fin b' => c i.succ * α ^ ((i : ℕ) + 1))
    refine hj.trans_lt (lt_of_le_of_ne ?_ (ne_one h0 h1 hd hα (hc j.succ) (Nat.succ_pos _) (by omega)))
    have := hle' j.succ (Finset.mem_univ _)
    simp only [Fin.val_succ] at this
    exact this.trans hx1
  have hcx : ‖x - c 0‖ < 1 := by rw [hsplit, add_sub_cancel_left]; exact hR
  have hfc : ‖c 0 ^ p ^ f - c 0‖ < 1 :=
    hf.1.2 (c 0) (fun g hg => (IntermediateField.mem_fixedField_iff _ _).1 (hc 0) g hg) hc0
  have hpw := UniformizerPowerApproximation.pow_near hx1 hc0 hcx (p ^ f)
  have e : x ^ p ^ f - x = (x ^ p ^ f - c 0 ^ p ^ f) + (c 0 ^ p ^ f - c 0) + (c 0 - x) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt
    (max_lt hpw hfc)) ?_)
  rw [norm_sub_rev]; exact hcx

end
end UniformizerRootResidueDegree
end PeriodModule
end
section

open PadicHodge

namespace PeriodModule
namespace TotallyRamifiedExtension
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ramExt {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f : ℕ} (hf : RDx H f) {b : ℕ} (hb : 0 < b) :
    ∃ H' : Subgroup (Γ p), H' ≤ H ∧ IsOpen (H' : Set (Γ p)) ∧ RDx H' f ∧
      Module.finrank ℚ_[p] (IntermediateField.fixedField H') =
        b * Module.finrank ℚ_[p] (IntermediateField.fixedField H) := by
  set K := IntermediateField.fixedField H with hK_def
  have := PadicHodge.fin_fixed H hH
  obtain ⟨ϖ, hϖ, h0, h1, hd⟩ := UniformizerPowerApproximation.unifQ K
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq ϖ hb
  set L := IntermediateField.adjoin ℚ_[p] {α}
  have : FiniteDimensional ℚ_[p] L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)
  set K' := K ⊔ L with hK'
  have : IsGalois ℚ_[p] (Qp p) := IsAlgClosure.isGalois _ _
  have hK : K.fixingSubgroup = H := FrobeniusSlopePoint.fix_eq hH
  have hfix' : IntermediateField.fixedField K'.fixingSubgroup = K' :=
    InfiniteGalois.fixedField_fixingSubgroup K'
  have hle : K'.fixingSubgroup ≤ H := fun g hg => by
    rw [← hK]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (le_sup_left (a := K) hx)
  have hsub : ∀ x : Qp p, (∀ g ∈ K'.fixingSubgroup, g x = x) → x ∈ K' := fun x hx => by
    rw [← hfix']; exact (IntermediateField.mem_fixedField_iff _ _).2 hx
  refine ⟨K'.fixingSubgroup, hle, K'.fixingSubgroup_isOpen, UniformizerRootResidueDegree.residueDegree_adjoin_root hH hf hϖ h0 h1 hd hb hα hle hsub, ?_⟩
  rw [hfix']
  have hαK : α ∈ K' := le_sup_right (a := K) (IntermediateField.mem_adjoin_simple_self ℚ_[p] α)
  have hα0 : α ≠ 0 := fun h => h0 (by rw [← hα, h, zero_pow hb.ne'])
  let Φ : (Fin b → K) →ₗ[ℚ_[p]] K' :=
    { toFun := fun c => ⟨∑ i, (c i : Qp p) * α ^ (i : ℕ), K'.sum_mem fun i _ =>
        K'.mul_mem (le_sup_left (a := K) (c i).2) (pow_mem hαK _)⟩
      map_add' := fun c c' => Subtype.ext (by simp [add_mul, Finset.sum_add_distrib])
      map_smul' := fun r c => Subtype.ext (by
        simp only [Pi.smul_apply, IntermediateField.coe_smul, RingHom.id_apply, Finset.smul_sum, smul_mul_assoc]) }
  have inj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun c hc => funext fun i => ?_
    have hc' : ∑ i, (c i : Qp p) * α ^ (i : ℕ) = 0 := congrArg Subtype.val hc
    have := UniformizerPowerApproximation.le_sum Finset.univ (fun i : Fin b => (c i : Qp p) * α ^ (i : ℕ))
      (fun i _ j _ hij hv => UniformizerRootResidueDegree.dist h0 h1 hd hα (fun i => (c i).2) i j hij hv) i (Finset.mem_univ _)
    rw [hc', norm_zero] at this
    have h2 : (c i : Qp p) * α ^ (i : ℕ) = 0 := norm_eq_zero.1 (le_antisymm this (norm_nonneg _))
    exact Subtype.ext (by simpa [hα0] using h2)
  have surj : Function.Surjective Φ := fun y => by
    obtain ⟨c, hc, e⟩ := UniformizerRootExpansion.mem_sum K hϖ hb hα y.2
    exact ⟨fun i => ⟨c i, hc i⟩, Subtype.ext e.symm⟩
  rw [← (LinearEquiv.ofBijective Φ ⟨inj, surj⟩).finrank_eq, Module.finrank_pi_fintype]
  simp

end
end TotallyRamifiedExtension
end PeriodModule
end
section

open scoped Matrix Classical Topology
open PadicHodge Polynomial Filter

namespace PeriodModule
namespace LimitUntwisting
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eps_alg (g : Γ p) (c : ℤ) : ((epsL g ^ c : (Qp p)ˣ) : Qp p) =
    algebraMap ℤ_[p] (Qp p) ((cyclotomicCharacter (Qp p) p g.toRingEquiv ^ c : ℤ_[p]ˣ) : ℤ_[p]) := by
  rw [epsL, ← map_zpow]; rfl

theorem twist_inv_val {n : ℕ} (c : ℤ) (ρ : LRep p n) (g : Γ p) :
    ((twL c ρ g)⁻¹).val = ((epsL g ^ (-c) : (Qp p)ˣ) : Qp p) • ((ρ g)⁻¹).val := by
  rw [twL, mul_inv_rev, Units.val_mul, ← map_inv, Units.coe_map, zpow_neg, Algebra.smul_def]
  exact (Algebra.commutes _ _).symm

theorem rep_tw {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} (c : ℤ) (h : IsRepL H ρ) : IsRepL H (twL c ρ) :=
  W.rep_twist (fun g _ => tateTwist_val c ρ g) h

theorem eps_mem (E : PadicCoeffField p) (g : Γ p) (c : ℤ) : ((epsL g ^ c : (Qp p)ˣ) : Qp p) ∈ E := by
  rw [eps_alg, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
  exact IntermediateField.algebraMap_mem E _

theorem refPt_tw (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (hL : EichlerShimuraIwahori.Laws p) {H : Subgroup (Γ p)} {f N : ℕ} {W : Γ p → Fin N → ℤ}
    {α : Fin N → Qp p} {r : LRep p N} (c : ℤ) (d : Qp p) (hd : d ≠ 0) (χ : LRep p 1)
    (hχ : ∀ g ∈ H, (χ g).val 0 0 = ((epsL g ^ c : (Qp p)ˣ) : Qp p))
    (hFχ : EichlerShimuraIwahori.HasFrobeniusMatrix H χ f (Matrix.scalar (Fin 1) d)) (h : Classicality.IsRefinedCrystallinePoint H f W α r) :
    Classicality.IsRefinedCrystallinePoint H f (fun δ l => W δ l - c) (fun l => d * α l) (twL c r) := by
  obtain ⟨⟨hrep, hb, E, hE, hin⟩, hcr, hw, hinj, A, hA, hcp⟩ := h
  refine ⟨⟨rep_tw c hrep, fun g hg s t => ⟨?_, ?_⟩, E, hE, fun g hg s t => ?_⟩, ?_, fun δ => ⟨?_, ?_⟩, ?_,
    d • A, ?_, ?_⟩
  · rw [tateTwist_val, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_eps, one_mul]; exact (hb g hg s t).1
  · rw [twist_inv_val, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_eps, one_mul]; exact (hb g hg s t).2
  · rw [tateTwist_val, Matrix.smul_apply, smul_eq_mul]; exact E.mul_mem (eps_mem E g c) (hin g hg s t)
  · exact ((PadicHodge.local_admissibility_laws p).twist N H r (twL c r) c (fun g _ => tateTwist_val c r g)).1 hcr
  · exact fun a b hab => sub_lt_sub_right ((hw δ).1 hab) c
  · exact hD.twist N ⊤ r (twL c r) c δ (W δ) isOpen_univ (fun g _ => tateTwist_val c r g) (hw δ).2
  · intro a b e; exact hinj (mul_left_cancel₀ hd e)
  · exact hL.tw N H r (twL c r) χ f A d (fun g hg => by rw [hχ g hg, tateTwist_val]) hA hFχ
  · exact DeRhamReciprocity.CharpolyScalingSeparable.charpoly_smul_eq A α d hd hcp

theorem cyc_pow (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (hF : CyclotomicCharacterFrobenius.CyclotomicCrystallineFrobenius p) (E : PadicCoeffField p) {H : Subgroup (Γ p)}
    (hH : IsOpen (H : Set (Γ p))) (f : ℕ) (c : ℤ) :
    EichlerShimuraIwahori.HasFrobeniusMatrix H (chL (DiagonalSubsetCharacters.integralCyclotomicCharacter E ^ c)) f (Matrix.scalar (Fin 1) ((((p : Qp p) ^ f)⁻¹) ^ c)) ∧
    ∀ g, (chL (DiagonalSubsetCharacters.integralCyclotomicCharacter E ^ c) g).val 0 0 = ((epsL g ^ c : (Qp p)ˣ) : Qp p) := by
  refine ⟨(UnitValueMap.isCrystallineCharacter_zpow hH (CyclotomicCharacterFrobenius.cyc_chr hD E H f hH (hF H f)) c).2.1, fun g => ?_⟩
  rw [CharacterGroupOperations.charRep_val, Matrix.diagonal_apply_eq, eps_alg]
  simp only [DiagonalSubsetCharacters.integralCyclotomicCharacter, chU, Pi.pow_apply]
  rw [← map_zpow, Units.coe_map]; rfl

theorem card_lt {N i : ℕ} (h : i ≤ N) : (Finset.univ.filter fun l : Fin N => l.val < i).card = i := by
  have : (Finset.univ.filter fun l : Fin N => l.val < i).map Fin.valEmbedding = Finset.range i := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      Fin.valEmbedding_apply]
    constructor
    · rintro ⟨l, hl, rfl⟩; exact hl
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← Finset.card_map, this, Finset.card_range]

theorem prod_scale {N i : ℕ} (h : i ≤ N) (d : Qp p) (α : Fin N → Qp p) :
    (∏ l : Fin N, if l.val < i then d * α l else 1) = d ^ i * ∏ l : Fin N, if l.val < i then α l else 1 := by
  rw [Finset.prod_ite, Finset.prod_ite, Finset.prod_mul_distrib, Finset.prod_const, card_lt h]; ring

theorem limPts_shift_weights_of_smul (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (hL : EichlerShimuraIwahori.Laws p) {H : Subgroup (Γ p)} {f : ℕ} {T : Finset (Γ p)}
    {π : Γ p → Qp p} {m M N : ℕ} (hmN : m ≤ N) {X Y : Γ p → Matrix (Fin N) (Fin N) (Qp p)}
    {w s : Γ p → Fin N → ℤ} {A : ℕ → Qp p} (c : ℤ) (d : Qp p) (hd : d ≠ 0) (χ : LRep p 1)
    (hχ : ∀ g ∈ H, (χ g).val 0 0 = ((epsL g ^ c : (Qp p)ˣ) : Qp p))
    (hFχ : EichlerShimuraIwahori.HasFrobeniusMatrix H χ f (Matrix.scalar (Fin 1) d))
    (hY : ∀ g ∈ H, X g = ((epsL g ^ c : (Qp p)ˣ) : Qp p) • Y g)
    (h : Classicality.LimPts H f T π m M Y w s A) :
    Classicality.LimPts H f T π m M X (fun δ l => w δ l - c) s (fun i => d ^ i * A i) := by
  obtain ⟨r, k, α, hk, hR, hc, hA⟩ := h
  refine ⟨fun n => twL c (r n), k, fun n l => d * α n l, hk, fun n => ?_, ?_, fun i hi => ?_⟩
  · have := refPt_tw hD hL c d hd χ hχ hFχ (hR n)
    convert this using 1
    funext δ l; ring
  · intro ε hε
    filter_upwards [hc ε hε] with n hn g hg a b
    have e : (twL c (r n) g).val a b - X g a b =
        ((epsL g ^ c : (Qp p)ˣ) : Qp p) * ((r n g).val a b - Y g a b) := by
      rw [tateTwist_val, hY g hg]; simp only [Matrix.smul_apply, smul_eq_mul]; ring
    rw [e, norm_mul, norm_eps, one_mul]; exact hn g hg a b
  · simp_rw [prod_scale (hi.trans hmN), mul_div_assoc]
    exact (hA i hi).const_mul _

end
end LimitUntwisting
end PeriodModule
end
section

open scoped Matrix Classical Topology
open PadicHodge Polynomial Filter

namespace PeriodModule
namespace CrystallinePartialProducts
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cyclotomicTwist_map_val {E : PadicCoeffField p} {ι : Type} (c : ℤ) (V : Γ p → Matrix ι ι (OE E)) (g : Γ p) :
    (cyclotomicTwist₂ c V g).map (OE E).val = ((epsL g ^ c : (Qp p)ˣ) : Qp p) • (V g).map (OE E).val := by
  ext a b
  simp only [cyclotomicTwist₂, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, LimitUntwisting.eps_alg]
  congr 1

theorem lim_congrA {H : Subgroup (Γ p)} {f : ℕ} {T : Finset (Γ p)} {π : Γ p → Qp p} {m M N : ℕ}
    {X : Γ p → Matrix (Fin N) (Fin N) (Qp p)} {w s : Γ p → Fin N → ℤ} {A A' : ℕ → Qp p}
    (h : Classicality.LimPts H f T π m M X w s A) (e : ∀ i ≤ m, A i = A' i) : Classicality.LimPts H f T π m M X w s A' := by
  obtain ⟨r, k, α, hk, hR, hc, hA⟩ := h
  exact ⟨r, k, α, hk, hR, hc, fun i hi => e i hi ▸ hA i hi⟩

theorem crystallineChar_initial_prod {E : PadicCoeffField p} {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f m : ℕ}
    {χ : Fin m → Γ p → (OE E)ˣ} {α : Fin m → Qp p} {wt : Γ p → Fin m → ℤ}
    (hχ : ∀ l, Classicality.IsCrystallineCharacter H f (χ l) (α l) fun δ => wt δ l) (i : ℕ) :
    Classicality.IsCrystallineCharacter H f (∏ l ∈ Finset.univ.filter (fun l : Fin m => l.val < i), χ l)
      (∏ l : Fin m, if l.val < i then α l else 1) (fun δ => partialWeightSum (wt δ) i) := by
  refine ⟨?_, ?_⟩
  · have := UnitValueMap.isContinuousRep_char_prod hH (Finset.univ.filter (fun l : Fin m => l.val < i)) (ψ := χ) (fun _ => 1)
      (fun l => (hχ l).1)
    simpa only [zpow_one] using this
  · have := CharacterGroupOperations.isCrystallineCharacter_prod H f hH χ α (fun l δ => wt δ l) (fun l => (hχ l).2)
      (Finset.univ.filter (fun l : Fin m => l.val < i))
    have e1 : (∏ l ∈ Finset.univ.filter (fun l : Fin m => l.val < i), α l) =
        ∏ l : Fin m, if l.val < i then α l else 1 := Finset.prod_filter _ _
    have e2 : (∑ l ∈ Finset.univ.filter (fun l : Fin m => l.val < i), fun δ => wt δ l) =
        fun δ => partialWeightSum (wt δ) i := by
      funext δ; rw [Finset.sum_apply, Finset.sum_filter]; rfl
    rw [e1, e2] at this
    exact this

theorem g_ex {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {m : ℕ} (a b : Γ p → Fin m → ℤ)
    (ha : ∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → a δ = a δ') (hb : ∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → b δ = b δ') :
    ∃ g : ℕ, ∀ δ i, i ≤ m → partialWeightSum (a δ) i - partialWeightSum (b δ) i ≤ g := by
  obtain ⟨g, hg⟩ := EmbeddingClassBound.bound hH (fun δ => ∑ i ∈ Finset.range (m + 1), |partialWeightSum (a δ) i - partialWeightSum (b δ) i|)
    (fun δ δ' h => by simp only [ha δ δ' h, hb δ δ' h])
  refine ⟨g, fun δ i hi => ?_⟩
  refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |partialWeightSum (a δ) i - partialWeightSum (b δ) i|)
    (fun j _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).trans (hg δ))

end
end CrystallinePartialProducts
end PeriodModule
end
