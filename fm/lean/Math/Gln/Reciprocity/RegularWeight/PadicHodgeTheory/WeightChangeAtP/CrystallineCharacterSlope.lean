import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.NormalisedFrobeniusValue
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.HodgeTateOperations
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.ResiduesAndInertia
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.CrystallineCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.CharacterLimits
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.DecompositionGroups
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.ExtensionContainingConjugates
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
section

open PadicHodge
open scoped Classical

noncomputable section
namespace SemistableCompatibility.CrystallineCharacterSlope
variable {p : ℕ} [Fact p.Prime]

theorem slope_T {H' : Subgroup (Γ p)} (hH' : IsOpen (H' : Set (Γ p))) {f : ℕ} (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H' f)
    {ψ : Γ p → (Qp p)ˣ} {b : Qp p} {e : Γ p → ℤ} (hCr : Crys H' (SemistableCompatibility.ch1 ψ))
    (hFm : EichlerShimuraIwahori.HasFrobeniusMatrix H' (SemistableCompatibility.ch1 ψ) f (Matrix.scalar (Fin 1) (b ^ f))) (hDB : ∀ δ, PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 ψ) δ ![e δ])
    (he : ∀ δ, ∀ s ∈ H', e (δ * s) = e δ) {T : Finset (Γ p)} (hT : ∀ δ, ∃! δ', δ' ∈ T ∧ Classicality.SameFixedFieldEmbedding H' δ δ') :
    ‖b ^ f‖ ^ Module.finrank ℚ_[p] (IntermediateField.fixedField H') =
      ‖(p : Qp p)‖ ^ ((f : ℤ) * ∑ δ ∈ T, e δ) := by
  set K := IntermediateField.fixedField H' with hKdef
  have := PadicHodge.fin_fixed H' hH'
  have hK := PeriodModule.FrobeniusSlopePoint.fix_eq hH'
  choose L hL using PeriodModule.FrobeniusSlopePoint.fixedFieldEmbedding_surjective H'
  let a : (K →ₐ[ℚ_[p]] Qp p) → ℤ := fun σ => e (L σ)
  have ha : ∀ γ, a (PeriodModule.FrobeniusSlopePoint.fixedFieldEmbedding H' γ) = e γ := fun γ => by
    have s : Classicality.SameFixedFieldEmbedding H' γ (L (PeriodModule.FrobeniusSlopePoint.fixedFieldEmbedding H' γ)) := (PeriodModule.FrobeniusSlopePoint.sameEmbedding_iff_fixedFieldEmbedding_eq H' _ _).2 (hL _).symm
    have m := (SemistableCompatibility.EmbeddingClassRegroup.sameK_iff_inv_mul_mem hH' _ _).1 s
    have := he γ _ m
    rw [mul_inv_cancel_left] at this
    exact this
  have hc' := hCr
  rw [← hK] at hf hc' hFm
  have key := EichlerShimuraIwahori.slope1T p K (SemistableCompatibility.ch1 ψ) f (b ^ f) a hf hc' hFm fun γ => by
    have hh := ((PhiModuleTheory.T.deRhamBasis_laws p).hb 1 (SemistableCompatibility.ch1 ψ) γ _ (hDB γ)).has hc'.1
    have e1 : a (γ.toAlgHom.comp K.val) = e γ := ha γ
    rw [e1]
    simpa using hh
  rw [key]
  congr 2
  symm
  refine Finset.sum_bij (fun δ _ => PeriodModule.FrobeniusSlopePoint.fixedFieldEmbedding H' δ) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a₁ h₁ a₂ h₂ eq
    exact (hT a₁).unique ⟨h₁, (PeriodModule.FrobeniusSlopePoint.sameEmbedding_iff_fixedFieldEmbedding_eq H' _ _).2 rfl⟩ ⟨h₂, (PeriodModule.FrobeniusSlopePoint.sameEmbedding_iff_fixedFieldEmbedding_eq H' _ _).2 eq⟩
  · intro σ _
    obtain ⟨δ', ⟨hδ', s⟩, -⟩ := hT (L σ)
    exact ⟨δ', hδ', ((PeriodModule.FrobeniusSlopePoint.sameEmbedding_iff_fixedFieldEmbedding_eq H' _ _).1 s).symm.trans (hL σ)⟩
  · intro δ _
    exact (ha δ).symm

end SemistableCompatibility.CrystallineCharacterSlope
end
end
section

open PadicHodge
open scoped Classical

noncomputable section
namespace SemistableCompatibility
namespace NormalisedFrobeniusValue
variable {p : ℕ} [Fact p.Prime]

def conjStabilizerSubgroup (H : Subgroup (Γ p)) (T₀ : Finset (Γ p)) (b : Qp p) : Subgroup (Γ p) where
  carrier := {g | (∀ τ ∈ T₀, τ⁻¹ * g * τ ∈ H) ∧ g b = b}
  one_mem' := ⟨fun τ _ => by simp, rfl⟩
  mul_mem' := fun {g h} a c => ⟨fun τ hτ => by
    have := mul_mem (a.1 τ hτ) (c.1 τ hτ)
    simpa [mul_assoc] using this, by rw [AlgEquiv.mul_apply, c.2, a.2]⟩
  inv_mem' := fun {g} a => ⟨fun τ hτ => by
    have := inv_mem (a.1 τ hτ)
    simpa [mul_assoc] using this, by
      change g.symm b = b
      conv_lhs => rw [← a.2]
      exact g.symm_apply_apply b⟩

theorem isOpen_nsub {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (T₀ : Finset (Γ p)) (b : Qp p) :
    IsOpen (conjStabilizerSubgroup H T₀ b : Set (Γ p)) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have h1 : ∀ τ ∈ T₀, {g : Γ p | τ⁻¹ * g * τ ∈ H} ∈ nhds (1 : Γ p) := fun τ _ =>
    (hH.preimage ((continuous_const.mul continuous_id).mul continuous_const)).mem_nhds (by simp)
  have h2 : (MulAction.stabilizer (Γ p) b : Set (Γ p)) ∈ nhds (1 : Γ p) :=
    (stabilizer_isOpen_of_isIntegral b).mem_nhds (one_mem _)
  filter_upwards [(Filter.biInter_finset_mem T₀).2 h1, h2] with g a c
  exact ⟨fun τ hτ => Set.mem_iInter₂.1 a τ hτ, c⟩

theorem prod_zpow_sum {ι : Type} (s : Finset ι) {a : ℝ} (ha : a ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, zpow_add₀ ha, ih]

end NormalisedFrobeniusValue

open NormalisedFrobeniusValue in
theorem deepNormsInOpenSubgroup_holds_slope (p : ℕ) [Fact p.Prime] : SemistableCompatibility.T.DeepNormsInOpenSubgroup p := SemistableCompatibility.LocalNormProduct.deepNormsInOpenSubgroup_holds p

open NormalisedFrobeniusValue in
theorem frobeniusValueCongruenceDeepField_holds (p : ℕ) [Fact p.Prime] : SemistableCompatibility.T.FrobeniusValueCongruenceDeepField p := by
  intro H ψ b e c hH hC he
  obtain ⟨hCr, -, b0, hDB, hFm⟩ := hC
  have : (⊤ : Subgroup (Γ p)).FiniteIndex := inferInstance
  have := PhiModuleTheory.T.CyclotomicFixedFieldTower.fidx H hH
  obtain ⟨T₀, -, h0, -⟩ := PhiModuleTheory.T.CyclotomicFixedFieldTower.exists_transversal_sum_invariant ⊤ H
  have h0' : ∀ g, ∃! s, s ∈ T₀ ∧ s⁻¹ * g ∈ H := fun g => h0 g trivial
  set N := conjStabilizerSubgroup H T₀ b
  have oN := isOpen_nsub hH T₀ b
  set F := IntermediateField.fixedField N
  have := PadicHodge.fin_fixed N oN
  have memF : ∀ x : Qp p, (∀ g ∈ N, g x = x) → x ∈ F := fun x hx =>
    (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => hx g hg
  obtain ⟨n, npos, hN⟩ := SemistableCompatibility.UniformUnitExponent₂.unif_exp F c
  obtain ⟨H₀, oH₀, hdiv⟩ := SemistableCompatibility.UniformUnitExponent₂.dvd_sub (p := p) n npos
  obtain ⟨H₁, le₁, o₁, hK⟩ := SemistableCompatibility.LocalNormProduct.nrm_pow H n hH npos
  refine ⟨H₁ ⊓ H₀, inf_le_left.trans le₁, o₁.inter oH₀, fun H' le' o' f T ϖ hRD hT hϖ => ?_⟩
  have leH : H' ≤ H := le'.trans (inf_le_left.trans le₁)
  obtain ⟨m, rfl⟩ := hdiv H' (le'.trans inf_le_right) f hRD.1
  have := PhiModuleTheory.T.CyclotomicFixedFieldTower.fidx H' o'
  obtain ⟨T₁, hT₁s, hT₁, -⟩ := PhiModuleTheory.T.CyclotomicFixedFieldTower.exists_transversal_sum_invariant H H'
  obtain ⟨c', fc', hprod⟩ := hK H' (le'.trans inf_le_left) o' T₁ ϖ hT₁s hT₁ hϖ.1 hϖ.2.1
  have reg := SemistableCompatibility.EmbeddingClassRegroup.regroup o' leH he hϖ.1 hT h0' hT₁s hT₁
  set v := ∏ τ ∈ T₀, τ c' ^ e τ
  have hv : ∏ δ ∈ T, δ ϖ ^ e δ = v ^ n := by
    rw [reg, hprod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [map_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  set u := b ^ m / v
  have hQ : b ^ (n * m) / ∏ δ ∈ T, δ ϖ ^ e δ = u ^ n := by
    rw [hv, div_pow, ← pow_mul, mul_comm m n]
  have uF : u ∈ F := by
    refine div_mem (pow_mem (memF b fun g hg => hg.2) m) (prod_mem fun τ hτ => zpow_mem (memF _ fun g hg => ?_) _)
    have h1 := fc' _ (hg.1 τ hτ)
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h1
    calc g (τ c') = τ (τ⁻¹ (g (τ c'))) := (τ.apply_symm_apply _).symm
      _ = τ c' := by rw [h1]
  have hϖ0 : ϖ ≠ 0 := hϖ.2.1
  have hCr' : Crys H' (SemistableCompatibility.ch1 ψ) :=
    ((PadicHodge.local_admissibility_laws p).res 1 H H' (SemistableCompatibility.ch1 ψ) (SemistableCompatibility.ch1 ψ) 1 1 o' (fun g hg => by simpa using leH hg)
      (fun g _ => by simp)).1 hCr
  have sl := SemistableCompatibility.CrystallineCharacterSlope.slope_T o' hRD.1 hCr' (hFm H' leH o' _ hRD) hDB (fun δ s hs => he δ s (leH hs)) hT
  have ua := SemistableCompatibility.ResidueFieldCardinality.unif_abs o' hRD hϖ
  set d := Module.finrank ℚ_[p] (IntermediateField.fixedField H')
  have d0 : d ≠ 0 := by
    have := PadicHodge.fin_fixed H' o'
    exact Module.finrank_pos.ne'
  set S := ∑ δ ∈ T, e δ
  have nprod : ‖∏ δ ∈ T, δ ϖ ^ e δ‖ = ‖ϖ‖ ^ S := by
    rw [norm_prod, ← prod_zpow_sum T (norm_pos_iff.2 hϖ0).ne']
    exact Finset.prod_congr rfl fun δ _ => by rw [norm_zpow, norm_gal]
  have n0 : 0 < ‖ϖ‖ := norm_pos_iff.2 hϖ0
  have eqn : ‖b ^ (n * m)‖ = ‖ϖ‖ ^ S := by
    refine (pow_left_inj₀ (norm_nonneg _) (zpow_nonneg n0.le _) d0).1 ?_
    have key : (‖ϖ‖ ^ S) ^ d = ‖(p : Qp p)‖ ^ (((n * m : ℕ) : ℤ) * S) := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ua, ← zpow_natCast, ← zpow_mul]
    rw [sl, key]
  have nQ : ‖u ^ n‖ = 1 := by
    rw [← hQ, norm_div, nprod, eqn, div_self (zpow_pos n0 _).ne']
  have nu : ‖u‖ = 1 := by
    rw [norm_pow] at nQ
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) npos.ne').1 nQ
  rw [hQ]
  exact hN u uF nu

end SemistableCompatibility
end
end
section

open PadicHodge

namespace SemistableCompatibility
namespace ResidueDegreeFrobenius
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem residueFrobenius_sub {H : Subgroup (Γ p)} {a b : ℕ} (ha : EichlerShimuraIwahori.ResidueFieldDegreeDivides H a) (hb : EichlerShimuraIwahori.ResidueFieldDegreeDivides H b) (hab : a < b) : EichlerShimuraIwahori.ResidueFieldDegreeDivides H (b - a) := by
  refine ⟨by omega, fun x hx h1 => ?_⟩
  set y := x ^ p ^ (b - a) with hy
  have yfix : ∀ g ∈ H, g y = y := fun g hg => by rw [hy, map_pow, hx g hg]
  have y1 : ‖y‖ ≤ 1 := by rw [hy, norm_pow]; exact pow_le_one₀ (norm_nonneg _) h1
  have e1 := ha.2 y yfix y1
  have e2 := hb.2 x hx h1
  have e3 : y ^ p ^ a = x ^ p ^ b := by
    rw [hy, ← pow_mul, ← pow_add, Nat.sub_add_cancel hab.le]
  rw [e3] at e1
  rw [show y - x = -(x ^ p ^ b - y) + (x ^ p ^ b - x) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ e2)
  rwa [norm_neg]

theorem residueFrobenius_mono {H H' : Subgroup (Γ p)} (hl : H' ≤ H) {f : ℕ} (h : EichlerShimuraIwahori.ResidueFieldDegreeDivides H' f) : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f :=
  ⟨h.1, fun x hx h1 => h.2 x (fun g hg => hx g (hl hg)) h1⟩

theorem exists_residueDegree {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) : ∃ f, PeriodModule.RDx H f := by
  classical
  obtain ⟨g₀, hg₀, f₀, f0, hd⟩ := PhiModuleTheory.G.FrobeniusDegreeOpen.ex_deg_open hH
  have ex : ∃ f, EichlerShimuraIwahori.ResidueFieldDegreeDivides H f := ⟨f₀, PeriodModule.UnitValueMap.residueDegree_of_frobenius hg₀ f0 hd⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, fun f' hf' => ?_⟩
  induction f' using Nat.strong_induction_on with
  | _ b ih =>
    have hm := Nat.find_spec ex
    have le : Nat.find ex ≤ b := Nat.find_min' ex hf'
    rcases le.lt_or_eq with lt | eq
    · have := ih (b - Nat.find ex) (by have := hm.1; omega) (residueFrobenius_sub hm hf' lt)
      have e : b = (b - Nat.find ex) + Nat.find ex := by omega
      rw [e]; exact dvd_add this dvd_rfl
    · rw [eq]

theorem frobeniusMatrix_mono_subgroup {H H' : Subgroup (Γ p)} (hl : H' ≤ H) {n : ℕ} {ρ : LRep p n} {f : ℕ}
    {A : Matrix (Fin n) (Fin n) (Qp p)} (h : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f A) : EichlerShimuraIwahori.HasFrobeniusMatrix H' ρ f A := by
  obtain ⟨W, e, e'⟩ := h
  exact ⟨W, fun g hg => e g (hl hg), e'⟩

theorem frob (H : Subgroup (Γ p)) (ψ : Γ p → (Qp p)ˣ) (hc : Crys H (ch1 ψ)) : ∃ b : Qp p, b ≠ 0 ∧
    ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → ∀ f, PeriodModule.RDx H' f → EichlerShimuraIwahori.HasFrobeniusMatrix H' (ch1 ψ) f (Matrix.scalar (Fin 1) (b ^ f)) := by
  obtain ⟨m, hm⟩ := exists_residueDegree hc.1.1
  obtain ⟨A, hA⟩ := (EichlerShimuraIwahori.laws_holds p).ex 1 H (ch1 ψ) m hm.1 hc
  have hu := (EichlerShimuraIwahori.laws_holds p).unit 1 H (ch1 ψ) m A hA
  rw [PeriodModule.UnramifiedPowerCharacter.m1_scal A] at hA hu
  have c0 : A 0 0 ≠ 0 := by
    intro h0
    rw [h0] at hu
    have := (Matrix.isUnit_iff_isUnit_det _).1 hu
    simp at this
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (A 0 0) hm.1.1
  refine ⟨b, fun h0 => c0 (by rw [← hb, h0, zero_pow hm.1.1.ne']), fun H' hl _ f hf => ?_⟩
  obtain ⟨t, rfl⟩ := hm.2 f (residueFrobenius_mono hl hf.1)
  have := PeriodModule.NearTrivialCharacterContinuity.frobeniusMatrix_scalar_pow hA t
  rw [← hb, ← pow_mul] at this
  exact frobeniusMatrix_mono_subgroup hl this

end
end ResidueDegreeFrobenius
end SemistableCompatibility
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT PadicHodge

namespace SemistableCompatibility
namespace CrystallineCharacterWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem lt_one {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) :
    ∃ (E : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E), ∀ δ₀ : Γ p, ∃ η : Γ p → (OE E)ˣ,
      Crys H (PeriodModule.chL η) ∧ ∀ δ, PhiModuleTheory.T.DBs (PeriodModule.chL η) δ ![if Classicality.SameFixedFieldEmbedding H δ δ₀ then 1 else 0] := by
  obtain ⟨E, fd, hB⟩ := FiniteExtContainingConjugates.exists_big hH
  obtain ⟨x, j, e, h, rfl⟩ := PeriodModule.OpenSubgroupDecompositionGroup.setup H hH
  obtain ⟨π, ψ, f, w, c, rc, -, -, w2⟩ := LocalCoefficients.Gal.lt_char h
  have rc' := PeriodModule.OpenSubgroupDecompositionGroup.lubinTate_eq_reciprocity_on_inertia rc
  refine ⟨E, fd, fun δ₀ => ⟨(PeriodModule.CrystallineCharacterPower.chi h c hB δ₀)⁻¹,
    ⟨PeriodModule.CharacterGroupOperations.isRepL_inv _ _ (PeriodModule.CrystallineCharacterPower.chi_rep h c hB δ₀), PeriodModule.CrystallineCharacterPower.chi_adm h c hB δ₀ w w2⟩, fun δ => ?_⟩⟩
  have := PeriodModule.CharacterGroupOperations.deRhamBasis_char_inv _ δ _ (PeriodModule.CrystallineCharacterPower.dbs_chi_weight_ite h c hB (PhiModuleTheory.T.deRhamBasis_laws p) δ₀ w w2 rc' δ)
  convert this using 3
  by_cases k : ∀ u, (δ⁻¹ * δ₀) (e u) = e u
  · rw [if_pos (show Classicality.SameFixedFieldEmbedding _ δ δ₀ from (PeriodModule.PrescribedWeightCharacter.cond_iff h δ₀ δ).2 k), if_pos k]; norm_num
  · rw [if_neg (show ¬ Classicality.SameFixedFieldEmbedding _ δ δ₀ from fun a => k ((PeriodModule.PrescribedWeightCharacter.cond_iff h δ₀ δ).1 a)), if_neg k]; norm_num

theorem t_ex {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) :
    ∃ T : Finset (Γ p), ∀ δ, ∃! δ', δ' ∈ T ∧ Classicality.SameFixedFieldEmbedding H δ δ' := by
  have := PadicHodge.fin_fixed H hH
  choose γ hγ using PeriodModule.FrobeniusSlopePoint.fixedFieldEmbedding_surjective H
  refine ⟨Finset.univ.image γ, fun δ => ⟨γ (PeriodModule.FrobeniusSlopePoint.fixedFieldEmbedding H δ), ⟨Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩,
    (PeriodModule.FrobeniusSlopePoint.sameEmbedding_iff_fixedFieldEmbedding_eq H _ _).2 (hγ _).symm⟩, fun δ' ⟨h1, h2⟩ => ?_⟩⟩
  obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 h1
  rw [(PeriodModule.FrobeniusSlopePoint.sameEmbedding_iff_fixedFieldEmbedding_eq H _ _).1 h2, hγ]

theorem inv_mul_mem_of_sameK {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {δ δ' : Γ p} (h : Classicality.SameFixedFieldEmbedding H δ δ') :
    δ⁻¹ * δ' ∈ H := by
  rw [← PeriodModule.FrobeniusSlopePoint.fix_eq hH]
  intro a
  have := h a.1 fun g hg => (IntermediateField.mem_fixedField_iff _ _).1 a.2 g hg
  change (δ⁻¹ * δ') a.1 = a.1
  rw [AlgEquiv.mul_apply, ← this, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]

theorem d_same {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {d : Γ p → ℤ}
    (hd : ∀ δ, ∀ s ∈ H, d (δ * s) = d δ) {δ δ' : Γ p} (h : Classicality.SameFixedFieldEmbedding H δ δ') : d δ = d δ' := by
  have := hd δ _ (inv_mul_mem_of_sameK hH h)
  rw [mul_inv_cancel_left] at this
  exact this.symm

theorem sum_cls {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {T : Finset (Γ p)}
    (hT : ∀ δ, ∃! δ', δ' ∈ T ∧ Classicality.SameFixedFieldEmbedding H δ δ') {d : Γ p → ℤ} (hd : ∀ δ, ∀ s ∈ H, d (δ * s) = d δ) (δ : Γ p) :
    ∑ τ ∈ T, d τ * (if Classicality.SameFixedFieldEmbedding H δ τ then 1 else 0) = d δ := by
  obtain ⟨τ₀, ⟨h1, h2⟩, h3⟩ := hT δ
  rw [Finset.sum_eq_single τ₀ (fun b hb hne => by rw [if_neg (fun hs => hne (h3 b ⟨hb, hs⟩)), mul_zero])
    (fun h => absurd h1 h), if_pos h2, mul_one, d_same hH hd h2]

theorem exists_chrB_integral_finite_coeff (H : Subgroup (Γ p)) (e : Γ p → ℤ) (hH : IsOpen (H : Set (Γ p))) (he : ∀ δ, ∀ s ∈ H, e (δ * s) = e δ) :
    ∃ H' ≤ H, IsOpen (H' : Set (Γ p)) ∧ ∃ ψ b, IsIntegralCrystallineCharacter H' ψ b e ∧ ∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧
      ∀ g ∈ H', ((ψ g : (Qp p)ˣ) : Qp p) ∈ OE E ∧ (((ψ g)⁻¹ : (Qp p)ˣ) : Qp p) ∈ OE E := by
  obtain ⟨E, fd, hη⟩ := lt_one hH
  choose η hη using hη
  obtain ⟨T, hT⟩ := t_ex hH
  obtain ⟨f, hf⟩ := ResidueDegreeFrobenius.exists_residueDegree hH
  have hx : ∀ τ, ∃ x : Qp p, EichlerShimuraIwahori.HasFrobeniusMatrix H (PeriodModule.chL (η τ)) f (Matrix.scalar (Fin 1) x) := fun τ => by
    obtain ⟨A, hA⟩ := (EichlerShimuraIwahori.laws_holds p).ex 1 H _ f hf.1 (hη τ).1
    exact ⟨A 0 0, PeriodModule.UnramifiedPowerCharacter.m1_scal A ▸ hA⟩
  choose x hx using hx
  have ch : ∀ τ, PeriodModule.CharacterGroupOperations.IsCrystallineCharacter₂ H f (η τ ^ e τ) (x τ ^ e τ)
      (fun δ => e τ * (if Classicality.SameFixedFieldEmbedding H δ τ then 1 else 0)) := fun τ =>
    PeriodModule.UnitValueMap.isCrystallineCharacter_zpow hH ⟨(hη τ).1, hx τ, (hη τ).2⟩ (e τ)
  have hP := PeriodModule.CharacterGroupOperations.isCrystallineCharacter_prod H f hH _ _ _ ch T
  set Φ := ∏ τ ∈ T, η τ ^ e τ with hΦ
  set ψ : Γ p → (Qp p)ˣ := fun g => Units.map (OE E).val.toMonoidHom (Φ g) with hψ
  have e1 : ch1 ψ = PeriodModule.chL Φ := rfl
  have hc : Crys H (ch1 ψ) := e1 ▸ hP.1
  obtain ⟨b, b0, hb⟩ := ResidueDegreeFrobenius.frob H ψ hc
  refine ⟨H, le_rfl, hH, ψ, b, ⟨hc, fun g _ i j => ?_, b0, fun δ => ?_, hb⟩, E, fd, fun g _ => ⟨(Φ g : OE E).2, ?_⟩⟩
  · fin_cases i; fin_cases j
    rw [e1, PeriodModule.CharacterGroupOperations.charRep_val, Matrix.diagonal_apply_eq]
    exact (Φ g : OE E).2.2
  · have := hP.2.2 δ
    rw [Finset.sum_apply, sum_cls hH hT he δ] at this
    rw [e1]; exact this
  · rw [hψ, ← map_inv]
    exact (((Φ g)⁻¹ : (OE E)ˣ) : OE E).2

end
end CrystallineCharacterWeights
end SemistableCompatibility
end
section

open PadicHodge

namespace SemistableCompatibility
namespace ResidueRootDegree
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem nat_cop {M : ℕ} (hM : ¬ p ∣ M) : ‖(M : Qp p)‖ = 1 := by
  have h : ‖(M : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hM)
  have e : (M : Qp p) = algebraMap ℚ_[p] (Qp p) M := (map_natCast _ M).symm
  rw [e, PadicAlgCl.norm_extends, h]

theorem root_res {ξ : Qp p} {M : ℕ} (hM : ¬ p ∣ M) (h : ξ ^ M = 1) (hn : ‖ξ - 1‖ < 1) : ξ = 1 := by
  by_contra hne
  have h1 : ‖ξ‖ = 1 := PeriodModule.PrincipalUnitRoots.nrm_eq hn
  have hs : ∑ k ∈ Finset.range M, ξ ^ k = 0 := by
    have := geom_sum_mul ξ M
    rw [h, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
  have e : ∑ k ∈ Finset.range M, (ξ ^ k - 1) = -(M : Qp p) := by
    rw [Finset.sum_sub_distrib, hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, zero_sub]
  have b : ‖∑ k ∈ Finset.range M, (ξ ^ k - 1)‖ ≤ ‖ξ - 1‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ =>
      PeriodModule.IntegralUnitCharacter.nrm_pow h1.le k
  rw [e, norm_neg, nat_cop hM] at b
  exact absurd (b.trans_lt hn) (lt_irrefl _)

theorem dvd_of_pow {N f : ℕ} (hN : 0 < N) (h : (p ^ N - 1 : ℤ) ∣ (p ^ f - 1 : ℤ)) : N ∣ f := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  set q := f / N; set r := f % N
  have hf : f = N * q + r := (Nat.div_add_mod f N).symm
  have hr : r < N := Nat.mod_lt f hN
  have e : (p ^ f - 1 : ℤ) = p ^ r * (p ^ (N * q) - 1) + (p ^ r - 1) := by
    rw [hf, pow_add]; ring
  have d1 : (p ^ N - 1 : ℤ) ∣ p ^ (N * q) - 1 := by
    simpa [pow_mul] using sub_dvd_pow_sub_pow ((p : ℤ) ^ N) 1 q
  have d2 : (p ^ N - 1 : ℤ) ∣ p ^ r - 1 := by
    have := (dvd_sub h (dvd_mul_of_dvd_right d1 ((p : ℤ) ^ r)))
    rwa [e, add_sub_cancel_left] at this
  have pos : (0 : ℤ) ≤ p ^ r - 1 := by
    have : (1 : ℤ) ≤ p ^ r := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
    linarith
  have lt : (p ^ r - 1 : ℤ) < p ^ N - 1 := by
    have : (p : ℤ) ^ r < p ^ N := pow_lt_pow_right₀ (by exact_mod_cast (by omega : 1 < p)) hr
    linarith
  have z := Int.eq_zero_of_dvd_of_nonneg_of_lt pos lt d2
  have : (p : ℤ) ^ r = 1 := by linarith
  have r0 : r = 0 := by
    by_contra hr0
    have : (p : ℤ) ^ 1 ≤ p ^ r := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) (by omega)
    rw [pow_one] at this
    omega
  rw [hf, r0, add_zero]; exact dvd_mul_right N q

theorem deg_ext {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {N : ℕ} (hN : 0 < N) :
    ∃ H' ≤ H, IsOpen (H' : Set (Γ p)) ∧ ∀ f', EichlerShimuraIwahori.ResidueFieldDegreeDivides H' f' → N ∣ f' := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  set M := p ^ N - 1 with hMdef
  have M0 : 0 < M := by
    have : 1 < p ^ N := Nat.one_lt_pow hN.ne' (by omega)
    omega
  have hM : ¬ p ∣ M := by
    intro hd
    have h1 : p ∣ p ^ N := dvd_pow_self p hN.ne'
    have : p ∣ p ^ N - M := Nat.dvd_sub h1 hd
    rw [show p ^ N - M = 1 by omega] at this
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 this)
  have : NeZero (M : Qp p) := ⟨Nat.cast_ne_zero.2 M0.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qp p) M
  set L := IntermediateField.adjoin ℚ_[p] {ζ}
  have : FiniteDimensional ℚ_[p] L := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  refine ⟨H ⊓ L.fixingSubgroup, inf_le_left, ?_, fun f' hf' => ?_⟩
  · rw [Subgroup.coe_inf]; exact hH.inter L.fixingSubgroup_isOpen
  · have fix : ∀ g ∈ H ⊓ L.fixingSubgroup, g ζ = ζ := fun g hg =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg.2 ζ (IntermediateField.mem_adjoin_simple_self ℚ_[p] ζ)
    have n1 : ‖ζ‖ = 1 := by
      have := congrArg norm hζ.pow_eq_one
      rw [norm_pow, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) M0.ne').1 this
    have close := hf'.2 ζ fix n1.le
    have z0 : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [n1]; exact one_ne_zero)
    have xi : ζ ^ p ^ f' * ζ⁻¹ = 1 := by
      refine root_res hM ?_ ?_
      · rw [mul_pow, inv_pow, hζ.pow_eq_one, inv_one, mul_one, pow_right_comm, hζ.pow_eq_one, one_pow]
      · rw [show ζ ^ p ^ f' * ζ⁻¹ - 1 = (ζ ^ p ^ f' - ζ) * ζ⁻¹ by field_simp, norm_mul, norm_inv, n1, inv_one,
          mul_one]
        exact close
    have e1 : ζ ^ (p ^ f' - 1) = 1 := by
      have : ζ ^ p ^ f' = ζ := by
        have := congrArg (· * ζ) xi
        simpa [z0] using this
      have h1 : 1 ≤ p ^ f' := Nat.one_le_pow _ _ (by omega)
      have e2 : ζ ^ (p ^ f' - 1) * ζ = 1 * ζ := by rw [← pow_succ, Nat.sub_add_cancel h1, one_mul, this]
      exact mul_right_cancel₀ z0 e2
    have d := hζ.dvd_of_pow_eq_one _ e1
    refine dvd_of_pow (p := p) hN ?_
    have h1 : 1 ≤ p ^ f' := Nat.one_le_pow _ _ (by omega)
    have := Int.natCast_dvd_natCast.2 d
    rw [hMdef] at this
    push_cast [Nat.cast_sub (Nat.one_le_pow _ _ (by omega : 0 < p)), Nat.cast_sub h1] at this
    exact this

end
end ResidueRootDegree
end SemistableCompatibility
end
section

open PadicHodge Filter Topology
open scoped Classical

namespace SemistableCompatibility
namespace CharacterNearOne
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem chr_one {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} (hm : ∀ a ∈ H, ∀ b ∈ H, ψ (a * b) = ψ a * ψ b) :
    ψ 1 = 1 := by
  have := hm 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm

theorem near {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {φ : Γ p → Qp p} (hc : ContinuousOn φ H)
    (h1 : φ 1 = 1) {r : ℝ} (hr : 0 < r) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, g ∈ H → ‖φ g - 1‖ ≤ r := by
  have t := (hc.continuousAt (hH.mem_nhds H.one_mem)).tendsto
  rw [h1] at t
  have ev : ∀ᶠ g in 𝓝 (1 : Γ p), φ g ∈ Metric.closedBall (1 : Qp p) r :=
    t.eventually (Metric.closedBall_mem_nhds _ hr)
  obtain ⟨U, hU, hu⟩ := ClassFieldsTheory.LA.ex_open ev
  exact ⟨U, hU, fun g hg _ => by simpa [dist_eq_norm] using hu g hg⟩

theorem exists_open_norm_sub_one_le_of_chrB {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} {b : Qp p} {e : Γ p → ℤ} (h : IsIntegralCrystallineCharacter H ψ b e)
    {r : ℝ} (hr : 0 < r) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
      ∀ g ∈ U, g ∈ H → ‖((ψ g : (Qp p)ˣ) : Qp p) - 1‖ ≤ r := by
  have rep := h.1.1
  have hm : ∀ a ∈ H, ∀ c ∈ H, ψ (a * c) = ψ a * ψ c := fun a ha c hc => by
    have := congrArg (fun u : GL (Fin 1) (Qp p) => u.val 0 0) (rep.2.1 a ha c hc)
    simp only [EichlerShimuraIwahori.CharacterRankOneMatrices.c1_val, Units.val_mul, EichlerShimuraIwahori.CharacterRankOneMatrices.m1_mul, Matrix.diagonal_apply_eq] at this
    exact Units.ext this
  have hc : ContinuousOn (fun g => ((ψ g : (Qp p)ˣ) : Qp p)) H := by
    have := rep.2.2
    have e : (fun g => ((ψ g : (Qp p)ˣ) : Qp p)) = (fun M : Matrix (Fin 1) (Fin 1) (Qp p) => M 0 0) ∘
      (fun g => (ch1 ψ g).val) := by
      funext g; simp [EichlerShimuraIwahori.CharacterRankOneMatrices.c1_val]
    rw [e]
    exact ((continuous_apply 0).comp (continuous_apply 0)).comp_continuousOn this
  exact near rep.1 hc (by rw [chr_one hm]; rfl) hr

theorem chrB_congr_weight {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} {b : Qp p} {e e' : Γ p → ℤ} (h : IsIntegralCrystallineCharacter H ψ b e)
    (he : ∀ δ, e δ = e' δ) : IsIntegralCrystallineCharacter H ψ b e' := by
  rwa [show e = e' from funext he] at h

theorem chrB_zpow {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {ψ : Γ p → (Qp p)ˣ} {b : Qp p}
    {e : Γ p → ℤ} (h : IsIntegralCrystallineCharacter H ψ b e) (n : ℤ) : IsIntegralCrystallineCharacter H (ψ ^ n) (b ^ n) (fun δ => n * e δ) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · have := EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_pow h hH m
    rw [zpow_natCast, zpow_natCast]
    exact chrB_congr_weight this fun δ => by simp
  · have := EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_inv (EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_pow h hH m)
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact chrB_congr_weight this fun δ => by simp

theorem exists_chrB_indicator_weight {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) :
    ∃ (θ : Γ p → Γ p → (Qp p)ˣ) (bθ : Γ p → Qp p),
      ∀ τ, IsIntegralCrystallineCharacter H (θ τ) (bθ τ) (fun δ => if Classicality.SameFixedFieldEmbedding H δ τ then 1 else 0) := by
  obtain ⟨E, fd, hη⟩ := CrystallineCharacterWeights.lt_one hH
  choose η hη using hη
  have key : ∀ τ, ∃ b, IsIntegralCrystallineCharacter H (fun g => Units.map (OE E).val.toMonoidHom (η τ g)) b
      (fun δ => if Classicality.SameFixedFieldEmbedding H δ τ then 1 else 0) := fun τ => by
    obtain ⟨b, b0, hb⟩ := ResidueDegreeFrobenius.frob H _ (hη τ).1
    refine ⟨b, (hη τ).1, fun g _ i j => ?_, b0, (hη τ).2, hb⟩
    fin_cases i; fin_cases j
    change ‖(PeriodModule.chL (η τ) g).val 0 0‖ ≤ 1
    rw [PeriodModule.CharacterGroupOperations.charRep_val, Matrix.diagonal_apply_eq]
    exact (η τ g : OE E).2.2
  choose b hb using key
  exact ⟨_, b, hb⟩

theorem nrm_zero {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f : ℕ} (hf : PeriodModule.RDx H f)
    {ψ : Γ p → (Qp p)ˣ} {u : Qp p} (h : IsIntegralCrystallineCharacter H ψ u fun _ => 0) : ‖u‖ = 1 := by
  have := PadicHodge.fin_fixed H hH
  have s := PeriodModule.FrobeniusSlopePoint.slope_pt (EichlerShimuraIwahori.slope1T p) hH hf.1 h.1 (h.2.2.2.2 H le_rfl hH f hf) 0 1
    fun δ => by convert h.2.2.2.1 δ using 3; simp
  rw [mul_zero, pow_zero, ← norm_pow, ← pow_mul] at s
  have d0 : 0 < Module.finrank ℚ_[p] (IntermediateField.fixedField H) := Module.finrank_pos
  have := (pow_eq_one_iff_of_nonneg (norm_nonneg u) (Nat.mul_ne_zero hf.1.1.ne' d0.ne')).1
  rw [norm_pow] at s
  exact this (by rw [← s, pow_mul])

theorem nrm_one {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f : ℕ} (hf : PeriodModule.RDx H f)
    {ψ : Γ p → (Qp p)ˣ} {b : Qp p} {τ : Γ p} (h : IsIntegralCrystallineCharacter H ψ b fun δ => if Classicality.SameFixedFieldEmbedding H δ τ then 1 else 0) :
    ‖b‖ ^ Module.finrank ℚ_[p] (IntermediateField.fixedField H) = ‖(p : Qp p)‖ := by
  have := PadicHodge.fin_fixed H hH
  have s := PeriodModule.FrobeniusSlopePoint.slope_pt (EichlerShimuraIwahori.slope1T p) hH hf.1 h.1 (h.2.2.2.2 H le_rfl hH f hf) 1 τ
    fun δ => by convert h.2.2.2.1 δ using 3 <;> rfl
  rw [mul_one, norm_pow, ← pow_mul, mul_comm, pow_mul] at s
  exact (pow_left_inj₀ (pow_nonneg (norm_nonneg _) _) (norm_nonneg _) hf.1.1.ne').1 s

end
end CharacterNearOne
end SemistableCompatibility
end
section

open PadicHodge
open scoped Classical

namespace SemistableCompatibility
namespace EmbeddingClassRepresentatives
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sameK_of_inv_mul_mem {H : Subgroup (Γ p)} {δ δ' : Γ p} (h : δ⁻¹ * δ' ∈ H) : Classicality.SameFixedFieldEmbedding H δ δ' := fun a ha => by
  have := ha _ h
  rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv] at this
  exact (δ.symm_apply_eq.1 this).symm

theorem sameK_symm {H : Subgroup (Γ p)} {δ δ' : Γ p} (h : Classicality.SameFixedFieldEmbedding H δ δ') : Classicality.SameFixedFieldEmbedding H δ' δ :=
  fun a ha => (h a ha).symm

theorem sameK_trans {H : Subgroup (Γ p)} {δ δ' δ'' : Γ p} (h : Classicality.SameFixedFieldEmbedding H δ δ') (h' : Classicality.SameFixedFieldEmbedding H δ' δ'') :
    Classicality.SameFixedFieldEmbedding H δ δ'' := fun a ha => (h a ha).trans (h' a ha)

theorem sameK_mono {H H' : Subgroup (Γ p)} (hl : H' ≤ H) {δ δ' : Γ p} (h : Classicality.SameFixedFieldEmbedding H' δ δ') : Classicality.SameFixedFieldEmbedding H δ δ' :=
  fun a ha => h a fun g hg => ha g (hl hg)

theorem reps {H H₃ : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (hH₃ : IsOpen (H₃ : Set (Γ p))) (hl : H₃ ≤ H)
    {T₀ : Finset (Γ p)} (hT₀ : ∀ δ, ∃! δ', δ' ∈ T₀ ∧ Classicality.SameFixedFieldEmbedding H δ δ') :
    ∃ S : Finset (Γ p), 0 < S.card ∧ (∀ s ∈ S, s ∈ H) ∧
      (∀ δ, ∃! δ', δ' ∈ (T₀ ×ˢ S).image (fun x => x.1 * x.2) ∧ Classicality.SameFixedFieldEmbedding H₃ δ δ') ∧
      Set.InjOn (fun x : Γ p × Γ p => x.1 * x.2) (T₀ ×ˢ S : Finset (Γ p × Γ p)) := by
  classical
  obtain ⟨T₃, hT₃⟩ := CrystallineCharacterWeights.t_ex hH₃
  set S := T₃.filter (· ∈ H) with hS
  have Srep : ∀ h ∈ H, ∃ s ∈ S, Classicality.SameFixedFieldEmbedding H₃ h s := fun h hh => by
    obtain ⟨s, ⟨s1, s2⟩, -⟩ := hT₃ h
    have m := CrystallineCharacterWeights.inv_mul_mem_of_sameK hH₃ s2
    refine ⟨s, Finset.mem_filter.2 ⟨s1, ?_⟩, s2⟩
    have : h * (h⁻¹ * s) ∈ H := H.mul_mem hh (hl m)
    rwa [mul_inv_cancel_left] at this
  have Suniq : ∀ h s s', s ∈ S → s' ∈ S → Classicality.SameFixedFieldEmbedding H₃ h s → Classicality.SameFixedFieldEmbedding H₃ h s' → s = s' := fun h s s' hs hs' a b =>
    (hT₃ h).unique ⟨(Finset.mem_filter.1 hs).1, a⟩ ⟨(Finset.mem_filter.1 hs').1, b⟩
  have SH : ∀ s ∈ S, s ∈ H := fun s hs => (Finset.mem_filter.1 hs).2
  have hembeddingUnique : ∀ δ τ τ', τ ∈ T₀ → τ' ∈ T₀ → Classicality.SameFixedFieldEmbedding H δ τ → Classicality.SameFixedFieldEmbedding H δ τ' → τ = τ' := fun δ τ τ' a b c d =>
    (hT₀ δ).unique ⟨a, c⟩ ⟨b, d⟩
  have tsK : ∀ τ s, s ∈ H → Classicality.SameFixedFieldEmbedding H (τ * s) τ := fun τ s hs => sameK_of_inv_mul_mem (by simpa using H.inv_mem hs)
  have inj : Set.InjOn (fun x : Γ p × Γ p => x.1 * x.2) (T₀ ×ˢ S : Finset (Γ p × Γ p)) := by
    rintro ⟨τ, s⟩ h1 ⟨τ', s'⟩ h2 he
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h1 h2
    simp only at he
    have e1 : τ = τ' := hembeddingUnique τ τ τ' h1.1 h2.1 (fun _ _ => rfl)
      (sameK_trans (sameK_symm (tsK τ s (SH s h1.2))) (he ▸ tsK τ' s' (SH s' h2.2)))
    subst e1
    rw [mul_right_inj] at he
    rw [he]
  obtain ⟨s₁, hs₁, -⟩ := Srep 1 H.one_mem
  refine ⟨S, Finset.card_pos.2 ⟨s₁, hs₁⟩, SH, fun δ => ?_, inj⟩
  obtain ⟨τ, ⟨τT, τK⟩, -⟩ := hT₀ δ
  have hm : τ⁻¹ * δ ∈ H := by simpa using H.inv_mem (CrystallineCharacterWeights.inv_mul_mem_of_sameK hH τK)
  obtain ⟨s, sS, sK⟩ := Srep _ hm
  refine ⟨τ * s, ⟨Finset.mem_image.2 ⟨(τ, s), Finset.mem_product.2 ⟨τT, sS⟩, rfl⟩, sameK_of_inv_mul_mem ?_⟩, ?_⟩
  · have := CrystallineCharacterWeights.inv_mul_mem_of_sameK hH₃ sK
    simpa [mul_assoc] using this
  · rintro δ'' ⟨h1, h2⟩
    obtain ⟨⟨τ', s'⟩, h3, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨τ'T, s'S⟩ := Finset.mem_product.1 h3
    simp only at h2 ⊢
    have e1 : τ' = τ := hembeddingUnique δ τ' τ τ'T τT
      (sameK_trans (sameK_mono hl h2) (tsK τ' s' (SH s' s'S))) τK
    subst e1
    have : Classicality.SameFixedFieldEmbedding H₃ (τ'⁻¹ * δ) s' := sameK_of_inv_mul_mem (by
      have := CrystallineCharacterWeights.inv_mul_mem_of_sameK hH₃ h2
      simpa [mul_assoc] using this)
    rw [Suniq _ s' s s'S sS this sK]

end
end EmbeddingClassRepresentatives
end SemistableCompatibility
end
section

open PadicHodge
open scoped Classical

namespace SemistableCompatibility
namespace UnitPowerCongruence
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_prime_pow_add_two_le_norm_four_mul (c : ℕ) : ‖(p : Qp p)‖ ^ (c + 2) ≤ ‖(4 * (p : Qp p) ^ c)‖ := by
  rw [norm_mul, norm_pow, pow_add, mul_comm ‖(4 : Qp p)‖]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) _)
  have h2 : ‖(p : Qp p)‖ ≤ ‖(2 : Qp p)‖ := by
    rcases eq_or_ne p 2 with rfl | hp
    · norm_num
    · have hn : ‖(2 : ℚ_[p])‖ = 1 := by
        have h := Padic.norm_natCast_eq_one_iff (p := p) (n := 2) |>.mpr
          ((Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).mpr hp)
        simpa using h
      have e : (2 : Qp p) = algebraMap ℚ_[p] (Qp p) 2 := (map_ofNat _ 2).symm
      rw [e, PadicAlgCl.norm_extends, hn]
      exact PeriodModule.PrincipalUnitRoots.nat_le p
  have e : (4 : Qp p) = 2 ^ 2 := by norm_num
  rw [e, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h2 2

theorem unit_N {u : Qp p} (hu : ‖u‖ = 1) (c : ℕ) : ∃ n, 0 < n ∧ ∀ m, ‖u ^ (n * m) - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖ := by
  obtain ⟨j, j0, hj⟩ := PeriodModule.FrobeniusSlopePoint.unit_pow hu
  obtain ⟨k₀, hk⟩ := PeriodModule.PrincipalUnitRoots.eventually_norm_pow_p_pow_sub_one_le hj (c + 2)
  refine ⟨j * p ^ k₀, Nat.mul_pos j0 (pow_pos (Fact.out : p.Prime).pos _), fun m => ?_⟩
  rw [pow_mul, pow_mul]
  have n1 : ‖(u ^ j) ^ p ^ k₀‖ ≤ 1 := by rw [norm_pow, norm_pow, hu, one_pow, one_pow]
  exact (PeriodModule.IntegralUnitCharacter.nrm_pow n1 m).trans ((hk k₀ le_rfl).trans (norm_prime_pow_add_two_le_norm_four_mul c))

end
end UnitPowerCongruence
end SemistableCompatibility
end
