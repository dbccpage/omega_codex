import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.ShapeCharacter
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TateTheorem
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.IntegralCharacterWeights
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.Nonpolarised
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Comparison.Definitions
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.SeparationClauses
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.CrystallineTensorChain
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.LocalToGlobal
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.InductionLemmas
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Substatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.AttachedWeights
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.NilpotentConjugacy
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace CharacterPowerConstruction
namespace DecompositionFixesRootsOfUnity
variable {p : ℕ} [Fact p.Prime]

theorem fix_base {x : Ql p} (h : ∀ γ : PadicHodge.Γ p, γ x = x) : ∃ q : ℚ_[p], algebraMap ℚ_[p] (Ql p) q = x := by
  have hx : x ∈ IntermediateField.fixedField
      (IntermediateField.fixingSubgroup (⊥ : IntermediateField ℚ_[p] (Ql p))) :=
    (IntermediateField.mem_fixedField_iff _ _).2 fun γ _ => h γ
  rw [InfiniteGalois.fixedField_fixingSubgroup] at hx
  exact IntermediateField.mem_bot.1 hx

theorem unit_of_pow {q : ℚ_[p]} {n : ℕ} (hn : n ≠ 0) (h : ‖q‖ ^ n = 1) : ‖q‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 h

theorem sq_p_zero : ((p : ZMod (p ^ 2))) ^ 2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

theorem pow_lin (c : ZMod (p ^ 2)) (i : ℕ) : (1 + (p : ZMod (p ^ 2)) * c) ^ i = 1 + (i : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * c := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show (1 + (p : ZMod (p ^ 2)) * c) ^ (i + 1) = (1 + (p : ZMod (p ^ 2)) * c) ^ i * (1 + (p : ZMod (p ^ 2)) * c)
      from pow_succ _ _, ih]
    have h2 := sq_p_zero (p := p)
    push_cast
    linear_combination (i * c * c) * h2

theorem p_ne_zero : (p : ZMod (p ^ 2)) ≠ 0 := by
  have hp : p.Prime := Fact.out
  intro h0
  have h := congrArg ZMod.val h0
  have lt : p < p ^ 2 := by nlinarith [hp.two_le]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt lt, ZMod.val_zero] at h
  exact hp.ne_zero h

theorem no_root_odd (hp2 : p ≠ 2) (q : ℚ_[p]) (h1 : q ^ p = 1) (hne : q ≠ 1) : False := by
  have hp : p.Prime := Fact.out
  have hn : ‖q‖ = 1 := unit_of_pow hp.ne_zero (by rw [← norm_pow, h1, norm_one])
  let z : ℤ_[p] := ⟨q, hn.le⟩
  have hz1 : z ^ p = 1 := Subtype.ext (by rw [PadicInt.coe_pow, PadicInt.coe_one]; exact h1)
  have hzne : z ≠ 1 := fun e => hne (by simpa [z] using congrArg Subtype.val e)
  have hs : ∑ i ∈ Finset.range p, z ^ i = 0 := by
    have h := geom_sum_mul z p
    rw [hz1, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hzne)
  have hmod : PadicInt.toZMod z = 1 := by
    have h := congrArg PadicInt.toZMod hz1
    rw [map_pow, map_one, ZMod.pow_card] at h
    exact h
  have hk : z - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, hmod, map_one, sub_self]
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hk
  obtain ⟨y, hy⟩ := hk
  have hz : z = 1 + (p : ℤ_[p]) * y := by rw [← hy]; ring
  set c := PadicInt.toZModPow 2 y
  have hψ : PadicInt.toZModPow 2 z = 1 + (p : ZMod (p ^ 2)) * c := by
    rw [hz, map_add, map_one, map_mul, map_natCast]
  have h2 := congrArg (PadicInt.toZModPow 2) hs
  rw [map_sum, map_zero] at h2
  simp only [map_pow, hψ, pow_lin] at h2
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := by
    rcases hp.eq_two_or_odd' with h | ⟨m, hm⟩
    · exact absurd h hp2
    · exact ⟨m, hm⟩
  have hsn : ∑ i ∈ Finset.range p, i = p * m := by
    have h := Finset.sum_range_id_mul_two p
    have e : p * (p - 1) = p * m * 2 := by
      rw [show p - 1 = 2 * m by omega]; ring
    omega
  have hsum : ∑ i ∈ Finset.range p, (i : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * m := by
    rw [← Nat.cast_sum, hsn]; push_cast; ring
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsum] at h2
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
  have h3 : (p : ZMod (p ^ 2)) = 0 := by
    linear_combination h2 - ((m : ZMod (p ^ 2)) * c) * sq_p_zero (p := p)
  exact p_ne_zero h3

theorem no_root_two (hp2 : p = 2) (q : ℚ_[p]) (h1 : q ^ 2 = -1) : False := by
  subst hp2
  have hn : ‖q‖ = 1 := unit_of_pow two_ne_zero (by rw [← norm_pow, h1, norm_neg, norm_one])
  let z : ℤ_[2] := ⟨q, hn.le⟩
  have hz1 : z ^ 2 = -1 := Subtype.ext (by rw [PadicInt.coe_pow, PadicInt.coe_neg, PadicInt.coe_one]; exact h1)
  have h2 := congrArg (PadicInt.toZModPow 2) hz1
  rw [map_pow, map_neg, map_one] at h2
  have key : ∀ a : ZMod 4, a ^ 2 ≠ -1 := by decide
  exact key _ h2

end DecompositionFixesRootsOfUnity

theorem decMu_holds : DecMu := by
  intro p _ L _ hmu P hP hp
  have hpr : p.Prime := Fact.out
  by_contra hcon
  push_neg at hcon
  have T := PadicHodge.trans p
  obtain ⟨j, hj⟩ := T.ex P hP hp
  have fix : ∀ z ∈ L, ∀ γ : PadicHodge.Γ p, γ (j z) = j z := fun z hz γ => by
    rw [← PadicHodge.res_spec]
    have hd : PadicHodge.res j γ ∈ Dec P := by rw [← T.range P j hj]; exact ⟨γ, rfl⟩
    rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 (hcon _ hd) z hz]
  by_cases hp2 : p = 2
  · have hdeg : (X ^ 2 + C 1 : Qb[X]).degree ≠ 0 := by
      rw [degree_X_pow_add_C (by norm_num)]; norm_num
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root _ hdeg
    have h2 : ζ ^ 2 = -1 := by
      simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at hζ
      exact eq_neg_of_add_eq_zero_left hζ
    have hzL : ζ ∈ L := hmu ζ (by rw [hp2, pow_mul, h2]; norm_num)
    obtain ⟨q, hq⟩ := DecompositionFixesRootsOfUnity.fix_base (fix ζ hzL)
    have : q ^ 2 = -1 := (algebraMap ℚ_[p] (Ql p)).injective (by
      rw [map_pow, hq, ← map_pow, h2, map_neg, map_one, map_neg, map_one])
    exact DecompositionFixesRootsOfUnity.no_root_two hp2 q this
  · haveI : NeZero (p : Qb) := ⟨by exact_mod_cast hpr.ne_zero⟩
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root _ (degree_cyclotomic_pos p Qb hpr.pos).ne'
    have hprim : IsPrimitiveRoot ζ p := (isRoot_cyclotomic_iff).1 hζ
    have hzL : ζ ∈ L := hmu ζ (by rw [mul_comm, pow_mul, hprim.pow_eq_one, one_pow])
    obtain ⟨q, hq⟩ := DecompositionFixesRootsOfUnity.fix_base (fix ζ hzL)
    have h1 : q ^ p = 1 := (algebraMap ℚ_[p] (Ql p)).injective (by
      rw [map_pow, hq, ← map_pow, hprim.pow_eq_one, map_one, map_one])
    have hne : q ≠ 1 := fun e => hprim.ne_one hpr.one_lt (j.injective (by
      rw [← hq, e, map_one, map_one]))
    exact DecompositionFixesRootsOfUnity.no_root_odd hp2 q h1 hne

end CharacterPowerConstruction
end DeRhamReciprocity.N
end
end
section

namespace DeRhamReciprocity.N

theorem exists_crystallineCharacterFamily_holds : ChrN :=
  CharacterPowerConstruction.CharacterConstructionAssembly.exists_crystallineCharacterFamily_of_components
    (CharacterPowerConstruction.ConjugateWeightExistence.conjugateWeightsExist_of CharacterPowerConstruction.num_holds (CharacterPowerConstruction.EmbeddingSign.eps_of CharacterPowerConstruction.decMu_holds))
    CharacterPowerConstruction.trivialCharacterAutomorphic_holds CharacterPowerConstruction.characterResiduallyFiniteOrder_holds CharacterPowerConstruction.potCrystallinePowWeights_holds CharacterPowerConstruction.potCrystallineBaseChange_holds

end DeRhamReciprocity.N

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.BlockDiagonalIntegral
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.N.LocalTensorBlocks

theorem integral_blockDiagonal {p n k : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J] {H : Subgroup (PadicHodge.Γ p)}
    {ρ : J → PadicHodge.LRep p k} (f : Fin n ≃ Σ _ : J, Fin k) {τ : PadicHodge.LRep p n}
    (hτ : ∀ g ∈ H, τ g = RegularReciprocity.BlockDiagonalGeometric.bdU f fun i => ρ i g) (h : ∀ i, PadicHodge.IsIntegralRepOn H (ρ i)) : PadicHodge.IsIntegralRepOn H τ := by
  intro g hg a b
  rw [hτ g hg]
  obtain ⟨⟨i, x⟩, hx⟩ : ∃ y, f a = y := ⟨_, rfl⟩
  obtain ⟨⟨i', y⟩, hy⟩ : ∃ y, f b = y := ⟨_, rfl⟩
  change ‖(Matrix.blockDiagonal' fun i => (ρ i g).val) (f a) (f b)‖ ≤ 1
  rw [hx, hy, Matrix.blockDiagonal'_apply]
  split_ifs with he
  · exact h _ g hg _ _
  · simp


theorem bkS : BkS := by
  intro p _ _ k n J _ _ _ H ρ f τ ho hτ h
  have hD : ∀ g ∈ H, (τ g).val = RegularReciprocity.BlockDiagonalGeometric.bd f fun i => (ρ i g).val := fun g hg => by rw [hτ g hg]; rfl
  have hc : PadicHodge.Crys H τ := (RegularReciprocity.BlockDiagonalGeometric.loc_bd ho f hD).1 fun i => (h i).1
  refine ⟨hc, integral_blockDiagonal f hτ fun i => (h i).2, fun γ W hW => ?_⟩
  have L := PadicHodge.local_admissibility_laws p
  refine RegularReciprocity.BlockDiagonalGeometric.ht_sum f hD hW (fun i => ?_) ?_
  · obtain ⟨M, hMc, hM⟩ := (L.hodgeTateOfDeRham _ _ _ (L.cris_dR _ _ _ (h i).1)).2 γ
    have e : W i = M := by
      ext x
      rw [hW i x, hM x]
    rw [e, hMc]
  · exact (L.hodgeTateOfDeRham _ _ _ (L.cris_dR _ _ _ hc)).2 γ

end DeRhamReciprocity.N.BlockDiagonalIntegral
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.CrystallineBlockConstruction
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.N.LocalTensorBlocks

theorem bkL : BkL := by
  intro p _ d m L M I _ σ B₀ Z A ν ν' b P j hF hZ hA hZw hAw hP hp hj
  have hL := PadicHodge.local_admissibility_laws p
  have hQ : ∀ i, ((σ i)⁻¹ • P).IsMaximal ∧ (p : Zb) ∈ (σ i)⁻¹ • P := fun i =>
    InducedRepProperties.InducedDeRham.inv_smul_isMaximal_and_mem P hP hp (σ i)
  have hPQ : ∀ i, (σ i) • ((σ i)⁻¹ • P) = P := fun i => by rw [smul_smul, mul_inv_cancel, one_smul]
  have hjQ : ∀ i, PadicHodge.Ind (j.comp (σ i : Qb →+* Qb)) ((σ i)⁻¹ • P) := fun i =>
    PadicHodge.Ind.smul (by rw [hPQ i]; exact hj)
  choose KZ hKZ hfZ hcZ using fun i => (hZw _ (hQ i).1 (hQ i).2).1
  obtain ⟨KA, hKA, hfA, hcA⟩ := (hAw P hP hp).1
  have hfL : FiniteDimensional ℚ L := hF.fdL.1.fd
  let H : Subgroup (PadicHodge.Γ p) := PadicHodge.localGaloisComap j L P ⊓ PadicHodge.localGaloisComap j KA P ⊓
    ⨅ i, PadicHodge.localGaloisComap (j.comp (σ i : Qb →+* Qb)) (KZ i) ((σ i)⁻¹ • P)
  have ho : IsOpen (H : Set (PadicHodge.Γ p)) := by
    simp only [H, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact ((LarsenPink.isOpen_localGaloisSubgroup hj L).inter (LarsenPink.isOpen_localGaloisSubgroup hj KA)).inter
      (isOpen_iInter_of_finite fun i => @LarsenPink.isOpen_localGaloisSubgroup _ _ _ _ (hjQ i) (KZ i) (hfZ i))
  refine ⟨H, ho, inf_le_left.trans inf_le_left, fun i => ?_⟩
  have hHZ : H ≤ PadicHodge.localGaloisComap (j.comp (σ i : Qb →+* Qb)) (KZ i) ((σ i)⁻¹ • P) := inf_le_right.trans (iInf_le _ i)
  have hHA : H ≤ PadicHodge.localGaloisComap j KA P := inf_le_left.trans inf_le_right
  have hHL : H ≤ PadicHodge.localGaloisComap j L P := inf_le_left.trans inf_le_left
  have hHM : H ≤ PadicHodge.localGaloisComap (j.comp (σ i : Qb →+* Qb)) M ((σ i)⁻¹ • P) := fun g hg =>
    CrystallineTensorStep.loc_mono (hKZ i) (hHZ hg)
  have eZ : ∀ g ∈ H, PadicHodge.localPullbackRep j (InducedRepProperties.InducedLocalBlocks.conjugateRep₂ (σ i) Z) g =
      1 * PadicHodge.localPullbackRep (j.comp (σ i : Qb →+* Qb)) Z g * 1⁻¹ := fun g _ => by
    simp only [one_mul, inv_one, mul_one, PadicHodge.localPullbackRep, PadicHodge.res_comp]
    rfl
  have rZ := PadicHodge.local_properties_restrict_iso hL ho hHZ eZ
  have cZ := rZ.1 ((hcZ i).2 _ (hjQ i))
  have rZM := PadicHodge.local_properties_restrict_iso hL ho hHM eZ
  have dZ := (hZw _ (hQ i).1 (hQ i).2).2
  have htZ := hL.hodgeTateOfDeRham _ _ _ (dZ.2 _ (hjQ i)).1
  have eA : ∀ g ∈ H, PadicHodge.localPullbackRep j A g = 1 * PadicHodge.localPullbackRep j A g * 1⁻¹ := fun g _ => by simp
  have cA := (PadicHodge.local_properties_restrict_iso hL ho hHA eA).1 (hcA.2 j hj)
  have rAL := PadicHodge.local_properties_restrict_iso hL ho hHL eA
  have dA := (hAw P hP hp).2
  have htA := hL.hodgeTateOfDeRham _ _ _ (dA.2 j hj).1
  have eT : ∀ g ∈ H, (localTensorBlock j (σ i) Z A g).val = Matrix.reindex finProdFinEquiv finProdFinEquiv
      ((PadicHodge.localPullbackRep j (InducedRepProperties.InducedLocalBlocks.conjugateRep₂ (σ i) Z) g).val ⊗ₖ (PadicHodge.localPullbackRep j A g).val) := fun g _ => by
    ext x y
    simp [localTensorBlock, PadicHodge.localPullbackRep, gen, tn]
    first
      | rfl
      | (rw [← map_mul]; rfl)
      | (norm_cast)
      | (push_cast; rfl)
  have T := hL.tens d m H _ _ (localTensorBlock j (σ i) Z A) eT
  refine ⟨T.1 cZ cA, PadicHodge.integral_pullback₅ H _, fun γ => ?_⟩
  have h1 := ((rZM.2.2.2.1 htZ).2 γ _).1 (PadicHodge.deRhamWithHodgeTateWeights.ht dZ (hjQ i) γ)
  have h2 := ((rAL.2.2.2.1 htA).2 γ _).1 (PadicHodge.deRhamWithHodgeTateWeights.ht dA hj γ)
  exact (T.2.2 (rZM.2.2.2.1 htZ).1 (rAL.2.2.2.1 htA).1).2 γ _ _ h1 h2

end DeRhamReciprocity.N.CrystallineBlockConstruction
end
end
section

namespace DeRhamReciprocity.N.LocalTensorBlocks

theorem bkS_holds : BkS := DeRhamReciprocity.N.BlockDiagonalIntegral.bkS

theorem bkL_holds : BkL := DeRhamReciprocity.N.CrystallineBlockConstruction.bkL

end DeRhamReciprocity.N.LocalTensorBlocks

end
section

open scoped Classical

noncomputable section
namespace DeRhamReciprocity.N
open RegularReciprocity (W0)

open DworkFamily.St in
theorem potCrystallineAutomorphyImplication_holds : PotCrystallineAutomorphyImplication := by
  intro T fdUp utn p n _ F ι μ ρ Fav hF hz hn hreg hirr hcl hfin hle hst
  have B := T.win.basic
  have fF : FiniteDimensional ℚ F := by
    obtain ⟨_, _⟩ := hF
    infer_instance
  obtain ⟨Fr, fFr, hFFr, stFr, hFr⟩ := B.frattiniAvoid p n F fF ρ hreg.rep
  have gal := B.gal
  have fFF : FiniteDimensional ℚ (Fav ⊔ Fr : Fld) := (gal.1 Fav Fr).2.2.1 hfin fFr
  obtain ⟨M, fM, hM, stM⟩ := ((gal.1 ⊥ (Fav ⊔ Fr)).2.2.2 fFF bot_le).2.2.2
  have bot_all : ∀ s : AbsGaloisRat, s ∈ Gal (⊥ : Fld) := fun s => by
    show s ∈ (⊥ : Fld).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_bot]; trivial
  have hFM : F ≤ M := hle.trans (le_sup_left.trans hM)
  have brF := T.brG p n F fF
  have gM : CharactersWithLocalConditions.GalOver F M := ((brF.2.2.2.1 M).1).2 ⟨hFM, fun s _ x hx => stM s (bot_all s) x hx⟩
  obtain ⟨K, fdK, chK, dK⟩ := fdUp F M hF fM gM
  have fK : FiniteDimensional ℚ K := fdK.1.fd
  have hFK := FieldChainAgreement.chain_le chK
  have brK := T.brG p n K fK
  have gMFr : Gal M ≤ Gal Fr := (gal.1 Fr M).1.2 (le_sup_right.trans hM)
  have hKFr : K ⊓ Fr = F := (gal.2.2.2 F Fr K fFr fK hFFr hFK stFr).2 fun g hg => by
    obtain ⟨h, hh, h'⟩ := dK g hg
    exact ⟨h, hh, gMFr h'⟩
  have lift := hFr K fK hFK hKFr
  have irrK : RegularReciprocity.St.IrrInf K ρ := fun V hV => hirr V fun g hg he v hv => by
    obtain ⟨h, hh, e1, e2⟩ := lift g hg
    rw [← e1]
    exact hV h hh (e2.trans he) v hv
  have ops := B.ops p n F ρ fF hreg.rep
  have repK : DworkFamily.St.IsRep K ρ := (ops.2.2.2.2.2 K fK hFK).1
  have geoK : RegularReciprocity.St.RegGeom .pcr K μ ρ := RegularReciprocity.regGeom_iff.2
    ⟨T.win.hodge.res p n .pcr F K μ ρ fK hFK (RegularReciprocity.regGeom_iff.1 hreg).1, (RegularReciprocity.regGeom_iff.1 hreg).2⟩
  obtain ⟨r, rr, iso⟩ := brK.2.1 ρ repK
  have hMu : ContainsTwoPRootsOfUnity p K := fun z hz' => hFK (hz z hz')
  obtain ⟨unrr, pcr, rg, irrH⟩ := RegularCrystallineDictionary.geoCr T p n μ K ρ r (by omega) fdK geoK irrK rr iso
  have fKM : FiniteDimensional ℚ (K ⊔ M : Fld) := (gal.1 K M).2.2.1 fK fM
  obtain ⟨Y, fY, hY, stY⟩ := ((gal.1 ⊥ (K ⊔ M)).2.2.2 fKM bot_le).2.2.2
  have fkp : FiniteDimensional ℚ (PolarisedDeformation.kp K) := fdK.1.tr.1
  have hkpK : PolarisedDeformation.kp K ≤ K := inf_le_left
  have hKY : K ≤ Y := le_sup_left.trans hY
  have avY : IsAvoidField K Y := ⟨fY, hKY,
    (((T.brG p n _ fkp).2.2.2.1 Y).1).2 ⟨hkpK.trans hKY, fun s _ x hx => stY s (bot_all s) x hx⟩⟩
  have isoK := (B.ops p n K ρ fK repK).2.2.2.2.1 (AutomorphyLiftingStatement.gen r) iso
  obtain ⟨L, e, s, ext, aw⟩ := utn p n ι K Y μ r (by omega) fdK hMu avY rr unrr pcr rg irrH
  have fL : FiniteDimensional ℚ L := ext.fd.1.fd
  have hKL := FieldChainAgreement.chain_le ext.chain
  have gLK : Gal L ≤ Gal K := (gal.1 K L).1.2 hKL
  have gYFav : Gal Y ≤ Gal Fav := (gal.1 Fav Y).1.2 (le_sup_left.trans (hM.trans (le_sup_right.trans hY)))
  have gMFav : Gal M ≤ Gal Fav := (gal.1 Fav M).1.2 (le_sup_left.trans hM)
  refine ⟨L, ((T.brG p n L fL).2.2.1 ext.fd).1, ((brF.2.2.2.1 L).2).mp (chK.trans ext.chain), ?_, s, e, ?_, aw.wt,
    fun _ => aw.sph trivial⟩
  · refine (gal.2.2.2 F Fav L hfin fL hle (hFK.trans hKL) hst).2 fun g hg => ?_
    obtain ⟨h, hh, h1⟩ := dK g hg
    obtain ⟨h', hh', h2⟩ := ext.disj h hh
    refine ⟨h', hh', ?_⟩
    have := (Gal Fav).mul_mem (gYFav h2) (gMFav h1)
    simpa [mul_assoc] using this
  · obtain ⟨Bs, hB⟩ := aw.mt
    refine ⟨Bs, fun P hP hO f hf => ?_⟩
    rw [← (isoK.2.2.2.2.2.2 f⁻¹ (gLK ((Gal L).inv_mem hf.1))).2]
    exact hB P hP hO f hf

end DeRhamReciprocity.N
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace FieldTowerConjugation
def TowerIsGaloisChain : Prop := ∀ L L' : Fld, FieldTower₃ L L' → Chain L L'
def ExistsDistinctBlockWeights : Prop := ∀ (p n s : ℕ) [Fact p.Prime], ∃ ab bb : Fin (s + 1) → ℤ, ab 0 = 0 ∧ bb 0 = 1 ∧
  (∀ t, ab t ≠ bb t ∧ ab t + bb t = 1) ∧
  ∀ j : Qb →+* Ql p, (symPowerProductWeights₂ (fun _ => 0) (fun t _ => ab t) (fun t _ => bb t) (kb n s) j).Nodup
def UnramifiedAeConjStable : Prop := ∀ (p m : ℕ) [Fact p.Prime] (M : Fld) (x : G) (Y : Rep m (Ol p)),
  (∀ g, g ∈ Gal M ↔ x⁻¹ * g * x ∈ Gal M) → AutomorphyLifting.UnrAe M Y → AutomorphyLifting.UnrAe M (cjR x Y)
def BigImageBasisChangeStable : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (r r' : Rep 2 (Ol p)) (C : GL (Fin 2) (Ol p)),
  (∀ g ∈ Gal K, r' g = C⁻¹ * r g * C) → (HasBigAdjointImage K r → HasBigAdjointImage K r') ∧
  ∀ A : Rep 2 (Ol p), (Sep K A r → Sep K A r') ∧ (Sep K r A → Sep K r' A)
def ConjugationIsInner : Prop := ∀ (p : ℕ) [Fact p.Prime] (L M : Fld) (x m m' : G) (Y : Rep 2 (Ol p)), GalOver L M → x ∈ Gal L →
  m ∈ Gal M → m' ∈ Gal M → IsRep (Gal M) Y →
  ∃ C : GL (Fin 2) (Ol p), ∀ g ∈ Gal M, cjR (m⁻¹ * x * m') Y g = C⁻¹ * cjR x Y g * C
end FieldTowerConjugation
end DeRhamReciprocity.N
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace TowerNormalityConjugate
variable {p n : ℕ} [Fact p.Prime]

theorem nf_of_fd {M : Fld} (h : Fd M) : NumberField M := by
  have : FiniteDimensional ℚ M := h.1.fd
  exact NumberField.mk

theorem norm_of {L M : Fld} (hg : GalOver L M) {s : G} (hs : s ∈ Gal L) :
    ∀ g, g ∈ Gal M ↔ s⁻¹ * g * s ∈ Gal M := by
  intro g
  constructor
  · intro h
    have := hg.2 _ (inv_mem hs) g h
    simpa using this
  · intro h
    have := hg.2 _ hs _ h
    simpa [mul_assoc] using this

theorem isRep_mono {m : ℕ} {H H' : Subgroup G} {r : Rep m (Ol p)} (h : IsRep H r) (hle : H' ≤ H) : IsRep H' r :=
  ⟨fun a ha b hb => h.1 a (hle ha) b (hle hb), h.2.mono hle⟩

theorem unramified_ae_of_attached {m : ℕ} {M : Fld} [NumberField M] {ι : Ql p ≃+* ℂ} {e : ℤ} {r : Rep m (Ol p)}
    {π : Cusp M (Fin m)} (h : AutomorphyLifting.E.IsAttachedHalfExponent π ι e r) : AutomorphyLifting.UnrAe M r := by
  obtain ⟨B, hB⟩ := h.2
  exact ⟨B, fun P hP hO => (hB P hP hO).2.1⟩

theorem gal_anti {K N : Fld} (h : K ≤ N) : Gal N ≤ Gal K :=
  IntermediateField.fixingSubgroup_antitone h

theorem conjRep_conjRep {m : ℕ} (s t : G) (r : Rep m (Ol p)) : cjR s (cjR t r) = cjR (s * t) r := by
  funext g
  simp only [cjR, mul_inv_rev, mul_assoc]

structure PartialBlockFrame (ι : Ql p ≃+* ℂ) (K Y : Fld) (r : Rep n (Ol p)) (c s : ℕ) (B₀ : Finset ℕ)
    (Ub : Fin (s + 1) → Set (Ideal Zb)) (Uw : Fin s → Set (Ideal Zb)) (ab bb : Fin (s + 1) → ℤ)
    (Yb : Fin (s + 1) → Rep 2 (Ol p)) (k : ℕ) (L M : Fld) [NumberField M] (σ : Fin c → G) : Prop where
  c1 : 1 < c
  s0 : 0 < s
  extL : Ext K L Y
  extM : Ext K M Y
  splitFieldPair₂ : SplitFieldPair p L M σ B₀
  lab : LabelledPlaces₂ r L M σ B₀ Ub Uw
  blk : ∀ t : Fin (s + 1), t.val < k → ∃ π, IsRankTwoBlock ι M (Ub t) (ab t) (bb t) (Yb t) π
  sep : ∀ i i' (t t' : Fin (s + 1)), t.val < k → t'.val < k → (i, t) ≠ (i', t') →
    Sep M (cjR (σ i) (Yb t)) (cjR (σ i') (Yb t'))
  pureOfLt : ∀ t : Fin (s + 1), t.val < k → IsPureOverPOpen ι 1 (Yb t)

end TowerNormalityConjugate
end DeRhamReciprocity.N
end
end
