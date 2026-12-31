import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.TransportAtP
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.PlaneCubicPointCounts
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.AlgebraicCharacters.LocalCharacters
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.EigenvaluesOfPowers
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.DisjointTowers
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.LocalToGlobal
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.LocalRestriction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.CharacterWeights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.TraceDifference
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
namespace ConjugateAssembly
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyCore DeRhamReciprocity.F.JointDensityFamily DeRhamReciprocity.F.GaloisTranslatesOfPrimes DeRhamReciprocity.F.InducedWeightsAssembly

theorem gal_anti {M M'' : Fld} (h : M ≤ M'') : Gal M'' ≤ Gal M := by
  intro g hg
  exact fun x => hg ⟨x.1, h x.2⟩

theorem choose_congr {α : Type} {P Q : α → Prop} (h : P = Q) (hp : ∃ x, P x) (hq : ∃ x, Q x) :
    Classical.choose hp = Classical.choose hq := by
  subst h
  rfl

theorem coset_iff {H : Subgroup G} {a b : G} (h : a⁻¹ * b ∈ H) (c : G) : a⁻¹ * c ∈ H ↔ b⁻¹ * c ∈ H := by
  constructor
  · intro hc
    convert mul_mem (inv_mem h) hc using 1
    group
  · intro hc
    convert mul_mem h hc using 1
    group

theorem self_mem (M : Fld) {I : Type} (σ : I → G) (i : I) : ∃ i', (σ i)⁻¹ * σ i' ∈ Gal M :=
  ⟨i, by rw [inv_mul_cancel]; exact one_mem _⟩

def rpc (M : Fld) {I : Type} (σ : I → G) (i : I) : I := Classical.choose (self_mem M σ i)

theorem inv_mul_cosetRep_mem (M : Fld) {I : Type} (σ : I → G) (i : I) : (σ i)⁻¹ * σ (rpc M σ i) ∈ Gal M :=
  Classical.choose_spec (self_mem M σ i)

theorem chosenCosetIndex_eq {M : Fld} {I : Type} {σ : I → G} {i i' : I} (h : (σ i)⁻¹ * σ i' ∈ Gal M) :
    rpc M σ i = rpc M σ i' :=
  choose_congr (funext fun x => propext (coset_iff h (σ x))) _ _

theorem cosetRep_cosetRep (M : Fld) {I : Type} (σ : I → G) (i : I) : rpc M σ (rpc M σ i) = rpc M σ i :=
  (chosenCosetIndex_eq (inv_mul_cosetRep_mem M σ i)).symm

def ChosenCosetIndex (M : Fld) {I : Type} (σ : I → G) : Type := {i : I // rpc M σ i = i}

instance (M : Fld) {I : Type} [Fintype I] (σ : I → G) : Fintype (ChosenCosetIndex M σ) := by
  unfold ChosenCosetIndex
  infer_instance

def sgM (M : Fld) {I : Type} (σ : I → G) : ChosenCosetIndex M σ → G := fun j => σ j.1

theorem idx_eq {M : Fld} {I : Type} {σ : I → G} {j j' : ChosenCosetIndex M σ} (h : (σ j.1)⁻¹ * σ j'.1 ∈ Gal M) : j = j' := by
  apply Subtype.ext
  rw [← j.2, ← j'.2]
  exact chosenCosetIndex_eq h

theorem cosetRepresentatives_intermediate {L M M'' : Fld} {I : Type} {σ : I → G} (hle : M ≤ M'') (hR : IsCosetRepresentativeSystem L M'' σ) :
    IsCosetRepresentativeSystem L M (sgM M σ) := by
  refine ⟨fun j => hR.1 j.1, fun g hg => ?_⟩
  obtain ⟨i, hi, -⟩ := hR.2 g hg
  have hi' : (σ i)⁻¹ * g ∈ Gal M := gal_anti hle hi
  refine ⟨⟨rpc M σ i, cosetRep_cosetRep M σ i⟩, ?_, ?_⟩
  · exact (coset_iff (inv_mul_cosetRep_mem M σ i) g).1 hi'
  · intro j hj
    have h2 : (σ (rpc M σ i))⁻¹ * g ∈ Gal M := (coset_iff (inv_mul_cosetRep_mem M σ i) g).1 hi'
    apply idx_eq
    show (σ j.1)⁻¹ * σ (rpc M σ i) ∈ Gal M
    have hj' : (σ j.1)⁻¹ * g ∈ Gal M := hj
    convert mul_mem hj' (inv_mem h2) using 1
    group

variable {p : ℕ} [Fact p.Prime]

theorem jointDensity_conjugate_blocks (h0 : JointDensityDichotomy) (h1 : JointDensityByDimension) (hJ : JointDensityConjugation) (hC : CjL) {s : ℕ} {I : Type} [Fintype I] {L M M'' : Fld}
    (hM : FiniteDimensional ℚ M'') (σ : I → G) (Y : Fin s → Rep 2 (Ol p)) (θ : G → (Ol p)ˣ)
    (hG : GalOver L M'') (hR : IsCosetRepresentativeSystem L M'' σ) (hY : ∀ t, IsRep (Gal M'') (Y t) ∧ HasBigAdjointImage M'' (Y t))
    (hθ : IsRep (Gal M'') (c1 θ))
    (hS : ∀ i i' t t', (t ≠ t' ∨ (σ i)⁻¹ * σ i' ∉ Gal M) → Sep M'' (cjR (σ i) (Y t)) (cjR (σ i') (Y t'))) :
    IsJointlyZariskiDense M'' (fam (sgM M σ) Y) (conjugateCharacters σ θ) := by
  refine hJ h0 h1 p M'' (ChosenCosetIndex M σ × Fin s) I (fam (sgM M σ) Y) (conjugateCharacters σ θ) hM ?_ ?_ ?_
  · intro q
    have := hC p 2 M'' (σ q.1.1) (Y q.2) hM (conj_mem hG (hR.1 q.1.1)) (hY q.2).1
    exact ⟨this.1, this.2.1 (hY q.2).2⟩
  · intro i
    rw [c1_chs_eq_cjR_c1]
    exact (hC p 1 M'' (σ i) (c1 θ) hM (conj_mem hG (hR.1 i)) hθ).1
  · intro q q' hq
    apply hS q.1.1 q'.1.1 q.2 q'.2
    by_cases ht : q.2 = q'.2
    · right
      intro hm
      exact hq (Prod.ext (idx_eq hm) ht)
    · exact Or.inl ht

theorem jointDensity_blocks_character (h0 : JointDensityDichotomy) (h1 : JointDensityByDimension) (hJ : JointDensityConjugation) (hC : CjL) {s : ℕ} {I : Type} [Fintype I] {L M'' : Fld}
    (hM : FiniteDimensional ℚ M'') (σ : I → G) (Y : Fin s → Rep 2 (Ol p)) (θ : G → (Ol p)ˣ)
    (hG : GalOver L M'') (hR : IsCosetRepresentativeSystem L M'' σ) (hY : ∀ t, IsRep (Gal M'') (Y t) ∧ HasBigAdjointImage M'' (Y t))
    (hθ : IsRep (Gal M'') (c1 θ))
    (hS : ∀ i t t', t ≠ t' → Sep M'' (cjR (σ i) (Y t)) (cjR (σ i) (Y t'))) :
    IsJointlyZariskiDense M'' Y (fun _ : Unit => θ) := by
  obtain ⟨i⟩ := nonempty_index_of_rps hR
  refine hJ h0 h1 p M'' (Fin s) Unit Y (fun _ => θ) hM hY (fun _ => hθ) ?_
  intro t t' htt
  have hs : (σ i)⁻¹ ∈ Gal L := inv_mem (hR.1 i)
  have hA := hC p 2 M'' (σ i) (Y t) hM (conj_mem hG (hR.1 i)) (hY t).1
  have hB := hC p 2 M'' (σ i)⁻¹ (cjR (σ i) (Y t)) hM (conj_mem hG hs) hA.1
  have := hB.2.2 _ rfl HEq.rfl (cjR (σ i) (Y t')) (hS i t t' htt)
  simpa [conjRep_inv_conjRep] using this

end ConjugateAssembly

open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyCore DeRhamReciprocity.F.JointDensityFamily DeRhamReciprocity.F.GaloisTranslatesOfPrimes DeRhamReciprocity.F.InducedWeightsAssembly ConjugateAssembly

theorem fillerCore_of_parts : T.FillerCoreOfParts := by
  intro hCI h0 h1 hJ hC hSP hRM hSD hSA hPA hPP hGB hJT hIX hReg hIrr p s D N _ ι L M M'' _ _ I _ σ Y πY w a b θ χ wθ aθ k eZ eB Z B μ hc hodd hZ hInd hB hZr hPol hμ
  have hfL : FiniteDimensional ℚ L := inferInstance
  have hfM : FiniteDimensional ℚ M'' := inferInstance
  have hle : M ≤ M'' := hc.le.2
  have hY : ∀ t, IsRep (Gal M'') (Y t) := fun t => isRep_mono (hc.rep t) (gal_anti hle)
  have hθ : IsRep (Gal M'') (c1 θ) := hc.autθ.att.1
  have jzF := jointDensity_conjugate_blocks (M := M) h0 h1 hJ hC hfM σ Y θ hc.gal hc.cosetRepresentatives (fun t => ⟨hY t, hc.big t⟩) hθ hc.sep
  have jzY := jointDensity_blocks_character h0 h1 hJ hC hfM σ Y θ hc.gal hc.cosetRepresentatives (fun t => ⟨hY t, hc.big t⟩) hθ
    (fun i t t' h => hc.sep i i t t' (Or.inl h))
  have hRs := cosetRepresentatives_intermediate hle hc.cosetRepresentatives
  have hRg : RegularElementsDense L B :=
    hReg hCI hSP hRM hSA p s D N L M M'' (ChosenCosetIndex M σ) I (sgM M σ) σ Y θ aθ k eZ eB Z B hfL hfM hc.le.1 hle hc.galM
      hc.gal hRs hc.cosetRepresentatives hZ hInd hB hZr hc.rep hθ hc.dR hodd jzF hc.ch
  have hIr : IsIrreducibleOnCyclotomicTower L B :=
    hIrr hCI hSA p s D N L M M'' (ChosenCosetIndex M σ) I (sgM M σ) σ Y θ aθ k eZ eB Z B hfL hfM hc.le.1 hle hc.galM
      hc.gal hRs hc.cosetRepresentatives hc.cyc hZ hInd hB hZr hc.rep hθ hc.dR hodd jzF hc.ch
  have hμi : ∀ j, (inducedWeights σ (symPowerProductWeights₂ aθ a b k) j).Nodup := fun j => (hμ j).1 ▸ (hμ j).2
  obtain ⟨-, -, Ψz, hAz, -⟩ := hPA p s D ι M'' Y πY w a b θ χ wθ aθ k eZ Z hc.fdM hc.aut hc.autθ hZ
    (nodup_of_ind σ _ (nonempty_index_of_rps hc.cosetRepresentatives) hμi) jzY
  obtain ⟨Ψ, hAΨ, -⟩ := hIX p N D ι L M'' I σ eB (wθ + ∑ t, k t * w t) (symPowerProductWeights₂ aθ a b k) Z B Ψz (pos_of_equiv eZ)
    hc.fdL hc.fdM hc.gal hc.cosetRepresentatives hInd hB hAz hμi (irreducible_of_irreducible_cyclotomicTower hIr)
  have hμe : μ = inducedWeights σ (symPowerProductWeights₂ aθ a b k) := funext fun j => (hμ j).1
  subst hμe
  refine ⟨Ψ, hAΨ, ?_, hRg, hIr, ?_⟩
  · exact (hPP p s D N L M'' I σ Y w θ wθ k eZ eB Z B _ hc.fdL hc.fdM hc.gal hc.gal' hc.cosetRepresentatives).2 hInd hB hPol
  · intro P hP hpP
    exact hGB p s D N ι L M'' I σ Y w θ wθ k eZ eB Z B P hc.fdL hc.fdM hc.gal hc.cosetRepresentatives hP hpP hZ hInd hB hZr hY hθ
      fun i => hc.pure _ (GaloisTranslatesOfPrimes.smul_max _ hP) (prime_not_mem_smul_ideal _ hpP)

end SemistableCompatibility
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace SemistableCompatibility
namespace RootExistence₂

theorem not_pow (p : ℕ) [hp : Fact p.Prime] (q : ℕ) (hq : 2 ≤ q) (b : ℚ_[p]) : b ^ q ≠ (p : ℚ_[p]) := by
  intro h
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hb : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at h
    exact hp0 h.symm
  have e := congrArg norm h
  rw [norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hb, ← zpow_natCast, ← zpow_mul,
    ← zpow_neg_one] at e
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have e2 : -b.valuation * (q : ℤ) = -1 := zpow_right_injective₀ (by positivity) h1.ne' e
  have e3 : b.valuation * (q : ℤ) = 1 := by linarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' e3 with ⟨-, h4⟩ | ⟨-, h4⟩ <;> omega

theorem roots_ex (p : ℕ) [Fact p.Prime] (q : ℕ) (hq : q.Prime) (β : Ql p) (hβ : β ^ q = (p : Ql p)) :
    ∃ s : Finset (Ql p), s.card = q ∧ ∀ x ∈ s, ∃ γ : PadicHodge.Γ p, γ β = x := by
  classical
  set f : ℚ_[p][X] := X ^ q - C (p : ℚ_[p]) with hf
  have irr : Irreducible f := X_pow_sub_C_irreducible_of_prime hq (not_pow p q hq.two_le)
  have mon : f.Monic := monic_X_pow_sub_C _ hq.ne_zero
  have ev : ∀ x : Ql p, x ^ q = (p : Ql p) → aeval x f = 0 := fun x hx => by
    simp [hf, hx]
  have mp : ∀ x : Ql p, x ^ q = (p : Ql p) → minpoly ℚ_[p] x = f := fun x hx =>
    (minpoly.eq_of_irreducible_of_monic irr (ev x hx) mon).symm
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have sep : f.Separable := separable_X_pow_sub_C _ (by exact_mod_cast hq.ne_zero) hp0
  refine ⟨(f.map (algebraMap ℚ_[p] (Ql p))).roots.toFinset, ?_, fun x hx => ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (nodup_roots sep.map), IsAlgClosed.card_roots_eq_natDegree,
      natDegree_map, hf, natDegree_X_pow_sub_C]
  · have h1 : aeval x f = 0 := by
      rw [Multiset.mem_toFinset, mem_roots (mon.map _).ne_zero, IsRoot, eval_map_algebraMap] at hx
      exact hx
    have hx' : x ^ q = (p : Ql p) := by
      have := h1
      simp only [hf, map_sub, map_pow, aeval_X, map_natCast] at this
      exact sub_eq_zero.1 this
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (Ql p)).1 ((mp x hx').trans (mp β hβ).symm)
    exact ⟨σ, hσ⟩

end RootExistence₂
open RootExistence₂ in
theorem embN : T.ManyNonconjugateEmbeddingsAtPlace := by
  classical
  intro p m _ P hP hp
  obtain ⟨q, hmq, hq⟩ := Nat.exists_infinite_primes (max m 2)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb) hq.pos
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {α} : Fld) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)
  obtain ⟨N, fdN, hKN, stab, -⟩ := CMBaseChange.exists_normalClosure_rat (IntermediateField.adjoin ℚ {α})
  have αN : α ∈ N := hKN (IntermediateField.mem_adjoin_simple_self ℚ α)
  refine ⟨N, fdN, ⟨bot_le, fun g _ h hh => mem_Gal.2 fun x hx => ?_⟩, fun K' _ hloc => ?_⟩
  · have h1 : h (g⁻¹ x) = g⁻¹ x := mem_Gal.1 hh _ (stab g⁻¹ x hx)
    change g (h (g⁻¹ x)) = x
    rw [h1]
    exact g.apply_symm_apply x
  obtain ⟨j₀, hj₀⟩ := (PadicHodge.trans p).ex P hP hp
  have hβ : j₀ α ^ q = (p : Ql p) := by rw [← map_pow, hα, map_natCast]
  obtain ⟨s, hs, hsγ⟩ := roots_ex p q hq (j₀ α) hβ
  choose! γ hγ using hsγ
  let J : Ql p → (Qb →+* Ql p) := fun x => j₀.comp (PadicHodge.res j₀ (γ x) : Qb →+* Qb)
  have hJ : ∀ x y, J x y = γ x (j₀ y) := fun x y => PadicHodge.res_spec j₀ (γ x) y
  have hJα : ∀ x ∈ s, J x α = x := fun x hx => (hJ x α).trans (hγ x hx)
  have hrange := (PadicHodge.trans p).range P j₀ hj₀
  refine ⟨s.image J, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hj
    intro y
    rw [hJ, PadicHodge.norm_gal]
    exact hj₀ y
  · rw [Finset.card_image_of_injOn fun x hx y hy e => by
      rw [← hJα x hx, ← hJα y hy, e], hs]
    omega
  · intro j hj j' hj' g hg e
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hj'
    have hg' : g = (PadicHodge.res j₀ (γ x))⁻¹ * PadicHodge.res j₀ (γ y) := by
      ext z
      have h1 : PadicHodge.res j₀ (γ y) z = PadicHodge.res j₀ (γ x) (g z) :=
        j₀.injective (congrArg (fun f : Qb →+* Ql p => f z) e)
      rw [AlgEquiv.mul_apply, h1]
      exact ((PadicHodge.res j₀ (γ x)).symm_apply_apply (g z)).symm
    have gD : g ∈ Dec P := by
      rw [hg', ← hrange]
      exact mul_mem (inv_mem ⟨_, rfl⟩) ⟨_, rfl⟩
    have gN : g ∈ Gal N := hloc ⟨gD, hg⟩
    have : y = x := by
      rw [← hJα y hy, ← hJα x hx, e]
      change J x (g α) = J x α
      rw [mem_Gal.1 gN α αN]
    rw [this]

end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F

namespace SphericalPurityWeightOne

theorem nat_mem_smul' (s : G) {P : Ideal Zb} {q : ℕ} (h : (q : Zb) ∈ P) : (q : Zb) ∈ s • P := by
  have h2 := Ideal.smul_mem_pointwise_smul s (q : Zb) P h
  have e : s • (q : Zb) = q := map_natCast (MulSemiringAction.toRingHom G Zb s) q
  rwa [e] at h2

theorem sph_pure (T : DeRhamReciprocity.SharedTransferHypotheses) (g0 : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {M : Fld} [NumberField M]
    {μ : HodgeTateWeightFamily p} {Y : Rep 2 (Ol p)} {π : Cusp M (Fin 2)} (fd : Fd M) (A : Aut M ι 1 μ Y π)
    (ir : Irr (Gal M) (gen Y)) {P : Ideal Zb} (hP : P.IsMaximal) (pP : (p : Zb) ∉ P) (sp : Sph π P) :
    Unram M P Y ∧ IsPureOfWeightAt ι M P Y 1 := by
  have A' : Aut M ι (AutomorphyLifting.E.hf 2) μ Y π := A
  have C := (g0 p 2 M ι π two_pos fd A'.conjSelfDual₂
    (DeRhamReciprocity.F.RegularAlgebraicPotUnramified.regularAlgebraicOfAutomorphic_holds p 2 ι M μ Y π two_pos fd A')).2 Y A'.att (DeRhamReciprocity.F.HeckePolynomialRoots₂.semisimple_of_irreducible₆ ir)
  have Fr := (C.2 P hP pP).1 sp
  have rm := DeRhamReciprocity.F.AlgebraicityRamanujanBound.ram T.win A' two_pos hP sp
  have q1 : 1 < GaloisComparison.qq M P := by have := hP; exact WeilDeligneTheory.one_lt_residueCard₁₃ M P
  have hq : (0 : ℝ) < GaloisComparison.qq M P := by exact_mod_cast (by omega : 0 < GaloisComparison.qq M P)
  refine ⟨Fr.1, M, le_rfl, inferInstance, fun φ hφ α ha => ⟨0, by norm_num, ?_, fun _ => rfl⟩⟩
  have hF := Fr.2 φ hφ
  rw [DeRhamReciprocity.F.HeckePolynomialRoots₂.gen_inv A'.att.1.1 hφ.1] at hF
  obtain ⟨a0, hi⟩ := DeRhamReciprocity.F.HeckePolynomialRoots₂.root_inv ha
  obtain ⟨s, hs, e⟩ := DeRhamReciprocity.F.HeckePolynomialRoots₂.root_hp ι.toRingHom hF hi
  have e2 : ‖ι α‖⁻¹ = ‖(GaloisComparison.qq M P : ℂ) ^ ((AutomorphyLifting.E.hf 2 : ℂ) / 2)‖ := by
    rw [← norm_inv, ← map_inv₀]
    change ‖ι.toRingHom α⁻¹‖ = _
    rw [e, norm_mul, rm s hs, mul_one]
  rw [show ((GaloisComparison.qq M P : ℕ) : ℂ) = ((GaloisComparison.qq M P : ℝ) : ℂ) by norm_cast,
    Complex.norm_cpow_eq_rpow_re_of_pos hq] at e2
  have h12 : (((AutomorphyLifting.E.hf 2 : ℤ) : ℂ) / 2).re = 1 / 2 := by norm_num [AutomorphyLifting.E.hf]
  rw [h12] at e2
  have e3 : ‖ι α‖ = ((GaloisComparison.qq M P : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by rw [← e2, inv_inv]
  rw [e3, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
  norm_num
  exact (Real.rpow_neg_one _).symm

end SphericalPurityWeightOne

open SphericalPurityWeightOne in
theorem stOffBc (Tl : DeRhamReciprocity.SharedTransferHypotheses) (g0 : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (ib : SemistableCompatibility.T.IrrBigB) : SemistableCompatibility.T.SteinbergBlockUnramifiedPure := by
  intro p _ ι M _ P₀ m ε Y π fd hp0 S M' hMM' fM' P hP pP
  have ns : ¬ Same (kp M) P₀ P := by
    rintro ⟨g, -, rfl⟩
    exact pP (nat_mem_smul' g hp0)
  have ir : Irr (Gal M) (gen Y) := ib p M Y S.big
  obtain ⟨hU, hPu⟩ := sph_pure Tl g0 fd S.aut ir hP pP (S.sph P hP ns)
  refine ⟨DeRhamReciprocity.F.PurityUnderExtension.isPureOfWeightAt_restrict hP pP S.aut.att.1 hPu, ?_⟩
  intro hnz
  have gM : Gal M' ≤ Gal M := IntermediateField.fixingSubgroup_antitone hMM'
  obtain ⟨g, ⟨⟨gI, gM'⟩, -⟩, hg⟩ := hnz M inferInstance
  exact hg (hU g ⟨gI, gM gM'⟩)

theorem bigUpG (h0 : DeRhamReciprocity.JointDensityDichotomy) (h1 : DeRhamReciprocity.JointDensityByDimension) : SemistableCompatibility.T.BigUpG := by
  intro p _ L M Yv Y _hL hM _hLM hAv _hMY hr hB
  refine ⟨Yv, hAv, le_rfl, fun L' _ _ hML' _ => ?_⟩
  have hMf : FiniteDimensional ℚ M := hM.1.fd
  exact ((h1 h0 p 2 2 M Y Y hMf hr hr hB).2.2.2 (M ⊔ L') le_sup_left hML'.1.fd).2

end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyCore DeRhamReciprocity.F.InducedTensorStatements₂
structure BlockwiseLocalData {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
    (b : Prop) where
  L : Fld
  M : Fld
  M'' : Fld
  M' : Fld
  [numberFieldBlockwise : NumberField L]
  [nM'' : NumberField M'']
  [nM' : NumberField M']
  D : ℕ
  d₂ : ℕ
  c : ℕ
  hd : d₂ = 2 * (2 * D) * n ^ 2
  hc : c = 2 * n * D * (2 * (2 * D) * n)
  σM : Fin (2 * n) → G
  σ₂ : Fin d₂ → G
  σ' : Fin c → G
  s : ℕ
  Yb : Fin s → Rep 2 (Ol p)
  πY : Fin s → Cusp M'' (Fin 2)
  w : Fin s → ℤ
  a : Fin s → (Qb →+* Ql p) → ℤ
  b' : Fin s → (Qb →+* Ql p) → ℤ
  ε : Fin s → ℤˣ
  k : Fin s → ℕ
  eZ : Fin D ≃ ∀ t, Fin (k t + 1)
  Z₀ : Rep D (Ol p)
  fdL : Fd L
  fdM : Fd M''
  le : L ≤ M ∧ M ≤ M''
  galM : GalOver L M
  galM' : GalOver (kp L) M
  gal : GalOver L M''
  gal' : GalOver (kp L) M''
  representativesBlockwise : IsCosetRepresentativeSystem L M σM
  secondCosetRepresentatives : IsCosetRepresentativeSystem M M'' σ₂
  cyc : ∀ g ∈ Gal L, ∃ h ∈ CyclotomicTowerGalois p L, h⁻¹ * g ∈ Gal M''
  rep : ∀ t, IsRep (Gal M) (Yb t)
  aut : ∀ t, Aut M'' ι (w t) (fun j => {a t j, b' t j}) (Yb t) (πY t)
  big : ∀ t, HasBigAdjointImage M'' (Yb t)
  sep : ∀ x x' t t', (t ≠ t' ∨ (productCosetRepresentatives σM σ₂ x)⁻¹ * productCosetRepresentatives σM σ₂ x' ∉ Gal M) →
    Sep M'' (cjR (productCosetRepresentatives σM σ₂ x) (Yb t)) (cjR (productCosetRepresentatives σM σ₂ x') (Yb t'))
  pos : 0 < s
  wtY : ∀ t j, a t j + b' t j = w t ∧ ∀ g ∈ Gal M, a t (j.comp (g : Qb →+* Qb)) = a t j ∧
    b' t (j.comp (g : Qb →+* Qb)) = b' t j
  weightAux : ∀ t, AutomorphyLifting.X.IsConjugateSymmetricWeights M'' (w t) (fun j => {a t j, b' t j})
  regZ : ∀ j j', (multisetSumset (μ j') (symPowerProductWeights₂ 0 a b' k j)).Nodup
  odd : ∃ t, ¬ 2 ∣ k t
  pol : ∀ t, HasPairingOfSign M'' (w t) (ε t) (Yb t)
  sgn : ∏ t, ε t ^ k t = 1
  pure : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (∀ t, IsPureOfWeightAt ι M'' P (Yb t) (w t)) ∧
    ∀ t t', InertiaImageInfinite M'' P (Yb t) → InertiaImageInfinite M'' P (Yb t') → t = t'
  drY : ∀ t, DrW M'' (fun j => {a t j, b' t j}) (Yb t)
  puY : ∀ t (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
    ∃ H ≤ PadicHodge.localGaloisComap j M'' P, IsOpen (H : Set (PadicHodge.Γ p)) ∧ IsWeilDelignePure ι (w t) H (PadicHodge.localPullbackRep j (Yb t))
  baseProduct : IsPrd (Gal M) 1 Yb k eZ Z₀
  rep₀ : IsRep (Gal M) Z₀
  ty : Ideal Zb → Fin (2 * n) → ℕ
  atb : ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
    ∃ J : Matrix (Fin n) (Fin n) ℤ,
      PadicHodge.SSt (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) ∧ PadicHodge.IsIntegralRepOn (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) ∧
      TyL J (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) ∧ (∀ i, 1 ≤ ty P i) ∧
      (∀ d : ℕ, (2 * rkJ J d : ℚ) = ∑ i, ((ty P i - d : ℕ) : ℚ) / ty P i) ∧
      ∀ i, (∀ t, PadicHodge.SSt (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) (Yb t))) ∧
          PadicHodge.DeR (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) (Yb t))) ∧
          PadicHodge.HasHT (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) (Yb t))) 1
            {a t (j.comp (σM i : Qb →+* Qb)), b' t (j.comp (σM i : Qb →+* Qb))}) ∧
        ∃ o : Option (Fin s), ty P i = o.elim 1 (fun t => k t + 1) ∧
          (∀ t, o = some t → TyL (jordanBlock₂ 2) (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) (Yb t))) ∧
            IsWeilDelignePure ι (w t) (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) (Yb t)))) ∧
          ∀ t, o ≠ some t → PadicHodge.Crys (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) (Yb t))) ∧
            IsWeilDelignePureZeroMonodromy ι (w t) (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) (Yb t)))
  locM : ∀ (P : Ideal Zb) i, P.IsMaximal → (p : Zb) ∈ P → ∀ g ∈ loc L P, (σM i)⁻¹ * g * σM i ∈ Gal M
  spl : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P ∧ loc L P ≤ Gal M'' ⊓ Gal M'
  emb : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ S : Finset (Qb →+* Ql p), (∀ j ∈ S, PadicHodge.Ind j P) ∧
    2 + (2 * n * d₂) ^ 3 ≤ S.card ∧ ∀ j ∈ S, ∀ j' ∈ S, ∀ g ∈ Gal L, j' = j.comp (g : Qb →+* Qb) → j' = j
  fd' : Fd M'
  secondTower : FieldTower₃ L M'
  galW : GalOver (kp L) M'
  mem' : ∀ i, σ' i ∈ CyclotomicTowerGalois p L
  reps' : ∀ g ∈ Gal L, ∃! i, (σ' i)⁻¹ * g ∈ Gal M'
  extL : Ext K L Y
  extM : Ext K M' Y
  irr' : IsIrreducibleOnCyclotomicTower M' r
  irr'' : IsIrreducibleOnCyclotomicTower M'' r
  mu : ContainsTwoPRootsOfUnity p L
  repr : IsRep (Gal L) r
  unr : AutomorphyLifting.UnrAe L r
  dr : DrW L μ r
  weightsAdmissible : AutomorphyLifting.X.IsConjugateSymmetricWeights L e μ
  polarisedCondition : b → IsSymmetricallyPolarised L e r
  jt : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∃ β : Multiset ℕ, HasJordanType L P r β ∧
    c • β = ∑ x, symPowerProductJordanType M'' ((productCosetRepresentatives σM σ₂ x)⁻¹ • P) Yb k D

namespace T
def GlobalHalfStatement : Prop := ExistsCyclicTowerOfDegree → AutomorphyLifting.T.Tow → BcX → ProductAndInducedRepsExist → SemistableLocalLaws → CjX → SteinbergBlockUnramifiedPure → BigUpG → PurityAscent →
  IrrBigB → SphericalCrystallinePure → CrystallineExactWeights (fun n => n = 2) → (∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p ∧ PadicHodge.T.WeilDeligneProperties p) → PolarisedDeformation.K.Fl → CycUp → ManyNonconjugateEmbeddingsAtPlace → DeRhamReciprocity.F.InducedTensorData.Hyp → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld)
  (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (b : Prop), 1 < n → Fd K → IsAvoidField K Y → IsRep (Gal K) r → SteinbergBlockData ι K Y e μ r b →
  Nonempty (BlockwiseLocalData ι K Y e μ r b)
def LocalHalfStatement : Prop := SemistableLocalLaws → (∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p ∧ PadicHodge.T.WeilDeligneProperties p) → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ)
  (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (b : Prop), 1 < n → BlockwiseLocalData ι K Y e μ r b → Nonempty (St4 ι K Y e μ r b)
theorem towerBaseChangeStep_of_halves (hg : GlobalHalfStatement) (hl : LocalHalfStatement) : TowerBaseChangeStep := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 p n _ ι K Y e μ r b hn hK hav hr d
  obtain ⟨d3⟩ := hg h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 p n ι K Y e μ r b hn hK hav hr d
  exact hl h5 h13 p n ι K Y e μ r b hn d3
end T
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F
namespace SuperincreasingSumInjective

theorem sumTri (v B : ℕ) (hv : v ≤ B) : (∑ d ∈ Finset.range B, (v - (d + 1))) * 2 = v * (v - 1) := by
  have h1 : ∑ d ∈ Finset.range B, (v - (d + 1)) = ∑ d ∈ Finset.range v, (v - 1 - d) := by
    rw [← Finset.sum_range_add_sum_Ico _ hv]
    rw [Finset.sum_eq_zero (s := Finset.Ico v B) (fun d hd => by simp at hd; omega)]
    simp only [add_zero]
    exact Finset.sum_congr rfl (fun d _ => by omega)
  rw [h1, Finset.sum_range_reflect (fun d => d) v]
  exact Finset.sum_range_id_mul_two v

theorem sum_type_sub_one_eq {ι : Type} [Fintype ι] {n : ℕ} (J : Matrix (Fin n) (Fin n) ℤ) (ty : ι → ℕ) (hty : ∀ i, 1 ≤ ty i)
    (h : ∀ d : ℕ, (2 * rkJ J d : ℚ) = ∑ i, ((ty i - d : ℕ) : ℚ) / ty i) :
    ∑ i, (ty i - 1) = 4 * ∑ d ∈ Finset.range (∑ i, ty i), rkJ J (d + 1) := by
  set B := ∑ i, ty i
  have hB : ∀ i, ty i ≤ B := fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have key : ∀ i, ∑ d ∈ Finset.range B, ((ty i - (d + 1) : ℕ) : ℚ) / ty i = ((ty i - 1 : ℕ) : ℚ) / 2 := by
    intro i
    rw [← Finset.sum_div, ← Nat.cast_sum]
    have hpos : (ty i : ℚ) ≠ 0 := by have := hty i; positivity
    have h2 : ((∑ d ∈ Finset.range B, (ty i - (d + 1)) : ℕ) : ℚ) = (ty i : ℚ) * ((ty i - 1 : ℕ) : ℚ) / 2 := by
      rw [eq_div_iff (by norm_num : (2:ℚ) ≠ 0)]; exact_mod_cast sumTri (ty i) B (hB i)
    rw [h2, mul_div_assoc, mul_div_cancel_left₀ _ hpos]
  have e : (4 * ∑ d ∈ Finset.range B, rkJ J (d + 1) : ℚ) = ∑ i, ((ty i - 1 : ℕ) : ℚ) := by
    have : ∀ d ∈ Finset.range B, (4 * rkJ J (d+1) : ℚ) = 2 * ∑ i, ((ty i - (d + 1) : ℕ) : ℚ) / ty i := by
      intro d _; rw [← h (d+1)]; ring
    push_cast
    rw [Finset.mul_sum, Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_comm,
      Finset.sum_congr rfl (fun i _ => key i), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  exact_mod_cast e.symm

theorem supInj {s : ℕ} (w : Fin s → ℤ) (c : Fin s → ℕ) (E : ℤ)
    (hw : ∀ t, E + ∑ u ∈ Finset.univ.filter (· < t), (c u : ℤ) * w u < w t) (hw0 : ∀ t, 0 ≤ w t)
    (y y' : Fin s → ℕ) (hy : ∀ t, y t ≤ c t) (hy' : ∀ t, y' t ≤ c t) (e e' : ℤ) (he : |e - e'| ≤ E)
    (h : e + ∑ t, (y t : ℤ) * w t = e' + ∑ t, (y' t : ℤ) * w t) : y = y' := by
  by_contra hne
  have hex : (Finset.univ.filter fun t => y t ≠ y' t).Nonempty := by
    obtain ⟨t, ht⟩ := Function.ne_iff.1 hne; exact ⟨t, by simp [ht]⟩
  set t := (Finset.univ.filter fun t => y t ≠ y' t).max' hex
  have ht : y t ≠ y' t := by have := Finset.max'_mem _ hex; simpa using this
  have hgt : ∀ u, t < u → y u = y' u := by
    intro u hu; by_contra hn
    have := Finset.le_max' (Finset.univ.filter fun t => y t ≠ y' t) u (by simpa using hn)
    exact absurd hu (not_lt.2 this)
  set D : Fin s → ℤ := fun u => ((y u : ℤ) - y' u) * w u with hD
  have hsum : ∑ u, D u = e' - e := by
    show ∑ u, ((y u : ℤ) - y' u) * w u = e' - e
    simp only [sub_mul, Finset.sum_sub_distrib]; linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (· < t) D
  have hrest : ∑ u ∈ Finset.univ.filter (fun u => ¬ u < t), D u = D t := by
    refine Finset.sum_eq_single_of_mem t (by simp) (fun u hu hne => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu
    simp [hD, hgt u (lt_of_le_of_ne hu (Ne.symm hne))]
  have hlow : |∑ u ∈ Finset.univ.filter (· < t), D u| ≤ ∑ u ∈ Finset.univ.filter (· < t), (c u : ℤ) * w u := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [hD]; dsimp only; rw [abs_mul, abs_of_nonneg (hw0 u)]
    refine mul_le_mul_of_nonneg_right ?_ (hw0 u)
    have a1 := hy u; have a2 := hy' u
    rw [abs_le]; constructor <;> omega
  have htop : w t ≤ |D t| := by
    rw [hD]; dsimp only; rw [abs_mul, abs_of_nonneg (hw0 t)]
    have : (1 : ℤ) ≤ |(y t : ℤ) - y' t| := by
      exact Int.one_le_abs (by omega)
    nlinarith [hw0 t]
  have hw1 := hw t
  have : |D t| ≤ |e - e'| + |∑ u ∈ Finset.univ.filter (· < t), D u| := by
    have e1 : D t = (e' - e) - ∑ u ∈ Finset.univ.filter (· < t), D u := by linarith
    rw [e1, abs_sub_comm e e']; exact abs_sub _ _
  linarith

theorem sumMap {α : Type} (s : Multiset ℤ) (t : Multiset α) (f : α → ℤ) :
    multisetSumset s (t.map f) = (s ×ˢ t).map (fun q => q.1 + f q.2) := by
  simp only [multisetSumset, SProd.sprod, Multiset.product, Multiset.map_bind, Multiset.map_map]
  rfl

end SuperincreasingSumInjective
end SemistableCompatibility

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F
namespace RegularWeights

open SuperincreasingSumInjective

theorem nodupLeft {s t : Multiset ℤ} (ht : t ≠ 0) (h : (multisetSumset s t).Nodup) : s.Nodup := by
  obtain ⟨-, hp⟩ := Multiset.nodup_bind.1 h
  obtain ⟨l, rfl, hl⟩ := hp
  refine Multiset.coe_nodup.2 (hl.imp fun {a b} hab => ?_)
  rintro rfl
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero ht
  exact Multiset.disjoint_left.1 hab (Multiset.mem_map_of_mem _ hz) (Multiset.mem_map_of_mem _ hz)

variable {p : ℕ} [Fact p.Prime]

theorem symPowerProductWeights₂_ne (an bn : Fin a → (Qb →+* Ql p) → ℤ) (kY : Fin a → ℕ) (j : Qb →+* Ql p) :
    symPowerProductWeights₂ 0 an bn kY j ≠ 0 := by
  simp only [symPowerProductWeights₂, ne_eq, Multiset.map_eq_zero, Finset.val_eq_zero]
  exact Finset.univ_nonempty.ne_empty

theorem nodup_sumset_symmetricProductWeights {a s : ℕ} (μ : HodgeTateWeightFamily p) (an bn : Fin a → (Qb →+* Ql p) → ℤ) (kY : Fin a → ℕ)
    (ms ks : Fin s → ℕ) (R : ℤ)
    (hreg : ∀ j j', (multisetSumset (μ j') (symPowerProductWeights₂ 0 an bn kY j)).Nodup)
    (hR : ∀ j j', ∀ x ∈ multisetSumset (μ j') (symPowerProductWeights₂ 0 an bn kY j), |x| ≤ R)
    (hw : ∀ t, 2 * R + ∑ u ∈ Finset.univ.filter (· < t), (ks u : ℤ) * (2 * ms u + 1) < 2 * ms t + 1) (j j' : Qb →+* Ql p) :
    (multisetSumset (μ j') (symPowerProductWeights₂ 0 (Fin.append an fun t _ => -(ms t : ℤ)) (Fin.append bn fun t _ => (ms t : ℤ) + 1)
      (Fin.append kY ks) j)).Nodup := by
  have hμ : (μ j').Nodup := nodupLeft (symPowerProductWeights₂_ne an bn kY j) (hreg j j')
  have h1 := hreg j j'
  simp only [symPowerProductWeights₂] at h1 hR ⊢
  simp only [sumMap] at h1 hR ⊢
  have inj1 := Multiset.inj_on_of_nodup_map h1
  refine Multiset.Nodup.map_on ?_ (Multiset.Nodup.product hμ Finset.univ.nodup)
  rintro ⟨c, x⟩ hx ⟨c', x'⟩ hx' hxx
  simp only [Multiset.mem_product, Finset.mem_val, Finset.mem_univ, and_true] at hx hx'
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right] at hxx
  let z : ∀ i : Fin a, Fin (kY i + 1) := fun i => ⟨x (Fin.castAdd s i), by
    have := (x (Fin.castAdd s i)).isLt; simpa using this⟩
  let z' : ∀ i : Fin a, Fin (kY i + 1) := fun i => ⟨x' (Fin.castAdd s i), by
    have := (x' (Fin.castAdd s i)).isLt; simpa using this⟩
  have mz : ∀ c ∈ μ j', ∀ y : ∀ i : Fin a, Fin (kY i + 1), (c, y) ∈ μ j' ×ˢ Finset.univ.val := fun c hc y => by
    simp [Multiset.mem_product, hc]
  set e := c + ∑ i : Fin a, (((kY i : ℤ) - (z i : ℕ)) * an i j + ((z i : ℕ) : ℤ) * bn i j) with he
  set e' := c' + ∑ i : Fin a, (((kY i : ℤ) - (z' i : ℕ)) * an i j + ((z' i : ℕ) : ℤ) * bn i j) with he'
  have be : |e| ≤ R := hR j j' e (Multiset.mem_map.2 ⟨(c, z), mz c hx z, by rw [he]; simp⟩)
  have be' : |e'| ≤ R := hR j j' e' (Multiset.mem_map.2 ⟨(c', z'), mz c' hx' z', by rw [he']; simp⟩)
  have hy : ∀ t, (x (Fin.natAdd a t) : ℕ) ≤ ks t := fun t => by
    have := (x (Fin.natAdd a t)).isLt; simp at this; omega
  have hy' : ∀ t, (x' (Fin.natAdd a t) : ℕ) ≤ ks t := fun t => by
    have := (x' (Fin.natAdd a t)).isLt; simp at this; omega
  have hw0 : ∀ t, (0 : ℤ) ≤ 2 * ms t + 1 := fun t => by positivity
  have dig := supInj (fun t => 2 * (ms t : ℤ) + 1) ks (2 * R) hw hw0 (fun t => x (Fin.natAdd a t))
    (fun t => x' (Fin.natAdd a t)) hy hy' e e' (by
      have := abs_sub e e'; linarith) (by
      simp only [he, he'] at *
      have e2 : ∀ y : ∀ u, Fin (Fin.append kY ks u + 1), ∑ t : Fin s, (((ks t : ℤ) - (y (Fin.natAdd a t) : ℕ)) *
          -(ms t : ℤ) + ((y (Fin.natAdd a t) : ℕ) : ℤ) * ((ms t : ℤ) + 1)) =
          ∑ t : Fin s, ((y (Fin.natAdd a t) : ℕ) : ℤ) * (2 * (ms t : ℤ) + 1) - ∑ t : Fin s, (ks t : ℤ) * ms t := by
        intro y; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ => by ring
      rw [e2 x, e2 x'] at hxx
      linarith)
  have hee : e = e' := by
    have e3 : ∀ t, (x (Fin.natAdd a t) : ℕ) = x' (Fin.natAdd a t) := fun t => congrFun dig t
    simp only [e3] at hxx
    simp only [he, he']
    linarith
  have hz := inj1 (c, z) (mz c hx z) (c', z') (mz c' hx' z') (by simpa [he, he'] using hee)
  simp only [Prod.mk.injEq] at hz
  obtain ⟨rfl, hz⟩ := hz
  refine Prod.ext rfl (funext fun u => ?_)
  induction u using Fin.addCases with
  | left i => exact Fin.ext (by have := congrArg (fun f => ((f i : ℕ))) hz; simpa [z, z'] using this)
  | right t => exact Fin.ext (congrFun dig t)

end RegularWeights
end SemistableCompatibility

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F
namespace SymmetricProductWeightBound

variable {p : ℕ} [Fact p.Prime]

theorem chainLe {K L : Fld} (h : Chain K L) : K ≤ L := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans hbc.1

theorem finEmb (L : Fld) [FiniteDimensional ℚ L] :
    ∃ S : Finset (Qb →+* Ql p), ∀ j, ∃ j₀ ∈ S, ∃ g ∈ Gal L, j = j₀.comp (g : Qb →+* Qb) := by
  have : Finite (G ⧸ Gal L) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal L)
  have := Fintype.ofFinite (G ⧸ Gal L)
  obtain ⟨j₁⟩ : Nonempty (Qb →+* Ql p) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] Ql p).toRingHom⟩
  refine ⟨Finset.univ.image fun q : G ⧸ Gal L => j₁.comp ((q.out : G) : Qb →+* Qb), fun j => ?_⟩
  obtain ⟨s, rfl⟩ := PadicHodge.exists_comp j₁ j
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Gal L) s
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (s : G ⧸ Gal L)), (h : G)⁻¹, inv_mem h.2, ?_⟩
  rw [hh]; ext x; simp

theorem absSum (an bn : (Qb →+* Ql p) → ℤ) (j : Qb →+* Ql p) :
    |an j| + |bn j| = (({an j, bn j} : Multiset ℤ).map abs).sum := by simp

theorem bound {a : ℕ} (L : Fld) [FiniteDimensional ℚ L] (μ : HodgeTateWeightFamily p) (an bn : Fin a → (Qb →+* Ql p) → ℤ)
    (kY : Fin a → ℕ) (hμ : ∀ τ, ∀ g ∈ Gal L, μ (τ.comp (g : Qb →+* Qb)) = μ τ)
    (hab : ∀ t τ, ∀ g ∈ Gal L, ({an t (τ.comp (g : Qb →+* Qb)), bn t (τ.comp (g : Qb →+* Qb))} : Multiset ℤ) =
      {an t τ, bn t τ}) :
    ∃ R : ℤ, 0 ≤ R ∧ ∀ j j', ∀ x ∈ multisetSumset (μ j') (symPowerProductWeights₂ 0 an bn kY j), |x| ≤ R := by
  obtain ⟨S, hS⟩ := finEmb (p := p) L
  set R₁ : ℤ := ∑ j₀ ∈ S, ((μ j₀).map abs).sum
  set R₂ : ℤ := ∑ j₀ ∈ S, ∑ t, (kY t : ℤ) * (|an t j₀| + |bn t j₀|)
  have n1 : ∀ j₀, 0 ≤ ((μ j₀).map abs).sum := fun j₀ =>
    Multiset.sum_nonneg fun x hx => by obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx; exact abs_nonneg y
  have n2 : ∀ j₀, 0 ≤ ∑ t, (kY t : ℤ) * (|an t j₀| + |bn t j₀|) := fun j₀ =>
    Finset.sum_nonneg fun t _ => by positivity
  refine ⟨R₁ + R₂, add_nonneg (Finset.sum_nonneg fun j₀ _ => n1 j₀) (Finset.sum_nonneg fun j₀ _ => n2 j₀), ?_⟩
  intro j j' x hx
  simp only [multisetSumset, Multiset.mem_bind, Multiset.mem_map, symPowerProductWeights₂] at hx
  obtain ⟨c, hc, _, ⟨z, -, rfl⟩, rfl⟩ := hx
  obtain ⟨j₀, hj₀, g, hg, rfl⟩ := hS j'
  obtain ⟨j₁, hj₁, g₁, hg₁, rfl⟩ := hS j
  rw [hμ _ g hg] at hc
  have b1 : |c| ≤ R₁ := by
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => n1 j) hj₀)
    exact Multiset.single_le_sum (fun x hx => by obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx; exact abs_nonneg y)
      _ (Multiset.mem_map_of_mem _ hc)
  have b2 : |∑ t, (((kY t : ℤ) - (z t : ℕ)) * an t (j₁.comp (g₁ : Qb →+* Qb)) +
      ((z t : ℕ) : ℤ) * bn t (j₁.comp (g₁ : Qb →+* Qb)))| ≤ R₂ := by
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => n2 j) hj₁)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    have e := congrArg (fun m : Multiset ℤ => (m.map abs).sum) (hab t j₁ g₁ hg₁)
    simp only [← absSum] at e
    have hz := (z t).isLt
    have h0 : (0 : ℤ) ≤ (kY t : ℤ) - (z t : ℕ) := by omega
    have h0' : ((z t : ℕ) : ℤ) ≤ kY t := by omega
    calc _ ≤ |((kY t : ℤ) - (z t : ℕ)) * an t (j₁.comp (g₁ : Qb →+* Qb))| +
          |((z t : ℕ) : ℤ) * bn t (j₁.comp (g₁ : Qb →+* Qb))| := abs_add_le _ _
      _ = ((kY t : ℤ) - (z t : ℕ)) * |an t (j₁.comp (g₁ : Qb →+* Qb))| +
          ((z t : ℕ) : ℤ) * |bn t (j₁.comp (g₁ : Qb →+* Qb))| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by positivity : (0:ℤ) ≤ ((z t : ℕ) : ℤ))]
      _ ≤ (kY t : ℤ) * (|an t (j₁.comp (g₁ : Qb →+* Qb))| + |bn t (j₁.comp (g₁ : Qb →+* Qb))|) := by
        nlinarith [abs_nonneg (an t (j₁.comp (g₁ : Qb →+* Qb))), abs_nonneg (bn t (j₁.comp (g₁ : Qb →+* Qb)))]
      _ = _ := by rw [e]
  calc |c + (0 + _)| ≤ |c| + |0 + _| := abs_add_le _ _
    _ ≤ R₁ + R₂ := by rw [zero_add]; exact add_le_add b1 b2

end SymmetricProductWeightBound
end SemistableCompatibility

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F
namespace PigeonholeSelection

def chooseMemAbove (S : ℕ → Set ℕ) (hS : ∀ n, (S n).Infinite) (n b : ℕ) : ℕ := Classical.choose ((hS n).exists_gt b)

theorem chooseMemAbove_mem_and_lt (S : ℕ → Set ℕ) (hS : ∀ n, (S n).Infinite) (n b : ℕ) :
    chooseMemAbove S hS n b ∈ S n ∧ b < chooseMemAbove S hS n b := Classical.choose_spec ((hS n).exists_gt b)

def oddWeightedPartialSum (S : ℕ → Set ℕ) (hS : ∀ n, (S n).Infinite) (k : ℕ → ℕ) (R : ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => oddWeightedPartialSum S hS k R n + k n * (2 * (chooseMemAbove S hS n (2 * R + oddWeightedPartialSum S hS k R n).toNat : ℤ) + 1)

theorem oddWeightedPartialSum_succ (S : ℕ → Set ℕ) (hS : ∀ n, (S n).Infinite) (k : ℕ → ℕ) (R : ℤ) (n : ℕ) :
    oddWeightedPartialSum S hS k R (n + 1) = oddWeightedPartialSum S hS k R n + k n * (2 * (chooseMemAbove S hS n (2 * R + oddWeightedPartialSum S hS k R n).toNat : ℤ) + 1) :=
  rfl

theorem oddWeightedPartialSum_nonneg (S : ℕ → Set ℕ) (hS : ∀ n, (S n).Infinite) (k : ℕ → ℕ) (R : ℤ) (n : ℕ) :
    0 ≤ oddWeightedPartialSum S hS k R n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [oddWeightedPartialSum_succ]; positivity

theorem oddWeightedPartialSum_monotone (S : ℕ → Set ℕ) (hS : ∀ n, (S n).Infinite) (k : ℕ → ℕ) (R : ℤ) :
    Monotone (oddWeightedPartialSum S hS k R) :=
  monotone_nat_of_le_succ fun n => by rw [oddWeightedPartialSum_succ]; have := oddWeightedPartialSum_nonneg S hS k R n; nlinarith

theorem select {s : ℕ} (S : Fin s → Set ℕ) (hS : ∀ t, (S t).Infinite) (ks : Fin s → ℕ) (hk : ∀ t, 1 ≤ ks t)
    (R : ℤ) (hR : 0 ≤ R) :
    ∃ ms : Fin s → ℕ, (∀ t, ms t ∈ S t) ∧ (∀ t, 1 ≤ ms t) ∧ Function.Injective ms ∧
      ∀ t, 2 * R + ∑ u ∈ Finset.univ.filter (· < t), (ks u : ℤ) * (2 * ms u + 1) < 2 * ms t + 1 := by
  let S' : ℕ → Set ℕ := fun n => if h : n < s then S ⟨n, h⟩ else Set.univ
  have hS' : ∀ n, (S' n).Infinite := fun n => by
    by_cases h : n < s
    · simp only [S', dif_pos h]; exact hS _
    · simp only [S', dif_neg h]; exact Set.infinite_univ
  let k' : ℕ → ℕ := fun n => if h : n < s then ks ⟨n, h⟩ else 0
  let T := oddWeightedPartialSum S' hS' k' R
  let m : ℕ → ℕ := fun n => chooseMemAbove S' hS' n (2 * R + T n).toNat
  have hm : ∀ n, m n ∈ S' n ∧ 2 * R + T n < m n := fun n => by
    obtain ⟨h1, h2⟩ := chooseMemAbove_mem_and_lt S' hS' n (2 * R + T n).toNat
    refine ⟨h1, ?_⟩
    have := Int.self_le_toNat (2 * R + T n)
    have : ((2 * R + T n).toNat : ℤ) < m n := by exact_mod_cast h2
    linarith
  have hT : ∀ n, T (n + 1) = T n + k' n * (2 * (m n : ℤ) + 1) := fun n => oddWeightedPartialSum_succ _ _ _ _ n
  have hsum : ∀ t : Fin s, ∑ u ∈ Finset.univ.filter (· < t), (ks u : ℤ) * (2 * m u + 1) = T t := by
    intro t
    have e1 : ∑ u ∈ Finset.univ.filter (· < t), (ks u : ℤ) * (2 * m u + 1) =
        ∑ u : Fin s, (fun n : ℕ => if n < t.val then (k' n : ℤ) * (2 * m n + 1) else 0) u.val := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [Fin.lt_def, k', dif_pos u.isLt]
    rw [e1, Fin.sum_univ_eq_sum_range (fun n : ℕ => if n < t.val then (k' n : ℤ) * (2 * m n + 1) else 0) s,
      ← Finset.sum_filter]
    have e2 : (Finset.range s).filter (· < t.val) = Finset.range t.val := by
      ext n; simp only [Finset.mem_filter, Finset.mem_range]; have := t.isLt; omega
    rw [e2]
    clear e1 e2
    induction (t : ℕ) with
    | zero => rfl
    | succ n ih => rw [Finset.sum_range_succ, ih, hT]
  refine ⟨fun t => m t, fun t => ?_, fun t => ?_, ?_, fun t => ?_⟩
  · have := (hm t).1; simpa [S', dif_pos t.isLt] using this
  · have h1 := (hm t).2; have h2 : 0 ≤ T t := oddWeightedPartialSum_nonneg S' hS' k' R t
    have h3 : (0 : ℤ) < m t := by linarith
    exact_mod_cast h3
  · refine StrictMono.injective fun u t hut => ?_
    have h1 := (hm t).2
    have h2 : T (u + 1) ≤ T t := oddWeightedPartialSum_monotone S' hS' k' R (Nat.succ_le_of_lt hut)
    have h3 := hT u
    have h4 := oddWeightedPartialSum_nonneg S' hS' k' R u
    have h5 : (1 : ℤ) ≤ k' u := by simp only [k', dif_pos u.isLt]; exact_mod_cast hk u
    have h6 : (0 : ℤ) ≤ m u := Nat.cast_nonneg _
    have : (m u : ℤ) < m t := by nlinarith
    exact_mod_cast this
  · rw [hsum t]; have := (hm t).2; have : (0 : ℤ) ≤ m t := Nat.cast_nonneg _; linarith

theorem pigeon {Q : ℕ → ℤˣ → Prop} (m₀ : ℕ) (h : ∀ m ≥ m₀, ∃ ε, Q m ε) :
    ∃ ε, {m | m₀ ≤ m ∧ Q m ε}.Infinite := by
  by_contra hne
  simp only [not_exists, Set.not_infinite] at hne
  have h1 := hne 1
  have h2 := hne (-1)
  refine Set.Ici_infinite m₀ ((h1.union h2).subset fun m hm => ?_)
  obtain ⟨ε, hε⟩ := h m hm
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact Or.inl ⟨hm, hε⟩
  · exact Or.inr ⟨hm, hε⟩

end PigeonholeSelection
end SemistableCompatibility

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F
namespace PrimeCover

theorem maxSmul (g : G) {Q : Ideal Zb} (h : Q.IsMaximal) : (g • Q).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g)

theorem natSmul (g : G) {Q : Ideal Zb} {m : ℕ} (h : (m : Zb) ∈ Q) : (m : Zb) ∈ g • Q :=
  Same.nat (k := ⊥) ⟨g, Gal_bot g, rfl⟩ h

theorem gal_realSubfield_antitone {L M : Fld} (h : L ≤ M) : Gal (kp M) ≤ Gal (kp L) := Gal_anti (DworkFamily.BrauerDescentCMFields.maximalRealSubfield_mono₂ h)

theorem gal_le_gal_realSubfield_self (L : Fld) : Gal L ≤ Gal (kp L) := Gal_anti inf_le_left

theorem eq_of_mul_inv_mem_gal {L M : Fld} {m : ℕ} {σ : Fin m → G} (hR : IsCosetRepresentativeSystem L M σ) (hG : GalOver L M) {i₁ i₂ : Fin m}
    (h : σ i₂ * (σ i₁)⁻¹ ∈ Gal M) : i₁ = i₂ := by
  have h1 : (σ i₁)⁻¹ * σ i₂ ∈ Gal M := by
    have := hG.2 _ (inv_mem (hR.1 i₁)) _ h
    have e : (σ i₁)⁻¹ * (σ i₂ * (σ i₁)⁻¹) * (σ i₁)⁻¹⁻¹ = (σ i₁)⁻¹ * σ i₂ := by group
    rwa [e] at this
  obtain ⟨i, -, hu⟩ := hR.2 (σ i₂) (hR.1 i₂)
  have a1 := hu i₁ h1
  have a2 := hu i₂ (by show (σ i₂)⁻¹ * σ i₂ ∈ Gal M; rw [inv_mul_cancel]; exact one_mem _)
  exact a1.trans a2.symm

theorem notSame {p : ℕ} {L M : Fld} (hL : Fd L) (hM : Fd M) (hLM : L ≤ M) (hG : GalOver L M)
    (hspl : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P ∧ loc L P ≤ Gal M)
    {Q : Ideal Zb} (hQ : Q.IsMaximal) (hp : (p : Zb) ∈ Q) {a b : G} (ha : a ∈ Gal L) (hb : b ∈ Gal L)
    (h : Same (kp M) (a • Q) (b • Q)) : b⁻¹ * a ∈ Gal M := by
  obtain ⟨g, hg, e⟩ := h
  have hx : b⁻¹ * g * a ∈ Dec Q := by
    show (b⁻¹ * g * a) • Q = Q
    rw [mul_smul, mul_smul, ← e, ← mul_smul, inv_mul_cancel, one_smul]
  have hgk : g ∈ Gal (kp L) := gal_realSubfield_antitone hLM hg
  have hxk : b⁻¹ * g * a ∈ Gal (kp L) :=
    mul_mem (mul_mem (gal_le_gal_realSubfield_self L (inv_mem hb)) hgk) (gal_le_gal_realSubfield_self L ha)
  have hxL : b⁻¹ * g * a ∈ Gal L := (hspl Q hQ hp).1 ⟨hx, hxk⟩
  have hgL : g ∈ Gal L := by
    have : g = b * (b⁻¹ * g * a) * a⁻¹ := by group
    rw [this]; exact mul_mem (mul_mem hb hxL) (inv_mem ha)
  have hgM : g ∈ Gal M := DworkFamily.BrauerDescentCMFields.cm_key hL hM hLM ⟨hg, hgL⟩
  have hxM : b⁻¹ * g * a ∈ Gal M := (hspl Q hQ hp).2 ⟨hx, hxL⟩
  have h2 : a⁻¹ * g⁻¹ * a⁻¹⁻¹ ∈ Gal M := hG.2 _ (inv_mem ha) _ (inv_mem hgM)
  have : b⁻¹ * a = (b⁻¹ * g * a) * (a⁻¹ * g⁻¹ * a⁻¹⁻¹) := by group
  rw [this]; exact mul_mem hxM h2

theorem cover {L M : Fld} {m : ℕ} {σ : Fin m → G} (hL : Fd L) (hLM : L ≤ M)
    (hR : IsCosetRepresentativeSystem L M σ) {z : G} (hz : z ∈ Gal (kp L)) : ∃ i, ∃ h ∈ Gal (kp M), z = h * (σ i)⁻¹ := by
  have key : ∀ w ∈ Gal L, ∃ i, w * σ i ∈ Gal M := fun w hw => by
    obtain ⟨i, hi, -⟩ := hR.2 w⁻¹ (inv_mem hw)
    refine ⟨i, ?_⟩
    have := inv_mem hi
    rwa [mul_inv_rev, inv_inv, inv_inv] at this
  by_cases hzL : z ∈ Gal L
  · obtain ⟨i, hi⟩ := key z hzL
    exact ⟨i, z * σ i, Gal_anti inf_le_left hi, by group⟩
  · obtain ⟨c, hc⟩ := DworkFamily.BrauerDescentCMFields.conj_ex
    have hcM : c ∈ Gal (kp M) := DworkFamily.BrauerDescentCMFields.conj_mem hc
    have hcL : c ∉ Gal L := hL.1.cx c hc
    have hw : c⁻¹ * z ∈ Gal L := hL.1.two _ (inv_mem (gal_realSubfield_antitone hLM hcM)) _ hz
      (fun h => hcL (by simpa using inv_mem h)) hzL
    obtain ⟨i, hi⟩ := key _ hw
    exact ⟨i, c * (c⁻¹ * z * σ i), mul_mem hcM (Gal_anti inf_le_left hi), by group⟩

theorem sameCover {L M : Fld} {m : ℕ} {σ : Fin m → G} (hL : Fd L) (hLM : L ≤ M)
    (hR : IsCosetRepresentativeSystem L M σ) {z : G} (hz : z ∈ Gal (kp L)) (Q : Ideal Zb) :
    ∃ i, Same (kp M) ((σ i)⁻¹ • Q) (z • Q) := by
  obtain ⟨i, h, hh, e⟩ := cover hL hLM hR hz
  exact ⟨i, h, hh, by rw [e, mul_smul]⟩

end PrimeCover
end SemistableCompatibility

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F
namespace SteinbergType

open PrimeCover

section
variable {p : ℕ} {L M : Fld} {n : ℕ} {σ : Fin (2 * n) → G} (hL : Fd L) (hM : Fd M) (hLM : L ≤ M) (hG : GalOver L M)
  (hspl : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P ∧ loc L P ≤ Gal M) (hR : IsCosetRepresentativeSystem L M σ)
  {T : Finset (Ideal Zb)} (hT : ∀ P ∈ T, P.IsMaximal ∧ (p : Zb) ∈ P)
  (hTu : ∀ P ∈ T, ∀ P' ∈ T, Same (kp L) P P' → P = P')
include hL hM hLM hG hspl hR hT hTu

theorem sameBlk {P₁ P₂ : Ideal Zb} (h₁ : P₁ ∈ T) (h₂ : P₂ ∈ T) {i₁ i₂ : Fin (2 * n)}
    (h : Same (kp M) ((σ i₁)⁻¹ • P₁) ((σ i₂)⁻¹ • P₂)) : P₁ = P₂ ∧ i₁ = i₂ := by
  have e12 : P₁ = P₂ := by
    obtain ⟨g, hg, e⟩ := h
    refine hTu P₁ h₁ P₂ h₂ ⟨σ i₂ * g * (σ i₁)⁻¹, ?_, ?_⟩
    · exact mul_mem (mul_mem (gal_le_gal_realSubfield_self L (hR.1 i₂)) (gal_realSubfield_antitone hLM hg)) (inv_mem (gal_le_gal_realSubfield_self L (hR.1 i₁)))
    · rw [mul_smul, mul_smul, ← e, ← mul_smul, mul_inv_cancel, one_smul]
  subst e12
  refine ⟨rfl, ?_⟩
  have := notSame hL hM hLM hG hspl (hT P₁ h₁).1 (hT P₁ h₁).2 (inv_mem (hR.1 i₁)) (inv_mem (hR.1 i₂)) h
  rw [inv_inv] at this
  exact eq_of_mul_inv_mem_gal hR hG this

variable {sS : ℕ} (b : Fin sS → {P // P ∈ T} × Fin (2 * n)) (hb : Function.Injective b)
include hb

theorem index_eq_of_same_place {Q : Ideal Zb} {t t' : Fin sS}
    (h : Same (kp M) ((σ (b t).2)⁻¹ • ((b t).1 : Ideal Zb)) Q)
    (h' : Same (kp M) ((σ (b t').2)⁻¹ • ((b t').1 : Ideal Zb)) Q) : t = t' := by
  obtain ⟨e1, e2⟩ := sameBlk hL hM hLM hG hspl hR hT hTu (b t).1.2 (b t').1.2 (h.trans h'.symm)
  exact hb (Prod.ext (Subtype.ext e1) e2)

theorem exists_perm_steinbergType_eq (ty : {P // P ∈ T} → Fin (2 * n) → ℕ) (ks : Fin sS → ℕ) (hty1 : ∀ x i, 1 ≤ ty x i)
    (hcov : ∀ x i, 2 ≤ ty x i → ∃ t, b t = (x, i)) (hks : ∀ t, ks t + 1 = ty (b t).1 (b t).2)
    (hks2 : ∀ t, 2 ≤ ty (b t).1 (b t).2)
    (x : {P // P ∈ T}) {z : G} (hz : z ∈ Gal (kp L)) :
    ∃ π : Equiv.Perm (Fin (2 * n)), ∀ i,
      steinbergBlockSize M (fun t => (σ (b t).2)⁻¹ • ((b t).1 : Ideal Zb)) ks ((σ i)⁻¹ • z • (x : Ideal Zb)) = ty x (π i) := by
  have hc : ∀ i, ∃ i', Same (kp M) ((σ i')⁻¹ • (x : Ideal Zb)) ((σ i)⁻¹ • z • (x : Ideal Zb)) := fun i => by
    rw [← mul_smul]
    exact sameCover hL hLM hR (mul_mem (inv_mem (gal_le_gal_realSubfield_self L (hR.1 i))) hz) _
  choose f hf using hc
  have hfi : Function.Injective f := by
    intro i₁ i₂ e
    have h12 : Same (kp M) ((σ i₁)⁻¹ • z • (x : Ideal Zb)) ((σ i₂)⁻¹ • z • (x : Ideal Zb)) :=
      (hf i₁).symm.trans (e ▸ hf i₂)
    have hzx : (z • (x : Ideal Zb)).IsMaximal := maxSmul z (hT _ x.2).1
    have := notSame hL hM hLM hG hspl hzx (natSmul z (hT _ x.2).2) (inv_mem (hR.1 i₁)) (inv_mem (hR.1 i₂)) h12
    rw [inv_inv] at this
    exact eq_of_mul_inv_mem_gal hR hG this
  have hfb : Function.Bijective f := Finite.injective_iff_bijective.1 hfi
  refine ⟨Equiv.ofBijective f hfb, fun i => ?_⟩
  simp only [Equiv.ofBijective_apply]
  unfold steinbergBlockSize
  by_cases h2 : 2 ≤ ty x (f i)
  · obtain ⟨t, ht⟩ := hcov x (f i) h2
    have hex : ∃ t, Same (kp M) ((σ (b t).2)⁻¹ • ((b t).1 : Ideal Zb)) ((σ i)⁻¹ • z • (x : Ideal Zb)) :=
      ⟨t, by rw [ht]; exact hf i⟩
    rw [dif_pos hex]
    have := index_eq_of_same_place hL hM hLM hG hspl hR hT hTu b hb (Classical.choose_spec hex) (by rw [ht]; exact hf i)
    rw [this, hks t, ht]
  · have hex : ¬ ∃ t, Same (kp M) ((σ (b t).2)⁻¹ • ((b t).1 : Ideal Zb)) ((σ i)⁻¹ • z • (x : Ideal Zb)) := by
      rintro ⟨t, ht⟩
      obtain ⟨e1, e2⟩ := sameBlk hL hM hLM hG hspl hR hT hTu (b t).1.2 x.2 (ht.trans (hf i).symm)
      have hbt : b t = (x, f i) := Prod.ext (Subtype.ext e1) e2
      have := hks2 t
      rw [hbt] at this
      exact h2 this
    rw [dif_neg hex]
    have := hty1 x (f i); omega
end

end SteinbergType
end SemistableCompatibility

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
namespace SteinbergBlockFamily
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F

variable {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}

structure BlkSt (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (st : Ideal Zb → Prop) (a b : (Qb →+* Ql p) → ℤ) (ε : ℤˣ)
    (A : Rep 2 (Ol p)) (π : Cusp M (Fin 2)) : Prop where
  aut : Aut M ι 1 (fun j => {a j, b j}) A π
  big : HasBigAdjointImage M A
  pol : HasPairingOfSign M 1 ε A
  dr : DrW M (fun j => {a j, b j}) A
  weightsAdmissible : AutomorphyLifting.X.IsConjugateSymmetricWeights M 1 (fun j => {a j, b j})
  wt : ∀ j, a j + b j = 1 ∧ ∀ g ∈ Gal M, a (j.comp (g : Qb →+* Qb)) = a j ∧ b (j.comp (g : Qb →+* Qb)) = b j
  sph : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ¬ st P → Sph π P
  steinbergAtMaximal : ∀ P : Ideal Zb, P.IsMaximal → st P → ∀ j, PadicHodge.Ind j P →
    PadicHodge.SSt (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j A) ∧ TyL (jordanBlock₂ 2) (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j A) ∧
      IsWeilDelignePure ι 1 (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j A)
  inv : ∀ g ∈ Gal M, ∀ P, st P → st (g • P)
  pure : ∀ M' : Fld, M ≤ M' → FiniteDimensional ℚ M' → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → IsPureOfWeightAt ι M' P A 1

theorem polE_of_polS {M : Fld} {A : Rep 2 (Ol p)} (h : IsSymmetricallyPolarised M 1 A) : HasPairingOfSign M 1 1 A := fun c hc => by
  obtain ⟨J, h1, h2, h3⟩ := h c hc
  refine ⟨J, by simpa using h1.eq, h2, fun g hg => ?_⟩
  have := h3 g hg
  norm_num at this ⊢
  exact this

def steinbergBlocks (d : SteinbergBlockData ι K Y e μ r b) : Fin (n - 1 + d.sS) → Rep 2 (Ol p) := Fin.append d.Yb d.Ys
def firstWeights (d : SteinbergBlockData ι K Y e μ r b) : Fin (n - 1 + d.sS) → (Qb →+* Ql p) → ℤ := Fin.append d.an fun t _ => -(d.ms t : ℤ)
def blockWeights₂ (d : SteinbergBlockData ι K Y e μ r b) : Fin (n - 1 + d.sS) → (Qb →+* Ql p) → ℤ :=
  Fin.append d.bn fun t _ => (d.ms t : ℤ) + 1
def expo (d : SteinbergBlockData ι K Y e μ r b) : Fin (n - 1 + d.sS) → ℕ := Fin.append (fun t => t.val + 1) d.ks
def blockSigns (d : SteinbergBlockData ι K Y e μ r b) : Fin (n - 1 + d.sS) → ℤˣ := Fin.append (fun _ => 1) d.ε
def stAt (d : SteinbergBlockData ι K Y e μ r b) (t : Fin (n - 1 + d.sS)) (P : Ideal Zb) : Prop :=
  ∃ u, t = Fin.natAdd (n - 1) u ∧ Same (kp d.M) (d.P₀ u) P

theorem fdOfM (d : St1 ι K Y e μ r b) : Fd d.M := d.extM.fd

theorem base_le_field (d : St1 ι K Y e μ r b) : K ≤ d.M := SymmetricProductWeightBound.chainLe d.extM.chain

theorem same_smul {F : Fld} {P Q : Ideal Zb} {g : G} (hg : g ∈ Gal F) (h : Same F P Q) : Same F P (g • Q) := by
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨g * x, mul_mem hg hx, (mul_smul g x P).symm⟩

theorem same_iff {F : Fld} {P Q : Ideal Zb} {g : G} (hg : g ∈ Gal F) : Same F P (g • Q) ↔ Same F P Q :=
  ⟨fun h => by simpa using same_smul (inv_mem hg) h, same_smul hg⟩

theorem exists_blkSt_steinbergBlocks (hoff : T.SteinbergBlockUnramifiedPure) (hK : Fd K) (d : SteinbergBlockData ι K Y e μ r b) (t : Fin (n - 1 + d.sS)) :
    ∃ π, @BlkSt p _ ι d.M d.nM (stAt d t) (firstWeights d t) (blockWeights₂ d t) (blockSigns d t) (steinbergBlocks d t) π := by
  have := d.nM
  have fM := (fdOfM d.toSt1).1.fd
  refine Fin.addCases (fun t => ?_) (fun t => ?_) t
  · simp only [firstWeights, blockWeights₂, blockSigns, steinbergBlocks, Fin.append_left]
    have B := d.blk t
    have ns : ∀ P, ¬ stAt d (Fin.castAdd d.sS t) P := by
      rintro P ⟨u, hu, -⟩
      have := congrArg Fin.val hu
      have := t.isLt
      simp at *; omega
    refine ⟨d.πY t, B.aut, B.big, polE_of_polS B.pol, fun P hP hp => ?_,
      ChainGaloisWeightsUp.weightCondition_mono hK (fdOfM d.toSt1) (base_le_field d.toSt1) (d.ab t).2.2,
      fun j => ⟨(d.ab t).2.1 j, fun g hg => d.anc t j g (Gal_anti (base_le_field d.toSt1) hg)⟩,
      fun P hP hp _ => B.sph P hP fun hU => (d.notOffAndPrimeToP t P hU).2 hp, fun P _ h => (ns P h).elim,
      fun _ _ P h => (ns P h).elim, fun M' _ fM' P hP hp => PurityUnderExtension.isPureOfWeightAt_restrict hP hp B.aut.att.1 (B.pure P hP hp)⟩
    obtain ⟨j, hj⟩ := (PadicHodge.trans p).ex P hP hp
    exact (d.crY t P j hP hp hj).2 P hP hp
  · simp only [firstWeights, blockWeights₂, blockSigns, steinbergBlocks, Fin.append_right]
    have B := d.isSteinbergBlock₂ t
    have hs : ∀ P, stAt d (Fin.natAdd (n - 1) t) P ↔ Same (kp d.M) (d.P₀ t) P := fun P =>
      ⟨fun ⟨u, hu, h⟩ => by rwa [Fin.natAdd_injective _ _ hu], fun h => ⟨t, rfl, h⟩⟩
    refine ⟨d.πs t, B.aut, B.big, B.pol, B.dr, fun τ => ⟨fun _ _ => rfl, fun _ _ _ => ?_⟩,
      fun j => ⟨by ring, fun _ _ => ⟨rfl, rfl⟩⟩, fun P hP _ h => B.sph P hP fun h' => h ((hs P).2 h'),
      fun P hP h => B.st P hP ((hs P).1 h),
      fun g hg P h => (hs _).2 (same_smul (Gal_anti (NormalClosureGalois.realSubfield_le _) hg) ((hs P).1 h)),
      fun M' hM' fM' P hP hp => (hoff p ι d.M _ _ _ _ _ (fdOfM d.toSt1) (d.p0 t).2 B M' hM' fM' P hP hp).1⟩
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
    rw [show (1 : ℤ) - -(d.ms t : ℤ) = d.ms t + 1 by ring, show (1 : ℤ) - ((d.ms t : ℤ) + 1) = -(d.ms t : ℤ) by ring]
    exact Multiset.pair_comm _ _

theorem sgn_all (d : SteinbergBlockData ι K Y e μ r b) : ∏ t, blockSigns d t ^ expo d t = 1 := by
  rw [Fin.prod_univ_add]
  simp only [blockSigns, expo, Fin.append_left, Fin.append_right, one_pow, Finset.prod_const_one, one_mul]
  exact d.sgn

theorem odd_all (hn : 1 < n) (d : SteinbergBlockData ι K Y e μ r b) : ∃ t, ¬ 2 ∣ expo d t :=
  ⟨Fin.castAdd d.sS ⟨0, by omega⟩, by simp only [expo, Fin.append_left]; omega⟩

theorem prod_fact : ∀ m : ℕ, ∏ t : Fin m, (t.val + 1 + 1) = (m + 1).factorial
  | 0 => by simp
  | m + 1 => by
    rw [Fin.prod_univ_castSucc, Nat.factorial_succ (m + 1), mul_comm]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [prod_fact m]

theorem card_all (hn : 1 < n) (d : SteinbergBlockData ι K Y e μ r b) :
    Fintype.card (∀ t, Fin (expo d t + 1)) = n.factorial * ∏ u, (d.ks u + 1) := by
  rw [Fintype.card_pi, Fin.prod_univ_add]
  simp only [expo, Fin.append_left, Fin.append_right, Fintype.card_fin]
  rw [prod_fact, show n - 1 + 1 = n by omega]

end SteinbergBlockFamily
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
namespace JordanTypeAscent
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F

open SteinbergBlockFamily NormalClosureGalois
variable {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}

theorem off_smul {P : Ideal Zb} (g : G) (hp : (p : Zb) ∉ P) : (p : Zb) ∉ g • P := fun h =>
  hp (by simpa using PrimeCover.natSmul g⁻¹ h)

theorem nz_left (hoff : T.SteinbergBlockUnramifiedPure) (d : SteinbergBlockData ι K Y e μ r b) {Q : Ideal Zb} (hQ : Q.IsMaximal) (hp : (p : Zb) ∉ Q)
    {t : Fin (n - 1 + d.sS)} (h : InertiaImageInfinite d.M Q (steinbergBlocks d t)) : ∃ u, t = Fin.castAdd d.sS u ∧ InertiaImageInfinite d.M Q (d.Yb u) := by
  have := d.nM
  revert h
  refine Fin.addCases (fun t => ?_) (fun t => ?_) t
  · intro h
    exact ⟨t, rfl, by simpa only [steinbergBlocks, Fin.append_left] using h⟩
  · intro h
    simp only [steinbergBlocks, Fin.append_right] at h
    exact ((hoff p ι d.M _ _ _ _ _ (fdOfM d.toSt1) (d.p0 t).2 (d.isSteinbergBlock₂ t) d.M le_rfl (fdOfM d.toSt1).1.fd Q hQ hp).2 h).elim

theorem block_index_eq_of_monodromy_ne_zero (hn : 1 < n) (d : St1 ι K Y e μ r b) {Q : Ideal Zb} (hQ : Q.IsMaximal) (hp : (p : Zb) ∉ Q)
    {t t' : Fin (n - 1)} (h : InertiaImageInfinite d.M Q (d.Yb t)) (h' : InertiaImageInfinite d.M Q (d.Yb t')) : t = t' := by
  let i : Fin (2 * n) := ⟨0, by omega⟩
  obtain ⟨β, -, hu, -⟩ := d.jt (d.σM i • Q) (PrimeCover.maxSmul _ hQ) (off_smul _ hp)
  exact hu i t t' (by rwa [inv_smul_smul]) (by rwa [inv_smul_smul])

theorem uniq (hoff : T.SteinbergBlockUnramifiedPure) (hn : 1 < n) (d : SteinbergBlockData ι K Y e μ r b) {Q : Ideal Zb} (hQ : Q.IsMaximal)
    (hp : (p : Zb) ∉ Q) {t t' : Fin (n - 1 + d.sS)} (h : InertiaImageInfinite d.M Q (steinbergBlocks d t)) (h' : InertiaImageInfinite d.M Q (steinbergBlocks d t')) :
    t = t' := by
  obtain ⟨u, rfl, hu⟩ := nz_left hoff d hQ hp h
  obtain ⟨u', rfl, hu'⟩ := nz_left hoff d hQ hp h'
  rw [block_index_eq_of_monodromy_ne_zero hn d.toSt1 hQ hp hu hu']

theorem symPowerProductJordanType_of_unique_monodromy {s : ℕ} {M : Fld} {Q : Ideal Zb} {A : Fin s → Rep 2 (Ol p)} (k : Fin s → ℕ) (D : ℕ) {t : Fin s}
    (h : InertiaImageInfinite M Q (A t)) (hu : ∀ t', InertiaImageInfinite M Q (A t') → t' = t) : symPowerProductJordanType M Q A k D = (D / (k t + 1)) • {k t + 1} := by
  have hx : ∃ t, InertiaImageInfinite M Q (A t) := ⟨t, h⟩
  unfold symPowerProductJordanType
  rw [dif_pos hx, hu _ (Classical.choose_spec hx)]

theorem symPowerProductJordanType_steinbergBlocks (hoff : T.SteinbergBlockUnramifiedPure) (hn : 1 < n) (d : SteinbergBlockData ι K Y e μ r b) {Q : Ideal Zb} (hQ : Q.IsMaximal)
    (hp : (p : Zb) ∉ Q) (E : ℕ) :
    symPowerProductJordanType d.M Q (steinbergBlocks d) (expo d) (n.factorial * E) = E • symPowerProductJordanType d.M Q d.Yb (fun t => t.val + 1) n.factorial := by
  by_cases hx : ∃ u, InertiaImageInfinite d.M Q (d.Yb u)
  · obtain ⟨u, hu⟩ := hx
    have hu' : InertiaImageInfinite d.M Q (steinbergBlocks d (Fin.castAdd d.sS u)) := by simpa only [steinbergBlocks, Fin.append_left] using hu
    rw [symPowerProductJordanType_of_unique_monodromy _ _ hu fun t' h => block_index_eq_of_monodromy_ne_zero hn d.toSt1 hQ hp h hu, symPowerProductJordanType_of_unique_monodromy _ _ hu' fun t' h => uniq hoff hn d hQ hp h hu']
    simp only [expo, Fin.append_left]
    have hd : u.val + 1 + 1 ∣ n.factorial := Nat.dvd_factorial (by omega) (by have := u.isLt; omega)
    rw [smul_smul, mul_comm n.factorial E, Nat.mul_div_assoc _ hd]
  · have hx' : ¬ ∃ t, InertiaImageInfinite d.M Q (steinbergBlocks d t) := fun ⟨t, ht⟩ => by
      obtain ⟨u, -, hu⟩ := nz_left hoff d hQ hp ht
      exact hx ⟨u, hu⟩
    unfold symPowerProductJordanType
    rw [dif_neg hx, dif_neg hx', Multiset.nsmul_replicate, mul_comm]

theorem exists_jordanType_smul_eq_sum_symPowerProduct (hoff : T.SteinbergBlockUnramifiedPure) (hn : 1 < n) (d : SteinbergBlockData ι K Y e μ r b) (hY : ∀ t, IsRep (Gal d.M) (steinbergBlocks d t))
    {L' M₂ : Fld} (fL' : FiniteDimensional ℚ L') (fM₂ : FiniteDimensional ℚ M₂) (hle : d.L ≤ L') {E D d₂ c : ℕ}
    (hD : D = n.factorial * E) (hd : d₂ = 2 * (2 * D) * n ^ 2) (hc : c = 2 * n * D * (2 * (2 * D) * n))
    {σ : Fin (2 * n) → G} {σ₂ : Fin d₂ → G} (hσ : ∀ i, (d.σM i)⁻¹ * σ i ∈ Gal d.M) (hσ₂ : ∀ y, σ₂ y ∈ Gal d.M)
    (P : Ideal Zb) (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) : ∃ β : Multiset ℕ, HasJordanType L' P r β ∧
      c • β = ∑ x, symPowerProductJordanType (d.M ⊔ L' ⊔ M₂) ((productCosetRepresentatives σ σ₂ x)⁻¹ • P) (steinbergBlocks d) (expo d) D := by
  obtain ⟨β, h1, -, h3⟩ := d.jt P hP hp
  refine ⟨β, ProductBaseChange.hasJordanType_of_le fL' hle h1, ?_⟩
  have key : ∀ x : Fin (2 * n) × Fin d₂, symPowerProductJordanType (d.M ⊔ L' ⊔ M₂) ((productCosetRepresentatives σ σ₂ x)⁻¹ • P) (steinbergBlocks d) (expo d) D =
      E • symPowerProductJordanType d.M ((d.σM x.1)⁻¹ • P) d.Yb (fun t => t.val + 1) n.factorial := fun x => by
    have e1 : (productCosetRepresentatives σ σ₂ x)⁻¹ • P = ((d.σM x.1)⁻¹ * σ x.1 * σ₂ x.2)⁻¹ • (d.σM x.1)⁻¹ • P := by
      rw [← mul_smul]; congr 1; simp only [productCosetRepresentatives]; group
    rw [e1, sup_assoc, ProductBaseChange.monodromyType_sup_smul inferInstance (fun t => (hY t).1) (mul_mem (hσ x.1) (hσ₂ x.2)), hD,
      symPowerProductJordanType_steinbergBlocks hoff hn d (PrimeCover.maxSmul _ hP) (off_smul _ hp)]
  simp only [key]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.smul_sum, ← Finset.smul_sum, ← h3, smul_smul, smul_smul, hc, hd, hD]
  congr 1
  ring

theorem sep_up (d : SteinbergBlockData ι K Y e μ r b) (hY : ∀ t, IsRep (Gal d.M) (steinbergBlocks d t))
    {L' M₂ : Fld} (fL' : FiniteDimensional ℚ L') (fM₂ : FiniteDimensional ℚ M₂) {d₂ : ℕ}
    {σ : Fin (2 * n) → G} {σ₂ : Fin d₂ → G} (hσ : ∀ i, (d.σM i)⁻¹ * σ i ∈ Gal d.M)
    (hσ₂ : ∀ y, σ₂ y ∈ Gal (d.M ⊔ L')) (x x' : Fin (2 * n) × Fin d₂) (t t' : Fin (n - 1 + d.sS))
    (h : t ≠ t' ∨ (productCosetRepresentatives σ σ₂ x)⁻¹ * productCosetRepresentatives σ σ₂ x' ∉ Gal (d.M ⊔ L')) :
    Sep (d.M ⊔ L' ⊔ M₂) (cjR (productCosetRepresentatives σ σ₂ x) (steinbergBlocks d t)) (cjR (productCosetRepresentatives σ σ₂ x') (steinbergBlocks d t')) := by
  have ne : (x.1, t) ≠ (x'.1, t') := by
    intro e1
    obtain ⟨e2, e3⟩ := Prod.mk.inj e1
    rcases h with h | h
    · exact h e3
    · apply h
      have : (productCosetRepresentatives σ σ₂ x)⁻¹ * productCosetRepresentatives σ σ₂ x' = (σ₂ x.2)⁻¹ * σ₂ x'.2 := by simp only [productCosetRepresentatives, e2]; group
      rw [this]; exact mul_mem (inv_mem (hσ₂ _)) (hσ₂ _)
  have e1 : ∀ x, productCosetRepresentatives σ σ₂ x = d.σM x.1 * ((d.σM x.1)⁻¹ * σ x.1 * σ₂ x.2) := fun x => by
    simp only [productCosetRepresentatives]; group
  have nm : ∀ i, ∀ z ∈ Gal d.M, (d.σM i)⁻¹ * z * d.σM i ∈ Gal d.M := fun i z hz => by
    simpa using d.galM.2 _ (inv_mem (d.cosetRepresentatives.1 i)) z hz
  rw [e1 x, e1 x', sup_assoc]
  exact ProductBaseChange.sepUp inferInstance (hY t).1 (hY t').1 (mul_mem (hσ _) (memSup.1 (hσ₂ _)).1)
    (mul_mem (hσ _) (memSup.1 (hσ₂ _)).1) (nm _) (nm _) (d.sepS _ _ _ _ ne)

end JordanTypeAscent
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
namespace CrystallineLocal
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F

open SteinbergBlockFamily NormalClosureGalois
variable {p : ℕ} [Fact p.Prime]

theorem finN (hFl : PolarisedDeformation.K.Fl) {F : Fld} (fF : FiniteDimensional ℚ F) (Φ : Ideal Zb → Fld → Prop)
    (h : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ k : Fld, FiniteDimensional ℚ k ∧ Φ P k) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ (∀ x : G, ∀ y ∈ Gal N, x * y * x⁻¹ ∈ Gal N) ∧
      ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → ∃ (P : Ideal Zb) (g : G) (k : Fld), g ∈ Gal F ∧ Q = g • P ∧
        P.IsMaximal ∧ (p : Zb) ∈ P ∧ k ≤ N ∧ FiniteDimensional ℚ k ∧ Φ P k := by
  obtain ⟨-, -, h3, -⟩ := hFl
  let D : Set (Ideal Zb) := {P | P.IsMaximal ∧ (p : Zb) ∈ P}
  obtain ⟨T, -, -, hTD, hout⟩ := h3 D F {p} ∅ fF
    (fun P hP => ⟨hP.1, fun h => h p (Finset.mem_singleton_self p) Fact.out hP.2⟩) ⟨by simp, by simp⟩ (by simp)
  choose kf fk hk using fun x : T => h x.1 (hTD x.1 x.2).1 (hTD x.1 x.2).2
  have : ∀ x, FiniteDimensional ℚ (kf x) := fk
  refine ⟨normalClosureRat (⨆ x, kf x), finiteDimensional_normalClosureRat _, conj_mem_gal_normalClosureRat _, fun Q hQ hp => ?_⟩
  have ho := hout Q ⟨hQ, hp⟩
  simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at ho
  obtain ⟨P, hP, g, hg, e⟩ := ho
  exact ⟨P, g, kf ⟨P, hP⟩, hg, e, (hTD P hP).1, (hTD P hP).2, (le_iSup kf _).trans (le_normalClosureRat _), fk _, hk ⟨P, hP⟩⟩

theorem embAll (hFl : PolarisedDeformation.K.Fl) (hE : T.ManyNonconjugateEmbeddingsAtPlace) (m : ℕ) : ∃ N : Fld, FiniteDimensional ℚ N ∧
    ∀ (L : Fld) (P : Ideal Zb), P.IsMaximal → (p : Zb) ∈ P → loc L P ≤ Gal N →
      ∃ S : Finset (Qb →+* Ql p), (∀ j ∈ S, PadicHodge.Ind j P) ∧ m ≤ S.card ∧
        ∀ j ∈ S, ∀ j' ∈ S, ∀ g ∈ Gal L, j' = j.comp (g : Qb →+* Qb) → j' = j := by
  obtain ⟨N, fN, nN, hN⟩ := finN (p := p) hFl (F := ⊥) inferInstance
    (fun P k => ∃ S : Finset (Qb →+* Ql p), (∀ j ∈ S, PadicHodge.Ind j P) ∧ m ≤ S.card ∧
      ∀ j ∈ S, ∀ j' ∈ S, ∀ g ∈ Gal k, j' = j.comp (g : Qb →+* Qb) → j' = j)
    (fun P hP hp => by
      obtain ⟨N, fN, -, h⟩ := hE p m P hP hp
      exact ⟨N, fN, h N fN inf_le_right⟩)
  refine ⟨N, fN, fun L Q hQ hp hl => ?_⟩
  obtain ⟨P, x, k, -, rfl, hP, hpP, hk, -, S, h1, h2, h3⟩ := hN Q hQ hp
  have inj : Function.Injective fun j : Qb →+* Ql p => j.comp ((x⁻¹ : G) : Qb →+* Qb) := fun j j' e => by
    have := congrArg (fun i : Qb →+* Ql p => i.comp (x : Qb →+* Qb)) e
    simp only [← ConjugateRestrictionWeights.comp_mul, inv_mul_cancel] at this
    ext z
    exact congrArg (fun i : Qb →+* Ql p => i z) this
  have ind : ∀ j ∈ S, PadicHodge.Ind (j.comp ((x⁻¹ : G) : Qb →+* Qb)) (x • P) := fun j hj =>
    PadicHodge.Ind.smul (by rw [inv_smul_smul]; exact h1 j hj)
  refine ⟨S.map ⟨_, inj⟩, ?_, by simpa using h2, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    exact ind i hi
  · intro j hj j' hj' g hg e
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    obtain ⟨i', hi', rfl⟩ := Finset.mem_map.1 hj'
    simp only [Function.Embedding.coeFn_mk] at e ⊢
    have hD : g ∈ Dec (x • P) := by
      have a1 := ind i hi
      have a2 := ind i' hi'
      rw [e] at a2
      have a3 : PadicHodge.Ind ((i.comp ((x⁻¹ : G) : Qb →+* Qb)).comp (g : Qb →+* Qb)) (g⁻¹ • x • P) :=
        PadicHodge.Ind.smul (by rw [smul_inv_smul]; exact a1)
      have e2 : g⁻¹ • x • P = x • P := Ideal.ext fun z => (a3 z).trans (a2 z).symm
      have : g⁻¹ ∈ Dec (x • P) := e2
      simpa using inv_mem this
    have hk' : x⁻¹ * g * x ∈ Gal k := by
      have := nN x⁻¹ g (hl ⟨hD, hg⟩)
      rw [inv_inv] at this
      exact Gal_anti hk this
    have : i' = i := h3 i hi i' hi' _ hk' (inj (by
      simp only [e, ← ConjugateRestrictionWeights.comp_mul, mul_inv_cancel_right]))
    rw [this]

theorem crysOne (hFl : PolarisedDeformation.K.Fl) (hMX : T.SphericalCrystallinePure) (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hW : PadicHodge.T.WeilDeligneProperties p) (hP : T.PurityLaws p)
    {ι : Ql p ≃+* ℂ} {M : Fld} [NumberField M] (fM : Fd M) {st : Ideal Zb → Prop} {a b : (Qb →+* Ql p) → ℤ} {ε : ℤˣ}
    {A : Rep 2 (Ol p)} {π : Cusp M (Fin 2)} (B : BlkSt ι M st a b ε A π) : ∃ N : Fld, FiniteDimensional ℚ N ∧
    ∀ (L : Fld) (Q : Ideal Zb) (j : Qb →+* Ql p), FiniteDimensional ℚ L → Q.IsMaximal → (p : Zb) ∈ Q → PadicHodge.Ind j Q →
      loc L Q ≤ Gal M → loc L Q ≤ Gal N → ¬ st Q →
      PadicHodge.Crys (PadicHodge.localGaloisComap j L Q) (PadicHodge.localPullbackRep j A) ∧ IsWeilDelignePureZeroMonodromy ι 1 (PadicHodge.localGaloisComap j L Q) (PadicHodge.localPullbackRep j A) := by
  obtain ⟨N, fN, nN, hN⟩ := finN (p := p) hFl fM.1.fd
    (fun P k => ¬ st P → ∃ (j₀ : Qb →+* Ql p) (H : Subgroup (PadicHodge.Γ p)), PadicHodge.Ind j₀ P ∧ PadicHodge.localGaloisComap j₀ k P ≤ H ∧
      PadicHodge.Crys H (PadicHodge.localPullbackRep j₀ A) ∧ IsWeilDelignePureZeroMonodromy ι 1 H (PadicHodge.localPullbackRep j₀ A))
    (fun P hP' hp => by
      by_cases hs : st P
      · exact ⟨M, fM.1.fd, fun h => (h hs).elim⟩
      obtain ⟨j₀, h₀⟩ := (PadicHodge.trans p).ex P hP' hp
      obtain ⟨H, -, hH⟩ := hMX p 2 ι M 1 _ A π two_pos fM B.aut (IrreducibleBigImage.irrBig_holds p M A B.big) P hP' hp
        (B.sph P hP' hp hs) j₀ h₀
      obtain ⟨r, hr, hr'⟩ := hH
      obtain ⟨H', hH', hc⟩ := ((hW.cris 2 H _ r 0 hr).1).2 rfl
      obtain ⟨k, -, fk, hle⟩ := ((PadicHodge.trans p).op P j₀ M h₀ fM.1.fd).2.2 H' hc.1.1
      refine ⟨k, fk, fun _ => ⟨j₀, H', h₀, hle, hc, ?_⟩⟩
      exact (hP.res ι 1 2 H H' _ _ 1 1 hc.1.1 (fun g hg => by simpa using hH' hg) (fun g _ => by simp)).2.1
        ⟨r, hr, hr'⟩)
  refine ⟨N, fN, fun L Q j fL hQ hp hj hM hl hs => ?_⟩
  obtain ⟨P, g, k, hg, rfl, hP', -, hk, -, h⟩ := hN Q hQ hp
  obtain ⟨j₀, H, h₀, hle, hc, hu⟩ := h fun h' => hs (B.inv g hg P h')
  obtain ⟨s, h1, h2⟩ := CyclotomicMultiplicativity.move' B.aut.att.1 hg hP' h₀ hj hM hk nN hl hle
  have op := LocalGroupBaseChange.isOpen_localSubgroup₂ fL hj
  exact ⟨(hL.res 2 H _ _ _ _ s op h1 h2).1 hc, (hP.res ι 1 2 H _ _ _ _ s op h1 h2).2.1 hu⟩

theorem locOne (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {ι : Ql p ≃+* ℂ} {M : Fld} [NumberField M] {st : Ideal Zb → Prop}
    {a b : (Qb →+* Ql p) → ℤ} {ε : ℤˣ} {A : Rep 2 (Ol p)} {π : Cusp M (Fin 2)} (B : BlkSt ι M st a b ε A π)
    {L : Fld} {Q : Ideal Zb} {j : Qb →+* Ql p} (fL : FiniteDimensional ℚ L) (hQ : Q.IsMaximal) (hp : (p : Zb) ∈ Q)
    (hj : PadicHodge.Ind j Q) (hM : loc L Q ≤ Gal M)
    (hc : ¬ st Q → PadicHodge.Crys (PadicHodge.localGaloisComap j L Q) (PadicHodge.localPullbackRep j A) ∧ IsWeilDelignePureZeroMonodromy ι 1 (PadicHodge.localGaloisComap j L Q) (PadicHodge.localPullbackRep j A)) :
    (PadicHodge.SSt (PadicHodge.localGaloisComap j L Q) (PadicHodge.localPullbackRep j A) ∧ PadicHodge.DeR (PadicHodge.localGaloisComap j L Q) (PadicHodge.localPullbackRep j A) ∧
      PadicHodge.HasHT (PadicHodge.localGaloisComap j L Q) (PadicHodge.localPullbackRep j A) 1 {a j, b j}) ∧
    (st Q → TyL (jordanBlock₂ 2) (PadicHodge.localGaloisComap j L Q) (PadicHodge.localPullbackRep j A) ∧ IsWeilDelignePure ι 1 (PadicHodge.localGaloisComap j L Q) (PadicHodge.localPullbackRep j A)) := by
  have hle : PadicHodge.localGaloisComap j L Q ≤ PadicHodge.localGaloisComap j M Q := Subgroup.comap_mono (le_inf inf_le_left hM)
  have R := ConjugateRestrictionWeights.type_and_pure_of_restrict_conj hL (LocalGroupBaseChange.isOpen_localSubgroup₂ fL hj) hle (ρ := PadicHodge.localPullbackRep j A) (ρ' := PadicHodge.localPullbackRep j A) 1
    (fun g _ => by simp)
  have hd := (B.dr Q hQ hp).2 j hj
  refine ⟨⟨?_, R.2.1 hd.1, R.2.2.1 hd.1 _ hd.2⟩, fun hs => ?_⟩
  · by_cases hs : st Q
    · exact R.1 (B.steinbergAtMaximal Q hQ hs j hj).1
    · exact PadicHodge.semistable_of_crystalline (hc hs).1
  · exact ⟨R.2.2.2.1 _ (B.steinbergAtMaximal Q hQ hs j hj).2.1, R.2.2.2.2 ι 1 (B.steinbergAtMaximal Q hQ hs j hj).2.2⟩

end CrystallineLocal
end SemistableCompatibility
end
end
