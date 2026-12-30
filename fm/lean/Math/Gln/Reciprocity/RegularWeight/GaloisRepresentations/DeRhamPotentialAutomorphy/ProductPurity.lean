import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.PairConstruction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.TensorPurity
import Gln.Reciprocity.RegularWeight.EllipticCurves.MonodromyOverP.SL2Triples
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.SeparationClauses
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.WeightChangeLifting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.EllipticMonodromy
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.ClebschGordan
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.GradedRanks
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.EigenspaceDimensions
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
section

open scoped Matrix Kronecker Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace SymProductPurity
open SemistableCompatibility (IsWeilDelignePure)
open DeRhamReciprocity.N.InducedRepProperties.SymTensorMatrix
namespace PurityPermutation
variable {p : ℕ} [Fact p.Prime]

def permMatrixGL {n : ℕ} (σ : Fin n ≃ Fin n) : GL (Fin n) (PadicHodge.Qp p) :=
  ⟨σ.toPEquiv.toMatrix, σ.symm.toPEquiv.toMatrix,
    by rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm, Equiv.toPEquiv_refl,
      PEquiv.toMatrix_refl],
    by rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self, Equiv.toPEquiv_refl,
      PEquiv.toMatrix_refl]⟩

theorem pure_perm (hP : SemistableCompatibility.T.PurityLaws p) {ι : Ql p ≃+* ℂ} {w : ℤ} {n : ℕ} {K : Subgroup (PadicHodge.Γ p)}
    (oK : IsOpen (K : Set (PadicHodge.Γ p))) {ρ τ : PadicHodge.LRep p n} (σ : Fin n ≃ Fin n)
    (h : ∀ g ∈ K, ∀ u v, (τ g).val u v = (ρ g).val (σ u) (σ v)) (hρ : IsWeilDelignePure ι w K ρ) : IsWeilDelignePure ι w K τ := by
  refine (hP.res ι w n K K ρ τ (permMatrixGL σ) 1 oK (fun g hg => by simpa using hg) (fun g hg => Units.ext ?_)).1 hρ
  simp only [inv_one, one_mul, mul_one, Units.val_mul]
  change (τ g).val = σ.toPEquiv.toMatrix * (ρ g).val * σ.symm.toPEquiv.toMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext u v
  simp [h g hg u v]

theorem base (hP : SemistableCompatibility.T.PurityLaws p) {ι : Ql p ≃+* ℂ} {K : Subgroup (PadicHodge.Γ p)} (oK : IsOpen (K : Set (PadicHodge.Γ p)))
    {χ : PadicHodge.LRep p 1} {w₀ : ℤ} (pχ : IsWeilDelignePure ι w₀ K χ) {D : ℕ} (k : Fin 0 → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1))
    (y : Fin 0 → PadicHodge.LRep p 2) (τ : PadicHodge.LRep p D)
    (h : ∀ g ∈ K, (τ g).val = (χ g).val 0 0 • prM k e (fun t => (y t g).val)) : IsWeilDelignePure ι w₀ K τ := by
  have hD : D = 1 := by simpa using Fintype.card_congr e
  subst hD
  refine pure_perm hP oK (Equiv.refl _) (fun g hg u v => ?_) pχ
  rw [h g hg]
  simp [prM, Subsingleton.elim u 0, Subsingleton.elim v 0]

end PurityPermutation
end SymProductPurity
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Kronecker Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace SymProductPurity
open SemistableCompatibility (IsWeilDelignePure)
open DeRhamReciprocity.N.InducedRepProperties.SymTensorMatrix
namespace SymProductPurityStep
variable {p : ℕ} [Fact p.Prime]

theorem step (hL : SemistableCompatibility.T.SemistableLocalLaws) {ι : Ql p ≃+* ℂ} {K : Subgroup (PadicHodge.Γ p)} (oK : IsOpen (K : Set (PadicHodge.Γ p)))
    {χ : PadicHodge.LRep p 1} {w₀ : ℤ} {s : ℕ}
    (ih : ∀ (D : ℕ) (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (y : Fin s → PadicHodge.LRep p 2) (τ : PadicHodge.LRep p D)
      (w : Fin s → ℤ), (∀ t, IsWeilDelignePure ι (w t) K (y t)) →
      (∀ g ∈ K, (τ g).val = (χ g).val 0 0 • prM k e (fun t => (y t g).val)) → IsWeilDelignePure ι (w₀ + ∑ t, (k t : ℤ) * w t) K τ)
    (D : ℕ) (k : Fin (s + 1) → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (y : Fin (s + 1) → PadicHodge.LRep p 2)
    (τ : PadicHodge.LRep p D) (w : Fin (s + 1) → ℤ) (hy : ∀ t, IsWeilDelignePure ι (w t) K (y t))
    (h : ∀ g ∈ K, (τ g).val = (χ g).val 0 0 • prM k e (fun t => (y t g).val)) :
    IsWeilDelignePure ι (w₀ + ∑ t, (k t : ℤ) * w t) K τ := by
  let k' : Fin s → ℕ := fun t => k t.succ
  let D' := Fintype.card (∀ t : Fin s, Fin (k' t + 1))
  let e' : Fin D' ≃ ∀ t : Fin s, Fin (k' t + 1) := (Fintype.equivFin _).symm
  let τ' : PadicHodge.LRep p D' := fun g => DeRhamReciprocity.N.InducedRepProperties.TwistEigenbasis.smulGL (DeRhamReciprocity.N.InducedRepProperties.TwistEigenbasis.unit00 (χ g)).unit
    (symTensorGL k' e' fun t => y t.succ g)
  have p' := ih D' k' e' (fun t => y t.succ) τ' (fun t => w t.succ) (fun t => hy t.succ) (fun g _ => rfl)
  let S : PadicHodge.LRep p (k 0 + 1) := fun g => PhiModuleTheory.G.SymmetricPowerMatrixProperties.symPowerGL (k 0) (y 0 g)
  have pS := ((hL p).2.2.2.2.2.1 (k 0) K (y 0) S (fun g _ => rfl)).2.2.2.1 ι (w 0) (hy 0)
  let T : PadicHodge.LRep p ((k 0 + 1) * D') := fun g =>
    Units.map (Matrix.reindexAlgEquiv (PadicHodge.Qp p) (PadicHodge.Qp p) finProdFinEquiv).toMulEquiv.toMonoidHom
      (Matrix.GeneralLinearGroup.kronecker (S g) (τ' g))
  have pT := SemistableCompatibility.pureTensorProduct_of_weilDeligneLaws (hL p).2.1 ι _ _ _ _ K S τ' T (fun g _ => rfl) pS p'
  have hD : D = (k 0 + 1) * D' := by
    have := Fintype.card_congr (e.trans (DeRhamReciprocity.N.TameMonodromyBlock.sp k))
    simpa [D', k'] using this
  subst hD
  let σ : Fin ((k 0 + 1) * D') ≃ Fin ((k 0 + 1) * D') :=
    (e.trans (DeRhamReciprocity.N.TameMonodromyBlock.sp k)).trans (((Equiv.refl _).prodCongr e'.symm).trans finProdFinEquiv)
  have hent : ∀ g ∈ K, ∀ u v, (τ g).val u v = (T g).val (σ u) (σ v) := by
    intro g hg u v
    have sp_app : ∀ x : (∀ t, Fin (k t + 1)), DeRhamReciprocity.N.TameMonodromyBlock.sp k x = (x 0, fun t : Fin s => x t.succ) := fun _ => rfl
    rw [h g hg]
    change _ = (Matrix.reindex finProdFinEquiv finProdFinEquiv ((S g).val ⊗ₖ (τ' g).val)) (σ u) (σ v)
    simp [Matrix.reindex_apply, Matrix.kroneckerMap_apply, σ, S, τ', DeRhamReciprocity.N.InducedRepProperties.TwistEigenbasis.smulGL_val, symTensorGL_val,
      prM, PhiModuleTheory.G.SymmetricPowerMatrixProperties.symPowerGL_val, sp_app, e', Fin.prod_univ_succ, k']
    ring
  have pτ := PurityPermutation.pure_perm (hL p).2.2.2.1 oK σ hent pT
  have eq : w₀ + ∑ t, (k t : ℤ) * w t = ↑(k 0) * w 0 + (w₀ + ∑ t, ↑(k' t) * w t.succ) := by
    rw [Fin.sum_univ_succ]; ring
  rw [eq]; exact pτ

end SymProductPurityStep

theorem symProductIsPure_of (hL : SemistableCompatibility.T.SemistableLocalLaws) : SymProductIsPure := by
  intro p _ ι s D k e K χ y τ w₀ w oK pχ hy h
  revert D k e y τ w hy h
  induction s with
  | zero =>
    intro D k e y τ w _ h
    simpa using PurityPermutation.base (hL p).2.2.2.1 oK pχ k e y τ h
  | succ s ih =>
    intro D k e y τ w hy h
    exact SymProductPurityStep.step hL oK ih D k e y τ w hy h

end SymProductPurity
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
namespace DeRhamClosure
namespace InducedPurity
open DeRhamReciprocity.N.InducedRepProperties
variable {p N d : ℕ} [Fact p.Prime] {I : Type} [Fintype I]

theorem res_comp (j : Qb →+* Ql p) (s : G) (γ : PadicHodge.Γ p) :
    PadicHodge.res (j.comp (s : Qb →+* Qb)) γ = s⁻¹ * PadicHodge.res j γ * s :=
  AlgEquiv.ext fun x => (j.comp (s : Qb →+* Qb)).injective (by rw [PadicHodge.res_spec]; simp [PadicHodge.res_spec])

theorem blk (L M : Fld) (σ : I → G) (e : Fin N ≃ I × Fin d) (Z : Rep d (Ol p)) (B : Rep N (Ol p))
    (hR : IsCosetRepresentativeSystem L M σ) (hB : IsInducedInBasis L M σ e Z B)
    (hspl : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → loc L Q ≤ Gal M)
    (P : Ideal Zb) (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (j : Qb →+* Ql p) :
    SemistableCompatibility.IsBlk (PadicHodge.localGaloisComap j L P : Set (PadicHodge.Γ p)) e (fun i => PadicHodge.localPullbackRep (j.comp (σ i : Qb →+* Qb)) Z) (PadicHodge.localPullbackRep j B) := by
  intro γ hγ s t
  have hg : PadicHodge.res j γ ∈ loc L P := hγ
  obtain ⟨⟨a, b⟩, hes⟩ : ∃ x, e s = x := ⟨_, rfl⟩
  obtain ⟨⟨a', b'⟩, het⟩ : ∃ x, e t = x := ⟨_, rfl⟩
  have hs := hB _ (Subgroup.mem_inf.1 hg).2 s t
  rw [hes, het] at hs
  simp only [hes, het]
  by_cases h : a = a'
  · subst h
    rw [if_pos (InducedDeRham.diag L M σ hR hspl P hP hp _ hg a)] at hs
    simp [PadicHodge.localPullbackRep, gen, hs, res_comp]
  · rw [if_neg h]
    have hn : (σ a)⁻¹ * PadicHodge.res j γ * σ a' ∉ Gal M := fun h' =>
      h (InducedLocalBlocks.off_diag L M σ hR _ a a' (InducedDeRham.diag L M σ hR hspl P hP hp _ hg a) h')
    rw [if_neg hn] at hs
    simp [PadicHodge.localPullbackRep, gen, hs]

theorem isPureOverP_induced (hPL : SemistableCompatibility.T.PurityLaws p) (hBL : SemistableCompatibility.T.FiniteDirectSumLaws p) (ι : Ql p ≃+* ℂ) (w : ℤ) (L M : Fld) (σ : I → G)
    (e : Fin N ≃ I × Fin d) (Z : Rep d (Ol p)) (B : Rep N (Ol p)) (hR : IsCosetRepresentativeSystem L M σ) (hB : IsInducedInBasis L M σ e Z B)
    (hspl : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → loc L Q ≤ Gal M) (fL : FiniteDimensional ℚ L)
    (hZ : IsPureOverP ι M w Z) : IsPureOverP ι L w B := by
  intro P hP hp j hj
  have hQ := fun i => InducedDeRham.inv_smul_isMaximal_and_mem P hP hp (σ i)
  choose H _ ho hpu using fun i => hZ _ (hQ i).1 (hQ i).2 (j.comp (σ i : Qb →+* Qb)) (LarsenPink.Ind.comp hj (σ i))
  have oH : IsOpen ((PadicHodge.localGaloisComap j L P ⊓ ⨅ i, H i : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) := by
    simp only [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (LarsenPink.isOpen_localGaloisSubgroup hj L).inter (isOpen_iInter_of_finite ho)
  refine ⟨PadicHodge.localGaloisComap j L P ⊓ ⨅ i, H i, inf_le_left, oH, ?_⟩
  refine (hBL I N d _ e (fun i => PadicHodge.localPullbackRep (j.comp (σ i : Qb →+* Qb)) Z) (PadicHodge.localPullbackRep j B) oH (fun γ hγ s t =>
    blk L M σ e Z B hR hB hspl P hP hp j γ (Subgroup.mem_inf.1 hγ).1 s t)).2.2.2.1 ι w fun i => ?_
  refine (hPL.res ι w d (H i) _ _ _ 1 1 oH (fun g hg => ?_) (fun g _ => by simp)).1 (hpu i)
  simpa using (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hg).2) i

end InducedPurity
end DeRhamClosure
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open DeRhamReciprocity.N.InducedRepProperties.SymTensorMatrix
namespace BlockPurity
variable {p : ℕ} [Fact p.Prime]

theorem isPureOverP_of_isPrd (hL : SemistableCompatibility.T.SemistableLocalLaws) (hX : SemistableCompatibility.T.SphericalCrystallinePure) {ι : Ql p ≃+* ℂ} {M : Fld} [NumberField M] (hM : Fd M)
    {s D : ℕ} {θ : G → (Ol p)ˣ} {χ : Cusp M (Fin 1)} {wθ : ℤ} {aθ : (Qb →+* Ql p) → ℤ} {Y : Fin s → Rep 2 (Ol p)}
    {k : Fin s → ℕ} {e : Fin D ≃ ∀ t, Fin (k t + 1)} {Z : Rep D (Ol p)}
    (haut : Aut M ι wθ (fun j => {aθ j}) (c1 θ) χ) (hsph : IsSphericalOverP p χ) (hY : ∀ t, IsPureOverPOpen ι 1 (Y t))
    (hPr : IsPrd (Gal M) θ Y k e Z) : DeRhamReciprocity.DeRhamPotentialAutomorphy.IsPureOverP ι M (wθ + ∑ t, k t) Z := by
  intro P hP hpP j hj
  obtain ⟨Hθ, hHθ, h0⟩ := hX p 1 ι M wθ (fun j => {aθ j}) (PolarisedDeformation.c1 θ) χ one_pos hM haut
    (DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamClosure.RankOneIrreducible.irr_one _ _) P hP hpP (hsph P hP hpP) j hj
  have pθ := (hL p).2.2.2.1.of0 ι wθ 1 Hθ _ h0
  have oθ : IsOpen (Hθ : Set (PadicHodge.Γ p)) := by
    obtain ⟨R, hW, -⟩ := h0
    obtain ⟨H', -, hO, hle, -⟩ := hW.2
    exact Subgroup.isOpen_mono hle hO
  choose HY oY pY using fun t => hY t P j hP hpP hj
  let K : Subgroup (PadicHodge.Γ p) := Hθ ⊓ ⨅ t, HY t
  have oK : IsOpen (K : Set (PadicHodge.Γ p)) := by
    change IsOpen ((Hθ : Set (PadicHodge.Γ p)) ∩ ((⨅ t, HY t : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)))
    rw [Subgroup.coe_iInf]
    exact oθ.inter (isOpen_iInter_of_finite oY)
  have hPur := DeRhamReciprocity.DeRhamPotentialAutomorphy.SymProductPurity.symProductIsPure_of hL p ι s D k e K (PadicHodge.localPullbackRep j (PolarisedDeformation.c1 θ)) (fun t => PadicHodge.localPullbackRep j (Y t))
    (PadicHodge.localPullbackRep j Z) wθ (fun _ => 1) oK (DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamClosure.PurityTensor.pure_le (hL p).2.2.2.1 pθ inf_le_left oK)
    (fun t => DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamClosure.PurityTensor.pure_le (hL p).2.2.2.1 (pY t) (inf_le_right.trans (iInf_le _ t)) oK)
    (fun g hg => InducedRepProperties.SymProductWeights.generic_product_val_eq_smul hPr (hHθ hg.1).2)
  refine ⟨K, inf_le_left.trans hHθ, oK, ?_⟩
  convert hPur using 2
  simp

theorem blockProperties_of_jointDensity_aux (hL : SemistableCompatibility.T.SemistableLocalLaws) (hX : SemistableCompatibility.T.SphericalCrystallinePure) (h0 : JointDensityDichotomy) (h1 : JointDensityByDimension) : PolarisedBlockPureOverP := by
  intro p _ ι M _ B₀ U a b Y π hM hU hB P j hP hp hj
  have hr : IsRep (Gal M) Y := hB.aut.att.1
  have hI : Irr (Gal M) (gen Y) := (h1 h0 p 2 2 M Y Y hM.1.fd hr hr hB.big).2.1 M le_rfl hM.1.fd
  obtain ⟨H, -, h0'⟩ := hX p 2 ι M 1 _ Y π two_pos hM hB.aut hI P hP hp (hB.sph P hP fun h => hU P h hp) j hj
  refine ⟨H, ?_, (hL p).2.2.2.1.of0 ι 1 2 H _ h0'⟩
  obtain ⟨R, hW, -⟩ := h0'
  obtain ⟨H', -, hO, hle, -⟩ := hW.2
  exact Subgroup.isOpen_mono hle hO

theorem inducedBlockPureOverP_of (hL : SemistableCompatibility.T.SemistableLocalLaws) (hX : SemistableCompatibility.T.SphericalCrystallinePure) : InducedBlockPureOverP := by
  intro p s D N _ ι L M _ I _ σ B₀ U Y πY a b θ χ aθ k eZ eB Z B hF _hN hY haut hsph hPr hB _ _
  have fL : FiniteDimensional ℚ L := hF.fdL.1.fd
  have hspl : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → loc L Q ≤ Gal M :=
    fun Q hQ hq => (hF.spl Q hQ (Or.inr hq)).2
  have hZ := BlockPurity.isPureOverP_of_isPrd hL hX hF.fdM haut hsph hY hPr
  have hBp := DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamClosure.InducedPurity.isPureOverP_induced (hL p).2.2.2.1 (hL p).2.2.2.2.1 ι _ L M σ eB Z B hF.cosetRepresentatives hB hspl fL hZ
  intro P j hP hp hj
  obtain ⟨H, -, hO, hH⟩ := hBp P hP hp j hj
  exact ⟨H, hO, by simpa using hH⟩

end BlockPurity
end DeRhamReciprocity.N
end
end
section

noncomputable section
namespace DeRhamReciprocity.N

theorem inducedBlockPureOverP_of_locS_matX (hL : SemistableCompatibility.T.SemistableLocalLaws) (hX : SemistableCompatibility.T.SphericalCrystallinePure) : InducedBlockPureOverP := BlockPurity.inducedBlockPureOverP_of hL hX

theorem blockProperties_of_jointDensity (hL : SemistableCompatibility.T.SemistableLocalLaws) (hX : SemistableCompatibility.T.SphericalCrystallinePure) (h0 : JointDensityDichotomy) (h1 : JointDensityByDimension) : PolarisedBlockPureOverP := BlockPurity.blockProperties_of_jointDensity_aux hL hX h0 h1

end DeRhamReciprocity.N

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
namespace WeilDeligneType

variable {p : ℕ} [Fact p.Prime]

theorem isWeilDeligne_mono {n : ℕ} {H H' : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n}
    {r : PadicHodge.Γ p → Matrix (Fin n) (Fin n) (PadicHodge.Qp p)} {N : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)}
    (h : PadicHodge.IsWeilDeligneRepOf H ρ r N) (hle : H' ≤ H) (ho : IsOpen (H' : Set (PadicHodge.Γ p))) : PadicHodge.IsWeilDeligneRepOf H' ρ r N := by
  obtain ⟨⟨_, hm, hc⟩, K, W, hK, hKH, ha, hN, hr⟩ := h
  refine ⟨⟨ho, fun a ha' b hb => hm a (hle ha') b (hle hb), hc.mono hle⟩, K ⊓ H', W, ?_, inf_le_right,
    fun g hg => ha g (Subgroup.mem_inf.1 hg).1, hN, fun g hg => hr g (hle hg)⟩
  rw [Subgroup.coe_inf]
  exact hK.inter ho

theorem localJordanType_mono {n : ℕ} {H H' : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n} {J : Matrix (Fin n) (Fin n) ℤ}
    (h : SemistableCompatibility.TyL J H ρ) (hle : H' ≤ H) (ho : IsOpen (H' : Set (PadicHodge.Γ p))) : SemistableCompatibility.TyL J H' ρ := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, isWeilDeligne_mono hr hle ho⟩

theorem isTen_pull {m m' : ℕ} (j : Qb →+* Ql p) (r : Rep m (Ol p)) (r' : Rep m' (Ol p)) (H : Set (PadicHodge.Γ p)) :
    SemistableCompatibility.IsTensorOn H (PadicHodge.localPullbackRep j r) (PadicHodge.localPullbackRep j r') (PadicHodge.localPullbackRep j (tn r r')) := by
  intro g _
  ext i k
  simp [PadicHodge.localPullbackRep, SemistableCompatibility.reindexedKronecker₂, gen, tn, Matrix.GeneralLinearGroup.kronecker, Matrix.kroneckerMap_apply]

theorem jordanType_of_rank_pow {m : ℕ} (hW : SemistableCompatibility.T.WeilDeligneLaws p) {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p m}
    {J : Matrix (Fin m) (Fin m) ℤ} {β : Multiset ℕ} {r : PadicHodge.Γ p → Matrix (Fin m) (Fin m) (PadicHodge.Qp p)}
    (hr : PadicHodge.IsWeilDeligneRepOf H ρ r (J.map (Int.castRingHom _))) (h0 : 0 ∉ β)
    (hk : ∀ i, SemistableCompatibility.rkJ J i = (β.map (· - i)).sum) :
    PureGradingSl2Type.TyR (J.map (Int.castRingHom (PadicHodge.Qp p))) β := by
  have nil := (hW.str _ _ _ _ _ hr).1
  have rk := ((hW.jordanForm (PadicHodge.Qp p) m _ 0 nil).2.2 J).2
  refine ⟨nil, h0, ?_, fun i => by rw [rk i, hk i]⟩
  have := hk 0
  rw [← rk 0, pow_zero, Matrix.rank_one, Fintype.card_fin] at this
  simpa using this.symm

theorem exists_tyL_tensor_wts_eq_sumM {m m' : ℕ} (hW : SemistableCompatibility.T.WeilDeligneLaws p) {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p m}
    {ρ' : PadicHodge.LRep p m'} {τ : PadicHodge.LRep p (m * m')} {J : Matrix (Fin m) (Fin m) ℤ}
    {J' : Matrix (Fin m') (Fin m') ℤ} {β β' : Multiset ℕ}
    (ht : SemistableCompatibility.IsTensorOn (H : Set (PadicHodge.Γ p)) ρ ρ' τ) (hT : SemistableCompatibility.TyL J H ρ) (hT' : SemistableCompatibility.TyL J' H ρ')
    (h0 : 0 ∉ β) (hk : ∀ i, SemistableCompatibility.rkJ J i = (β.map (· - i)).sum)
    (h0' : 0 ∉ β') (hk' : ∀ i, SemistableCompatibility.rkJ J' i = (β'.map (· - i)).sum) :
    ∃ (J'' : Matrix (Fin (m * m')) (Fin (m * m')) ℤ) (β'' : Multiset ℕ), SemistableCompatibility.TyL J'' H τ ∧ 0 ∉ β'' ∧
      (∀ i, SemistableCompatibility.rkJ J'' i = (β''.map (· - i)).sum) ∧ blockWeights₃ β'' = multisetSumset (blockWeights₃ β) (blockWeights₃ β') := by
  obtain ⟨r, hr⟩ := hT
  obtain ⟨r', hr'⟩ := hT'
  have tR := jordanType_of_rank_pow hW hr h0 hk
  have tR' := jordanType_of_rank_pow hW hr' h0' hk'
  obtain ⟨Fm, Hm, hT1, hD1⟩ := PureGradingSl2Type.jacobsonMorozovForType_holds _ m _ β tR
  obtain ⟨Fm', Hm', hT1', hD1'⟩ := PureGradingSl2Type.jacobsonMorozovForType_holds _ m' _ β' tR'
  have hG := PureGradingSl2Type.slGr_holds _ m _ Fm Hm _ hT1 hD1
  have hG' := PureGradingSl2Type.slGr_holds _ m' _ Fm' Hm' _ hT1' hD1'
  have gk : PureGradingSl2Type.GrRk := PureGradingSl2Type.gradedRank_of_lefschetz LefschetzRanks.lefschetzRankFormula_holds LefschetzRanks.lefschetzOfRankBound_holds
  have hG2 := ClebschGordanPurity.graded_kroneckerSum PureGradingSl2Type.slGr_holds gk PureGradingSl2Type.jacobsonMorozovForType_holds PureGradingSl2Type.kroneckerSumOfTriples_holds hG hG'
  obtain ⟨γ, hγ, wγ⟩ := (gk _ _ _ _ _ hG2.1 hG2.2.1).1 hG2
  have hw := hW.tens m m' H ρ ρ' τ r _ r' _ ht hr hr'
  have e : SemistableCompatibility.reindexedKronecker₂ (J.map (Int.castRingHom (PadicHodge.Qp p))) 1 + SemistableCompatibility.reindexedKronecker₂ 1 (J'.map (Int.castRingHom (PadicHodge.Qp p))) =
      PureGradingSl2Type.ks (J.map (Int.castRingHom (PadicHodge.Qp p))) (J'.map (Int.castRingHom (PadicHodge.Qp p))) := rfl
  rw [e] at hw
  have nil := (hW.str _ _ _ _ _ hw).1
  obtain ⟨J'', hJ⟩ := (hW.jordanForm (PadicHodge.Qp p) _ _ 0 nil).1
  have rk := ((hW.jordanForm (PadicHodge.Qp p) _ _ 0 nil).2.2 J'').2
  obtain ⟨Y, hY⟩ := (hW.jordanForm (PadicHodge.Qp p) _ _ (J''.map (Int.castRingHom (PadicHodge.Qp p))) nil).2.1
    (fun i => by rw [hJ i, rk i])
  refine ⟨J'', γ, ?_, hγ.2.1, fun i => ?_, wγ⟩
  · have hc := hW.conj _ H τ _ _ Y⁻¹ hw
    have eq : (Y⁻¹)⁻¹.val * PureGradingSl2Type.ks (J.map (Int.castRingHom (PadicHodge.Qp p))) (J'.map (Int.castRingHom (PadicHodge.Qp p))) *
        (Y⁻¹).val = J''.map (Int.castRingHom (PadicHodge.Qp p)) := by
      rw [inv_inv, ← hY, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    rw [eq] at hc
    exact ⟨_, hc⟩
  · rw [← hJ i]
    exact hγ.2.2.2 i

end WeilDeligneType
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
namespace LocalGaloisTransport

variable {p : ℕ} [Fact p.Prime]

theorem gen_mul_of {m : ℕ} {H : Subgroup G} {r : Rep m (Ol p)} (hr : IsRep H r) {a b : G} (ha : a ∈ H)
    (hb : b ∈ H) : gen r (a * b) = gen r a * gen r b := by
  simp only [gen, hr.1 a ha b hb, map_mul]

theorem gen_one_of {m : ℕ} {H : Subgroup G} {r : Rep m (Ol p)} (hr : IsRep H r) : gen r 1 = 1 := by
  have h := gen_mul_of hr (one_mem H) (one_mem H)
  rw [one_mul] at h
  exact mul_left_cancel (a := gen r 1) (by rw [mul_one]; exact h.symm)

theorem gal_move {m : ℕ} (hL : SemistableCompatibility.T.SemistableLocalLaws) {K : Fld} {P : Ideal Zb} {r : Rep m (Ol p)} (hr : IsRep (Gal K) r)
    {s : G} (hs : s ∈ Gal K) {j : Qb →+* Ql p} {x : Multiset ℤ}
    (h : JordanTypeOverP.HasMonodromyTypeAtEmbedding (j.comp (s : Qb →+* Qb)) K P r x) : JordanTypeOverP.HasMonodromyTypeAtEmbedding j K (s • P) r x := by
  obtain ⟨H, J, β, hH, ho, hT, h0, hk, hw⟩ := h
  have mem : ∀ g ∈ H, PadicHodge.res j g ∈ loc K (s • P) := fun g hg => by
    have h1 : s⁻¹ * PadicHodge.res j g * s ∈ loc K P := by rw [← PadicHodge.res_comp]; exact hH hg
    show PadicHodge.res j g ∈ Dec (s • P) ⊓ Gal K
    rw [Subgroup.mem_inf, mem_Dec_smul]
    refine ⟨h1.1, ?_⟩
    have h2 := mul_mem (mul_mem hs h1.2) (inv_mem hs)
    simpa [mul_assoc] using h2
  obtain ⟨ι⟩ : Nonempty (Ql p ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota p
  refine ⟨H, J, β, fun g hg => mem g hg, ho, ?_, h0, hk, hw⟩
  refine ((hL p).2.2.2.1.res ι 0 m H H _ _ (gen r s) 1 ho (fun g hg => by simpa using hg) ?_).2.2 J hT
  intro g hg
  have ha : PadicHodge.res j g ∈ Gal K := (mem g hg).2
  show gen r (PadicHodge.res j g) = gen r s * gen r (PadicHodge.res (j.comp (s : Qb →+* Qb)) (1⁻¹ * g * 1)) * (gen r s)⁻¹
  have e1 : gen r s * gen r s⁻¹ = 1 := by rw [← gen_mul_of hr hs (inv_mem hs), mul_inv_cancel, gen_one_of hr]
  rw [inv_one, one_mul, mul_one, PadicHodge.res_comp, gen_mul_of hr (mul_mem (inv_mem hs) ha) hs,
    gen_mul_of hr (inv_mem hs) ha]
  simp only [mul_assoc]
  rw [mul_inv_cancel, mul_one, ← mul_assoc, e1, one_mul]

theorem gal_back {m : ℕ} (hL : SemistableCompatibility.T.SemistableLocalLaws) {K : Fld} {P : Ideal Zb} {r : Rep m (Ol p)} (hr : IsRep (Gal K) r)
    {s : G} (hs : s ∈ Gal K) {j : Qb →+* Ql p} {x : Multiset ℤ}
    (h : JordanTypeOverP.HasMonodromyTypeAtEmbedding j K (s • P) r x) : JordanTypeOverP.HasMonodromyTypeAtEmbedding (j.comp (s : Qb →+* Qb)) K P r x := by
  have e1 : (j.comp (s : Qb →+* Qb)).comp ((s⁻¹ : G) : Qb →+* Qb) = j := by
    ext y
    simp
  have k := gal_move hL hr (inv_mem hs) (j := j.comp (s : Qb →+* Qb)) (P := s • P) (by rw [e1]; exact h)
  rwa [inv_smul_smul] at k

end LocalGaloisTransport
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
namespace JordanTypeOverP

theorem tensor_jordanType_holds : TnJ := by
  intro hL p m m' _ K P r r' j x x' fK hj hr hr' h h'
  obtain ⟨H, J, β, hH, ho, hT, h0, hk, hw⟩ := h
  obtain ⟨H', J', β', hH', ho', hT', h0', hk', hw'⟩ := h'
  have o2 : IsOpen ((H ⊓ H' : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) := by
    rw [Subgroup.coe_inf]
    exact ho.inter ho'
  obtain ⟨J'', β'', hT'', h0'', hk'', hw''⟩ := WeilDeligneType.exists_tyL_tensor_wts_eq_sumM (hL p).2.1 (WeilDeligneType.isTen_pull j r r' _)
    (WeilDeligneType.localJordanType_mono hT inf_le_left o2) (WeilDeligneType.localJordanType_mono hT' inf_le_right o2) h0 hk h0' hk'
  exact ⟨H ⊓ H', J'', β'', inf_le_left.trans hH, o2, hT'', h0'', hk'', by rw [hw'', hw, hw']⟩

theorem galoisConj_jordanType_holds : GaloisTypeAtConjugatePlace := by
  intro hL p m _ K P r fK hP hpP hr s hs x
  constructor
  · intro h j hj
    have hj' : PadicHodge.Ind (j.comp ((s⁻¹ : G) : Qb →+* Qb)) (s • P) := PadicHodge.Ind.smul (by rwa [inv_smul_smul])
    have k := LocalGaloisTransport.gal_back hL hr hs (h _ hj')
    have e : (j.comp ((s⁻¹ : G) : Qb →+* Qb)).comp (s : Qb →+* Qb) = j := by
      ext y
      simp
    rw [e] at k
    exact k
  · intro h j hj
    exact LocalGaloisTransport.gal_move hL hr hs (h _ (PadicHodge.Ind.smul hj))

end JordanTypeOverP
end DeRhamReciprocity.DeRhamPotentialAutomorphy

end
end
