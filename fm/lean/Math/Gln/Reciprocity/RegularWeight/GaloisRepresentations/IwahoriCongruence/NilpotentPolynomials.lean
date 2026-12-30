import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.HeckePolynomialLimits
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.Signs
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ResidualFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ArchimedeanParameters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
section
open Polynomial
noncomputable section
namespace EichlerShimuraIwahori.MatrixPolynomialNilpotency
variable {K : Type} [Field K] {n : ℕ}

theorem blk_add (M M' : Matrix (Fin n) (Fin n) K) (U U' : Matrix (Fin 1) (Fin 1) K) :
    UnitaryTraceFormula.HeckePolynomialLimits.blk (M + M') (U + U') = UnitaryTraceFormula.HeckePolynomialLimits.blk M U + UnitaryTraceFormula.HeckePolynomialLimits.blk M' U' := by
  simp only [UnitaryTraceFormula.HeckePolynomialLimits.blk, Matrix.reindex_apply]
  rw [show Matrix.fromBlocks (M + M') 0 0 (U + U') = Matrix.fromBlocks M 0 0 U + Matrix.fromBlocks M' 0 0 U' by
    rw [Matrix.fromBlocks_add, add_zero, add_zero]]
  rfl

theorem blk_smul (c : K) (M : Matrix (Fin n) (Fin n) K) (U : Matrix (Fin 1) (Fin 1) K) :
    UnitaryTraceFormula.HeckePolynomialLimits.blk (c • M) (c • U) = c • UnitaryTraceFormula.HeckePolynomialLimits.blk M U := by
  simp only [UnitaryTraceFormula.HeckePolynomialLimits.blk, Matrix.reindex_apply]
  rw [show Matrix.fromBlocks (c • M) 0 0 (c • U) = c • Matrix.fromBlocks M 0 0 U by
    rw [Matrix.fromBlocks_smul, smul_zero, smul_zero]]
  rfl

theorem blk_pow (M : Matrix (Fin n) (Fin n) K) (U : Matrix (Fin 1) (Fin 1) K) (m : ℕ) :
    UnitaryTraceFormula.HeckePolynomialLimits.blk M U ^ m = UnitaryTraceFormula.HeckePolynomialLimits.blk (M ^ m) (U ^ m) := by
  induction m with
  | zero => simpa using (UnitaryTraceFormula.HeckePolynomialLimits.blk_one (n := n) (A := K)).symm
  | succ m ih => rw [pow_succ, ih, UnitaryTraceFormula.HeckePolynomialLimits.blk_mul, ← pow_succ, ← pow_succ]

theorem aeval_blk (M : Matrix (Fin n) (Fin n) K) (U : Matrix (Fin 1) (Fin 1) K) (Q : K[X]) :
    aeval (UnitaryTraceFormula.HeckePolynomialLimits.blk M U) Q = UnitaryTraceFormula.HeckePolynomialLimits.blk (aeval M Q) (aeval U Q) := by
  induction Q using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg, blk_add]
  | monomial m a => simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
                    rw [blk_pow, blk_smul]

theorem nil_blk {M : Matrix (Fin n) (Fin n) K} {U : Matrix (Fin 1) (Fin 1) K} (h : IsNilpotent (UnitaryTraceFormula.HeckePolynomialLimits.blk M U)) :
    IsNilpotent M := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, Matrix.ext fun i j => ?_⟩
  have := congrFun (congrFun hm i.castSucc) j.castSucc
  rw [blk_pow, UnitaryTraceFormula.HeckePolynomialLimits.blk_cc] at this
  simpa using this

theorem nil_gcd {A : Matrix (Fin n) (Fin n) K} {Q : K[X]} {x y : K} (h1 : IsNilpotent (aeval A (Q * (X - C x))))
    (h2 : IsNilpotent (aeval A (Q * (X - C y)))) (ne : x ≠ y) : IsNilpotent (aeval A Q) := by
  have cm : Commute (aeval A (Q * (X - C y))) (aeval A (Q * (X - C x))) := by
    simp only [Commute, SemiconjBy, ← map_mul]
    rw [mul_comm]
  have h3 := cm.isNilpotent_sub h2 h1
  have e : aeval A (Q * (X - C y)) - aeval A (Q * (X - C x)) = (x - y) • aeval A Q := by
    rw [← map_sub, show Q * (X - C y) - Q * (X - C x) = C (x - y) * Q by rw [C_sub]; ring, map_mul, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [e] at h3
  have hn : x - y ≠ 0 := sub_ne_zero.2 ne
  have := h3.smul (x - y)⁻¹
  rwa [smul_smul, inv_mul_cancel₀ hn, one_smul] at this

theorem aeval_smul (A : Matrix (Fin n) (Fin n) K) (c : K) (t : Multiset K) :
    aeval (c • A) (t.map fun β => X - C (c * β)).prod = c ^ Multiset.card t • aeval A (t.map fun β => X - C β).prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have e : aeval (c • A) (X - C (c * a)) = c • aeval A (X - C a) := by
      simp only [map_sub, aeval_X, aeval_C, map_mul, smul_sub]
      rw [Algebra.smul_def c (algebraMap K _ a)]
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    rw [map_mul (aeval (c • A)), e, ih, map_mul (aeval A), pow_succ', smul_mul_smul_comm]

theorem isNilpotent_aeval_of_smul {A : Matrix (Fin n) (Fin n) K} {c : K} (c0 : c ≠ 0) (t : Multiset K)
    (h : IsNilpotent (aeval (c • A) (t.map fun β => X - C (c * β)).prod)) : IsNilpotent (aeval A (t.map fun β => X - C β).prod) := by
  rw [aeval_smul] at h
  have := h.smul (c ^ Multiset.card t)⁻¹
  rwa [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ c0), one_smul] at this

end EichlerShimuraIwahori.MatrixPolynomialNilpotency
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriNilpotentRelationStability
variable {k : Fld} [NumberField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {P : Ideal Zb}

theorem sub_one {n : ℕ} (A : Matrix (Fin n) (Fin n) (Ql p)) : A - 1 = aeval A (X - C 1 : (Ql p)[X]) := by simp

theorem iwahoriNilpotent_of_dsum {n : ℕ} {r : Rep n (Ol p)} {c : Rep 1 (Ol p)} {H : ℂ[X]} (h : IwN ι k P (UnitaryTraceFormula.HeckePolynomialLimits.directSumWithCharacter r c) H) :
    IwN ι k P r H := by
  refine ⟨fun φ hφ => ?_, fun s hs => ?_⟩
  · have := h.1 φ hφ
    rw [UnitaryTraceFormula.HeckePolynomialLimits.generic_directSumWithCharacter_val, MatrixPolynomialNilpotency.aeval_blk] at this
    exact MatrixPolynomialNilpotency.nil_blk this
  · have := h.2 s hs
    rw [UnitaryTraceFormula.HeckePolynomialLimits.generic_directSumWithCharacter_val, sub_one, MatrixPolynomialNilpotency.aeval_blk] at this
    rw [sub_one]
    exact MatrixPolynomialNilpotency.nil_blk this

theorem iwahoriNilpotent_of_mul_X_sub_C {n : ℕ} {r : Rep n (Ol p)} {Q : ℂ[X]} {x y : ℂ} (h1 : IwN ι k P r (Q * (X - C x)))
    (h2 : IwN ι k P r (Q * (X - C y))) (ne : x ≠ y) : IwN ι k P r Q := by
  refine ⟨fun φ hφ => ?_, h1.2⟩
  have a1 := h1.1 φ hφ
  have a2 := h2.1 φ hφ
  simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C] at a1 a2
  exact MatrixPolynomialNilpotency.nil_gcd a1 a2 fun e => ne (ι.symm.injective e)

theorem iwN_of_iwN_twist [IsCMField k] {N : ℕ} {w : Pl k} {r : Rep N (Ol p)} {ν : G → (Ol p)ˣ} {z : ℂ}
    (F : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k P (r1 ν) (X - C z)) (s : Multiset ℂ) (h : IwN ι k P (TensorProductLifting.tw r ν) (UnitaryTraceFormula.NormalizedHeckePolynomial N w (s.map (· * z)))) :
    IwN ι k P r (UnitaryTraceFormula.NormalizedHeckePolynomial N w s) := by
  have key : ∀ s' : Multiset ℂ, (UnitaryTraceFormula.NormalizedHeckePolynomial N w s').map ι.symm.toRingHom =
      ((s'.map fun α => ι.symm ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α)).map fun β => X - C β).prod := by
    intro s'
    simp [UnitaryTraceFormula.NormalizedHeckePolynomial, Polynomial.map_multiset_prod, Multiset.map_map]
  refine ⟨fun φ hφ => ?_, fun g hg => ?_⟩
  · have t := UnitaryTraceFormula.HeckePolynomialLimits.character_inv_frobenius_eq ι F hφ
    rw [LocalCoefficients.Gal.gen_r1] at t
    have hc : ι.symm z = ((ν φ⁻¹ : Ol p) : Ql p) := by rw [← t]; simp
    have c0 : ((ν φ⁻¹ : Ol p) : Ql p) ≠ 0 := by
      intro e
      apply (ν φ⁻¹).ne_zero
      exact_mod_cast e
    have h' := h.1 φ hφ
    rw [Crystallinity.CrystallineWeightTwist.gen_tw, key] at h'
    rw [key]
    have e2 : ((Multiset.map (· * z) s).map fun α => ι.symm ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α)).map
        (fun β => X - C β) = (s.map fun α => ι.symm ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α)).map
        fun β => X - C (((ν φ⁻¹ : Ol p) : Ql p) * β) := by
      simp only [Multiset.map_map, Function.comp_def]
      congr 1
      funext α
      rw [← hc, ← map_mul, mul_comm z, ← mul_assoc]
    rw [e2] at h'
    exact MatrixPolynomialNilpotency.isNilpotent_aeval_of_smul c0 _ h'
  · have b := congrArg (fun X => X.val 0 0) (F.1 g hg)
    have b0 : (ν g : Ol p) = 1 := by simpa [WeilDeligneTheory.r1, TensorProductLifting.diagonalCharacters_val₂] using b
    have := h.2 g hg
    rw [Crystallinity.CrystallineWeightTwist.gen_tw, b0] at this
    simpa using this

end EichlerShimuraIwahori.IwahoriNilpotentRelationStability
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriRelationOddRank
open _root_.Crystallinity _root_.Crystallinity.TowerInductionStep
open UnitaryTraceFormula.AttachedGaloisRepresentation UnitaryTraceFormula.HeckePolynomialLimits _root_.Crystallinity.CrystallineTwistLimits
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {n : ℕ}

theorem ex_l (I : SpectralInputs) {P : Cusp k (Fin (n + 1))} {a : (k →+* ℂ) → Fin (n + 1) → ℤ} (hc : Coh a P) :
    ∃ l : AlgebraicWeight₂ (A0 k n), l.a = a := by
  have cj := UnitarySimilitudeShimura.HeckePolynomialTransfer.weight_conjugate_eq_neg_rev hc.2.1 hc.2.2
  obtain ⟨l, hl⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := n) (fun i => a (AutomorphicRepresentationsGL.coE i)) fun i => (hc.2.2 _).1
  exact ⟨l, a_eq l.cj cj fun i => congrFun hl i⟩

theorem ex_w0 (ι : Ql p ≃+* ℂ) (h : 2 ≤ Fintype.card (AutomorphicRepresentationsGL.CP k)) : ∃ w₀ : Pl k, w₀ ∈ ovP k p := by
  obtain ⟨i₀⟩ : Nonempty (AutomorphicRepresentationsGL.CP k) := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨w₀, hi₀⟩ := exists_isPlaceOfEmbedding (k := k) ι i₀
  exact ⟨w₀, mem_placesOver_of_isPlaceOfEmbedding hi₀⟩

theorem iwahori_nilpotent_of_congruence (I : SpectralInputs) (hDn : Down) (hDO : CuspidalToDefiniteTransfer) (hB : UnitarySimilitudeShimura.Base k E₀) (hBn : IsLargeCMField k (n + 1))
    (hsp : ∀ u ∈ ovP k p, cP (E := k) u ≠ u) {P : Cusp k (Fin (n + 1))} {l l' : AlgebraicWeight₂ (A0 k n)} {S : Set (Pl k)}
    {r : Rep (n + 1) (Ol p)} (hc : Coh l.a P) (hs : SphIn P) (fS : S.Finite)
    (hat : AtS ι E₀ S (fun w => AutomorphicTensorProduct.sat (P.loc w)) r) {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∉ ovP k p) (hcw : cP w ≠ w)
    {w₀ : Pl k} (h0 : w₀ ∈ ovP k p) {α : Fin (n + 1) → ℂ} (hα : HasIwahoriEigenvector (P.loc w) α) (he : IwahoriRelationSupercuspidal ι E₀ l'.a v w₀) :
    IwN ι k v.P r (NormalizedHeckePolynomial (n + 1) w (ms α)) := by
  obtain ⟨D⟩ := ex_df I l
  obtain ⟨D'⟩ := ex_df I l'
  obtain ⟨Y, irr, sph, bc⟩ := hDn k n hBn l D P hc hs
  have fN : {x : Pl k | ¬ (P.loc x).Sph}.Finite := eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae P)
  have off : D.Off Y (S ∪ {x | ¬ (P.loc x).Sph}) fun x => AutomorphicTensorProduct.sat (P.loc x) := fun x hx hcx => by
    have : (P.loc x).Sph := by
      by_contra q
      exact hx (.inr q)
    exact ⟨P.loc x, bc.2.2 x hcx, this, rfl⟩
  have hat' : AtS ι E₀ (S ∪ {x | ¬ (P.loc x).Sph}) (fun x => AutomorphicTensorProduct.sat (P.loc x)) r :=
    attached_of_split_congr hat fun x hx _ => ⟨fun q => hx (.inl q), rfl⟩
  exact hDO k p ι E₀ n l l' D D' Y _ _ r w v w₀ (P.loc w) α hB hBn hsp irr sph (fS.union fN) off hat' hw hcw h0
    (bc.2.2 w hcw) hα he

theorem odd_rk (I : SpectralInputs) (hDn : Down) (hDO : CuspidalToDefiniteTransfer) (hGa : IwahoriRelationWeightZeroOddRank) (ev : Even n) (n0 : 0 < n) (hBl : IsLargeBaseField k E₀ (n + 1) p)
    {P : Cusp k (Fin (n + 1))} {a : (k →+* ℂ) → Fin (n + 1) → ℤ} {S : Set (Pl k)} {r : Rep (n + 1) (Ol p)}
    (hc : Coh a P) (hs : SphIn P) (fS : S.Finite) (hat : AtS ι E₀ S (fun w => AutomorphicTensorProduct.sat (P.loc w)) r) {w : Pl k}
    (v : UnitarySimilitudeShimura.Over k w) (hw : w ∉ ovP k p) (hspw : UnitarySimilitudeShimura.SplitE E₀ w) {α : Fin (n + 1) → ℂ} (hα : HasIwahoriEigenvector (P.loc w) α) :
    IwN ι k v.P r (NormalizedHeckePolynomial (n + 1) w (ms α)) := by
  obtain ⟨hB, hB2, hsp⟩ := hBl
  have hBn1 : IsLargeCMField k (n + 1) := baseFieldCondition_pred hB2
  have unr : UnitaryLift.Unr k := hBn1.1.1
  obtain ⟨l, hl⟩ := ex_l I hc
  obtain ⟨l3, D3, l30⟩ := ResidualFieldFrobenius.exD I k n
  obtain ⟨w₀, h0⟩ := ex_w0 ι hBn1.2.2
  have he : IwahoriRelationSupercuspidal ι E₀ l3.a v w₀ := by
    rw [l30]
    exact hGa k p ι E₀ n w v w₀ hB unr ev n0 (hsp w₀ h0) hw hspw
  exact iwahori_nilpotent_of_congruence I hDn hDO hB hBn1 hsp (by rw [hl]; exact hc) hs fS hat v hw (split_ne hspw) h0 hα he

end EichlerShimuraIwahori.IwahoriRelationOddRank
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriRelationIsobaricSum
open _root_.Crystallinity _root_.Crystallinity.TowerInductionStep
open AutomorphicRepresentationsGL (Hecke)
open UnitaryTraceFormula.AttachedGaloisRepresentation UnitaryTraceFormula.HeckePolynomialLimits _root_.Crystallinity.CrystallineTwistLimits
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {n : ℕ}

theorem one_box (I : SpectralInputs) (hDO : CuspidalToDefiniteTransfer) (hGW : WeakGaloisRepresentationsOfCuspForms) (hB : UnitarySimilitudeShimura.Base k E₀) (hBn2 : IsLargeCMField k (n + 1 + 1))
    (hsp : ∀ u ∈ ovP k p, cP (E := k) u ≠ u) {L l0 : AlgebraicWeight₂ (A0 k (n + 1))} (DL : DefiniteUnitaryForms₂ L) {μ χ : Hecke k} {R : Finset (Pl k)}
    {u w : Pl k} {Pi : Cusp k (Fin (n + 1))} {α : Fin (n + 1) → ℂ}
    (he : ∃ Y, IsIrreducibleSubrepresentation DL.M Y ∧ IsSphericalAtInertPlaces DL.q DL.M Y ∧ (∃ (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin (n + 1 + 1)) w)) (α' : Fin (n + 1 + 1) → ℂ),
        IsSplitLocalComponent DL.q DL.M Y w ρ ∧ HasIwahoriEigenvector ρ α' ∧ ms α' = twistedParameterSum μ (n + 1) 1 w (ms α) (AutomorphicTensorProduct.sat (χ.cusp.loc w))) ∧
      ∀ x, cP x ≠ x → x ∉ R → cP x ∉ R → x ≠ u → x ≠ cP u → x ≠ w → x ≠ cP w → (Pi.loc x).Sph → (χ.cusp.loc x).Sph →
        ∃ ρ, IsSplitLocalComponent DL.q DL.M Y x ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = twistedParameterSum μ (n + 1) 1 x (AutomorphicTensorProduct.sat (Pi.loc x)) (AutomorphicTensorProduct.sat (χ.cusp.loc x)))
    (rcχ : χ.cusp.IsRegularAlgebraicConjSelfDual) {ν : G → (Ol p)ˣ}
    (hν : AtS ι E₀ (ovP k p ∪ ↑R) (fun x => {(SymplecticTransfer.qv x : ℂ) ^ (1 / 2 : ℂ) * ((μ.loc x (SymplecticTransfer.unif x) : ℂ))⁻¹}) (r1 ν))
    {rj : Rep (n + 1) (Ol p)} (hrG : AtS ι E₀ (ovP k p ∪ {x | ¬ (Pi.loc x).Sph}) (fun x => AutomorphicTensorProduct.sat (Pi.loc x)) rj)
    (v : UnitarySimilitudeShimura.Over k w) (hw : w ∉ ovP k p) (hcw : cP w ≠ w) (χw : (χ.cusp.loc w).Sph) {w₀ : Pl k} (h0 : w₀ ∈ ovP k p)
    (ih : IwahoriRelationSupercuspidal ι E₀ l0.a v w₀) :
    IwN ι k v.P (TensorProductLifting.tw rj ν) (NormalizedHeckePolynomial (n + 1) w ((ms α).map (· * ((SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) *
      ((μ.loc w (SymplecticTransfer.unif w) : ℂ))⁻¹))) * NormalizedHeckePolynomial 1 w (({(χ.loc w (SymplecticTransfer.unif w) : ℂ)} : Multiset ℂ).map
        (· * ((SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * ((μ.loc w (SymplecticTransfer.unif w) : ℂ))⁻¹) ^ (n + 1)))) := by
  have cc : ∀ x : Pl k, cP (cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  obtain ⟨Y, y1, y2, ⟨ρ, α', hLoc, hIw, e⟩, y3⟩ := he
  obtain ⟨D0⟩ := ex_df I l0
  obtain ⟨c', hc', -, -, Fc⟩ := hGW k p ι 1 χ.cusp one_pos rcχ
  set B : Set (Pl k) := ovP k p ∪ ↑R ∪ {u} ∪ {w} ∪ {x | ¬ (Pi.loc x).Sph} ∪ {x | ¬ (χ.cusp.loc x).Sph} with hBd
  have fB : B.Finite := ((((finite_placesOver₄.union R.finite_toSet).union (Set.finite_singleton u)).union
    (Set.finite_singleton w)).union (eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae Pi))).union
    (eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae χ.cusp))
  have nB : ∀ {x}, x ∉ B → x ∉ ovP k p ∧ x ∉ (R : Set (Pl k)) ∧ x ≠ u ∧ x ≠ w ∧ (Pi.loc x).Sph ∧
      (χ.cusp.loc x).Sph := fun {x} h => by
    simp only [hBd, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or, not_not] at h
    tauto
  have fA := fB.union (fB.image (conjPlace k))
  let A : Finset (Pl k) := fA.toFinset
  have mS : ∀ x, x ∈ A ↔ x ∈ B ∪ conjPlace k '' B := fun x => by simp only [A, Set.Finite.mem_toFinset]
  have mem : ∀ {x}, x ∉ (A : Set (Pl k)) → x ∉ ovP k p ∧ x ∉ R ∧ cP x ∉ R ∧ x ≠ u ∧ x ≠ cP u ∧ x ≠ w ∧ x ≠ cP w ∧
      (Pi.loc x).Sph ∧ (χ.cusp.loc x).Sph := fun {x} h => by
    have h' : x ∉ A := fun q => h (Finset.mem_coe.2 q)
    have a := nB fun q => h' ((mS x).2 (.inl q))
    have b := nB fun q => h' ((mS x).2 (.inr ⟨_, q, cc x⟩))
    exact ⟨a.1, fun q => a.2.1 (Finset.mem_coe.2 q), fun q => b.2.1 (Finset.mem_coe.2 q), a.2.2.1,
      fun q => b.2.2.1 (by rw [q, cc]), a.2.2.2.1, fun q => b.2.2.2.1 (by rw [q, cc]), a.2.2.2.2.1, a.2.2.2.2.2⟩
  have off : DL.Off Y (A : Set (Pl k)) fun x => twistedParameterSum μ (n + 1) 1 x (AutomorphicTensorProduct.sat (Pi.loc x)) (AutomorphicTensorProduct.sat (χ.cusp.loc x)) :=
    fun x hx hs => by
      obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := mem hx
      exact y3 x hs m2 m3 m4 m5 m6 m7 m8 m9
  have ats := HeckePolynomialIsobaricSum.attachedOutside_box (ι := ι) (E₀ := E₀) (S := (A : Set (Pl k))) (Pi := Pi) (χ := χ) (μ := μ) hrG.1 hrG.2.1 hc'
    hν.1 (fun x v' hx hs => hrG.2.2 x v' (fun q => q.elim (mem hx).1 fun y => y (mem hx).2.2.2.2.2.2.2.1) hs)
    (fun x v' hx hs => Fc x v' (mem hx).1 (mem hx).2.2.2.2.2.2.2.2)
    (fun x v' hx hs => by
      have := hν.2.2 x v' (fun q => q.elim (mem hx).1 fun y => (mem hx).2.1 (Finset.mem_coe.1 y)) hs
      simpa [UnitaryTraceFormula.NormalizedHeckePolynomial] using this)
    (fun x hx hs => (mem hx).2.2.2.2.2.2.2.2)
  have hd := hDO k p ι E₀ (n + 1) L l0 DL D0 Y _ _ _ w v w₀ ρ α' hB hBn2 hsp y1 y2 A.finite_toSet off ats hw hcw h0
    hLoc hIw ih
  rw [e, cmb_eq_map_add_singleton μ χ w _ (satake_character_eq_singleton χw), HeckePolynomialIsobaricSum.heckePolynomial_combine_eq_mul] at hd
  exact IwahoriNilpotentRelationStability.iwahoriNilpotent_of_dsum hd

end EichlerShimuraIwahori.IwahoriRelationIsobaricSum
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriRelationRankStep
open _root_.Crystallinity _root_.Crystallinity.TowerInductionStep
open AutomorphicRepresentationsGL (Hecke)
open UnitaryTraceFormula.AttachedGaloisRepresentation UnitaryTraceFormula.HeckePolynomialLimits _root_.Crystallinity.CrystallineTwistLimits
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {n : ℕ}

theorem iwahoriRelationAt_step (I : SpectralInputs) (hDO : CuspidalToDefiniteTransfer) (hGW : WeakGaloisRepresentationsOfCuspForms) (ex3 : ExistsTwoCharactersOfWeight) (hB : UnitarySimilitudeShimura.Base k E₀) (unr : UnitaryLift.Unr k)
    (hBn2 : IsLargeCMField k (n + 1 + 1)) (hsp : ∀ u ∈ ovP k p, cP (E := k) u ≠ u) {L l0 : AlgebraicWeight₂ (A0 k (n + 1))} (DL : DefiniteUnitaryForms₂ L)
    {l' : AlgebraicWeight₂ (A0 k n)} {l₁ : AlgebraicWeight₂ (A0 k 0)} {μ : Hecke k} {R : Finset (Pl k)} (hR : UnrOff μ R) {ν : G → (Ol p)ˣ} {a}
    (hνc : LocalCoefficients.IsRChar ι (kap μ) a ν) {w : Pl k}
    (hev : ∀ (Pi : Cusp k (Fin (n + 1))) (P₁ : Cusp k (Fin (0 + 1))), Coh l'.a Pi → SphIn Pi → Coh l₁.a P₁ → SphIn P₁ →
      ∀ u, cP u ≠ u → u ∉ R → cP u ∉ R → (Pi.loc u).Sph → (P₁.loc u).Sph → ∀ α : Fin (n + 1) → ℂ, w ≠ u → w ≠ cP u →
        HasIwahoriEigenvector (Pi.loc w) α → (P₁.loc w).Sph → ∃ Y, IsIrreducibleSubrepresentation DL.M Y ∧ IsSphericalAtInertPlaces DL.q DL.M Y ∧
          (∃ (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin (n + 1 + 1)) w)) (α' : Fin (n + 1 + 1) → ℂ), IsSplitLocalComponent DL.q DL.M Y w ρ ∧ HasIwahoriEigenvector ρ α' ∧
            ms α' = twistedParameterSum μ (n + 1) 1 w (ms α) (AutomorphicTensorProduct.sat (P₁.loc w))) ∧
          ∀ x, cP x ≠ x → x ∉ R → cP x ∉ R → x ≠ u → x ≠ cP u → x ≠ w → x ≠ cP w → (Pi.loc x).Sph → (P₁.loc x).Sph →
            ∃ ρ, IsSplitLocalComponent DL.q DL.M Y x ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = twistedParameterSum μ (n + 1) 1 x (AutomorphicTensorProduct.sat (Pi.loc x)) (AutomorphicTensorProduct.sat (P₁.loc x)))
    (v : UnitarySimilitudeShimura.Over k w) (hw : w ∉ ovP k p) (hcw : cP w ≠ w) (wR : w ∉ R) (cwR : cP w ∉ R) (hspw : UnitarySimilitudeShimura.SplitE E₀ w)
    {w₀ : Pl k} (h0 : w₀ ∈ ovP k p) (ih : IwahoriRelationSupercuspidal ι E₀ l0.a v w₀) : IwahoriRelationSupercuspidal ι E₀ l'.a v w₀ := by
  intro Pi rj α hc' hs' hsc hα hat
  have cc : ∀ x : Pl k, cP (cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  have fN : {x : Pl k | ¬ (Pi.loc x).Sph}.Finite := eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae Pi)
  have fF : ((R : Set (Pl k)) ∪ conjPlace k '' (R : Set (Pl k)) ∪ {w, cP w} ∪ {x | ¬ (Pi.loc x).Sph}).Finite :=
    ((R.finite_toSet.union (R.finite_toSet.image _)).union (by simp)).union fN
  obtain ⟨u, hu, hu'⟩ := ((UnitaryTraceComparison.Gl.split_inf k).sdiff fF).nonempty
  have hu : cP u ≠ u := hu
  have uR : u ∉ R := fun q => hu' (.inl (.inl (.inl q)))
  have cuR : cP u ∉ R := fun q => hu' (.inl (.inl (.inr ⟨_, q, cc u⟩)))
  have wu : w ≠ u := fun q => hu' (.inl (.inr (by simp [q])))
  have wcu : w ≠ cP u := fun q => hu' (.inl (.inr (by simp [q, cc])))
  have Pu : (Pi.loc u).Sph := by
    by_contra q
    exact hu' (.inr q)
  obtain ⟨χ, χ', c1, c1', s1, s1', hT, hne⟩ := ex3 k unr ({w, cP w, u, cP u} : Finset (Pl k)) l₁.a w
    (fun τ i => by rw [l₁.cj, Subsingleton.elim i.rev i]) (by simp) hcw
  have hν := Crystallinity.TwistedDualForm.attached_char_inv_mul_norm_half (E₀ := E₀) hνc (Set.subset_union_left) (Set.subset_union_right) hR
  have e1 := IwahoriRelationIsobaricSum.one_box I hDO hGW hB hBn2 hsp DL
    (hev Pi χ.cusp hc' hs' c1 s1 u hu uR cuR Pu (hT u (by simp)).1 α wu wcu hα (hT w (by simp)).1)
    ⟨⟨_, c1.2.2⟩, c1.2.1⟩ hν hat v hw hcw (hT w (by simp)).1 h0 ih
  have e1' := IwahoriRelationIsobaricSum.one_box I hDO hGW hB hBn2 hsp DL
    (hev Pi χ'.cusp hc' hs' c1' s1' u hu uR cuR Pu (hT u (by simp)).2 α wu wcu hα (hT w (by simp)).2)
    ⟨⟨_, c1'.2.2⟩, c1'.2.1⟩ hν hat v hw hcw (hT w (by simp)).2 h0 ih
  rw [EichlerShimuraRankStep.hp1m] at e1 e1'
  have hq : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by have := SymplecticTransfer.residueCard_pos₃ w; exact_mod_cast this.ne'
  have hz : ((SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * ((μ.loc w (SymplecticTransfer.unif w) : ℂ))⁻¹) ^ (n + 1) ≠ 0 := by
    refine pow_ne_zero _ (mul_ne_zero ?_ (inv_ne_zero (Units.ne_zero _)))
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hq h.1
  have g := IwahoriNilpotentRelationStability.iwahoriNilpotent_of_mul_X_sub_C e1 e1' fun e => hne (Units.ext (mul_right_cancel₀ hz e))
  have F := hν.2.2 w v (fun q => q.elim hw fun y => wR (Finset.mem_coe.1 y)) hspw
  simp only [UnitaryTraceFormula.NormalizedHeckePolynomial, Multiset.map_singleton, Multiset.prod_singleton] at F
  have e0 : ((SymplecticTransfer.qv w : ℂ) ^ ((((1 : ℕ) : ℂ) - 1) / 2)) = 1 := by norm_num
  rw [e0, one_mul] at F
  exact IwahoriNilpotentRelationStability.iwN_of_iwN_twist F _ g

end EichlerShimuraIwahori.IwahoriRelationRankStep
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriRelationEvenRank
open _root_.Crystallinity _root_.Crystallinity.TowerInductionStep
open AutomorphicRepresentationsGL (Hecke)
open UnitaryTraceFormula.AttachedGaloisRepresentation UnitaryTraceFormula.HeckePolynomialLimits _root_.Crystallinity.CrystallineTwistLimits
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {n : ℕ}

theorem even_rk (I : SpectralInputs) (hDn : Down) (hGW : WeakGaloisRepresentationsOfCuspForms) (hMU : CharactersUnramifiedAtPlaces) (ex3 : ExistsTwoCharactersOfWeight) (hE : EvI) (hDO : CuspidalToDefiniteTransfer) (hGa : IwahoriRelationWeightZeroOddRank)
    (hev : Even (n + 1)) (hBl : IsLargeBaseField k E₀ (n + 1) p) {P : Cusp k (Fin (n + 1))} {a : (k →+* ℂ) → Fin (n + 1) → ℤ}
    {S : Set (Pl k)} {r : Rep (n + 1) (Ol p)} (hc : Coh a P) (hs : SphIn P) (fS : S.Finite)
    (hat : AtS ι E₀ S (fun w => AutomorphicTensorProduct.sat (P.loc w)) r) {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∉ ovP k p)
    (hspw : UnitarySimilitudeShimura.SplitE E₀ w) {α : Fin (n + 1) → ℂ} (hα : HasIwahoriEigenvector (P.loc w) α) : IwN ι k v.P r (NormalizedHeckePolynomial (n + 1) w (ms α)) := by
  obtain ⟨hB, hB2, hsp⟩ := hBl
  have hBn1 : IsLargeCMField k (n + 1) := baseFieldCondition_pred hB2
  have unr : UnitaryLift.Unr k := hBn1.1.1
  have hcw : cP w ≠ w := split_ne hspw
  obtain ⟨w₀, h0⟩ := IwahoriRelationOddRank.ex_w0 ι hBn1.2.2
  obtain ⟨μ, R, hμ, hR, hd⟩ := hMU k unr ({w, cP w} : Finset (Pl k))
  have wR : w ∉ R := fun q => Finset.disjoint_left.1 hd q (by simp)
  have cwR : cP w ∉ R := fun q => Finset.disjoint_left.1 hd q (by simp)
  obtain ⟨ν, a', hνc⟩ := Crystallinity.TwistedDualForm.ex_nu ι hμ
  obtain ⟨k₀, hk₀, hEv⟩ := hE n hev
  obtain ⟨L, hL⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := n + 1) (fun _ j => 0 - ((k₀ : ℤ) - 1) * (j : ℕ)) fun i a b h => by
    have : (a : ℤ) ≤ (b : ℕ) := by exact_mod_cast h
    nlinarith
  have ant : ∀ i, Antitone (wt L i) := fun i a b h => by
    rw [hL]
    have : (a : ℤ) ≤ (b : ℕ) := by exact_mod_cast h
    nlinarith
  obtain ⟨l', hl'⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := n) (fun i j => wt L i j.succ) fun i a b h => ant i (Fin.succ_le_succ_iff.2 h)
  obtain ⟨l₁, hl₁⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := 0) (fun i _ => wt L i 0 + (n + 1 : ℕ)) fun i a b _ => le_rfl
  obtain ⟨DL⟩ := ex_df I L
  have ap : IsArithmeticProgressionWeight k₀ (wt L) := fun i => ⟨0, k₀, le_rfl, fun j => by rw [hL]⟩
  obtain ⟨l0, D0, l00⟩ := ResidualFieldFrobenius.exD I k (n + 1)
  have ih : IwahoriRelationSupercuspidal ι E₀ l0.a v w₀ := by
    rw [l00]
    exact hGa k p ι E₀ (n + 1) w v w₀ hB unr hev (Nat.succ_pos n) (hsp w₀ h0) hw hspw
  have hes : IwahoriRelationSupercuspidal ι E₀ l'.a v w₀ := IwahoriRelationRankStep.iwahoriRelationAt_step I hDO hGW ex3 hB unr hB2 hsp DL (l' := l') (l₁ := l₁) hR hνc
    (fun Pi P₁ e s e1 s1 u hu uR cuR su s1u β wu wcu hβ s1w => hEv k hB2 l' l₁ L DL ap (fun i j => by rw [hl'])
      (fun i => by rw [hl₁]; push_cast; rfl) Pi P₁ e s e1 s1 μ R hμ hR u hu uR cuR su s1u w β hcw wR cwR wu wcu hβ s1w)
    v hw hcw wR cwR hspw h0 ih
  obtain ⟨l, hl⟩ := IwahoriRelationOddRank.ex_l I hc
  exact IwahoriRelationOddRank.iwahori_nilpotent_of_congruence I hDn hDO hB hBn1 hsp (l' := l') (by rw [hl]; exact hc) hs fS hat v hw hcw h0 hα hes

end EichlerShimuraIwahori.IwahoriRelationEvenRank
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori

theorem iWB : IwahoriRelationBaseFieldOfInputs ExistsTwoCharactersOfWeight := by
  intro I hU hDn hGW h11 hMU ex3 hE hDO hGa hIS k _ _ p _ ι E₀ n P a S r w v α n0 hBl hc hs fS hat hw hspw hα
  rcases Nat.even_or_odd n with h | h
  · exact IwahoriRelationOddRank.odd_rk I hDn hDO hGa h n0 hBl hc hs fS hat v hw hspw hα
  · exact IwahoriRelationEvenRank.even_rk I hDn hGW hMU ex3 hE hDO hGa h.add_one hBl hc hs fS hat v hw hspw hα

end EichlerShimuraIwahori
end
end
