import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.EllipticMonodromy
import Gln.Reciprocity.RegularWeight.EllipticCurves.MonodromyOverP.SL2Triples
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.TensorClauses
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.KroneckerProducts
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.SymmetricPowerBases
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.SeparableCharacteristicPolynomial
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.JordanTypes
import Gln.Reciprocity.RegularWeight.EllipticCurves.MonodromyOverP.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.PolarisedBlocks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.UnramifiedCharacterNorm
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open SemistableCompatibility (IsWeilDelignePure IsWeilDelignePureZeroMonodromy)
namespace PairPurityOverP
variable {p : ℕ} [Fact p.Prime]

theorem pure_le (hP : SemistableCompatibility.T.PurityLaws p) {ι : Ql p ≃+* ℂ} {w : ℤ} {n : ℕ} {H H' : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n}
    (h : IsWeilDelignePure ι w H ρ) (le : H' ≤ H) (o : IsOpen (H' : Set (PadicHodge.Γ p))) : IsWeilDelignePure ι w H' ρ :=
  ((hP.res ι w n H H' ρ ρ 1 1 o (fun g hg => by simpa using le hg) (fun g _ => by simp)).1 h)

theorem isPureOverP_of_q (hP : SemistableCompatibility.T.PurityLaws p) {ι : Ql p ≃+* ℂ} {K : Fld} (fK : FiniteDimensional ℚ K) {w : ℤ} {n : ℕ}
    {r : Rep n (Ol p)} (h : IsPureOverPOpen ι w r) : DeRhamReciprocity.DeRhamPotentialAutomorphy.IsPureOverP ι K w r := by
  intro P hP0 hp j hj
  obtain ⟨H, oH, pH⟩ := h P j hP0 hp hj
  have o : IsOpen ((H ⊓ PadicHodge.localGaloisComap j K P : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) := by
    rw [Subgroup.coe_inf]; exact oH.inter (LarsenPink.isOpen_localGaloisSubgroup hj K)
  exact ⟨_, inf_le_right, o, pure_le hP pH inf_le_left o⟩

theorem isPureOverP_tn (hL : SemistableCompatibility.T.SemistableLocalLaws) {ι : Ql p ≃+* ℂ} {M : Fld} {m m' : ℕ} {r : Rep m (Ol p)} {r' : Rep m' (Ol p)}
    {w w' : ℤ} (h : DeRhamReciprocity.DeRhamPotentialAutomorphy.IsPureOverP ι M w r) (h' : DeRhamReciprocity.DeRhamPotentialAutomorphy.IsPureOverP ι M w' r') : DeRhamReciprocity.DeRhamPotentialAutomorphy.IsPureOverP ι M (w + w') (tn r r') := by
  intro P hP hpP j hj
  obtain ⟨H, hH, oH, pH⟩ := h P hP hpP j hj
  obtain ⟨H', -, oH', pH'⟩ := h' P hP hpP j hj
  have o : IsOpen ((H ⊓ H' : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) := by
    rw [Subgroup.coe_inf]; exact oH.inter oH'
  refine ⟨H ⊓ H', inf_le_left.trans hH, o, SemistableCompatibility.pureTensorProduct_of_weilDeligneLaws (hL p).2.1 ι w w' m m' (H ⊓ H') _ _ _ ?_
    (pure_le (hL p).2.2.2.1 pH inf_le_left o) (pure_le (hL p).2.2.2.1 pH' inf_le_right o)⟩
  intro g _
  exact JordanTypeClauses.NilpotentExpTrivial.generic_tensor_val_eq_reindex_kronecker r r' (PadicHodge.res j g)

theorem isPureOverP_iso (hP : SemistableCompatibility.T.PurityLaws p) {K : Fld} (fK : FiniteDimensional ℚ K) (ι : Ql p ≃+* ℂ) (w : ℤ) {n : ℕ}
    {r r' : Rep n (Ol p)} (hI : Iso (Gal K) (gen r) (gen r')) (h : DeRhamReciprocity.DeRhamPotentialAutomorphy.IsPureOverP ι K w r) : DeRhamReciprocity.DeRhamPotentialAutomorphy.IsPureOverP ι K w r' := by
  intro P hP0 hp j hj
  obtain ⟨H, -, ho, hpu⟩ := h P hP0 hp j hj
  obtain ⟨X, hX⟩ := hI
  have o' := LarsenPink.isOpen_localGaloisSubgroup hj K
  have oH : IsOpen ((H ⊓ PadicHodge.localGaloisComap j K P : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) := by
    rw [Subgroup.coe_inf]; exact ho.inter o'
  refine ⟨H ⊓ PadicHodge.localGaloisComap j K P, inf_le_right, oH, ?_⟩
  refine (hP.res ι w n H _ (PadicHodge.localPullbackRep j r) (PadicHodge.localPullbackRep j r') X 1 oH ?_ ?_).1 hpu
  · intro g hg; simpa using (Subgroup.mem_inf.1 hg).1
  · intro g hg
    have hg2 : PadicHodge.res j g ∈ loc K P := (Subgroup.mem_inf.1 hg).2
    simp only [inv_one, one_mul, mul_one]
    exact hX _ (Subgroup.mem_inf.1 hg2).2

theorem isPureOverP_aut (hL : SemistableCompatibility.T.SemistableLocalLaws) (hX : SemistableCompatibility.T.SphericalCrystallinePure) {ι : Ql p ≃+* ℂ} {K : Fld} [NumberField K] (hK : Fd K)
    {m : ℕ} {e : ℤ} {ν : HodgeTateWeightFamily p} {r : Rep m (Ol p)} {α : Cusp K (Fin m)} (hm : 0 < m) (ha : Aut K ι e ν r α)
    (hs : IsSphericalOverP p α) (hi : Irr (Gal K) (gen r)) : DeRhamReciprocity.DeRhamPotentialAutomorphy.IsPureOverP ι K e r := by
  intro P hP hp j hj
  obtain ⟨H, hH, h0⟩ := hX p m ι K e ν r α hm hK ha hi P hP hp (hs P hP hp) j hj
  refine ⟨H, hH, ?_, (hL p).2.2.2.1.of0 ι e m H _ h0⟩
  obtain ⟨R, hW, -⟩ := h0
  obtain ⟨H', -, hO, hle, -⟩ := hW.2
  exact Subgroup.isOpen_mono hle hO

end PairPurityOverP
end DeRhamReciprocity.N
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
open SemistableCompatibility.I (HasWp RankTwoBlockWithMonodromy)
namespace JordanTypeOverP
namespace JordanBlockRank

theorem rk_rep_one (k i : ℕ) : SemistableCompatibility.rkJ (0 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) i =
    ((Multiset.replicate (k + 1) 1).map (· - i)).sum := by
  rw [SemistableCompatibility.JordanShapeProductWeights.rank_pow_zero_matrix, Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul]
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h; simp
  · rw [if_neg (Nat.pos_iff_ne_zero.mp h), Nat.sub_eq_zero_of_le h, mul_zero]

theorem rk_blk (k i : ℕ) : SemistableCompatibility.rkJ (SemistableCompatibility.jordanBlock₂ (k + 1)) i = (({k + 1} : Multiset ℕ).map (· - i)).sum := by
  rw [SemistableCompatibility.JordanShapeProductWeights.rkJ_jordanBlock_eq_sub _ (Nat.succ_pos k)]; simp

end JordanBlockRank

theorem symJ_holds : TypeOfSymmetricPower := by
  intro hL p _ K P fK hP hpP ι _ U a b Y π k S hB hS hSr j hj
  have e : ∀ g ∈ PadicHodge.localGaloisComap j K P, (PadicHodge.localPullbackRep j S g).val = DeRhamReciprocity.F.symMat k (PadicHodge.localPullbackRep j Y g).val :=
    fun g hg => DeRhamReciprocity.N.InducedRepProperties.SymPowerLocalRep.gen_sym (hS _ hg.2)
  obtain ⟨-, -, -, -, -, hsym, -⟩ := hL p
  by_cases hU : P ∈ U
  · obtain ⟨H, hH, ho, hty⟩ := (hB.nzp P hP hpP).2 hU j hj
    have hs := hsym k H (PadicHodge.localPullbackRep j Y) (PadicHodge.localPullbackRep j S) (fun g hg => e g (hH hg))
    refine ⟨H, SemistableCompatibility.jordanBlock₂ (k + 1), {k + 1}, hH, ho, hs.2.2.2.2.2.1 hty, by simp, JordanBlockRank.rk_blk k, ?_⟩
    rw [symPowerCharacterAtPlace, if_pos hU]
  · obtain ⟨H, hH, ho, -, hc⟩ := hB.pure_over_p P hP hpP j hj
    have hs := hsym k H (PadicHodge.localPullbackRep j Y) (PadicHodge.localPullbackRep j S) (fun g hg => e g (hH hg))
    obtain ⟨r, hr, -⟩ := hs.2.2.2.2.1 ι 1 (hc hU).2
    refine ⟨H, 0, Multiset.replicate (k + 1) 1, hH, ho, ⟨r, ?_⟩, fun h => by simpa using (Multiset.eq_of_mem_replicate h), JordanBlockRank.rk_rep_one k, ?_⟩
    · rw [Matrix.map_zero _ (map_zero _)]; exact hr
    · rw [symPowerCharacterAtPlace, if_neg hU]; exact DeRhamReciprocity.N.JordanTypeClauses.NilpotentExpTrivial.blockWeights_replicate_one _

end JordanTypeOverP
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
open SemistableCompatibility.I (HasWp)
namespace JordanTypeOverP
namespace WeightReindexPermutation
variable {p : ℕ} [Fact p.Prime]

theorem sumset_assoc (a b c : Multiset ℤ) : multisetSumset (multisetSumset a b) c = multisetSumset a (multisetSumset b c) := by
  simp only [multisetSumset, Multiset.bind_assoc, Multiset.bind_map, Multiset.map_bind, Multiset.map_map,
    Function.comp_def, add_assoc]

theorem singleton_zero_sumset (a : Multiset ℤ) : multisetSumset {0} a = a := by simp [multisetSumset]

theorem sumset_singleton_zero (a : Multiset ℤ) : multisetSumset a {0} = a := by
  simp only [multisetSumset, Multiset.map_singleton, add_zero]
  rw [Multiset.bind_singleton, Multiset.map_id']

theorem characterListProd_append_singleton (l : List (Multiset ℤ)) (x : Multiset ℤ) : characterListProd (l ++ [x]) = multisetSumset (characterListProd l) x := by
  induction l with
  | nil => simp [characterListProd, singleton_zero_sumset, sumset_singleton_zero]
  | cons a l ih =>
    simp only [List.cons_append, characterListProd, List.foldr_cons] at ih ⊢
    rw [ih, sumset_assoc]

theorem wz_eq_sumM_castSucc_last {s : ℕ} (U : Fin (s + 1) → Set (Ideal Zb)) (k : Fin (s + 1) → ℕ) (Q : Ideal Zb) :
    wz U k Q = multisetSumset (wz (fun t => U t.castSucc) (fun t => k t.castSucc) Q) (symPowerCharacterAtPlace (U (Fin.last s)) (k (Fin.last s)) Q) := by
  rw [wz, List.ofFn_succ', List.concat_eq_append, characterListProd_append_singleton]
  rfl

theorem wz_fin_zero_eq_replicate (U : Fin 0 → Set (Ideal Zb)) (k : Fin 0 → ℕ) (Q : Ideal Zb) :
    wz U k Q = Multiset.replicate 1 0 := by
  simp [wz, characterListProd]

theorem gen_sub {n D : ℕ} (σ : Fin D ≃ Fin n) {R : Rep n (Ol p)} {Z : Rep D (Ol p)} {g : G}
    (e : (Z g).val = (R g).val.submatrix σ σ) : (gen Z g).val = (gen R g).val.submatrix σ σ := by
  simp only [gen, Matrix.GeneralLinearGroup.map]
  change (Z g).val.map _ = ((R g).val.map _).submatrix σ σ
  rw [e]
  rfl

def permMatrixUnit {n : ℕ} (σ : Fin n ≃ Fin n) : GL (Fin n) (PadicHodge.Qp p) :=
  ⟨σ.toPEquiv.toMatrix, σ.symm.toPEquiv.toMatrix,
    by rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm, Equiv.toPEquiv_refl,
      PEquiv.toMatrix_refl],
    by rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self, Equiv.toPEquiv_refl,
      PEquiv.toMatrix_refl]⟩

theorem permMatrixUnit_conj {n : ℕ} (σ : Fin n ≃ Fin n) (M : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) :
    ((permMatrixUnit (p := p) σ).val * M * (permMatrixUnit (p := p) σ)⁻¹.val) = M.submatrix σ σ := by
  ext u v
  simp [permMatrixUnit, Matrix.mul_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_eq]

theorem hasWp_reidx {K : Fld} {P : Ideal Zb} {D n : ℕ} (σ : Fin D ≃ Fin n) {R : Rep n (Ol p)} {Z : Rep D (Ol p)}
    {x : Multiset ℤ} (h : ∀ g ∈ Gal K, (Z g).val = (R g).val.submatrix σ σ) (hR : HasWp K P R x) :
    HasWp K P Z x := by
  obtain rfl : D = n := by simpa using Fintype.card_congr σ
  intro j hj
  obtain ⟨H, J, β, hH, ho, ⟨r, hr⟩, h0, hrk, hw⟩ := hR j hj
  have hc : ∀ g ∈ H, PadicHodge.localPullbackRep j Z g = permMatrixUnit σ * PadicHodge.localPullbackRep j R (1⁻¹ * g * 1) * (permMatrixUnit σ)⁻¹ := by
    intro g hg
    rw [inv_one, one_mul, mul_one]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, permMatrixUnit_conj]
    exact gen_sub σ (h _ (hH hg).2)
  have := ((PadicHodge.local_admissibility_laws p).res D H H (PadicHodge.localPullbackRep j R) (PadicHodge.localPullbackRep j Z) (permMatrixUnit σ) 1 ho
    (fun g hg => by simpa using hg) hc).2.2.2.2 r _ hr
  refine ⟨H, J, β, hH, ho, ⟨r, ?_⟩, h0, hrk, hw⟩
  simpa using this

end WeightReindexPermutation
end JordanTypeOverP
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
open SemistableCompatibility.I (HasWp RankTwoBlockWithMonodromy)
namespace JordanTypeOverP
namespace SymProductInduction

theorem symProduct_blocks_induction (ht : TnJ) (hcr : CrJ) (hL : SemistableCompatibility.T.SemistableLocalLaws) {p : ℕ} [Fact p.Prime] {K : Fld} {P : Ideal Zb}
    (fK : FiniteDimensional ℚ K) (hP : P.IsMaximal) (hpP : (p : Zb) ∈ P) (ι : Ql p ≃+* ℂ) [NumberField K]
    (θ : G → (Ol p)ˣ) (aθ : (Qb →+* Ql p) → ℤ) (hθ : IsRep (Gal K) (c1 θ))
    (hθw : IsPotCrystallineWithWeights K (fun j => {aθ j}) (c1 θ)) :
    ∀ (s D : ℕ) (Y : Fin s → Rep 2 (Ol p)) (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (Z : Rep D (Ol p))
      (U : Fin s → Set (Ideal Zb)) (a b : Fin s → ℤ) (π : Fin s → Cusp K (Fin 2)),
      (∀ t, RankTwoBlockWithMonodromy ι K (U t) (a t) (b t) (Y t) (π t)) → IsPrd (Gal K) θ Y k e Z →
      IsRep (Gal K) Z ∧ HasWp K P Z (wz U k P)
  | 0, D, Y, k, e, Z, U, a, b, π, _, hprd => by
    obtain ⟨hr, σ, hσ, -⟩ := DeRhamReciprocity.F.ProductAutomorphyPolarization.emptyProductEqCharacter_holds p D K θ Y k e Z hprd
    refine ⟨hr hθ, WeightReindexPermutation.hasWp_reidx σ hσ ?_⟩
    rw [WeightReindexPermutation.wz_fin_zero_eq_replicate]
    exact hcr hL p 1 K P (c1 θ) fK hP hpP hθ _ hθw
  | s + 1, D, Y, k, e, Z, U, a, b, π, hB, hprd => by
    have hY : ∀ t, IsRep (Gal K) (Y t) := fun t => (hB t).aut.att.1
    obtain ⟨hr, D', e', Z', S, σ, hprd', hsym, hS, hZ, -⟩ :=
      DeRhamReciprocity.F.ProductAutomorphyPolarization.productSuccSplit_holds DeRhamReciprocity.F.symA_holds p s D K θ Y k e Z hprd
    obtain ⟨hr', hw'⟩ := symProduct_blocks_induction ht hcr hL fK hP hpP ι θ aθ hθ hθw s D' (fun t => Y t.castSucc)
      (fun t => k t.castSucc) e' Z' (fun t => U t.castSucc) (fun t => a t.castSucc) (fun t => b t.castSucc)
      (fun t => π t.castSucc) (fun t => hB _) hprd'
    have hSw := symJ_holds hL p K P fK hP hpP ι (U (Fin.last s)) (a _) (b _) (Y _) (π _) (k _) S (hB _) hsym (hS hY)
    refine ⟨hr hY hθ, WeightReindexPermutation.hasWp_reidx σ hZ ?_⟩
    rw [WeightReindexPermutation.wz_eq_sumM_castSucc_last]
    exact fun j hj => ht hL p D' (k (Fin.last s) + 1) K P Z' S j _ _ fK hj hr' (hS hY) (hw' j hj) (hSw j hj)

end SymProductInduction

theorem twistedSymPowerProductType_of (ht : TnJ) (hcr : CrJ) : TwistedSymPowerProductType := by
  intro hL p _ K P fK hP hpP ι _ s D θ aθ Y k e Z U a b π hθ hθw hB _ hprd
  exact (SymProductInduction.symProduct_blocks_induction ht hcr hL fK hP hpP ι θ aθ hθ hθw s D Y k e Z U a b π hB hprd).2

end JordanTypeOverP
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace WeightDensity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F PadicHodge PH
variable {p : ℕ} [Fact p.Prime]

theorem quo_diff (hQ : SemistableCompatibility.AdjointSubquotientSpread.AdSubQ p) {M N : Fld} {P₀ : Ideal Zb}
    {j : Qb →+* Ql p} {n : ℕ} {Y : Rep 2 (Ol p)} {ρ : Rep n (Ol p)} {μ : HodgeTateWeightFamily p} {a b : ℤ}
    (hMN : M ≤ N) (hN : FiniteDimensional ℚ N) (hmax : P₀.IsMaximal) (hp : (p : Zb) ∈ P₀) (hj : PadicHodge.Ind j P₀)
    (hY : SemistableCompatibility.DrW M (fun _ => {a, b}) Y) (hρ : SemistableCompatibility.DrW M μ ρ) (hq : AdQuo M (Gal N) Y ρ) (hab : a ≠ b) :
    ∃ c ∈ μ j, ∃ d ∈ μ j, a - b = c - d := by
  have hLL := PadicHodge.local_admissibility_laws p
  have hT := PadicHodge.trans p
  have hM : FiniteDimensional ℚ M := (hY P₀ hmax hp).1.1
  obtain ⟨hY1, hY2⟩ := (hY P₀ hmax hp).2 j hj
  obtain ⟨hρ1, hρ2⟩ := (hρ P₀ hmax hp).2 j hj
  have hopN := hT.op P₀ j N hj hN
  have hopM := hT.op P₀ j M hj hM
  have hle : localGaloisComap j N P₀ ≤ localGaloisComap j M P₀ := by
    rw [hopN.2.1, hopM.2.1]; exact Subgroup.comap_mono (AutomorphicRepresentationsGL.gal_anti hMN)
  obtain ⟨dY, hY'⟩ := SemistableCompatibility.AdjointSubquotientSpread.restr hLL hopN.1 hle hY1 hY2
  obtain ⟨dρ, hρ'⟩ := SemistableCompatibility.AdjointSubquotientSpread.restr hLL hopN.1 hle hρ1 hρ2
  obtain ⟨W, f, -, hr, heq⟩ := hq
  have hmem : ∀ g ∈ localGaloisComap j N P₀, PadicHodge.res j g ∈ Gal N := fun g hg => by rw [hopN.2.1] at hg; exact hg
  exact hQ n 2 (localGaloisComap j N P₀) (localPullbackRep j ρ) (localPullbackRep j Y) W f 1 (μ j) ({a, b} : Multiset ℤ) hopN.1 dρ dY
    hρ' hY' hr (fun g hg X => heq (PadicHodge.res j g) (hmem g hg) X) a (by simp) b (by simp) hab

theorem card_eq {M : Fld} {P₀ : Ideal Zb} {j : Qb →+* Ql p} {n : ℕ} {ρ : Rep n (Ol p)} {μ : HodgeTateWeightFamily p}
    (hmax : P₀.IsMaximal) (hp : (p : Zb) ∈ P₀) (hj : PadicHodge.Ind j P₀) (hρ : SemistableCompatibility.DrW M μ ρ) : (μ j).card = n := by
  obtain ⟨hρ1, hρ2⟩ := (hρ P₀ hmax hp).2 j hj
  obtain ⟨-, hht⟩ := (PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham n _ _ hρ1
  obtain ⟨M', hc, hM'⟩ := hht 1
  have : M' = μ j := Multiset.ext.2 fun i => by rw [hM' i, hρ2 i]
  rw [← this, hc]

theorem not_adjointQuotient_rank_zero {M N : Fld} {Y : Rep 2 (Ol p)} {ρ : Rep 0 (Ol p)} (hq : AdQuo M (Gal N) Y ρ) : False := by
  obtain ⟨W, f, -, hr, -⟩ := hq
  have hX : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) (Ql p)) ∈ LinearMap.range f :=
    (hr _).1 (by simp [Matrix.trace_fin_two])
  obtain ⟨w, hw⟩ := hX
  have h0 : w = 0 := Subtype.ext (by ext i; exact i.elim0)
  rw [h0, map_zero] at hw
  have := congrFun (congrFun hw 0) 0
  simp at this

end WeightDensity
end DeRhamReciprocity.DeRhamPotentialAutomorphy

namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace WeightDensity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F

theorem density_of_adjointSubquotient_aux (hJ : DeRhamReciprocity.JointDensityDichotomy) (hQ : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.AdjointSubquotientSpread.AdSubQ p) : IndependenceByHodgeTateWeights := by
  intro p d _ M Y τ a b C ν _ hY hBig hYd hτ _ _ hτd hC hab
  obtain ⟨-, N, hMN, hN, hadj, hsc⟩ := hBig
  rcases hJ p 2 d M N Y τ le_rfl hMN hN hY hτ hadj hsc with h | h
  · exact h
  exfalso
  let j : Qb →+* Ql p := (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := Ql p)).toRingHom
  obtain ⟨P₀, hmax, hp, hj⟩ := (PadicHodge.trans p).ind j
  by_cases hne : a = b
  · subst hne
    have hC0 : C < 0 := by simp at hab; omega
    have hν : ν j = 0 := Multiset.eq_zero_of_forall_notMem fun x hx => by
      have := hC j x hx; have := abs_nonneg x; omega
    have hd := card_eq hmax hp hj hτd
    rw [hν, Multiset.card_zero] at hd
    subst hd
    exact not_adjointQuotient_rank_zero h
  · obtain ⟨c, hc, e, he, hce⟩ := quo_diff (hQ p) hMN hN hmax hp hj hYd hτd h hne
    have h1 := abs_le.1 (hC j c hc)
    have h2 := abs_le.1 (hC j e he)
    rcases lt_abs.1 hab with h3 | h3 <;> omega

end WeightDensity
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace DeRhamBlockExistence
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)

def BlkOffS : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ)
  (M₀ L M Yv : Fld) [NumberField L] [NumberField M] (I : Type) [Fintype I] (σ : I → G) (B₀ : Finset ℕ)
    (U : Set (Ideal Zb)) (κ : ℤ), AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 M₀ → ContainsTwoPRootsOfUnity p M₀ → M₀ ≤ M → SplitFieldPair p L M σ B₀ → (IsSplitPlaceSetAwayFromEll p M U ∧ ∀ P ∈ U, ¬ Off B₀ P) → IsAvoidField L Yv → M ≤ Yv →
    (∀ P ∈ U, (p : Zb) ∈ P → ∀ i i', i ≠ i' → ∃ Q : Ideal Zb, Q.IsMaximal ∧ (σ i)⁻¹ • Q ∈ U ∧ (σ i')⁻¹ • Q ∉ U) →
    ∃ (L' : Fld) (_ : NumberField (M ⊔ L' : Fld)) (a b : ℤ) (Y : Rep 2 (Ol p)) (π π' : Cusp (M ⊔ L' : Fld) (Fin 2)),
      Ext L L' Yv ∧ Fd (M ⊔ L') ∧ a + b = 1 ∧ κ < b - a ∧ RankTwoBlockWithMonodromy ι (M ⊔ L') U a b Y π ∧
      Aut (M ⊔ L') ι 1 (fun _ => {a, b}) Y π' ∧
      ∀ x ∈ Gal L', ∀ x' ∈ Gal L', x⁻¹ * x' ∉ Gal M → Sep (M ⊔ L') (cjR x Y) (cjR x' Y)
def BlkStS : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ)
  (M₀ L M Yv : Fld) [NumberField L] [NumberField M] (I : Type) [Fintype I] (σ : I → G) (B₀ : Finset ℕ)
    (U : Set (Ideal Zb)) (κ : ℤ), AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 M₀ → ContainsTwoPRootsOfUnity p M₀ → M₀ ≤ M → SplitFieldPair p L M σ B₀ → (∃ P₀ : Ideal Zb, P₀.IsMaximal ∧ (p : Zb) ∈ P₀ ∧ U = {P | P.IsMaximal ∧ Same (kp M₀) P₀ P}) → IsAvoidField L Yv → M ≤ Yv →
    (∀ P ∈ U, (p : Zb) ∈ P → ∀ i i', i ≠ i' → ∃ Q : Ideal Zb, Q.IsMaximal ∧ (σ i)⁻¹ • Q ∈ U ∧ (σ i')⁻¹ • Q ∉ U) →
    ∃ (L' : Fld) (_ : NumberField (M ⊔ L' : Fld)) (a b : ℤ) (Y : Rep 2 (Ol p)) (π π' : Cusp (M ⊔ L' : Fld) (Fin 2)),
      Ext L L' Yv ∧ Fd (M ⊔ L') ∧ a + b = 1 ∧ κ < b - a ∧ RankTwoBlockWithMonodromy ι (M ⊔ L') U a b Y π ∧
      Aut (M ⊔ L') ι 1 (fun _ => {a, b}) Y π' ∧
      ∀ x ∈ Gal L', ∀ x' ∈ Gal L', x⁻¹ * x' ∉ Gal M → Sep (M ⊔ L') (cjR x Y) (cjR x' Y)
def BlkUpS : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] U a b (Y : Rep 2 (Ol p)) π,
  Fd M → RankTwoBlockWithMonodromy ι M U a b Y π → ∀ (M' : Fld) [NumberField M'], Fd M' → M ≤ M' → ∃ π', RankTwoBlockWithMonodromy ι M' U a b Y π'

theorem blkEx_of (h1 : BlkOffS) (h2 : BlkStS) (h3 : BlkUpS) : BlkEx := by
  intro p _ ι
  refine ⟨?_, fun M _ U a b Y π hM hB M' _ hM' hle => h3 p ι M U a b Y π hM hB M' hM' hle⟩
  intro M₀ L M Yv _ _ I _ σ B₀ U κ hBf hMu hle hF hS hAv hMY hsep
  rcases hS with hS | hS
  · exact h1 p ι M₀ L M Yv I σ B₀ U κ hBf hMu hle hF hS hAv hMY hsep
  · exact h2 p ι M₀ L M Yv I σ B₀ U κ hBf hMu hle hF hS hAv hMY hsep

end DeRhamBlockExistence
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace BlockBaseChange
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy)
open SemistableCompatibility.I (NZp RankTwoBlockWithMonodromy)
variable {p : ℕ} [Fact p.Prime]

theorem wd_r {n : ℕ} {H H' : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n} {r : PadicHodge.Γ p → Matrix (Fin n) (Fin n) (PadicHodge.Qp p)}
    {N : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)} (ho : IsOpen (H' : Set (PadicHodge.Γ p))) (hle : H' ≤ H) (h : PadicHodge.IsWeilDeligneRepOf H ρ r N) :
    PadicHodge.IsWeilDeligneRepOf H' ρ r N := by
  have := ((PadicHodge.local_admissibility_laws p).res n H H' ρ ρ 1 1 ho (fun g hg => by simpa using hle hg) (fun g _ => by simp)).2.2.2.2 r N h
  simpa using this

theorem localJordanType_restrict {n : ℕ} {J : Matrix (Fin n) (Fin n) ℤ} {H H' : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n}
    (ho : IsOpen (H' : Set (PadicHodge.Γ p))) (hle : H' ≤ H) (h : SemistableCompatibility.TyL J H ρ) : SemistableCompatibility.TyL J H' ρ := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, wd_r ho hle hr⟩

theorem localPure_restrict {n : ℕ} {ι : PadicHodge.Qp p ≃+* ℂ} {w : ℤ} {H H' : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n}
    (ho : IsOpen (H' : Set (PadicHodge.Γ p))) (hle : H' ≤ H) (h : IsWeilDelignePure ι w H ρ) : IsWeilDelignePure ι w H' ρ := by
  obtain ⟨r, N, hr, hp⟩ := h
  exact ⟨r, N, wd_r ho hle hr, fun g hg => hp g (hle hg)⟩

theorem pureZero_restrict {n : ℕ} {ι : PadicHodge.Qp p ≃+* ℂ} {w : ℤ} {H H' : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n}
    (ho : IsOpen (H' : Set (PadicHodge.Γ p))) (hle : H' ≤ H) (h : IsWeilDelignePureZeroMonodromy ι w H ρ) : IsWeilDelignePureZeroMonodromy ι w H' ρ := by
  obtain ⟨r, hr, hp⟩ := h
  exact ⟨r, wd_r ho hle hr, fun g hg => hp g (hle hg)⟩

theorem crys_r {n : ℕ} {H H' : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n}
    (ho : IsOpen (H' : Set (PadicHodge.Γ p))) (hle : H' ≤ H) (h : PadicHodge.Crys H ρ) : PadicHodge.Crys H' ρ :=
  ((PadicHodge.local_admissibility_laws p).res n H H' ρ ρ 1 1 ho (fun g hg => by simpa using hle hg) (fun g _ => by simp)).1 h

theorem localSubgroup_antitone {K L : Fld} (hKL : K ≤ L) (j : Qb →+* Ql p) (P : Ideal Zb) : PadicHodge.localGaloisComap j L P ≤ PadicHodge.localGaloisComap j K P :=
  fun _ hg => ⟨hg.1, IntermediateField.fixingSubgroup_le hKL hg.2⟩

theorem nonzeroMonodromyAtP_iff_of_le {M M' : Fld} (hle : M ≤ M') (fM' : FiniteDimensional ℚ M') {P : Ideal Zb} {Y : Rep 2 (Ol p)} :
    NZp M' P Y ↔ NZp M P Y := by
  constructor
  · intro h j hj
    obtain ⟨H, h1, h2, h3⟩ := h j hj
    exact ⟨H, le_trans h1 (localSubgroup_antitone hle j P), h2, h3⟩
  · intro h j hj
    obtain ⟨H, h1, h2, h3⟩ := h j hj
    have ho := ((PadicHodge.trans p).op P j M' hj fM').1
    exact ⟨H ⊓ PadicHodge.localGaloisComap j M' P, inf_le_right, h2.inter ho, localJordanType_restrict (h2.inter ho) inf_le_left h3⟩

end BlockBaseChange
end DeRhamReciprocity.DeRhamPotentialAutomorphy

namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace BlockBaseChange
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy)
open SemistableCompatibility.I (NZp RankTwoBlockWithMonodromy)

theorem blkUpS_of (trn : TrN) (jd0 : DeRhamReciprocity.JointDensityDichotomy) (jd1 : DeRhamReciprocity.JointDensityByDimension) : DeRhamBlockExistence.BlkUpS := by
  intro p _ ι M _ U a b Y π hM h M' _ hM' le
  have fM : FiniteDimensional ℚ M := hM.1.fd
  have fM' : FiniteDimensional ℚ M' := hM'.1.fd
  have rY : IsRep (Gal M) Y := h.aut.att.1
  have big' : HasBigAdjointImage M' Y := ((jd1 jd0 p 2 2 M Y Y fM rY rY h.big).2.2.2 M' le fM').2
  obtain ⟨π', aut', sph'⟩ := (trn p ι M hM).1 2 M' 1 _ Y π (by norm_num) hM' le h.aut
    (PolarisedBlock.irr_of_big big')
  refine ⟨π', ⟨aut', big', fun P hP hp => ?_, fun P hP hp => ?_, fun P hP hp hU => sph' P hP (h.sph P hP hp hU),
    fun P hP hp => DeRhamReciprocity.F.PurityUnderExtension.isPureOfWeightAt_restrict hP hp rY (h.pure P hP hp), SemistableCompatibility.SymmetricIrreducibleChain.deRhamWeights_of_le₂ (PadicHodge.local_admissibility_laws p) fM' le h.dr,
    fun P hP hp j hj => ?_⟩⟩
  · rw [← h.nz P hP hp]
    exact ⟨fun x => DeRhamReciprocity.F.PowerDegreeMonodromyUp.nz_up x, fun x => DeRhamReciprocity.F.PowerDegreeMonodromyUp.nz_up x⟩
  · rw [nonzeroMonodromyAtP_iff_of_le le fM', h.nzp P hP hp]
  · obtain ⟨H, h1, h2, h3, h4⟩ := h.pure_over_p P hP hp j hj
    have ho := ((PadicHodge.trans p).op P j M' hj fM').1
    have ho' := h2.inter ho
    exact ⟨H ⊓ PadicHodge.localGaloisComap j M' P, inf_le_right, ho', localPure_restrict ho' inf_le_left h3, fun hU =>
      ⟨crys_r ho' inf_le_left (h4 hU).1, pureZero_restrict ho' inf_le_left (h4 hU).2⟩⟩

end BlockBaseChange
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
