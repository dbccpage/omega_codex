import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.WeightIndependence
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.BlockWeights.PullbackRepresentations
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.AdjointUnipotent
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.SymmetricPowerTensor
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.WeightMultisets
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.WeierstrassScheme
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.LocalConditionsCongruence
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.F
namespace BlockSumLocalRepresentation
open PadicHodge

variable {p : ℕ} [Fact p.Prime] {n d : ℕ}

def blockSumUnit₂ {A : Type} [CommRing A] (f : Fin d → GL (Fin n) A) : GL (Fin (n * d)) A :=
  Units.map (PadicHodge.blk (A := A) (n := n) (d := d)).toMonoidHom (MulEquiv.piUnits.symm f)

theorem blockSumUnit_val {A : Type} [CommRing A] (f : Fin d → GL (Fin n) A) :
    (blockSumUnit₂ f).val = PadicHodge.blk fun i => (f i).val := rfl

theorem blk_apply {A : Type} [CommRing A] (M : Fin d → Matrix (Fin n) (Fin n) A) (a b : Fin n) (i i' : Fin d) :
    PadicHodge.blk M (finProdFinEquiv (a, i)) (finProdFinEquiv (b, i')) = if i = i' then M i a b else 0 := by
  change Matrix.reindex _ _ (Matrix.blockDiagonal M) _ _ = _
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.blockDiagonal_apply]

theorem adm_blk {R B : Type} [CommRing R] [CommRing B] [Algebra R (Qp p)] [Algebra R B]
    (σ : Γ p → B →ₐ[R] B) {H : Subgroup (Γ p)} (hd : 0 < d) {ρ : Fin d → LRep p n} {τ : LRep p (n * d)}
    (e : ∀ g, (τ g).val = PadicHodge.blk fun i => (ρ i g).val) (h : ∀ i, IsRepL H (ρ i) ∧ Adm σ H (ρ i)) :
    IsRepL H τ ∧ Adm σ H τ := by
  choose W hW using fun i => (h i).2
  refine ⟨⟨(h ⟨0, hd⟩).1.1, fun a ha b hb => Units.ext ?_, ?_⟩,
    Units.map PadicHodge.blk.toMonoidHom (MulEquiv.piUnits.symm W), fun g hg => ?_⟩
  · rw [Units.val_mul, e, e, e, ← map_mul]
    exact congrArg PadicHodge.blk (funext fun i => congrArg Units.val ((h i).1.2.1 a ha b hb))
  · simp only [e]
    exact (continuous_id.matrix_blockDiagonal.matrix_reindex _ _).comp_continuousOn
      (continuousOn_pi.2 fun i => (h i).1.2.2)
  · change act _ _ _ (PadicHodge.blk fun i => (W i).val) = PadicHodge.blk fun i => (W i).val
    rw [act, e, blk_map _ (map_zero _), blk_map _ (map_zero _), ← map_mul]
    exact congrArg PadicHodge.blk (funext fun i => hW i g hg)

theorem crys_blk {H : Subgroup (Γ p)} (hd : 0 < d) {ρ : Fin d → LRep p n} {τ : LRep p (n * d)}
    (e : ∀ g, (τ g).val = PadicHodge.blk fun i => (ρ i g).val) (h : ∀ i, Crys H (ρ i)) : Crys H τ :=
  adm_blk σB hd e h

theorem integral_blockSum {H : Subgroup (Γ p)} {ρ : Fin d → LRep p n} {τ : LRep p (n * d)}
    (e : ∀ g, (τ g).val = PadicHodge.blk fun i => (ρ i g).val) (h : ∀ i, IsIntegralRepOn H (ρ i)) : IsIntegralRepOn H τ := by
  intro g hg x y
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨b, i'⟩, rfl⟩ := finProdFinEquiv.surjective y
  rw [e, blk_apply]
  split_ifs with hi
  · exact h i g hg a b
  · simp

theorem ht_blk {H : Subgroup (Γ p)} (hd : 0 < d) {ρ : Fin d → LRep p n} {τ : LRep p (n * d)}
    (e : ∀ g, (τ g).val = PadicHodge.blk fun i => (ρ i g).val) (h : ∀ i, Crys H (ρ i)) (γ : Γ p)
    (M : Fin d → Multiset ℤ) (hM : ∀ i, HasHT H (ρ i) γ (M i)) : HasHT H τ γ (∑ i, M i) :=
  (deRham_and_hasHodgeTateWeights_sum (local_admissibility_laws p) hd e fun i => (local_admissibility_laws p).cris_dR _ _ _ (h i)).2 γ M hM

end BlockSumLocalRepresentation
end DeRhamReciprocity.F
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.F
namespace PermutationUnitConjugation
open PadicHodge BlockSumLocalRepresentation

variable {p : ℕ} [Fact p.Prime]

def permMatrixUnit₃ {A : Type} [CommRing A] {N : ℕ} (f : Fin N ≃ Fin N) : GL (Fin N) A :=
  ⟨f.toPEquiv.toMatrix, f.symm.toPEquiv.toMatrix,
    by rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm, Equiv.toPEquiv_refl,
      PEquiv.toMatrix_refl],
    by rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self, Equiv.toPEquiv_refl,
      PEquiv.toMatrix_refl]⟩

theorem permMatrixUnit_conj₃ {A : Type} [CommRing A] {N : ℕ} (f : Fin N ≃ Fin N) (M : Matrix (Fin N) (Fin N) A) :
    (permMatrixUnit₃ f).val * M * (permMatrixUnit₃ f)⁻¹.val = M.submatrix f f := by
  change f.toPEquiv.toMatrix * M * f.symm.toPEquiv.toMatrix = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Equiv.symm_symm]
  rfl

def reU {A : Type} [CommRing A] {N N' : ℕ} (f : Fin N' ≃ Fin N) (X : GL (Fin N) A) : GL (Fin N') A :=
  Units.map (Matrix.reindexAlgEquiv A A f.symm).toMonoidHom X

theorem reindexUnit_val {A : Type} [CommRing A] {N N' : ℕ} (f : Fin N' ≃ Fin N) (X : GL (Fin N) A) :
    (reU f X).val = X.val.submatrix f f := rfl

theorem reindexUnit_inv_val {A : Type} [CommRing A] {N N' : ℕ} (f : Fin N' ≃ Fin N) (X : GL (Fin N) A) :
    (reU f X)⁻¹.val = X⁻¹.val.submatrix f f := rfl

theorem submatrix_mul_mul {A : Type} [CommRing A] {N N' : ℕ} (f : Fin N' ≃ Fin N) (a b c : Matrix (Fin N) (Fin N) A) :
    (a * b * c).submatrix f f = a.submatrix f f * b.submatrix f f * c.submatrix f f := by
  have := map_mul (Matrix.reindexAlgEquiv A A f.symm) (a * b) c
  rw [map_mul (Matrix.reindexAlgEquiv A A f.symm) a b] at this
  exact this

theorem cast_val {N N' : ℕ} (h : N = N') (ρ : LRep p N) (g : Γ p) :
    ((h ▸ ρ) g).val = (ρ g).val.submatrix (finCongr h.symm) (finCongr h.symm) := by
  subst h; rfl

end PermutationUnitConjugation
end DeRhamReciprocity.F
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.F
namespace BlockDiagonalEntries₂
open PadicHodge BlockSumLocalRepresentation PermutationUnitConjugation
open Classical

variable {p : ℕ} [Fact p.Prime]

def numberedBlockDiagonal {N D : ℕ} {I : Type} (e : Fin N ≃ I × Fin D) (τ : I → LRep p D) (g : Γ p) :
    Matrix (Fin N) (Fin N) (Qp p) :=
  Matrix.of fun s t => if (e s).1 = (e t).1 then (τ (e s).1 g).val (e s).2 (e t).2 else 0

def piE {N D k m : ℕ} {I : Type} (e : Fin N ≃ I × Fin D) (E : I ≃ Fin k ⊕ Fin m) : Fin N ≃ Fin (D * k + D * m) :=
  e.trans ((Equiv.prodComm _ _).trans ((Equiv.prodCongr (Equiv.refl _) E).trans
    ((Equiv.prodSumDistrib _ _ _).trans ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv))))

theorem entry {N D k m : ℕ} {I : Type} (e : Fin N ≃ I × Fin D) (E : I ≃ Fin k ⊕ Fin m) (τ : I → LRep p D)
    (g : Γ p) : numberedBlockDiagonal e τ g = (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks
      (blockSumUnit₂ fun t => τ (E.symm (Sum.inl t)) g).val 0 0 (blockSumUnit₂ fun t => τ (E.symm (Sum.inr t)) g).val)).submatrix
      (piE e E) (piE e E) := by
  ext s t
  obtain ⟨⟨i, a⟩, rfl⟩ := e.symm.surjective s
  obtain ⟨⟨i', b⟩, rfl⟩ := e.symm.surjective t
  obtain ⟨u, rfl⟩ := E.symm.surjective i
  obtain ⟨u', rfl⟩ := E.symm.surjective i'
  cases u <;> cases u' <;> simp [numberedBlockDiagonal, piE, blockSumUnit_val, blk_apply]

end BlockDiagonalEntries₂
end DeRhamReciprocity.F
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.F
namespace BlockSumConjugation
open PadicHodge BlockSumLocalRepresentation PermutationUnitConjugation BlockDiagonalEntries₂
open Classical

variable {p : ℕ} [Fact p.Prime]

theorem mul_conj_eq_conj_conj {A : Type} [CommRing A] {N : ℕ} (a q : GL (Fin N) A) (R : Matrix (Fin N) (Fin N) A) :
    (a * q).val * R * (a * q)⁻¹.val = a.val * (q.val * R * q⁻¹.val) * a⁻¹.val := by
  simp only [Units.val_mul, mul_inv_rev, Matrix.mul_assoc]

theorem core {N D : ℕ} {I : Type} [Fintype I] (H : Subgroup (Γ p)) (ρ : LRep p N) (X : GL (Fin N) (Qp p))
    (e : Fin N ≃ I × Fin D) (τ : I → LRep p D) (w : Γ p → I → Multiset ℤ) (S : Finset I) (γ₁ γ₂ : Γ p)
    (hD : 0 < D) (hρ : ∀ g ∈ H, (ρ g).val = X.val * numberedBlockDiagonal e τ g * X⁻¹.val)
    (hτ : ∀ i, Crys H (τ i) ∧ IsIntegralRepOn H (τ i) ∧ ∀ γ, HasHT H (τ i) γ (w γ i))
    (h₁ : ∃ i, i ∈ S) (h₂ : ∃ i, i ∉ S) (lo : ∀ i ∈ S, ∀ i' ∉ S, ∀ x ∈ w γ₁ i, ∀ y ∈ w γ₁ i', x < y)
    (hi : ∀ i ∈ S, ∀ i' ∉ S, ∀ x ∈ w γ₂ i, ∀ y ∈ w γ₂ i', y < x) :
    ∃ (n₁ n₂ : ℕ) (h : N = n₁ + n₂) (ρ₁ : LRep p n₁) (ρ₂ : LRep p n₂), HasTwoWeightClusters H (h ▸ ρ) ρ₁ ρ₂ := by
  let E : I ≃ Fin (Fintype.card {i // i ∈ S}) ⊕ Fin (Fintype.card {i // i ∉ S}) :=
    (Equiv.sumCompl (fun i => i ∈ S)).symm.trans (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _))
  have mS : ∀ t, E.symm (Sum.inl t) ∈ S := fun t => by simp [E]
  have mT : ∀ t, E.symm (Sum.inr t) ∉ S := fun t => by
    simpa [E] using ((Fintype.equivFin {a // a ∉ S}).symm t).2
  obtain ⟨i₁, m₁⟩ := h₁
  obtain ⟨i₂, m₂⟩ := h₂
  have hk : 0 < Fintype.card {i // i ∈ S} := Fintype.card_pos_iff.2 ⟨⟨i₁, m₁⟩⟩
  have hm : 0 < Fintype.card {i // i ∉ S} := Fintype.card_pos_iff.2 ⟨⟨i₂, m₂⟩⟩
  have hN : N = D * Fintype.card {i // i ∈ S} + D * Fintype.card {i // i ∉ S} := by
    have a := Fintype.card_congr e
    have b := Fintype.card_congr E
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_sum] at a b
    rw [a, b]; ring
  let c := finCongr hN.symm
  let ψ := c.trans (piE e E)
  refine ⟨_, _, hN, fun g => blockSumUnit₂ fun t => τ (E.symm (Sum.inl t)) g,
    fun g => blockSumUnit₂ fun t => τ (E.symm (Sum.inr t)) g, reU c X * permMatrixUnit₃ ψ,
    fun γ => ∑ t, w γ (E.symm (Sum.inl t)), fun γ => ∑ t, w γ (E.symm (Sum.inr t)), γ₁, γ₂,
    Nat.mul_pos hD hk, Nat.mul_pos hD hm, fun g hg => ?_,
    crys_blk hk (fun g => rfl) (fun t => (hτ _).1), crys_blk hm (fun g => rfl) (fun t => (hτ _).1),
    integral_blockSum (fun g => rfl) (fun t => (hτ _).2.1), integral_blockSum (fun g => rfl) (fun t => (hτ _).2.1),
    fun γ => ⟨ht_blk hk (fun g => rfl) (fun t => (hτ _).1) γ _ fun t => (hτ _).2.2 γ,
      ht_blk hm (fun g => rfl) (fun t => (hτ _).1) γ _ fun t => (hτ _).2.2 γ⟩, ?_, ?_⟩
  · rw [mul_conj_eq_conj_conj, permMatrixUnit_conj₃, cast_val, hρ g hg, submatrix_mul_mul, entry e E τ g, Matrix.submatrix_submatrix, reindexUnit_val,
      reindexUnit_inv_val]
    rfl
  · intro x hx y hy
    obtain ⟨t, -, ht⟩ := Multiset.mem_sum.1 hx
    obtain ⟨t', -, ht'⟩ := Multiset.mem_sum.1 hy
    exact lo _ (mS t) _ (mT t') x ht y ht'
  · intro x hx y hy
    obtain ⟨t, -, ht⟩ := Multiset.mem_sum.1 hx
    obtain ⟨t', -, ht'⟩ := Multiset.mem_sum.1 hy
    exact hi _ (mS t) _ (mT t') x ht y ht'

end BlockSumConjugation
end DeRhamReciprocity.F
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.F
namespace BlockDiagonalEqBlock
open PadicHodge BlockSumLocalRepresentation BlockDiagonalEntries₂

theorem blockDiagMatrix_eq_blockSum {p : ℕ} [Fact p.Prime] {n c : ℕ} (ρ : Fin c → LRep p n) (g : Γ p) :
    numberedBlockDiagonal (finProdFinEquiv.symm.trans (Equiv.prodComm (Fin n) (Fin c))) ρ g = PadicHodge.blk fun i => (ρ i g).val := by
  ext s t
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective s
  obtain ⟨⟨b, i'⟩, rfl⟩ := finProdFinEquiv.surjective t
  rw [blk_apply]
  simp only [numberedBlockDiagonal, Matrix.of_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk]

end BlockDiagonalEqBlock

namespace TensorBlockClusters

theorem blockSumHasTwoWeightClusters_holds : BlockSumHasTwoWeightClusters := by
  intro p _ n c H τ X ρ w S γ₁ γ₂ _ hn e hρ h₁ h₂ lo hi
  exact BlockSumConjugation.core H τ X (finProdFinEquiv.symm.trans (Equiv.prodComm (Fin n) (Fin c))) ρ w S γ₁ γ₂ hn
    (fun g hg => by rw [BlockDiagonalEqBlock.blockDiagMatrix_eq_blockSum]; exact e g hg) hρ h₁ h₂ lo hi

end TensorBlockClusters

namespace PotentiallyCrystallineClusters

theorem tensorHasTwoClusters_holds : TensorHasTwoClusters := TensorBlockClusters.tensorHasTwoClusters_of TensorBlockClusters.blockSumHasTwoWeightClusters_holds TensorBlockClusters.blkW_holds

end PotentiallyCrystallineClusters
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.StronglyIrreducibleUnipotent
open DeRhamReciprocity.N.EigenvectorDecomposition DeRhamReciprocity.N.TateModuleNonzeroMonodromy

theorem nrm_ex (M K' : Fld) (hK' : M ≤ K') (hfd : FiniteDimensional ℚ K') :
    ∃ K'' : Fld, K' ≤ K'' ∧ FiniteDimensional ℚ K'' ∧ GalOver M K'' := by
  obtain ⟨Y, hY, hXY, hn⟩ := DeRhamReciprocity.FieldAndWeightBounds.closure_ex K' hfd
  exact ⟨Y, hXY, hY, hn.over (le_trans hK' hXY)⟩

theorem one_of {p : ℕ} [Fact p.Prime] {M : Fld} {r : Rep 2 (Ql p)} (hom : IsHom (Gal M) r) : r 1 = 1 := by
  have e := hom 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at e
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)

theorem gen_val {p : ℕ} [Fact p.Prime] {n : ℕ} (E : Rep n (Ol p)) (g : G) (i j : Fin n) :
    (gen E g).val i j = ((E g).val i j : Ql p) := rfl

theorem gen_ne {p : ℕ} [Fact p.Prime] {n : ℕ} (E : Rep n (Ol p)) (g : G) (h : E g ≠ 1) : (gen E g).val ≠ 1 := by
  intro e
  apply h
  refine Units.ext (Matrix.ext fun i j => Subtype.ext ?_)
  have := congrFun (congrFun e i) j
  rw [gen_val] at this
  rw [this]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij]

theorem gen_hom' {p : ℕ} [Fact p.Prime] {n : ℕ} {H : Subgroup G} {E : Rep n (Ol p)} (h : IsHom H E) :
    IsHom H (gen E) := by
  intro a ha b hb
  simp only [gen, h a ha b hb, map_mul]

theorem unip {p : ℕ} [Fact p.Prime] {M N : Fld} {P₀ : Ideal Zb} {E : Rep 2 (Ol p)} (hZ : InertiaImageInfinite M P₀ E)
    (hN : FiniteDimensional ℚ N) (hu : ∀ g ∈ Ine P₀ ⊓ Gal M ⊓ Gal N, ((gen E g).val - 1) ^ 2 = 0) :
    ∀ K' : Fld, M ≤ K' → FiniteDimensional ℚ K' →
      ∃ u ∈ Gal K', (gen E u).val ≠ 1 ∧ ((gen E u).val - 1) ^ 2 = 0 := by
  intro K' _ hK
  obtain ⟨g, hg, hg1⟩ := hZ (K' ⊔ N) inferInstance
  have h1 : Gal (K' ⊔ N) ≤ Gal K' := gal_anti le_sup_left
  have h2 : Gal (K' ⊔ N) ≤ Gal N := gal_anti le_sup_right
  exact ⟨g, h1 hg.2, gen_ne E g hg1, hu g ⟨hg.1, h2 hg.2⟩⟩

end DeRhamReciprocity.F.StronglyIrreducibleUnipotent

namespace DeRhamReciprocity.F.StronglyIrreducibleUnipotent
open DeRhamReciprocity.N.EigenvectorDecomposition DeRhamReciprocity.N.TateModuleNonzeroMonodromy

theorem str_of_irr {p : ℕ} [Fact p.Prime] {F M : Fld} {r : Rep 2 (Ql p)} (hom : IsHom (Gal F) r) (hFM : F ≤ M)
    (hIM : Irr (Gal F) r) (hU : ∀ K' : Fld, M ≤ K' → FiniteDimensional ℚ K' →
      ∃ u ∈ Gal K', (r u).val ≠ 1 ∧ ((r u).val - 1) ^ 2 = 0) :
    ∀ K' : Fld, M ≤ K' → FiniteDimensional ℚ K' → Irr (Gal K') r := by
  intro K' hK' hfd V hV
  by_contra hc
  rw [not_or] at hc
  obtain ⟨K'', h1, h2, hgal⟩ := nrm_ex F K' (le_trans hFM hK') hfd
  obtain ⟨u, hu, hu1, hu2⟩ := hU K'' (le_trans hK' h1) h2
  obtain ⟨-, Q, -, -, hQ⟩ := uniq ((r u).val - 1) (sub_ne_zero.2 hu1) (by rw [← sq]; exact hu2)
  have hsub : Gal K'' ≤ Gal K' := gal_anti h1
  have hsubM : Gal K'' ≤ Gal F := gal_anti (le_trans hFM (le_trans hK' h1))
  have hVc := hQ V hc.1 hc.2 (fun v hv => by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; exact V.sub_mem (hV u (hsub hu) v hv) hv)
  refine (not_or.2 hc) (hIM V ?_)
  intro g hg v hv
  have rinv : r g⁻¹ = (r g)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← hom _ (inv_mem hg) _ hg, inv_mul_cancel, one_of hom])
  have ginv : ∀ w, (r g)⁻¹.val *ᵥ ((r g).val *ᵥ w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  let Vg : Submodule (Ql p) (Fin 2 → Ql p) := V.comap (Matrix.mulVecLin (r g)⁻¹.val)
  have mem : ∀ w, w ∈ Vg ↔ (r g)⁻¹.val *ᵥ w ∈ V := fun w => Iff.rfl
  have hb : Vg ≠ ⊥ := by
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff V).1 hc.1
    intro h
    have hm : (r g).val *ᵥ y ∈ Vg := by rw [mem, ginv]; exact hy
    rw [h, Submodule.mem_bot] at hm
    apply hy0; rw [← ginv y, hm, Matrix.mulVec_zero]
  have ht : Vg ≠ ⊤ := by
    intro h; apply hc.2; rw [eq_top_iff]; intro y _
    have hm : (r g).val *ᵥ y ∈ Vg := h ▸ Submodule.mem_top
    rwa [mem, ginv] at hm
  have hs : ∀ w ∈ Vg, ((r u).val - 1) *ᵥ w ∈ Vg := by
    intro w hw; rw [mem] at hw ⊢
    have hc' : g⁻¹ * u * g ∈ Gal K'' := by
      have := hgal.2 g⁻¹ (inv_mem hg) u hu; rwa [inv_inv] at this
    have e : (r g)⁻¹.val * ((r u).val - 1) = ((r (g⁻¹ * u * g)).val - 1) * (r g)⁻¹.val := by
      rw [hom _ (mul_mem (inv_mem hg) (hsubM hu)) _ hg, hom _ (inv_mem hg) _ (hsubM hu), rinv]
      simp only [Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc,
        Units.mul_inv]
    rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    exact V.sub_mem (hV _ (hsub hc') _ hw) hw
  have hVg := hQ Vg hb ht hs
  have hm : (r g).val *ᵥ v ∈ Vg := by rw [mem, ginv]; exact hv
  rwa [hVg, ← hVc] at hm

end DeRhamReciprocity.F.StronglyIrreducibleUnipotent
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.TateStrongIrreducibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.TateLineCharacters

theorem tateModuleStronglyIrreducible_of (hC : ChrEps) (hE : CyclotomicPowerNotLineCharacter) (hH : RegularReciprocity.Hodge) (tX : EllipticTateModule.T.TateModuleExistence) (tG : EllipticTateModule.T.TateModuleGoodReduction) (gB : EllipticTateModule.T.GoodReductionBasics)
    (tD : EllipticTateModule.T.TateDeterminantCyclotomic) (tO : EllipticTateModule.T.OrdinaryUnramifiedQuotient) : DeRhamReciprocity.F.TateModuleStatements.TateModuleStronglyIrreducible := by
  intro p _ M W E P₀ N hM hW hT hR hO hZ hN hU
  have hom := StronglyIrreducibleUnipotent.gen_hom' hR.1
  have hIrr : Irr (Gal (kp M)) (gen E) := by
    intro V hV
    by_contra hc
    rw [not_or] at hc
    obtain ⟨v, χ, hv0, hχ⟩ := LineAndCharacterExtraction.char_of (gen E) V hV hc.1 hc.2
    have L : StableLineData p M W E v χ := ⟨hM, hW, hT, hR, hO, hv0, hχ⟩
    obtain ⟨a, N', hN', hle, he⟩ := hC hH tX tG gB tD tO p M W E v χ L
    exact hE tX tG gB tD p M W E v χ L a N' hN' hle he
  exact StronglyIrreducibleUnipotent.str_of_irr hom hM.1.le hIrr (StronglyIrreducibleUnipotent.unip hZ hN hU)

end DeRhamReciprocity.F.TateStrongIrreducibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.CrystallineLineCharacter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
structure GoodReductionOverP (p : ℕ) (M : Fld) (W : WeierstrassCurve Qb) : Prop where
  ovr : EllipticTateModule.IsEllipticCurveOver M W
  ord : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ a : ℤ, EllipticTateModule.GoodAt M W P a
structure Line (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb)) (W : WeierstrassCurve Qb)
    (e : ℕ → Fin 2 → EllipticTateModule.Pt W) (ρ : Rep 2 ℤ_[p]) (v : Fin 2 → Ql p) (χ : G → (Ql p)ˣ) : Prop where
  curveCondition : GoodReductionOverP p M W
  tate : EllipticTateModule.Tate M W e ρ
  nz : v ≠ 0
  eig : ∀ g ∈ Gal M, (gen (EllipticTateModule.du ρ) g).val *ᵥ v = (χ g : Ql p) • v
def LineCharacterIsDeRham : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) (e : ℕ → Fin 2 → EllipticTateModule.Pt W) (ρ : Rep 2 ℤ_[p]) (v : Fin 2 → Ql p) (χ : G → (Ql p)ˣ),
  Line p M U W e ρ v χ → ∃ μ : RegularReciprocity.HTw p, RegularReciprocity.Geo .dR M μ (RegularReciprocity.chRep χ)
end DeRhamReciprocity.N.CrystallineLineCharacter
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace LineCharacterStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open CrystallineLineCharacter

structure EllipticCrystallineHypotheses : Prop where
  coh : UnitarySimilitudeShimura.HasCoh
  cheb : CharactersWithLocalConditions.Chebotarev
  firstEllipticHypothesis : EllipticTateModule.T.WeierstrassProjectiveModel
  pm : EllipticTateModule.T.PointMapAdditive
  existenceProperty : EllipticTateModule.T.TateModuleExistence
  goodReductionBasics₂ : EllipticTateModule.T.GoodReductionBasics
  tateModuleGoodReduction₂ : EllipticTateModule.T.TateModuleGoodReduction
  tateModuleDeterminant : EllipticTateModule.T.TateDeterminantCyclotomic
  n2 : EllipticTateModule.T.N2

def LineCharacterHasIntegralModel : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) (e : ℕ → Fin 2 → EllipticTateModule.Pt W) (ρ : Rep 2 ℤ_[p]) (v : Fin 2 → Ql p) (χ : G → (Ql p)ˣ),
  Line p M U W e ρ v χ → ∃ r : Rep 1 (Ol p), IsRep (Gal M) r ∧ ∀ g ∈ Gal M, gen r g = RegularReciprocity.chRep χ g

def LineCharacterCrystalline₄ : Prop := EllipticCrystallineHypotheses → ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) (e : ℕ → Fin 2 → EllipticTateModule.Pt W) (ρ : Rep 2 ℤ_[p]) (v : Fin 2 → Ql p) (χ : G → (Ql p)ˣ),
  Line p M U W e ρ v χ → (∃ g ∈ Gal M, (χ g : Ql p) ≠ 1) →
  (∃ g ∈ Gal M, (χ g : Ql p) ≠ (gen (EllipticTateModule.du ρ) g).val.det) →
  ∀ r : Rep 1 (Ol p), IsRep (Gal M) r → (∀ g ∈ Gal M, gen r g = RegularReciprocity.chRep χ g) →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → UnitarySimilitudeShimura.CrisBox 1 M P r

def CrystallineLineCharacterDeRham : Prop := EllipticTateModule.T.TateModuleExistence → EllipticTateModule.T.TateModuleGoodReduction → EllipticTateModule.T.GoodReductionBasics → ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M]
  (U : Set (Ideal Zb)) (W : WeierstrassCurve Qb) (e : ℕ → Fin 2 → EllipticTateModule.Pt W) (ρ : Rep 2 ℤ_[p]) (v : Fin 2 → Ql p)
  (χ : G → (Ql p)ˣ), Line p M U W e ρ v χ →
  ∀ r : Rep 1 (Ol p), IsRep (Gal M) r → (∀ g ∈ Gal M, gen r g = RegularReciprocity.chRep χ g) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → UnitarySimilitudeShimura.CrisBox 1 M P r) → ∃ μ : RegularReciprocity.HTw p, RegularReciprocity.Geo .dR M μ (RegularReciprocity.chRep χ)

def TrivialAndDetCharacterDeRham₂ : Prop := RegularReciprocity.Hodge → EllipticTateModule.T.TateModuleExistence → EllipticTateModule.T.TateDeterminantCyclotomic → ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M]
  (U : Set (Ideal Zb)) (W : WeierstrassCurve Qb) (e : ℕ → Fin 2 → EllipticTateModule.Pt W) (ρ : Rep 2 ℤ_[p]) (v : Fin 2 → Ql p)
  (χ : G → (Ql p)ˣ), Line p M U W e ρ v χ →
  ((∀ g ∈ Gal M, (χ g : Ql p) = 1) ∨ ∀ g ∈ Gal M, (χ g : Ql p) = (gen (EllipticTateModule.du ρ) g).val.det) →
  ∃ μ : RegularReciprocity.HTw p, RegularReciprocity.Geo .dR M μ (RegularReciprocity.chRep χ)

theorem crysCh_of (hI : LineCharacterHasIntegralModel) (hC : LineCharacterCrystalline₄) (hG : CrystallineLineCharacterDeRham) (hE : TrivialAndDetCharacterDeRham₂) (hH : RegularReciprocity.Hodge) (h : EllipticCrystallineHypotheses) : LineCharacterIsDeRham := by
  intro p _ M _ U W e ρ v χ hl
  by_cases h1 : ∀ g ∈ Gal M, (χ g : Ql p) = 1
  · exact hE hH h.existenceProperty h.tateModuleDeterminant p M U W e ρ v χ hl (Or.inl h1)
  by_cases h2 : ∀ g ∈ Gal M, (χ g : Ql p) = (gen (EllipticTateModule.du ρ) g).val.det
  · exact hE hH h.existenceProperty h.tateModuleDeterminant p M U W e ρ v χ hl (Or.inr h2)
  push Not at h1 h2
  obtain ⟨r, hr, er⟩ := hI p M U W e ρ v χ hl
  exact hG h.existenceProperty h.tateModuleGoodReduction₂ h.goodReductionBasics₂ p M U W e ρ v χ hl r hr er (hC h p M U W e ρ v χ hl h1 h2 r hr er)

end LineCharacterStatements
end DeRhamReciprocity.N
end
end
section

noncomputable section
namespace DeRhamReciprocity.N
namespace IntegralCharacterStatement

def ConditionalIntegralLineCharacter : Prop := EllipticTateModule.T.TateModuleExistence → LineCharacterStatements.LineCharacterHasIntegralModel

end IntegralCharacterStatement
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace LineCharacterStatements
namespace EigenvalueNorm
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open CrystallineLineCharacter

variable {p : ℕ} [Fact p.Prime]

theorem norm_integer_le_one₃ (x : Ol p) : ‖(x : Ql p)‖ ≤ 1 := by
  have h : ‖(x : Ql p)‖₊ ≤ 1 := x.2
  exact_mod_cast h

theorem norm_eig {B : Matrix (Fin 2) (Fin 2) (Ql p)} (hB : ∀ i j, ‖B i j‖ ≤ 1) {v : Fin 2 → Ql p} (hv : v ≠ 0)
    {c : Ql p} (h : B *ᵥ v = c • v) : ‖c‖ ≤ 1 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun k => ‖v k‖) Finset.univ_nonempty
  have hvi : v i ≠ 0 := by
    intro h0; apply hv; funext k
    have := hi k (Finset.mem_univ _); rw [h0, norm_zero] at this
    exact norm_le_zero_iff.1 this
  have e : (B *ᵥ v) i = c * v i := by rw [h]; rfl
  have b : ‖(B *ᵥ v) i‖ ≤ ‖v i‖ := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul] <;>
      exact (mul_le_mul (hB _ _) (hi _ (Finset.mem_univ _)) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  rw [e, norm_mul] at b
  have hp : 0 < ‖v i‖ := norm_pos_iff.2 hvi
  nlinarith

end EigenvalueNorm
end LineCharacterStatements
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace LineCharacterStatements
namespace EigenvalueUnit₂
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open CrystallineLineCharacter EigenvalueNorm

variable {p : ℕ} [Fact p.Prime]

theorem mem_integer_of_norm_le_one₂ {x : Ql p} (h : ‖x‖ ≤ 1) : x ∈ Ol p := by
  show ‖x‖₊ ≤ 1
  exact_mod_cast h

def unitOf (χ : G → (Ql p)ˣ) (g : G) : (Ol p)ˣ :=
  if h : ‖(χ g : Ql p)‖ ≤ 1 ∧ ‖(((χ g)⁻¹ : (Ql p)ˣ) : Ql p)‖ ≤ 1 then
    ⟨⟨χ g, mem_integer_of_norm_le_one₂ h.1⟩, ⟨_, mem_integer_of_norm_le_one₂ h.2⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩ else 1

def intModel (χ : G → (Ql p)ˣ) : Rep 1 (Ol p) := fun g => Matrix.GeneralLinearGroup.scalar (Fin 1) (unitOf χ g)

theorem coe_unitOf₄ {χ : G → (Ql p)ˣ} {g : G} (h : ‖(χ g : Ql p)‖ ≤ 1 ∧ ‖(((χ g)⁻¹ : (Ql p)ˣ) : Ql p)‖ ≤ 1) :
    ((unitOf χ g : Ol p) : Ql p) = χ g := by
  rw [unitOf, dif_pos h]

theorem gen_intModel {χ : G → (Ql p)ˣ} {g : G} (h : ‖(χ g : Ql p)‖ ≤ 1 ∧ ‖(((χ g)⁻¹ : (Ql p)ˣ) : Ql p)‖ ≤ 1) :
    gen (intModel χ) g = RegularReciprocity.chRep χ g := by
  ext i j
  simp [gen, intModel, RegularReciprocity.chRep, Matrix.GeneralLinearGroup.map, Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs
  · exact coe_unitOf₄ h
  · simp

theorem gen_ent (D : Rep 2 (Ol p)) (g : G) (i j : Fin 2) : (gen D g).val i j = ((D g).val i j : Ql p) := rfl

theorem gen_inv_ent (D : Rep 2 (Ol p)) (g : G) (i j : Fin 2) :
    ((gen D g)⁻¹).val i j = (((D g)⁻¹).val i j : Ql p) := by
  rw [gen, ← map_inv]; rfl

theorem eig_inv {A : GL (Fin 2) (Ql p)} {v : Fin 2 → Ql p} {c : (Ql p)ˣ} (h : A.val *ᵥ v = (c : Ql p) • v) :
    (A⁻¹).val *ᵥ v = (((c⁻¹ : (Ql p)ˣ)) : Ql p) • v := by
  have e : (A⁻¹).val *ᵥ (A.val *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  rw [h, Matrix.mulVec_smul] at e
  conv_lhs => rw [← one_smul (Ql p) ((A⁻¹).val *ᵥ v), ← Units.inv_mul c, ← smul_smul, e]

theorem eig_eq {A : Matrix (Fin 2) (Fin 2) (Ql p)} {v : Fin 2 → Ql p} (hv : v ≠ 0) {c c' : Ql p}
    (h : A *ᵥ v = c • v) (h' : A *ᵥ v = c' • v) : c = c' :=
  smul_left_injective (Ql p) hv (h.symm.trans h')

end EigenvalueUnit₂
end LineCharacterStatements
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace IntegralCharacterStatement
namespace IntegralCharacterProof
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open CrystallineLineCharacter LineCharacterStatements LineCharacterStatements.EigenvalueNorm LineCharacterStatements.EigenvalueUnit₂

theorem conditionalIntegralLineCharacter_main : ConditionalIntegralLineCharacter := by
  intro hX p _ M _ U W e ρ v χ hl
  have hR : IsRep (Gal M) (EllipticTateModule.du ρ) := (((hX M W hl.curveCondition.ovr).2.2.2.2 p).2 e ρ hl.tate).2.1
  have hI : ∀ g ∈ Gal M, ‖(χ g : Ql p)‖ ≤ 1 ∧ ‖(((χ g)⁻¹ : (Ql p)ˣ) : Ql p)‖ ≤ 1 := fun g hg =>
    ⟨norm_eig (fun i j => by rw [gen_ent]; exact norm_integer_le_one₃ _) hl.nz (hl.eig g hg),
     norm_eig (B := ((gen (EllipticTateModule.du ρ) g)⁻¹).val) (fun i j => by rw [gen_inv_ent]; exact norm_integer_le_one₃ _) hl.nz
      (eig_inv (hl.eig g hg))⟩
  have hM : ∀ a ∈ Gal M, ∀ b ∈ Gal M, χ (a * b) = χ a * χ b := by
    intro a ha b hb
    apply Units.ext
    refine eig_eq hl.nz (hl.eig _ (mul_mem ha hb)) ?_
    have : gen (EllipticTateModule.du ρ) (a * b) = gen (EllipticTateModule.du ρ) a * gen (EllipticTateModule.du ρ) b := by
      simp only [gen, hR.1 a ha b hb, map_mul]
    rw [this, Units.val_mul, ← Matrix.mulVec_mulVec, hl.eig b hb, Matrix.mulVec_smul, hl.eig a ha, smul_smul,
      Units.val_mul, mul_comm]
  have hc : ContinuousOn (fun g => (χ g : Ql p)) (Gal M) := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hl.nz (funext h)
    have h1 : ContinuousOn (fun g => ((gen (EllipticTateModule.du ρ) g).val *ᵥ v) i / v i) (Gal M) :=
      (((continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)).comp_continuousOn hR.2).div_const _
    refine h1.congr fun g hg => ?_
    simp only [hl.eig g hg, Pi.smul_apply, smul_eq_mul]
    field_simp
  have h2 : ContinuousOn (fun g => (RegularReciprocity.chRep χ g).val) (Gal M) := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    simpa [RegularReciprocity.chRep, Subsingleton.elim i j] using hc
  refine ⟨intModel χ, ⟨fun a ha b hb => ?_, h2.congr fun g hg => by rw [gen_intModel (hI g hg)]⟩, fun g hg => gen_intModel (hI g hg)⟩
  simp only [intModel, ← map_mul]
  congr 1
  apply Units.ext
  apply Subtype.ext
  show ((unitOf χ (a * b) : Ol p) : Ql p) = ((unitOf χ a : Ol p) : Ql p) * ((unitOf χ b : Ol p) : Ql p)
  rw [coe_unitOf₄ (hI _ (mul_mem ha hb)), coe_unitOf₄ (hI a ha), coe_unitOf₄ (hI b hb), hM a ha b hb, Units.val_mul]

end IntegralCharacterProof
end IntegralCharacterStatement
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace LineCharacterStatements
namespace DualDeterminantCyclotomic
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open CrystallineLineCharacter

variable {p : ℕ} [Fact p.Prime]

theorem gen_mul {D : Rep 2 (Ol p)} {M : Fld} (hD : IsRep (Gal M) D) {a b : G} (ha : a ∈ Gal M) (hb : b ∈ Gal M) :
    gen D (a * b) = gen D a * gen D b := by
  simp only [gen, hD.1 a ha b hb, map_mul]

theorem det_dual_tateModule (hT : EllipticTateModule.T.TateDeterminantCyclotomic) {M : Fld} {W : WeierstrassCurve Qb} {e : ℕ → Fin 2 → EllipticTateModule.Pt W} {ρ : Rep 2 ℤ_[p]}
    (hW : EllipticTateModule.IsEllipticCurveOver M W) (hρ : EllipticTateModule.Tate M W e ρ) {g : G} (hg : g ∈ Gal M) :
    (gen (EllipticTateModule.du ρ) g).val.det = DworkFamily.St.eps p g ^ (-1 : ℤ) := by
  set f : ℤ_[p] →+* Ql p := (algebraMap (Ol p) (Ql p)).comp (EllipticTateModule.zO p) with hf
  have e1 : (gen (EllipticTateModule.du ρ) g).val.det = f ((ρ g)⁻¹).val.det := by
    rw [RingHom.map_det, ← Matrix.det_transpose]; rfl
  have e2 : f (ρ g).val.det * f ((ρ g)⁻¹).val.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, map_one]
  have e3 : f (ρ g).val.det = DworkFamily.St.eps p g := by
    rw [hT p M W e ρ hW hρ g hg]; rfl
  rw [e1, zpow_neg_one, ← e3]
  exact eq_inv_of_mul_eq_one_right e2

theorem trivialAndDetCharacterDeRham₃ : TrivialAndDetCharacterDeRham₂ := by
  intro H hX hT p _ M _ U W e ρ v χ hl hc
  have hR : IsRep (Gal M) (EllipticTateModule.du ρ) := (((hX M W hl.curveCondition.ovr).2.2.2.2 p).2 e ρ hl.tate).2.1
  have fd : FiniteDimensional ℚ M := hl.curveCondition.ovr.fd
  obtain ⟨a, hm, ha⟩ : ∃ a : ℤ, (∀ g ∈ Gal M, ∀ h ∈ Gal M, χ (g * h) = χ g * χ h) ∧
      ∀ g ∈ Gal M, (χ g : Ql p) = DworkFamily.St.eps p g ^ a := by
    rcases hc with h1 | h2
    · refine ⟨0, fun g hg h hh => Units.ext ?_, fun g hg => by rw [h1 g hg, zpow_zero]⟩
      rw [Units.val_mul, h1 _ (mul_mem hg hh), h1 g hg, h1 h hh, one_mul]
    · refine ⟨-1, fun g hg h hh => Units.ext ?_, fun g hg => by rw [h2 g hg, det_dual_tateModule hT hl.curveCondition.ovr hl.tate hg]⟩
      rw [Units.val_mul, h2 _ (mul_mem hg hh), h2 g hg, h2 h hh, gen_mul hR hg hh, Units.val_mul, Matrix.det_mul]
  have hp : RegularReciprocity.Geo .pcr M (fun _ => {-a}) (RegularReciprocity.chRep χ) := (H.twist p).2 M M a χ fd le_rfl hm ha
  exact ⟨_, (H.kind p 1 .dR M _ _ fd).1 hp⟩

end DualDeterminantCyclotomic
end LineCharacterStatements
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace LineCharacterStatements
namespace LineCharacterGeometric₂
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open CrystallineLineCharacter LocalConditionCongr

variable {p : ℕ} [Fact p.Prime]

def WtAt (M : Fld) (r : Rep 1 (Ol p)) (j : Qb →+* Ql p) (m : Multiset ℤ) : Prop :=
  ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∈ P ∧ PadicHodge.Ind j P ∧ PadicHodge.HasHT (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j r) 1 m ∧ m.card = 1

def muOf (M : Fld) (r : Rep 1 (Ol p)) : RegularReciprocity.HTw p := fun j => if h : ∃ m, WtAt M r j m then Classical.choose h else {0}

theorem muOf_card (M : Fld) (r : Rep 1 (Ol p)) (j : Qb →+* Ql p) : (muOf M r j).card = 1 := by
  by_cases hq : ∃ m, WtAt M r j m
  · rw [muOf, dif_pos hq]
    obtain ⟨_, -, -, -, -, h⟩ := Classical.choose_spec hq
    exact h
  · rw [muOf, dif_neg hq]
    rfl

theorem muOf_spec {M : Fld} {r : Rep 1 (Ol p)} {j : Qb →+* Ql p} (hq : ∃ m, WtAt M r j m) : WtAt M r j (muOf M r j) := by
  rw [muOf, dif_pos hq]
  exact Classical.choose_spec hq

theorem crystallineLineCharacterDeRham₂ : CrystallineLineCharacterDeRham := by
  intro hX hT hG p _ M _ U W e ρ v χ hl r hr hre hcb
  obtain ⟨B, hB⟩ := (DualTateModuleGoodPlaces.isRep_and_unramified_ae_dual_tateModule hX hT hG hl.curveCondition.ovr hl.tate).2
  have hloc : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ j, PadicHodge.Ind j P →
      PadicHodge.DeR (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j r) ∧ ∃ m, WtAt M r j m := by
    intro P hP hp j hj
    obtain ⟨Mw, hd, -⟩ := (hcb P hP hp).2
    have h2 := hd.2 j hj
    exact ⟨h2.1, Mw j, P, hP, hp, hj, h2.2, PadicHodge.HasHT.card h2.2 ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ h2.1)⟩
  have heq : ∀ (P : Ideal Zb) (j : Qb →+* Ql p), ∀ γ ∈ PadicHodge.localGaloisComap j M P,
      PadicHodge.localPullbackRep j r γ = DworkFamily.St.pullbackToLocalGalois j (RegularReciprocity.chRep χ) γ := fun P j γ hγ => hre _ hγ.2
  refine ⟨muOf M r, ⟨fun a ha b hb => ?_, ?_⟩, ⟨B, fun P hP hoff g hg => ?_⟩,
    fun P hP hp => ⟨trivial, fun j hj => ?_⟩, fun j => muOf_card M r j⟩
  · rw [← hre _ (mul_mem ha hb), ← hre a ha, ← hre b hb]
    simp only [gen, hr.1 a ha b hb, map_mul]
  · exact hr.2.congr fun g hg => by simp only [hre g hg]
  · have h1 := hB P hP hoff g hg
    have h3 := hl.eig g hg.2
    have h4 : (gen (EllipticTateModule.du ρ) g).val = 1 := by simp [gen, h1]
    rw [h4, Matrix.one_mulVec] at h3
    have h5 : (χ g : Ql p) = 1 := (smul_left_injective (Ql p) hl.nz (h3.symm.trans (one_smul _ v).symm))
    ext i j
    simp [RegularReciprocity.chRep, h5]
  · obtain ⟨hd, hq⟩ := hloc P hP hp j hj
    obtain ⟨P', -, -, hj', hht, -⟩ := muOf_spec hq
    have : P' = P := Ideal.ext fun x => (hj' x).trans (hj x).symm
    subst this
    exact ⟨deRham_congr₂ (heq _ _) hd, hasHodgeTateWeights_congr (heq _ _) hht⟩

end LineCharacterGeometric₂
end LineCharacterStatements
end DeRhamReciprocity.N
end
end
section

noncomputable section
namespace DeRhamReciprocity.N

theorem IntegralCharacterStatement.conditionalIntegralLineCharacter_holds : IntegralCharacterStatement.ConditionalIntegralLineCharacter := IntegralCharacterStatement.IntegralCharacterProof.conditionalIntegralLineCharacter_main

theorem LineCharacterStatements.crystallineLineCharacterDeRham_holds : LineCharacterStatements.CrystallineLineCharacterDeRham := LineCharacterStatements.LineCharacterGeometric₂.crystallineLineCharacterDeRham₂

theorem LineCharacterStatements.trivialAndDetCharacterDeRham_holds₂ : LineCharacterStatements.TrivialAndDetCharacterDeRham₂ := LineCharacterStatements.DualDeterminantCyclotomic.trivialAndDetCharacterDeRham₃

end DeRhamReciprocity.N

end
end
