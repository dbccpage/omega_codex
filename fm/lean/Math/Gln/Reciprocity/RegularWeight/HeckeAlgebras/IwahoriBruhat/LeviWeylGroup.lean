import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriBruhat.OrbitDecomposition
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriBruhat.MonomialMatrices
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.CharacterTwist
import Mathlib.GroupTheory.Perm.Finite
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.KernelMapStatements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriFaces.UnipotentConjugates
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.TranslationRepresentation
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Mathlib.Data.Fin.Tuple.Sort
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.RestrictionAndNorms
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.LevelChangedAtSplitPlaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
section

open IntegralDuality.UnitaryBlockComponents (eB)
open IntegralDuality.PlaceTransportTheta (leviWeylEmbedding)
open IntegralDuality.LeviWeylRepresentatives (IsMinimalLeviCosetReps PreservesTwoBlocks)
open IntegralDuality.FiniteProductRepresentatives (CoordinateProductFamily apply_mem_of_mem_piFinsetList mem_piFinsetList_of_forall)
open scoped Classical

noncomputable section
namespace IntegralDuality
namespace LeviPermutationFactorization
variable {m : ℕ}

def lw (m : ℕ) (a b : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (2 * m)) :=
  (eB m).symm.trans ((Equiv.sumCongr a (Fin.revPerm.trans (b.trans Fin.revPerm))).trans (eB m))

theorem leviWeylTuple_apply {q : ℕ} (σ : NormFunctor.WQ (q + q) m) (i : Fin q) :
    leviWeylEmbedding q m σ i = lw m (σ (Fin.castAdd q i)) (σ (Fin.natAdd q i)) := rfl

theorem preservesTwoBlocks_blockPerm (a b : Equiv.Perm (Fin m)) : PreservesTwoBlocks m (lw m a b) := fun i => by
  obtain ⟨y, rfl⟩ := (eB m).surjective i
  rcases y with x | x
  · simp [lw, IntegralDuality.BlockReindexInvolution.eB_inl_val]
  · simp [lw, IntegralDuality.BlockReindexInvolution.eB_inr_val]

theorem exists_eq_blockPerm_of_preservesTwoBlocks {ρ : Equiv.Perm (Fin (2 * m))} (h : PreservesTwoBlocks m ρ) : ∃ a b, ρ = lw m a b := by
  set e : Equiv.Perm (Fin m ⊕ Fin m) := (eB m).trans (ρ.trans (eB m).symm) with he
  have hmap : Set.MapsTo e (Set.range Sum.inl) (Set.range Sum.inl) := by
    rintro _ ⟨x, rfl⟩
    have h1 := (h (eB m (Sum.inl x))).2 (by rw [IntegralDuality.BlockReindexInvolution.eB_inl_val]; exact x.2)
    obtain ⟨y, hy⟩ := (eB m).surjective (ρ (eB m (Sum.inl x)))
    rcases y with y | y
    · exact ⟨y, by simp [he, ← hy]⟩
    · rw [← hy, IntegralDuality.BlockReindexInvolution.eB_inr_val] at h1; omega
  obtain ⟨⟨a, b'⟩, hab⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hmap
  refine ⟨a, Fin.revPerm.trans (b'.trans Fin.revPerm), ?_⟩
  ext i
  obtain ⟨y, rfl⟩ := (eB m).surjective i
  have key : ∀ z, e z = Equiv.sumCongr a b' z := fun z => by rw [← hab]; rfl
  have h2 : ρ (eB m y) = eB m (e y) := by simp [he]
  rw [h2, key]
  rcases y with x | x <;> simp [lw, Fin.rev_rev]

theorem blockPerm_inj {a b a' b' : Equiv.Perm (Fin m)} (h : lw m a b = lw m a' b') : a = a' ∧ b = b' := by
  constructor
  · refine Equiv.ext fun x => ?_
    have := congrArg (fun ρ : Equiv.Perm (Fin (2 * m)) => (eB m).symm (ρ (eB m (Sum.inl x)))) h
    simpa [lw] using this
  · refine Equiv.ext fun x => ?_
    have := congrArg (fun ρ : Equiv.Perm (Fin (2 * m)) => (eB m).symm (ρ (eB m (Sum.inr (Fin.rev x))))) h
    simpa [lw] using this

section glob
variable {q : ℕ} {C : Finset (Equiv.Perm (Fin (2 * m)))}

def PermutationSetPower (C : Finset (Equiv.Perm (Fin (2 * m)))) (q : ℕ) : Finset (NormFunctor.WQ q (2 * m)) := CoordinateProductFamily (fun _ : Fin q => C) (List.finRange q)

theorem mem_permutationSetPower {c : NormFunctor.WQ q (2 * m)} : c ∈ PermutationSetPower C q ↔ ∀ i, c i ∈ C :=
  ⟨fun h i => apply_mem_of_mem_piFinsetList h i (List.mem_finRange i),
    fun h => mem_piFinsetList_of_forall (List.nodup_finRange q) (fun i _ => h i) (fun i hi => absurd (List.mem_finRange i) hi)⟩

theorem levW_mul_injective (hC : IsMinimalLeviCosetReps m C) {σ₂ σ₂' : NormFunctor.WQ (q + q) m} {c c' : NormFunctor.WQ q (2 * m)} (hc : ∀ i, c i ∈ C) (hc' : ∀ i, c' i ∈ C)
    (h : leviWeylEmbedding q m σ₂ * c = leviWeylEmbedding q m σ₂' * c') : σ₂ = σ₂' ∧ c = c' := by
  have hi : ∀ i, leviWeylEmbedding q m σ₂ i * c i = leviWeylEmbedding q m σ₂' i * c' i := fun i => congrFun h i
  have hcc : ∀ i, c i = c' i := fun i => by
    obtain ⟨c₀, -, hu⟩ := hC.1 (leviWeylEmbedding q m σ₂ i * c i)
    have e1 := hu (c i) ⟨hc i, by rw [mul_inv_cancel_right, leviWeylTuple_apply]; exact preservesTwoBlocks_blockPerm _ _⟩
    have e2 := hu (c' i) ⟨hc' i, by rw [hi, mul_inv_cancel_right, leviWeylTuple_apply]; exact preservesTwoBlocks_blockPerm _ _⟩
    rw [e1, e2]
  have hc2 : c = c' := funext hcc
  subst hc2
  refine ⟨?_, rfl⟩
  have hl : ∀ i, leviWeylEmbedding q m σ₂ i = leviWeylEmbedding q m σ₂' i := fun i => mul_right_cancel (hi i)
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · exact (blockPerm_inj ((leviWeylTuple_apply σ₂ i).symm.trans ((hl i).trans (leviWeylTuple_apply σ₂' i)))).1
  · exact (blockPerm_inj ((leviWeylTuple_apply σ₂ i).symm.trans ((hl i).trans (leviWeylTuple_apply σ₂' i)))).2

theorem exists_levW_mul_eq (hC : IsMinimalLeviCosetReps m C) (σ : NormFunctor.WQ q (2 * m)) : ∃ σ₂ c, (∀ i, c i ∈ C) ∧ leviWeylEmbedding q m σ₂ * c = σ := by
  choose c hc using fun i => (hC.1 (σ i)).exists
  choose a b hab using fun i => exists_eq_blockPerm_of_preservesTwoBlocks (hc i).2
  refine ⟨fun k => Fin.addCases (motive := fun _ => Equiv.Perm (Fin m)) a b k, c, fun i => (hc i).1, ?_⟩
  funext i
  show leviWeylEmbedding q m _ i * c i = σ i
  rw [leviWeylTuple_apply]
  simp only [Fin.addCases_left, Fin.addCases_right]
  rw [← hab i, inv_mul_cancel_right]

theorem norm_split {M : Type} [AddCommMonoid M] (s : NormFunctor.WQ q (2 * m) → M →+ M) (hmul : ∀ w w' v, s w (s w' v) = s (w * w') v)
    (hC : IsMinimalLeviCosetReps m C) (v : M) : ∑ σ, s σ v = ∑ σ₂, s (leviWeylEmbedding q m σ₂) (∑ c ∈ PermutationSetPower C q, s c v) := by
  simp only [map_sum, hmul]
  rw [← Finset.sum_product' (s := Finset.univ) (t := PermutationSetPower C q) (f := fun σ₂ c => s (leviWeylEmbedding q m σ₂ * c) v)]
  refine (Finset.sum_bij (fun p _ => leviWeylEmbedding q m p.1 * p.2) (fun _ _ => Finset.mem_univ _) (fun p hp p' hp' e => ?_)
    (fun σ _ => ?_) (fun _ _ => rfl)).symm
  · rw [Finset.mem_product, mem_permutationSetPower] at hp hp'
    obtain ⟨h1, h2⟩ := levW_mul_injective hC hp.2 hp'.2 e
    exact Prod.ext h1 h2
  · obtain ⟨σ₂, c, hc, e⟩ := exists_levW_mul_eq hC σ
    exact ⟨(σ₂, c), Finset.mem_product.2 ⟨Finset.mem_univ _, mem_permutationSetPower.2 hc⟩, e⟩
end glob
end LeviPermutationFactorization
end IntegralDuality
end
end
section

open NumberField
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open NormFunctor (GQ MaximalCompactAtQ IwahoriPowerSubgroupPi permElementPi)
open Classicality (AuxiliaryLocalData IsDbl)
open IntegralDuality.UnitaryBlockComponents (Nup)
open IntegralDuality.PlaceTransportTheta (leviEmbedding)
open IntegralDuality.LeviWeylRepresentatives (IsMinimalLeviCosetReps)
open scoped Classical

noncomputable section
namespace IntegralDuality
def GlobC : Prop := ∀ [Rank] (L : Fld) [NumberField L] [IsCMField L] (l q : ℕ) [Fact l.Prime] (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U)
  (Λ₂ : AuxiliaryLocalData L l (q + q) U) (hd : IsDbl Λ Λ₂) (n : ℕ) (C : Finset (Equiv.Perm (Fin (2 * Rank.r)))), IsMinimalLeviCosetReps Rank.r C →
  ∀ (V : Type) [AddCommGroup V], (∀ i (x : V), Ideal.absNorm (Λ.w n i).asIdeal • x = x) → ∀ Φ : GQ (Λ.w n) (2 * Rank.r) → V,
  (∀ u, ∀ k ∈ IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n), Φ (u * k) = Φ u) →
  (∀ u i, ∀ x ∈ Nup (Valued.v : Valuation (TameTaylorWilesSystems.Fv (Λ.w n i)) _) Rank.r, Φ (Pi.mulSingle i x * u) = Φ u) →
  ∃ (Y₁ : Finset (GQ (Λ.w n) (2 * Rank.r))) (Y₂ : Finset (GQ (Λ₂.w n) Rank.r)) (Z : NormFunctor.WQ q (2 * Rank.r) → Finset (GQ (Λ.w n) (2 * Rank.r))),
    (∀ k ∈ MaximalCompactAtQ (Λ.w n) (2 * Rank.r), ∃! y, y ∈ Y₁ ∧ y⁻¹ * k ∈ IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)) ∧ (∀ y ∈ Y₁, y ∈ MaximalCompactAtQ (Λ.w n) (2 * Rank.r)) ∧
    (∀ k ∈ MaximalCompactAtQ (Λ₂.w n) Rank.r, ∃! y, y ∈ Y₂ ∧ y⁻¹ * k ∈ IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)) ∧ (∀ y ∈ Y₂, y ∈ MaximalCompactAtQ (Λ₂.w n) Rank.r) ∧
    (∀ c ∈ LeviPermutationFactorization.PermutationSetPower C q, (∀ z ∈ Z c, ∃ c₁ ∈ IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n), ∃ c₂ ∈ IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n),
        z = c₁ * permElementPi c * c₂) ∧
      ∀ k ∈ IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n), ∃! z, z ∈ Z c ∧ z⁻¹ * (k * permElementPi c) ∈ IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)) ∧
    ∑ y ∈ Y₁, Φ y = ∑ y₂ ∈ Y₂, ∑ c ∈ LeviPermutationFactorization.PermutationSetPower C q, ∑ h ∈ Z c, Φ (leviEmbedding hd n y₂ * h)
end IntegralDuality
end
end
section

open NumberField IsDedekindDomain
open IntegralDuality.LeviWeylRepresentatives (IsMinimalLeviCosetReps)
open scoped Classical

noncomputable section
namespace IntegralDuality
namespace ResidueTrivialAction

theorem exists_residue_representatives_card_eq_absNorm {K : CharactersWithLocalConditions.Fld} [NumberField K] (v : HeightOneSpectrum (𝓞 K)) : ∃ R : Finset (TameTaylorWilesSystems.Fv v), (∀ r ∈ R, Valued.v r ≤ 1) ∧
    (∀ x, Valued.v x ≤ 1 → ∃! r, r ∈ R ∧ Valued.v (x - r) < 1) ∧ R.card = Ideal.absNorm v.asIdeal := by
  obtain ⟨R, h1, h2, -, -, h3⟩ := UnitaryCusps.LeviBlockHecke.exists_residue_representatives_with_zero (F := K) v
  refine ⟨R, fun r hr => (TameTaylorWilesSystems.UnitaryFormTowers.norm_le_one_iff_valued_le_one₃ r).1 (h1 r hr), fun x hx => ?_, h3⟩
  obtain ⟨r, ⟨hr, hr'⟩, hu⟩ := h2 x ((TameTaylorWilesSystems.UnitaryFormTowers.norm_le_one_iff_valued_le_one₃ x).2 hx)
  exact ⟨r, ⟨hr, (TameTaylorWilesSystems.UnitaryFormTowers.norm_lt_one_iff_valued_lt_one₂ _).1 hr'⟩, fun r' h => hu r' ⟨h.1, (TameTaylorWilesSystems.UnitaryFormTowers.norm_lt_one_iff_valued_lt_one₂ _).2 h.2⟩⟩

theorem nsmul_triv {A : Type} [CommRing A] (J : Ideal A) (k : ℕ) (X : ModuleCat.{0} A) (l n N : ℕ)
    (hk : k = 0 ∨ (l : A) ^ n ∈ J ^ k) (hN : l ^ n ∣ N - 1) (hN1 : 1 ≤ N) (x : X ⧸ (J ^ k • ⊤ : Submodule A X)) : N • x = x := by
  have hkill : ∀ y : X ⧸ (J ^ k • ⊤ : Submodule A X), (l ^ n) • y = 0 := fun y => by
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      rcases hk with h0 | hl
      · subst h0; simp
      · have : (l ^ n : ℕ) • y = ((l : A) ^ n) • y := by rw [← Nat.cast_smul_eq_nsmul A]; push_cast; rfl
        rw [this]; exact Submodule.smul_mem_smul hl trivial
  obtain ⟨c, hc⟩ := hN
  have : N = 1 + l ^ n * c := by omega
  rw [this, add_smul, one_smul, mul_comm, mul_smul, hkill, smul_zero, add_zero]
end ResidueTrivialAction
end IntegralDuality
end
end
section

open Matrix
open NormFunctor.MonomialFactorization (IwahoriPowerDiagonalSubgroup HasDiagonalPowersModMaximal StandardIwahori)
open TameTaylorWilesSystems.ParahoricHeckeTheory (ParahoricUnitGroup pw dg)
open IntegralDuality.UnitaryBlockComponents (blk Nup LowerBlockUnipotentMaximalIdeal eB blk_val)
open IntegralDuality.LeviWeylRepresentatives (pmU)
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
namespace IntegralDuality
namespace IwahoriDiagonalSplitting
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {w : Valuation F Γ} {m : ℕ}

theorem permUnit_eq_perm_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) : (pmU σ : GL (Fin n) F) = pw σ⁻¹ := Units.ext rfl

theorem permUnit_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : (pmU (σ * τ) : GL (Fin n) F) = pmU σ * pmU τ := by
  rw [permUnit_eq_perm_inv, permUnit_eq_perm_inv, permUnit_eq_perm_inv, _root_.mul_inv_rev, TameTaylorWilesSystems.ParahoricHeckeTheory.permGL_mul]

theorem permUnit_apply₂ {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (pmU σ : GL (Fin n) F).val i j = if σ⁻¹ i = j then 1 else 0 := by
  rw [permUnit_eq_perm_inv, TameTaylorWilesSystems.ParahoricHeckeTheory.permGL_apply]

theorem permUnit_inv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    ((pmU σ)⁻¹ : GL (Fin n) F).val i j = if σ i = j then 1 else 0 := by
  rw [permUnit_eq_perm_inv, ← TameTaylorWilesSystems.ParahoricHeckeTheory.permGL_inv, inv_inv, TameTaylorWilesSystems.ParahoricHeckeTheory.permGL_apply]

theorem conj_apply {n : ℕ} (c c' : Equiv.Perm (Fin n)) (g : GL (Fin n) F) (i j : Fin n) :
    ((pmU c)⁻¹ * g * pmU c' : GL (Fin n) F).val i j = g.val (c i) (c' j) := by
  simp only [Units.val_mul, Matrix.mul_apply, permUnit_apply₂, permUnit_inv_apply]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_mul, mul_ite, Equiv.Perm.inv_eq_iff_eq, eq_comm]
  simp [Equiv.eq_symm_apply]

theorem permUnit_mem_integral {n : ℕ} (σ : Equiv.Perm (Fin n)) : (pmU σ : GL (Fin n) F) ∈ ParahoricUnitGroup w (fun _ : Fin n => 0) := by
  rw [permUnit_eq_perm_inv, TameTaylorWilesSystems.ParahoricHeckeTheory.power_mem_aux]; intro i; exact le_refl _


def IsBlockUpperTriangularWith (g : GL (Fin (2 * m)) F) (A D : Matrix (Fin m) (Fin m) F) : Prop :=
  ∃ B, g.val = reindex (eB m) (eB m) (fromBlocks A B 0 D)

theorem isBlockUpperTriangularWith_mul {g h : GL (Fin (2 * m)) F} {A D A' D' : Matrix (Fin m) (Fin m) F} (hg : IsBlockUpperTriangularWith g A D) (hh : IsBlockUpperTriangularWith h A' D') :
    IsBlockUpperTriangularWith (g * h) (A * A') (D * D') := by
  obtain ⟨B, e⟩ := hg
  obtain ⟨B', e'⟩ := hh
  refine ⟨A * B' + B * D', ?_⟩
  rw [Units.val_mul, e, e', BlockUnipotentConjugation.rmul, fromBlocks_multiply]
  simp

theorem isBlockUpperTriangularWith_blockDiag (x y : GL (Fin m) F) : IsBlockUpperTriangularWith (blk (x, y)) x.val y.val := ⟨0, blk_val _⟩

theorem isBlockUpperTriangularWith_blockDiag_inv (x y : GL (Fin m) F) : IsBlockUpperTriangularWith (blk (x, y))⁻¹ x⁻¹.val y⁻¹.val := ⟨0, BlockUnipotentConjugation.blk_inv x y⟩

theorem isBlockUpperTriangularWith_unipotent {n : GL (Fin (2 * m)) F} (hn : n ∈ Nup w m) : IsBlockUpperTriangularWith n 1 1 := by
  obtain ⟨B, _, e⟩ := hn
  exact ⟨B, e⟩

theorem isBlockUpperTriangularWith_unipotent_inv {n : GL (Fin (2 * m)) F} (hn : n ∈ Nup w m) : IsBlockUpperTriangularWith n⁻¹ 1 1 := by
  obtain ⟨B, _, e⟩ := hn
  refine ⟨-B, ?_⟩
  have h1 : n.val * reindex (eB m) (eB m) (fromBlocks 1 (-B) 0 1) = 1 := by
    rw [e, BlockUnipotentConjugation.rmul, fromBlocks_multiply]; simp
  calc n⁻¹.val = n⁻¹.val * (n.val * reindex (eB m) (eB m) (fromBlocks 1 (-B) 0 1)) := by rw [h1, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, n.inv_mul, Matrix.one_mul]

theorem reindex_blockEquiv_apply (Y : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) (s t : Fin m ⊕ Fin m) :
    reindex (eB m) (eB m) Y (eB m s) (eB m t) = Y s t := by simp [reindex_apply]

theorem lowerLeft_eq_zero_of_isBlockUpperTriangularWith {g : GL (Fin (2 * m)) F} {A D : Matrix (Fin m) (Fin m) F} (hg : IsBlockUpperTriangularWith g A D) {i j : Fin (2 * m)}
    (hi : m ≤ (i : ℕ)) (hj : (j : ℕ) < m) : g.val i j = 0 := by
  obtain ⟨B, e⟩ := hg
  obtain ⟨s, rfl⟩ := (eB m).surjective i
  obtain ⟨t, rfl⟩ := (eB m).surjective j
  rw [e, reindex_blockEquiv_apply]
  rcases s with s | s
  · rw [BlockReindexInvolution.eB_inl_val] at hi; exact absurd s.isLt (by omega)
  rcases t with t | t
  · simp
  · rw [BlockReindexInvolution.eB_inr_val] at hj; omega

theorem upperLeft_eq_of_isBlockUpperTriangularWith {g : GL (Fin (2 * m)) F} {A D : Matrix (Fin m) (Fin m) F} (hg : IsBlockUpperTriangularWith g A D) (i j : Fin m) :
    g.val (eB m (.inl i)) (eB m (.inl j)) = A i j := by
  obtain ⟨B, e⟩ := hg; rw [e, reindex_blockEquiv_apply]; simp

theorem lowerRight_eq_of_isBlockUpperTriangularWith {g : GL (Fin (2 * m)) F} {A D : Matrix (Fin m) (Fin m) F} (hg : IsBlockUpperTriangularWith g A D) (i j : Fin m) :
    g.val (eB m (.inr i)) (eB m (.inr j)) = D i j := by
  obtain ⟨B, e⟩ := hg; rw [e, reindex_blockEquiv_apply]; simp

theorem blk_of (g : GL (Fin (2 * m)) F)
    (h : ∀ i j : Fin (2 * m), ¬(((i : ℕ) < m) ↔ ((j : ℕ) < m)) → g.val i j = 0 ∧ g⁻¹.val i j = 0) :
    ∃ x y : GL (Fin m) F, g = blk (x, y) := by
  set X := g.val.submatrix (eB m) (eB m) with hXd
  set Y := g⁻¹.val.submatrix (eB m) (eB m) with hYd
  have hX : X = fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₂₂ := by
    ext (s | s) (t | t)
    · rfl
    · exact (h _ _ (by rw [BlockReindexInvolution.eB_inl_val, BlockReindexInvolution.eB_inr_val]; simp)).1
    · exact (h _ _ (by rw [BlockReindexInvolution.eB_inl_val, BlockReindexInvolution.eB_inr_val]; simp)).1
    · rfl
  have hY : Y = fromBlocks Y.toBlocks₁₁ 0 0 Y.toBlocks₂₂ := by
    ext (s | s) (t | t)
    · rfl
    · exact (h _ _ (by rw [BlockReindexInvolution.eB_inl_val, BlockReindexInvolution.eB_inr_val]; simp)).2
    · exact (h _ _ (by rw [BlockReindexInvolution.eB_inl_val, BlockReindexInvolution.eB_inr_val]; simp)).2
    · rfl
  have e1 : X * Y = 1 := by rw [hXd, hYd, submatrix_mul_equiv, g.mul_inv, submatrix_one_equiv]
  have e2 : Y * X = 1 := by rw [hXd, hYd, submatrix_mul_equiv, g.inv_mul, submatrix_one_equiv]
  rw [hX, hY, fromBlocks_multiply, ← fromBlocks_one] at e1 e2
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at e1 e2
  obtain ⟨a1, -, -, d1⟩ := fromBlocks_inj.1 e1
  obtain ⟨a2, -, -, d2⟩ := fromBlocks_inj.1 e2
  refine ⟨⟨_, _, a1, a2⟩, ⟨_, _, d1, d2⟩, Units.ext ?_⟩
  rw [blk_val]
  change g.val = reindex (eB m) (eB m) (fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₂₂)
  rw [← hX, hXd]
  ext i j; simp [reindex_apply]

theorem mem_integral_of_blockDiag_mem_integral {x y : GL (Fin m) F} (h : blk (x, y) ∈ ParahoricUnitGroup w (fun _ : Fin (2 * m) => 0)) :
    x ∈ ParahoricUnitGroup w (fun _ : Fin m => 0) ∧ y ∈ ParahoricUnitGroup w (fun _ : Fin m => 0) := by
  have H := (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb'.1 h).1
  refine ⟨TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb'.2 ⟨fun i j => ⟨?_, ?_⟩, fun i j e => absurd e (lt_irrefl _)⟩,
    TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb'.2 ⟨fun i j => ⟨?_, ?_⟩, fun i j e => absurd e (lt_irrefl _)⟩⟩
  · have := (H (eB m (.inl i)) (eB m (.inl j))).1; rwa [blk_val, reindex_blockEquiv_apply, fromBlocks_apply₁₁] at this
  · have := (H (eB m (.inl i)) (eB m (.inl j))).2; rwa [BlockUnipotentConjugation.blk_inv, reindex_blockEquiv_apply, fromBlocks_apply₁₁] at this
  · have := (H (eB m (.inr i)) (eB m (.inr j))).1; rwa [blk_val, reindex_blockEquiv_apply, fromBlocks_apply₂₂] at this
  · have := (H (eB m (.inr i)) (eB m (.inr j))).2; rwa [BlockUnipotentConjugation.blk_inv, reindex_blockEquiv_apply, fromBlocks_apply₂₂] at this

theorem valuation_diag_eq_one_of_mem_iwahori {n : ℕ} {g : GL (Fin n) F} (hg : g ∈ StandardIwahori w n) (i : Fin n) : w (g.val i i) = 1 := by
  have h := NormFunctor.MonomialFactorization.diag_inv hg i
  have h2 : w (g.val i i * g⁻¹.val i i) = 1 := by
    have := Valuation.map_add_eq_of_lt_left (v := w) (x := 1) (y := g.val i i * g⁻¹.val i i - 1) (by simpa using h)
    simpa using this
  rw [map_mul] at h2
  exact TameTaylorWilesSystems.ParahoricHeckeTheory.eq_one_of_mul (hg.1.1 i i) (((StandardIwahori w n).inv_mem hg).1.1 i i) h2

theorem exists_diag_inv_mul_mem_diagPowIwahori {n M : ℕ} {g : GL (Fin n) F} (hg : g ∈ StandardIwahori w n) :
    ∃ s : Fin n → Fˣ, (∀ i, w (s i) = 1) ∧ (dg s)⁻¹ * g ∈ IwahoriPowerDiagonalSubgroup w n M := by
  have h0 : ∀ i, g.val i i ≠ 0 := fun i e => by have := valuation_diag_eq_one_of_mem_iwahori hg i; rw [e] at this; simp at this
  refine ⟨fun i => Units.mk0 _ (h0 i), fun i => valuation_diag_eq_one_of_mem_iwahori hg i, (StandardIwahori w n).mul_mem ((StandardIwahori w n).inv_mem
    (TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalGL_mem_parahoricUnitGroup_iff.2 fun i => valuation_diag_eq_one_of_mem_iwahori hg i)) hg, fun i => ⟨1, by simp, ?_⟩⟩
  rw [← map_inv, Units.val_mul, TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalGL_val₂, diagonal_mul]
  simp [h0 i]

end IwahoriDiagonalSplitting
end IntegralDuality
end
end
section

open Matrix
open NormFunctor.MonomialFactorization (IwahoriPowerDiagonalSubgroup HasDiagonalPowersModMaximal StandardIwahori)
open TameTaylorWilesSystems.ParahoricHeckeTheory (ParahoricUnitGroup pw dg)
open IntegralDuality.UnitaryBlockComponents (blk Nup LowerBlockUnipotentMaximalIdeal eB blk_val)
open IntegralDuality.LeviWeylRepresentatives (pmU PreservesTwoBlocks IsMinimalLeviCosetReps)
open IntegralDuality.IwahoriDiagonalSplitting
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
namespace IntegralDuality
namespace DiagonalLowerConjugation
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {w : Valuation F Γ} {m : ℕ}

theorem valuation_diag_eq_one_of_mem_diagPowIwahori {n M : ℕ} {k : GL (Fin n) F} (hk : k ∈ IwahoriPowerDiagonalSubgroup w n M) (i : Fin n) : w (k.val i i) = 1 := valuation_diag_eq_one_of_mem_iwahori hk.1 i

theorem sub_S {M : ℕ} {p : GL (Fin (2 * m)) F} {A D : Matrix (Fin m) (Fin m) F} (hp : IsBlockUpperTriangularWith p A D)
    {c c' : Equiv.Perm (Fin (2 * m))} (h : (pmU c)⁻¹ * p * pmU c' ∈ IwahoriPowerDiagonalSubgroup w (2 * m) M) (i : Fin (2 * m))
    (hi : m ≤ (c i : ℕ)) : m ≤ (c' i : ℕ) := by
  by_contra hc
  have := valuation_diag_eq_one_of_mem_diagPowIwahori h i
  rw [conj_apply, lowerLeft_eq_zero_of_isBlockUpperTriangularWith hp hi (by omega)] at this
  simp at this

theorem card_filter_le_perm_apply (c : Equiv.Perm (Fin (2 * m))) :
    (Finset.univ.filter fun i => m ≤ (c i : ℕ)).card = (Finset.univ.filter fun j : Fin (2 * m) => m ≤ (j : ℕ)).card := by
  refine Finset.card_bij (fun i _ => c i) (fun i hi => by simpa using hi) (fun a _ b _ e => c.injective e)
    (fun b hb => ⟨c.symm b, by simpa using hb, by simp⟩)

theorem c_eq {C : Finset (Equiv.Perm (Fin (2 * m)))} (hC : IsMinimalLeviCosetReps m C) {c c' : Equiv.Perm (Fin (2 * m))} (hc : c ∈ C)
    (hc' : c' ∈ C) (h : ∀ i, m ≤ (c i : ℕ) → m ≤ (c' i : ℕ)) : c = c' := by
  have hsub : (Finset.univ.filter fun i => m ≤ (c i : ℕ)) ⊆ Finset.univ.filter fun i => m ≤ (c' i : ℕ) := by
    intro i; simpa using h i
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_filter_le_perm_apply, card_filter_le_perm_apply])
  have h2 : ∀ i, m ≤ (c' i : ℕ) → m ≤ (c i : ℕ) := fun i hi => by
    have : i ∈ Finset.univ.filter fun i => m ≤ (c' i : ℕ) := by simpa using hi
    rw [← heq] at this; simpa using this
  have hL : PreservesTwoBlocks m (c' * c⁻¹) := fun j => by
    have a := h (c⁻¹ j); have b := h2 (c⁻¹ j)
    have ej : c (c⁻¹ j) = j := by simp
    rw [ej] at a b
    simp only [Equiv.Perm.mul_apply]
    constructor
    · intro e; by_contra e'; rw [not_lt] at e'; have := a e'; omega
    · intro e; by_contra e'; rw [not_lt] at e'; have := b e'; omega
  have h1 : PreservesTwoBlocks m (c' * c'⁻¹) := fun j => by simp
  exact (hC.1 c').unique ⟨hc, hL⟩ ⟨hc', h1⟩


theorem blockQ {M : ℕ} {C : Finset (Equiv.Perm (Fin (2 * m)))} (hC : IsMinimalLeviCosetReps m C) {c : Equiv.Perm (Fin (2 * m))}
    (hc : c ∈ C) {p : GL (Fin (2 * m)) F} (hk : (pmU c)⁻¹ * p * pmU c ∈ IwahoriPowerDiagonalSubgroup w (2 * m) M) (e : Fin m → Fin (2 * m))
    (he : ∀ i j, i < j → e i < e j) (hb : ∀ i j, ((e i : ℕ) < m ↔ (e j : ℕ) < m)) {q : GL (Fin m) F}
    (hq0 : q ∈ ParahoricUnitGroup w (fun _ : Fin m => 0)) (hq : ∀ i j, q.val i j = p.val (e i) (e j)) : q ∈ IwahoriPowerDiagonalSubgroup w m M := by
  have hp : ∀ a b, p.val a b = ((pmU c)⁻¹ * p * pmU c).val (c⁻¹ a) (c⁻¹ b) := fun a b => by rw [conj_apply]; simp
  have H := TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb'.1 hq0
  have Hk := TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb'.1 hk.1
  refine ⟨TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb'.2 ⟨H.1, fun i j hij => ?_⟩, fun i => ?_⟩
  · rw [hq, hp]; exact Hk.2 _ _ (hC.2 c hc _ _ (hb j i) (he _ _ (Fin.lt_def.2 hij)))
  · obtain ⟨y, hy, hy'⟩ := hk.2 (c⁻¹ (e i)); exact ⟨y, hy, by rw [hq, hp]; exact hy'⟩

theorem low_ent {n : GL (Fin (2 * m)) F} (hn : n ∈ LowerBlockUnipotentMaximalIdeal w m) (a b : Fin (2 * m)) :
    (a = b → n.val a b = 1) ∧ (a ≠ b → w (n.val a b) < 1) := by
  obtain ⟨C, hC, e⟩ := hn
  obtain ⟨s, rfl⟩ := (eB m).surjective a
  obtain ⟨t, rfl⟩ := (eB m).surjective b
  rw [e, reindex_blockEquiv_apply]
  rcases s with s | s <;> rcases t with t | t <;> simp [one_apply, hC] <;> intro h <;> simp [h]

theorem low_conj {M : ℕ} {n : GL (Fin (2 * m)) F} (hn : n ∈ LowerBlockUnipotentMaximalIdeal w m) (c : Equiv.Perm (Fin (2 * m))) :
    (pmU c)⁻¹ * n * pmU c ∈ IwahoriPowerDiagonalSubgroup w (2 * m) M := by
  have hn' := BlockUnipotentConjugation.low_mem (M := M) hn
  have E := low_ent hn
  refine ⟨⟨⟨fun i j => ?_, fun i j hij => ?_⟩, ?_⟩, fun i => ⟨1, by simp, ?_⟩⟩
  · rw [conj_apply]
    by_cases h : c i = c j
    · rw [(E _ _).1 h]; simp
    · exact ((E _ _).2 h).le
  · rw [conj_apply]
    exact (E _ _).2 fun h => by have := c.injective h; subst this; exact lt_irrefl _ hij
  · rw [TameTaylorWilesSystems.ParahoricHeckeTheory.det_conj]; exact hn'.1.2
  · rw [conj_apply, (E _ _).1 rfl]; simp

theorem core {M : ℕ} {C : Finset (Equiv.Perm (Fin (2 * m)))} (hC : IsMinimalLeviCosetReps m C) {c c' : Equiv.Perm (Fin (2 * m))}
    (hc : c ∈ C) (hc' : c' ∈ C) {k k' : GL (Fin (2 * m)) F} (hk : k ∈ IwahoriPowerDiagonalSubgroup w (2 * m) M) (hk' : k' ∈ IwahoriPowerDiagonalSubgroup w (2 * m) M)
    {α β : GL (Fin m) F} (hα : α ∈ ParahoricUnitGroup w (fun _ : Fin m => 0)) (hβ : β ∈ ParahoricUnitGroup w (fun _ : Fin m => 0))
    (h : (pmU c)⁻¹ * (k⁻¹ * blk (α, β) * k') * pmU c' ∈ IwahoriPowerDiagonalSubgroup w (2 * m) M) :
    c = c' ∧ α ∈ IwahoriPowerDiagonalSubgroup w m M ∧ β ∈ IwahoriPowerDiagonalSubgroup w m M := by
  obtain ⟨n₁, hn₁, x, hx, y, hy, n₂, hn₂, e1⟩ := SchurComplementFactorization.exists_lower_mul_blockDiag_mul_upper (v := w) k⁻¹ ((IwahoriPowerDiagonalSubgroup w _ M).inv_mem hk)
  obtain ⟨n₁', hn₁', x', hx', y', hy', n₂', hn₂', e2⟩ := SchurComplementFactorization.exists_lower_mul_blockDiag_mul_upper (v := w) k'⁻¹ ((IwahoriPowerDiagonalSubgroup w _ M).inv_mem hk')
  have hp : IsBlockUpperTriangularWith (blk (x, y) * n₂ * blk (α, β) * n₂'⁻¹ * (blk (x', y'))⁻¹)
      (x.val * 1 * α.val * 1 * x'⁻¹.val) (y.val * 1 * β.val * 1 * y'⁻¹.val) :=
    isBlockUpperTriangularWith_mul (isBlockUpperTriangularWith_mul (isBlockUpperTriangularWith_mul (isBlockUpperTriangularWith_mul (isBlockUpperTriangularWith_blockDiag x y) (isBlockUpperTriangularWith_unipotent hn₂)) (isBlockUpperTriangularWith_blockDiag α β)) (isBlockUpperTriangularWith_unipotent_inv hn₂')) (isBlockUpperTriangularWith_blockDiag_inv x' y')
  have ek' : k' = n₂'⁻¹ * (blk (x', y'))⁻¹ * n₁'⁻¹ := by rw [← inv_inv k', e2]; group
  have hmain : (pmU c)⁻¹ * (blk (x, y) * n₂ * blk (α, β) * n₂'⁻¹ * (blk (x', y'))⁻¹) * pmU c' =
      ((pmU c)⁻¹ * n₁ * pmU c)⁻¹ * ((pmU c)⁻¹ * (k⁻¹ * blk (α, β) * k') * pmU c') * ((pmU c')⁻¹ * n₁' * pmU c') := by
    rw [e1, ek']; group
  have hP := hmain ▸ mul_mem (mul_mem (inv_mem (low_conj (M := M) hn₁ c)) h) (low_conj (M := M) hn₁' c')
  have hcc := c_eq hC hc hc' (sub_S hp hP)
  subst hcc
  have pb : ∀ {z : GL (Fin m) F}, z ∈ IwahoriPowerDiagonalSubgroup w m M → z ∈ ParahoricUnitGroup w (fun _ : Fin m => 0) := fun hz => NormFunctor.PermutationDoubleCosets.valuationIwahori_le_blockParahoric_zero hz.1
  refine ⟨rfl, ?_, ?_⟩
  · have hq := blockQ hC hc hP (fun i => eB m (.inl i))
      (fun i j hij => by rw [Fin.lt_def, BlockReindexInvolution.eB_inl_val, BlockReindexInvolution.eB_inl_val]; exact hij)
      (fun i j => by rw [BlockReindexInvolution.eB_inl_val, BlockReindexInvolution.eB_inl_val]; simp) (q := x * α * x'⁻¹)
      (mul_mem (mul_mem (pb hx) hα) (inv_mem (pb hx'))) (fun i j => by rw [upperLeft_eq_of_isBlockUpperTriangularWith hp]; simp [Matrix.mul_one])
    have : α = x⁻¹ * (x * α * x'⁻¹) * x' := by group
    rw [this]; exact mul_mem (mul_mem (inv_mem hx) hq) hx'
  · have hq := blockQ hC hc hP (fun i => eB m (.inr i))
      (fun i j hij => by rw [Fin.lt_def, BlockReindexInvolution.eB_inr_val, BlockReindexInvolution.eB_inr_val]; exact Nat.add_lt_add_left hij m)
      (fun i j => by rw [BlockReindexInvolution.eB_inr_val, BlockReindexInvolution.eB_inr_val]; simp) (q := y * β * y'⁻¹)
      (mul_mem (mul_mem (pb hy) hβ) (inv_mem (pb hy'))) (fun i j => by rw [lowerRight_eq_of_isBlockUpperTriangularWith hp]; simp [Matrix.mul_one])
    have : β = y⁻¹ * (y * β * y'⁻¹) * y' := by group
    rw [this]; exact mul_mem (mul_mem (inv_mem hy) hq) hy'

end DiagonalLowerConjugation
end IntegralDuality
end
end
section

open Matrix
open NormFunctor.MonomialFactorization (IwahoriPowerDiagonalSubgroup HasDiagonalPowersModMaximal StandardIwahori)
open TameTaylorWilesSystems.ParahoricHeckeTheory (ParahoricUnitGroup pw dg)
open IntegralDuality.UnitaryBlockComponents (blk Nup LowerBlockUnipotentMaximalIdeal eB blk_val)
open IntegralDuality.LeviWeylRepresentatives (pmU PreservesTwoBlocks IsMinimalLeviCosetReps)
open IntegralDuality.IwahoriDiagonalSplitting
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
namespace IntegralDuality
namespace MinimalWeylRepresentative

theorem blk_sort {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) (j : Fin (2 * m)) :
    ((σ (Tuple.sort (fun i => if (σ i : ℕ) < m then 0 else 1) j) : ℕ) < m ↔ (j : ℕ) < m) := by
  set f : Fin (2 * m) → ℕ := fun i => if (σ i : ℕ) < m then 0 else 1 with hf
  set s := Tuple.sort f
  have hmono := Tuple.monotone_sort f
  set Z := Finset.univ.filter fun j => (σ (s j) : ℕ) < m with hZd
  set Z0 := Finset.univ.filter fun j : Fin (2 * m) => (j : ℕ) < m with hZ0d
  have hcard : Z.card = Z0.card :=
    Finset.card_bij (fun j _ => σ (s j)) (fun j hj => by simpa [hZd, hZ0d] using hj)
      (fun a _ b _ e => s.injective (σ.injective e))
      (fun b hb => ⟨s.symm (σ.symm b), by simpa [hZd, hZ0d] using hb, by simp⟩)
  have lower : ∀ i j, i ≤ j → j ∈ Z → i ∈ Z := fun i j hij hj => by
    have h1 : f (s i) ≤ f (s j) := hmono hij
    simp only [hZd, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hc
    simp only [hf, hj, hc, if_true, if_false] at h1
    omega
  have heq : Z = Z0 := by
    by_cases hZ : Z ⊆ Z0
    · exact Finset.eq_of_subset_of_card_le hZ (le_of_eq hcard.symm)
    · obtain ⟨j, hjZ, hjZ0⟩ := Finset.not_subset.1 hZ
      have hj : m ≤ (j : ℕ) := by simpa [hZ0d] using hjZ0
      have : Z0 ⊆ Z := fun i hi => lower i j (by
        have : (i : ℕ) < m := by simpa [hZ0d] using hi
        exact Fin.le_def.2 (by omega)) hjZ
      exact (Finset.eq_of_subset_of_card_le this (le_of_eq hcard)).symm
  have := congrArg (fun S => j ∈ S) heq
  simpa [hZd, hZ0d] using this

theorem exists_isMinimalLeviCosetReps (m : ℕ) : ∃ C, IsMinimalLeviCosetReps m C := by
  refine ⟨Finset.univ.filter fun c : Equiv.Perm (Fin (2 * m)) => ∀ i j : Fin (2 * m), ((i : ℕ) < m ↔ (j : ℕ) < m) →
    i < j → c⁻¹ i < c⁻¹ j, fun σ => ?_, fun c hc => by simpa using hc⟩
  set f : Fin (2 * m) → ℕ := fun i => if (σ i : ℕ) < m then 0 else 1 with hf
  set s := Tuple.sort f
  have hblk : ∀ j, ((σ (s j) : ℕ) < m ↔ (j : ℕ) < m) := blk_sort σ
  have key : ∀ j, f (s j) = if (j : ℕ) < m then 0 else 1 := fun j => by
    simp only [hf]; simp [hblk j]
  refine ⟨s⁻¹, ⟨?_, fun j => by simpa using hblk j⟩, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, inv_inv]
    intro i j hij lt
    refine (Tuple.eq_sort_iff.1 rfl).2 i j lt ?_
    rw [key, key]
    by_cases h : (i : ℕ) < m
    · simp [h, hij.1 h]
    · simp [h, mt hij.2 h]
  · rintro c' ⟨hc', hL⟩
    have key' : ∀ j, f (c'⁻¹ j) = if (j : ℕ) < m then 0 else 1 := fun j => by
      have := hL j
      simp only [Equiv.Perm.mul_apply] at this
      show (if (σ (c'⁻¹ j) : ℕ) < m then 0 else 1) = _
      exact if_congr this rfl rfl
    have hs : c'⁻¹ = s := Tuple.eq_sort_iff.2 ⟨fun i j hij => by
      simp only [Function.comp, key']
      have := Fin.le_def.1 hij
      split_ifs <;> omega, fun i j lt e => by
      rw [key', key'] at e
      have hij : ((i : ℕ) < m ↔ (j : ℕ) < m) := by
        constructor <;> intro h <;> by_contra h' <;> simp [h, h'] at e
      exact (by simpa using hc' : ∀ i j : Fin (2 * m), ((i : ℕ) < m ↔ (j : ℕ) < m) → i < j → c'⁻¹ i < c'⁻¹ j)
        i j hij lt⟩
    rw [← hs, inv_inv]


section surj
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {w : Valuation F Γ} {m : ℕ}

theorem surj {M : ℕ} {C : Finset (Equiv.Perm (Fin (2 * m)))} (hC : IsMinimalLeviCosetReps m C) {y : GL (Fin (2 * m)) F}
    (hy : y ∈ ParahoricUnitGroup w (fun _ : Fin (2 * m) => 0)) : ∃ c ∈ C, ∃ α β : GL (Fin m) F, α ∈ ParahoricUnitGroup w (fun _ : Fin m => 0) ∧
      β ∈ ParahoricUnitGroup w (fun _ : Fin m => 0) ∧ ∃ k ∈ IwahoriPowerDiagonalSubgroup w (2 * m) M, ∃ k' ∈ IwahoriPowerDiagonalSubgroup w (2 * m) M, y = blk (α, β) * k * pmU c * k' := by
  obtain ⟨σ, u, hu, v, hv, e⟩ := NormFunctor.PermutationDoubleCosets.b1 hy
  obtain ⟨c, ⟨hc, hL⟩, -⟩ := hC.1 σ⁻¹
  set wL := σ⁻¹ * c⁻¹ with hwL
  have eσ : (pw σ : GL (Fin (2 * m)) F) = pmU wL * pmU c := by
    rw [← permUnit_mul, hwL, inv_mul_cancel_right, permUnit_eq_perm_inv, inv_inv]
  obtain ⟨s, hs, hks⟩ := exists_diag_inv_mul_mem_diagPowIwahori (M := M) hv
  have hpd : pw σ * dg s = (dg fun i => s (σ i) : GL (Fin (2 * m)) F) * pw σ := TameTaylorWilesSystems.ParahoricHeckeTheory.permGL_mul_diagonalGL σ s
  obtain ⟨r, hr, hk0⟩ := exists_diag_inv_mul_mem_diagPowIwahori (M := M) ((StandardIwahori w _).mul_mem hu (TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalGL_mem_parahoricUnitGroup_iff.2 fun i => hs (σ i)))
  obtain ⟨n₁, hn₁, x₀, hx₀, y₀, hy₀, n₂, hn₂, e1⟩ := SchurComplementFactorization.exists_lower_mul_blockDiag_mul_upper (v := w) _ hk0
  obtain ⟨T₁, T₂, eT⟩ := blk_of (dg r : GL (Fin (2 * m)) F) fun i j hij => by
    have hne : i ≠ j := fun e' => hij (e' ▸ Iff.rfl)
    exact ⟨by rw [TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalGL_val₂, diagonal_apply_ne _ hne], by rw [← map_inv, TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalGL_val₂, diagonal_apply_ne _ hne]⟩
  obtain ⟨P₁, P₂, eP⟩ := blk_of (pmU wL : GL (Fin (2 * m)) F) fun i j hij => by
    have h1 : ¬ wL⁻¹ i = j := fun e' => by
      subst e'; apply hij; have := hL (wL⁻¹ i); have ei : wL (wL⁻¹ i) = i := by simp
      rw [ei] at this; exact this
    have h2 : ¬ wL i = j := fun e' => by
      apply hij; have := hL i; rw [e'] at this; exact this.symm
    exact ⟨by rw [permUnit_apply₂, if_neg h1], by rw [permUnit_inv_apply, if_neg h2]⟩
  obtain ⟨hT₁, hT₂⟩ := mem_integral_of_blockDiag_mem_integral (eT ▸ (TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalGL_mem_parahoricUnitGroup_iff.2 hr : (dg r : GL (Fin (2 * m)) F) ∈ ParahoricUnitGroup w (fun _ => 0)))
  obtain ⟨hP₁, hP₂⟩ := mem_integral_of_blockDiag_mem_integral (eP ▸ (permUnit_mem_integral wL : (pmU wL : GL (Fin (2 * m)) F) ∈ ParahoricUnitGroup w (fun _ => 0)))
  have pb : ∀ {z : GL (Fin m) F}, z ∈ IwahoriPowerDiagonalSubgroup w m M → z ∈ ParahoricUnitGroup w (fun _ : Fin m => 0) := fun hz => NormFunctor.PermutationDoubleCosets.valuationIwahori_le_blockParahoric_zero hz.1
  have hα : T₁ * x₀ * P₁ ∈ ParahoricUnitGroup w (fun _ : Fin m => 0) := mul_mem (mul_mem hT₁ (pb hx₀)) hP₁
  have hβ : T₂ * y₀ * P₂ ∈ ParahoricUnitGroup w (fun _ : Fin m => 0) := mul_mem (mul_mem hT₂ (pb hy₀)) hP₂
  have hn₂' := BlockUnipotentConjugation.conj_up hP₁ hP₂ hn₂
  have hinvT : (blk (T₁, T₂))⁻¹ = blk (T₁⁻¹, T₂⁻¹) := by rw [← map_inv]; rfl
  have hn₁' := BlockUnipotentConjugation.conj_low (inv_mem hT₁) (inv_mem hT₂) hn₁
  rw [← hinvT, inv_inv] at hn₁'
  have hn₁'' := BlockUnipotentConjugation.conj_low hα hβ hn₁'
  refine ⟨c, hc, _, _, hα, hβ, _, mul_mem (BlockUnipotentConjugation.low_mem hn₁'') (BlockUnipotentConjugation.up_mem hn₂'), _, hks, ?_⟩
  have eΛ : blk (T₁ * x₀ * P₁, T₂ * y₀ * P₂) = blk (T₁, T₂) * blk (x₀, y₀) * blk (P₁, P₂) := by
    rw [← map_mul, ← map_mul]; rfl
  have eu : u = dg r * (n₁ * blk (x₀, y₀) * n₂) * (dg fun i => s (σ i))⁻¹ := by rw [← e1]; group
  have hpd' : (dg fun i => s (σ i)) = pw σ * dg s * (pw σ)⁻¹ := by rw [hpd]; group
  rw [hpd', eT] at eu
  rw [e, eu, eσ, eP, eΛ]
  group
end surj

end MinimalWeylRepresentative
end IntegralDuality
end
end
section

open ChangeOfWeight NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa siegel)
open NormFunctor (GQ MaximalCompactAtQ IwahoriPowerSubgroupPi permElementPi LvJ)
open Classicality Classicality.T Classicality.SectionRestrictionMapDefs
open IntegralDuality.PlaceTransportTheta (leviEmbedding)
open IntegralDuality.LeviWeylRepresentatives (IsMinimalLeviCosetReps)
open scoped Classical

noncomputable section
namespace IntegralDuality
def T1L : Prop := ∀ [Rank] (L : Fld) [NumberField L] [IsCMField L] (l q : ℕ) [Fact l.Prime] (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U)
  (Λ₂ : AuxiliaryLocalData L l (q + q) U) (S : Finset (Pl L)) (Jl : LvJ L Rank.r) (Jt : AutomorphicCohomology.LocalLevelFamily L) (𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt))
  (𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)) (twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ) (ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool) (O' A Z₁ : Type)
  [CommRing O'] [CommRing A] [Algebra O' A] [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁] (J : Ideal A) (h h₂ : ℕ)
  (η : Fin h → A) (η₂ : Fin h₂ → A) (c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r))
  (c₂ : ℕ → PlaceRankIndex (q + q) Rank.r → Fin h₂ → LaurentRingAtQ O' (q + q) Rank.r) (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c)
  (Pk₂ : CochainPackage 𝒬₂ J (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η₂ c₂) (π : siegel L →* GLq L Rank.r) (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L))
  (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r) (b : OpenSiegelOrbit (hU l S Jt) → Z₁) (ρ : ∀ n, 𝒬t.R J n →+* 𝒬₂.R J n)
  (rC : ∀ n X, ((Pk₁.𝒞.F n).obj X).V →+ (((Pk₂.𝒞.inf π).F n).obj X).V)
  (τE : ∀ n X, ((Pk₁.ℰ.F n).obj X).V →+ (((Pk₂.ℰ.inf π).F n).obj X).V)
  (τD : ∀ n X, ((Pk₁.𝒟.F n).obj X).V →+ (((Pk₂.𝒟.inf π).F n).obj X).V),
  IsUnipotentQuotient _ prA Z₁ b → WeightedShifting.IsSiegelProjection prA → (∀ g, prA (sA g) = g ∧ (UnitaryLift.mat (sA g).1).toBlocks₁₂ = 0) → ∀ hd : IsDbl Λ Λ₂,
  UnitaryGlobalData 𝒬t twistedPlaceIndex → GeneralLinearGlobalData 𝒬₂ Jl ix₂ → 0 < Rank.r → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → IsSectionRestrictionMap Pk₁ Pk₂ π sA b ρ rC →
  IsRestrictionDescent Pk₁ Pk₂ π ρ rC τE → (∀ n X v, Pk₂.i n X (τD n X v) = τE n X (Pk₁.i n X v)) →
  ∀ n (X : ModuleCat.{0} A), Finite X → (∀ a (v : X), η a • v = 0) → (∀ a (v : X), η₂ a • v = 0) →
  ∀ v x₀, Pk₁.i n X v = ∑ σ, Pk₁.s n σ X (eliminationClass Pk₁.hE n X x₀) →
  ∀ (C : Finset (Equiv.Perm (Fin (2 * Rank.r)))) (Y₂ : Finset (GQ (Λ₂.w n) Rank.r))
    (Z : NormFunctor.WQ q (2 * Rank.r) → Finset (GQ (Λ.w n) (2 * Rank.r))), IsMinimalLeviCosetReps Rank.r C →
  (∀ k ∈ MaximalCompactAtQ (Λ₂.w n) Rank.r, ∃! y, y ∈ Y₂ ∧ y⁻¹ * k ∈ IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)) → (∀ y ∈ Y₂, y ∈ MaximalCompactAtQ (Λ₂.w n) Rank.r) →
  (∀ c ∈ LeviPermutationFactorization.PermutationSetPower C q, (∀ z ∈ Z c, ∃ c₁ ∈ IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n), ∃ c₂ ∈ IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n),
      z = c₁ * permElementPi c * c₂) ∧
    ∀ k ∈ IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n), ∃! z, z ∈ Z c ∧ z⁻¹ * (k * permElementPi c) ∈ IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)) →
  ∀ g : GLa L Rank.r, HEq (Pk₂.g n X (τD n X v) g)
    (∑ y₂ ∈ Y₂, ∑ c ∈ LeviPermutationFactorization.PermutationSetPower C q, ∑ h ∈ Z c, Pk₁.e n X x₀ (((𝒬t.D n).j (leviEmbedding hd n y₂ * h))⁻¹ • b (siegelSectionPoint sA _ g)))
end IntegralDuality
end
end
section

open Matrix
open NormFunctor.MonomialFactorization (IwahoriPowerDiagonalSubgroup)
open TameTaylorWilesSystems.ParahoricHeckeTheory (ParahoricUnitGroup)
open IntegralDuality.UnitaryBlockComponents (blk Nup)
open IntegralDuality.LeviWeylRepresentatives (pmU IsMinimalLeviCosetReps IsLeftTransversalIn DcS)
open scoped Classical

noncomputable section
namespace IntegralDuality
namespace LocalCosetIdentity

theorem exists_isLeftTransversalIn {G : Type} [Group G] (U V : Subgroup G) (hf : Finite (U ⧸ TameTaylorWilesSystems.cap U V 1)) : ∃ Y, IsLeftTransversalIn U V Y :=
  IntegralDuality.CosetRepresentativeAction.reps U V hf

theorem exists_doubleCoset_representatives₂ {G : Type} [Group G] (J : Subgroup G) (g : G) (hfin : Finite (J ⧸ TameTaylorWilesSystems.cap J J g)) : ∃ Y, DcS J g Y := by
  haveI := Fintype.ofFinite (J ⧸ TameTaylorWilesSystems.cap J J g)
  refine ⟨Finset.univ.image fun c : J ⧸ TameTaylorWilesSystems.cap J J g => ((c.out : J) : G) * g, ?_, ?_⟩
  · intro z hz
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨_, (c.out : J).2, 1, one_mem _, by rw [mul_one]⟩
  · intro c hc
    set o : J ⧸ TameTaylorWilesSystems.cap J J g := QuotientGroup.mk ⟨c, hc⟩
    have h1 : (o.out : J)⁻¹ * ⟨c, hc⟩ ∈ TameTaylorWilesSystems.cap J J g := by rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    obtain ⟨y, hy, ey⟩ := NormFunctor.SphericalDoubleCosets₂.mem_cap.1 h1
    refine ⟨((o.out : J) : G) * g, ⟨Finset.mem_image.2 ⟨o, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · have e : (((o.out : J) : G) * g)⁻¹ * (c * g) = y := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv] at ey
        rw [show c = (o.out : J) * (g * y * g⁻¹) by rw [ey, mul_inv_cancel_left]]
        group
      rw [e]; exact hy
    · rintro z ⟨hz, hz'⟩
      obtain ⟨o', -, rfl⟩ := Finset.mem_image.1 hz
      have h2 := NormFunctor.HeckeOperatorValueSum.cap_of (J := J) (o1 := o'.out) (o2 := ⟨c, hc⟩) (by rw [inv_mul_cancel]; exact one_mem _) hz'
      have h3 : o' = o := by rw [← QuotientGroup.out_eq' o']; exact QuotientGroup.eq.2 h2
      rw [h3]

theorem locId (hB : BruhatParabolicProperty) {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (m M : ℕ)
    (R : Finset F) (hR1 : ∀ r ∈ R, v r ≤ 1) (hR2 : ∀ x, v x ≤ 1 → ∃! r, r ∈ R ∧ v (x - r) < 1)
    (C : Finset (Equiv.Perm (Fin (2 * m)))) (hC : IsMinimalLeviCosetReps m C) (YK : Finset (GL (Fin (2 * m)) F))
    (hYK : IsLeftTransversalIn (ParahoricUnitGroup v fun _ : Fin (2 * m) => 0) (IwahoriPowerDiagonalSubgroup v (2 * m) M) YK) (Yc : Equiv.Perm (Fin (2 * m)) → Finset (GL (Fin (2 * m)) F))
    (hYc : ∀ c ∈ C, DcS (IwahoriPowerDiagonalSubgroup v (2 * m) M) (pmU c) (Yc c)) {P₁ P₂ : Type} [Group P₁] [Group P₂] (f₁ : P₁ →* GL (Fin m) F)
    (f₂ : P₂ →* GL (Fin m) F) (Y₁ : Finset P₁) (Y₂ : Finset P₂) (hf₁ : Set.InjOn f₁ Y₁) (hf₂ : Set.InjOn f₂ Y₂)
    (hY₁ : IsLeftTransversalIn (ParahoricUnitGroup v fun _ : Fin m => 0) (IwahoriPowerDiagonalSubgroup v m M) (Y₁.image f₁)) (hY₂ : IsLeftTransversalIn (ParahoricUnitGroup v fun _ : Fin m => 0) (IwahoriPowerDiagonalSubgroup v m M) (Y₂.image f₂))
    (V : Type) [AddCommGroup V] (hV : ∀ x : V, R.card • x = x) (φ : GL (Fin (2 * m)) F → V)
    (hK : ∀ u, ∀ k ∈ IwahoriPowerDiagonalSubgroup v (2 * m) M, φ (u * k) = φ u) (hN : ∀ u, ∀ n ∈ Nup v m, φ (n * u) = φ u) :
    ∑ t ∈ YK, φ t = ∑ p ∈ Y₁ ×ˢ Y₂, ∑ c ∈ C, ∑ h ∈ Yc c, φ (blk.comp (f₁.prodMap f₂) p * h) := by
  rw [(hB F Γ v m M R hR1 hR2).2 C YK _ _ Yc hC hYK hY₁ hY₂ hYc V hV φ hK hN, Finset.sum_product, Finset.sum_image hf₁]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_image hf₂]
  rfl
end LocalCosetIdentity
end IntegralDuality
end
end
