import Mathlib
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.CharacterTwist
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriBruhat.OrbitDecomposition
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.BruhatDecomposition
section

namespace Classicality
namespace AbstractDoubleCoset
variable {G₁ G₂ : Type} [Group G₁] [Group G₂] [DecidableEq G₁]
theorem conj_split (lam : G₂ →* G₁) (z m g : G₂) (a b : G₁) :
    (lam z)⁻¹ * (a * lam m * b * lam g) = ((lam z)⁻¹ * a * lam z) * lam (z⁻¹ * (m * g)) * ((lam g)⁻¹ * b * lam g) := by
  simp only [map_mul, map_inv]; group
theorem abstract_doubleCoset_lemma (lam : G₂ →* G₁) (J₁ : Subgroup G₁) (J₂ : Subgroup G₂) (Nm Np : Set G₁) (B : Submonoid G₂) (g : G₂) (Z : Finset G₂)
    (hmem : ∀ x, lam x ∈ J₁ ↔ x ∈ J₂) (hfac : ∀ k ∈ J₁, ∃ a ∈ Nm, ∃ m ∈ J₂, ∃ b ∈ Np, k = a * lam m * b)
    (hNm : ∀ a ∈ Nm, a ∈ J₁) (hNp : ∀ a ∈ Np, a ∈ J₁) (hJB : ∀ x ∈ J₂, x ∈ B) (hgB : g ∈ B)
    (hcm : ∀ x ∈ B, ∀ a ∈ Nm, (lam x)⁻¹ * a * lam x ∈ Nm) (hcp : ∀ x ∈ B, ∀ a ∈ Np, (lam x)⁻¹ * a * lam x ∈ Np)
    (hZ1 : ∀ z ∈ Z, ∃ c ∈ J₂, ∃ c' ∈ J₂, z = c * g * c') (hZ2 : ∀ c ∈ J₂, ∃! z, z ∈ Z ∧ z⁻¹ * (c * g) ∈ J₂) :
    Set.InjOn lam Z ∧ (∀ z ∈ Z.image lam, ∃ c ∈ J₁, ∃ c' ∈ J₁, z = c * lam g * c') ∧
      ∀ c ∈ J₁, ∃! z, z ∈ Z.image lam ∧ z⁻¹ * (c * lam g) ∈ J₁ := by
  have hZB : ∀ z ∈ Z, z ∈ B := by
    intro z hz
    obtain ⟨c, hc, c', hc', rfl⟩ := hZ1 z hz
    exact B.mul_mem (B.mul_mem (hJB c hc) hgB) (hJB c' hc')
  have key : ∀ z ∈ Z, ∀ a ∈ Nm, ∀ m, ∀ b ∈ Np, ((lam z)⁻¹ * (a * lam m * b * lam g) ∈ J₁ ↔ z⁻¹ * (m * g) ∈ J₂) := by
    intro z hz a ha m b hb
    rw [conj_split]
    have h1 := hNm _ (hcm z (hZB z hz) a ha)
    have h3 := hNp _ (hcp g hgB b hb)
    constructor
    · intro h
      rw [← hmem]
      have e : ∀ x y w : G₁, y = x⁻¹ * (x * y * w) * w⁻¹ := fun x y w => by group
      rw [e ((lam z)⁻¹ * a * lam z) (lam (z⁻¹ * (m * g))) ((lam g)⁻¹ * b * lam g)]
      exact J₁.mul_mem (J₁.mul_mem (J₁.inv_mem h1) h) (J₁.inv_mem h3)
    · intro h
      exact J₁.mul_mem (J₁.mul_mem h1 ((hmem _).2 h)) h3
  refine ⟨?_, ?_, ?_⟩
  · intro z hz z' hz' e
    obtain ⟨c, hc, c', hc', hzc⟩ := hZ1 z hz
    have h0 : z⁻¹ * (c * g) ∈ J₂ := by
      rw [hzc, show (c * g * c')⁻¹ * (c * g) = c'⁻¹ by group]; exact J₂.inv_mem hc'
    have h0' : z'⁻¹ * (c * g) ∈ J₂ := by
      rw [← hmem, map_mul, map_inv, ← e, ← map_inv, ← map_mul, hmem]; exact h0
    exact (hZ2 c hc).unique ⟨hz, h0⟩ ⟨hz', h0'⟩
  · intro z hz
    obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨c, hc, c', hc', rfl⟩ := hZ1 z₂ hz₂
    exact ⟨lam c, (hmem c).2 hc, lam c', (hmem c').2 hc', by simp only [map_mul]⟩
  · intro c hc
    obtain ⟨a, ha, m, hm, b, hb, rfl⟩ := hfac c hc
    obtain ⟨z₂, ⟨hz₂, hzm⟩, hu⟩ := hZ2 m hm
    refine ⟨lam z₂, ⟨Finset.mem_image_of_mem _ hz₂, (key z₂ hz₂ a ha m b hb).2 hzm⟩, ?_⟩
    rintro z ⟨hz, hzc⟩
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hz
    exact congrArg lam (hu z' ⟨hz', (key z' hz' a ha m b hb).1 hzc⟩)
end AbstractDoubleCoset
end Classicality
end
section

open Matrix NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (GQ IwahoriPowerSubgroupPi permElementPi)
open IntegralDuality.UnitaryBlockComponents (LowerBlockUnipotentMaximalIdeal Nup)
open IntegralDuality.PlaceTransportTheta (leviEmbedding leviWeylEmbedding)
open scoped Classical

noncomputable section
namespace Classicality
namespace LeviDoubleCosetStatements
def LeviPermutationEmbedding : Prop := ∀ [Rank] (L : Fld) [NumberField L] [IsCMField L] (l q : ℕ) (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (hd : IsDbl Λ Λ₂) (n : ℕ), ∀ σ : NormFunctor.WQ (q + q) Rank.r,
  leviEmbedding hd n (permElementPi σ : GQ (Λ₂.w n) Rank.r) = permElementPi (leviWeylEmbedding q Rank.r σ)
def LeviMemLevelIff : Prop := ∀ [Rank] (L : Fld) [NumberField L] [IsCMField L] (l q : ℕ) (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (hd : IsDbl Λ Λ₂) (n M : ℕ), ∀ x : GQ (Λ₂.w n) Rank.r, leviEmbedding hd n x ∈ IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) M ↔ x ∈ IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r M
def LeviIwahoriFactorization : Prop := ∀ [Rank] (L : Fld) [NumberField L] [IsCMField L] (l q : ℕ) (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (hd : IsDbl Λ Λ₂) (n M : ℕ), ∀ k ∈ IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) M, ∃ a : GQ (Λ.w n) (2 * Rank.r), (∀ i, a i ∈ LowerBlockUnipotentMaximalIdeal Valued.v Rank.r) ∧
  ∃ m ∈ IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r M, ∃ b : GQ (Λ.w n) (2 * Rank.r), (∀ i, b i ∈ Nup Valued.v Rank.r) ∧ k = a * leviEmbedding hd n m * b
def LeviNormalizerMonoid : Prop := ∀ [Rank] (L : Fld) [NumberField L] [IsCMField L] (l q : ℕ) (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (hd : IsDbl Λ Λ₂) (n M : ℕ), ∃ B : Submonoid (GQ (Λ₂.w n) Rank.r), (∀ x ∈ IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r M, x ∈ B) ∧
  (∀ σ : NormFunctor.WQ (q + q) Rank.r, (permElementPi σ : GQ (Λ₂.w n) Rank.r) ∈ B) ∧ ∀ x ∈ B, ∀ a : GQ (Λ.w n) (2 * Rank.r),
    ((∀ i, a i ∈ LowerBlockUnipotentMaximalIdeal Valued.v Rank.r) → ∀ i, ((leviEmbedding hd n x)⁻¹ * a * leviEmbedding hd n x) i ∈ LowerBlockUnipotentMaximalIdeal Valued.v Rank.r) ∧
    ((∀ i, a i ∈ Nup Valued.v Rank.r) → ∀ i, ((leviEmbedding hd n x)⁻¹ * a * leviEmbedding hd n x) i ∈ Nup Valued.v Rank.r)
end LeviDoubleCosetStatements
open LeviDoubleCosetStatements in
theorem LeviDoubleCosetStatements.leviDoubleCosets_of_local (hS : IntegralDuality.PlaceTransportTheta.SaJ) (hP : LeviPermutationEmbedding) (hM : LeviMemLevelIff) (hF : LeviIwahoriFactorization) (hC : LeviNormalizerMonoid) : IntegralDuality.PlaceTransportTheta.DcL := by
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ prA sA hpr hsA hd hUU hGL n σ Y₂ hY
  obtain ⟨Z, rfl, hZ1, hZ2⟩ := hY
  obtain ⟨B, hJB, hgB, hcB⟩ := hC L l q U Λ Λ₂ hd n (l ^ n)
  obtain ⟨hinj, h1, h2⟩ := AbstractDoubleCoset.abstract_doubleCoset_lemma (leviEmbedding hd n) (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)) (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n))
    {a | ∀ i, a i ∈ LowerBlockUnipotentMaximalIdeal Valued.v Rank.r} {a | ∀ i, a i ∈ Nup Valued.v Rank.r} B (permElementPi σ) Z (hM L l q U Λ Λ₂ hd n (l ^ n))
    (hF L l q U Λ Λ₂ hd n (l ^ n))
    (fun a ha => NormFunctor.PermutationDoubleCosets.mem_iwahoriPowerSubgroupPi.2 fun i => (IntegralDuality.nMem _ _ Valued.v _ _).1 _ (ha i))
    (fun a ha => NormFunctor.PermutationDoubleCosets.mem_iwahoriPowerSubgroupPi.2 fun i => (IntegralDuality.nMem _ _ Valued.v _ _).2.1 _ (ha i)) hJB (hgB σ)
    (fun x hx a ha => (hcB x hx a).1 ha) (fun x hx a ha => (hcB x hx a).2 ha) hZ1 hZ2
  rw [← hP L l q U Λ Λ₂ hd n σ]
  refine ⟨(Z.image (leviEmbedding hd n)).val.map (𝒬t.D n).j, ⟨Z.image (leviEmbedding hd n), rfl, h1, h2⟩, ?_⟩
  rw [Finset.image_val_of_injOn hinj, Multiset.map_map, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun z _ => (hS L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ prA sA hpr hsA hd hUU hGL n z).symm
end Classicality
end
end
section

open Matrix NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open NormFunctor (GQ permElementPi permutationElement₂)
open IntegralDuality.UnitaryBlockComponents (eB blk)
open IntegralDuality.PlaceTransportTheta (trP thH leviEmbedding leviWeylEmbedding)
open scoped Classical

noncomputable section
namespace Classicality
namespace LeviPermutationMatrix
theorem trP_prm_eq_prm {L : Fld} [NumberField L] {u w : Pl L} (h : u = w) (m : ℕ) (τ : Equiv.Perm (Fin m)) :
    trP h m (permutationElement₂ u τ) = permutationElement₂ w τ := by
  subst h; rfl
theorem perm_entry {R : Type} [Semiring R] {m : ℕ} (τ : Equiv.Perm (Fin m)) (a b : Fin m) :
    τ.permMatrix R a b = if τ a = b then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]
theorem thH_prm_eq_prm_revPerm {F : Type} [Field F] [NumberField F] {u w : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (c : TameTaylorWilesSystems.Fv u →+* TameTaylorWilesSystems.Fv w)
    (m : ℕ) (τ : Equiv.Perm (Fin m)) : thH c m (permutationElement₂ u τ) = permutationElement₂ w (Fin.revPerm.trans (τ.trans Fin.revPerm)) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show c (τ.permMatrix (TameTaylorWilesSystems.Fv u) b.rev a.rev) = Equiv.Perm.permMatrix (TameTaylorWilesSystems.Fv w) ((Fin.revPerm.trans (τ.trans Fin.revPerm) : Equiv.Perm (Fin m))⁻¹) a b
  rw [perm_entry, perm_entry]
  have : ((Fin.revPerm.trans (τ.trans Fin.revPerm) : Equiv.Perm (Fin m))⁻¹ a = b) ↔ (τ b.rev = a.rev) := by
    simp only [Equiv.Perm.inv_def, Equiv.symm_trans_apply, Fin.revPerm_symm, Fin.revPerm_apply]
    constructor
    · rintro rfl; simp
    · intro h
      have h2 : a = (τ b.rev).rev := by rw [h, Fin.rev_rev]
      subst h2; simp
  by_cases h : τ b.rev = a.rev
  · rw [if_pos h, if_pos (this.2 h), map_one]
  · rw [if_neg h, if_neg (fun h' => h (this.1 h')), map_zero]
theorem blk_prm_eq_prm_sumCongr {F : Type} [Field F] [NumberField F] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} {m : ℕ}
    (τ₁ τ₂ : Equiv.Perm (Fin m)) :
    blk (permutationElement₂ v τ₁, permutationElement₂ v τ₂) = permutationElement₂ v ((eB m).symm.trans ((Equiv.sumCongr τ₁ τ₂).trans (eB m))) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  obtain ⟨a', rfl⟩ := (eB m).surjective a
  obtain ⟨b', rfl⟩ := (eB m).surjective b
  rw [IntegralDuality.UnitaryBlockComponents.blk_val]
  show fromBlocks (τ₁⁻¹.permMatrix (TameTaylorWilesSystems.Fv v)) 0 0 (τ₂⁻¹.permMatrix (TameTaylorWilesSystems.Fv v)) ((eB m).symm (eB m a')) ((eB m).symm (eB m b')) =
    Equiv.Perm.permMatrix (TameTaylorWilesSystems.Fv v) (((eB m).symm.trans ((Equiv.sumCongr τ₁ τ₂).trans (eB m)) : Equiv.Perm (Fin (2 * m)))⁻¹) (eB m a') (eB m b')
  rw [perm_entry]
  rcases a' with a' | a' <;> rcases b' with b' | b' <;>
    simp [Equiv.Perm.inv_def, Equiv.sumCongr_symm, Equiv.sumCongr_apply]
end LeviPermutationMatrix
theorem LeviPermutationMatrix.prmL_holds : LeviDoubleCosetStatements.LeviPermutationEmbedding := by
  intro _ L _ _ l q U Λ Λ₂ hd n σ
  funext i
  show blk (trP (hd.fst n i).fst.symm Rank.r (permutationElement₂ _ (σ (Fin.castAdd q i))),
    thH (UnitaryLift.cL (IntegralDuality.PlaceTransportTheta.cPc hd n i)) Rank.r (permutationElement₂ _ (σ (Fin.natAdd q i)))) = permutationElement₂ (Λ.w n i) (leviWeylEmbedding q Rank.r σ i)
  rw [LeviPermutationMatrix.trP_prm_eq_prm, LeviPermutationMatrix.thH_prm_eq_prm_revPerm, LeviPermutationMatrix.blk_prm_eq_prm_sumCongr]
  rfl
end Classicality
end
end
