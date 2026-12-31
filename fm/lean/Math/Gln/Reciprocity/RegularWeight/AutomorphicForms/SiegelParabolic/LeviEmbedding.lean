import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.DoubleCosetLemma
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.Main
section

open Matrix NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open NormFunctor (GQ IwahoriPowerSubgroupPi)
open NormFunctor.MonomialFactorization (IwahoriPowerDiagonalSubgroup)
open scoped Classical

noncomputable section
namespace Classicality
namespace LeviEmbeddingLevelMembership
theorem transport_mem_level_iff {L : Fld} [NumberField L] {u w : Pl L} (h : u = w) (m M : ℕ) (x : GL (Fin m) (Fv L u)) :
    IntegralDuality.PlaceTransportTheta.trP h m x ∈ IwahoriPowerDiagonalSubgroup Valued.v m M ↔ x ∈ IwahoriPowerDiagonalSubgroup Valued.v m M := by
  subst h; rfl
theorem conjDual_mem_level_iff {L : Fld} [NumberField L] [IsCMField L] {w u : Pl L} (h : cP w = u) (m M : ℕ) (y : GL (Fin m) (Fv L w)) :
    IntegralDuality.PlaceTransportTheta.thH (UnitaryLift.cL h) m y ∈ IwahoriPowerDiagonalSubgroup Valued.v m M ↔ y ∈ IwahoriPowerDiagonalSubgroup Valued.v m M := by
  have h' : cP u = w := by rw [← h, UnitaryLift.conjPlace_conjPlace₆]
  exact IntegralDuality.BlockReindexInvolution.th_iff (RingEquiv.ofRingHom (UnitaryLift.cL h) (UnitaryLift.cL h') (RingHom.ext fun x => UnitaryLift.cL_cL' h' h x)
    (RingHom.ext fun x => UnitaryLift.cL_cL' h h' x)) (fun x => MiddleDegreeVanishing.VH.LocalNormTransport.v_cL h x) y _ rfl
end LeviEmbeddingLevelMembership
theorem LeviEmbeddingLevelMembership.leviMemLevelIff_holds : LeviDoubleCosetStatements.LeviMemLevelIff := by
  intro _ L _ _ l q U Λ Λ₂ hd n M x
  rw [NormFunctor.PermutationDoubleCosets.mem_iwahoriPowerSubgroupPi, NormFunctor.PermutationDoubleCosets.mem_iwahoriPowerSubgroupPi, Fin.forall_fin_add, ← forall_and]
  refine forall_congr' fun i => ?_
  exact (IntegralDuality.BlockReindexInvolution.blk_iff _ _).trans (and_congr (LeviEmbeddingLevelMembership.transport_mem_level_iff _ _ _ _) (LeviEmbeddingLevelMembership.conjDual_mem_level_iff _ _ _ _))
end Classicality
end
end
section

open Matrix NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open NormFunctor (GQ IwahoriPowerSubgroupPi)
open NormFunctor.MonomialFactorization (IwahoriPowerDiagonalSubgroup)
open scoped Classical

noncomputable section
namespace Classicality
namespace LeviEmbeddingConjugation
theorem perm_mem_parahoric {F : Type} [Field F] [NumberField F] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    NormFunctor.permutationElement₂ v σ ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup Valued.v (fun _ : Fin m => 0) := by
  rw [TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb']
  refine ⟨fun i j => ⟨?_, ?_⟩, fun i j h => absurd h (lt_irrefl _)⟩
  · show Valued.v ((σ⁻¹.permMatrix (TameTaylorWilesSystems.Fv v)) i j) ≤ 1
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    split_ifs <;> simp
  · show Valued.v ((σ.permMatrix (TameTaylorWilesSystems.Fv v)) i j) ≤ 1
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    split_ifs <;> simp
theorem conjDual_mem_parahoric {F F' Γ : Type} [Field F] [Field F'] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (v' : Valuation F' Γ)
    (c : F →+* F') (hc : ∀ x, v' (c x) = v x) (m : ℕ) (y : GL (Fin m) F) (hy : y ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup v (fun _ : Fin m => 0)) :
    IntegralDuality.PlaceTransportTheta.thH c m y ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup v' (fun _ : Fin m => 0) := by
  rw [TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb'] at hy ⊢
  refine ⟨fun a b => ⟨?_, ?_⟩, fun i j h => absurd h (lt_irrefl _)⟩
  · show v' (c (y⁻¹.val b.rev a.rev)) ≤ 1
    rw [hc]; exact (hy.1 _ _).2
  · show v' (c (y⁻¹⁻¹.val b.rev a.rev)) ≤ 1
    rw [hc, inv_inv]; exact (hy.1 _ _).1
theorem transport_mem_parahoric {L : Fld} [NumberField L] {u w : Pl L} (h : u = w) (m : ℕ) (x : GL (Fin m) (Fv L u))
    (hx : x ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup Valued.v (fun _ : Fin m => 0)) : IntegralDuality.PlaceTransportTheta.trP h m x ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup Valued.v (fun _ : Fin m => 0) := by
  subst h; exact hx
end LeviEmbeddingConjugation
theorem LeviEmbeddingConjugation.leviNormalizerMonoid_holds : LeviDoubleCosetStatements.LeviNormalizerMonoid := by
  intro _ L _ _ l q U Λ Λ₂ hd n M
  refine ⟨(Subgroup.pi Set.univ fun j => TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup Valued.v (fun _ : Fin Rank.r => 0)).toSubmonoid,
    fun x hx j _ => NormFunctor.PermutationDoubleCosets.valuationIwahori_le_blockParahoric_zero (NormFunctor.PermutationDoubleCosets.mem_iwahoriPowerSubgroupPi.1 hx j).1, fun σ j _ => LeviEmbeddingConjugation.perm_mem_parahoric _ _,
    fun x hx a => ⟨fun ha i => ?_, fun ha i => ?_⟩⟩
  · exact IntegralDuality.BlockUnipotentConjugation.conj_low (LeviEmbeddingConjugation.transport_mem_parahoric _ _ _ (hx (Fin.castAdd q i) trivial))
      (LeviEmbeddingConjugation.conjDual_mem_parahoric _ _ _ (fun x => MiddleDegreeVanishing.VH.LocalNormTransport.v_cL _ x) _ _ (hx (Fin.natAdd q i) trivial)) (ha i)
  · exact IntegralDuality.BlockUnipotentConjugation.conj_up (LeviEmbeddingConjugation.transport_mem_parahoric _ _ _ (hx (Fin.castAdd q i) trivial))
      (LeviEmbeddingConjugation.conjDual_mem_parahoric _ _ _ (fun x => MiddleDegreeVanishing.VH.LocalNormTransport.v_cL _ x) _ _ (hx (Fin.natAdd q i) trivial)) (ha i)
end Classicality
end
end
section

open Matrix NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open NormFunctor (GQ IwahoriPowerSubgroupPi)
open NormFunctor.MonomialFactorization (IwahoriPowerDiagonalSubgroup)
open IntegralDuality.PlaceTransportTheta (trP thH leviEmbedding)
open scoped Classical

noncomputable section
namespace Classicality
namespace LeviEmbeddingFactorization
theorem transport_symm_transport₂ {L : Fld} [NumberField L] {u w : Pl L} (h : u = w) (m : ℕ) (x : GL (Fin m) (Fv L u)) :
    trP h.symm m (trP h m x) = x := by
  subst h; rfl
theorem conjDual_conjDual {F F' : Type} [Field F] [Field F'] (c : F' →+* F) (c' : F →+* F') (hcc : ∀ x, c (c' x) = x) (m : ℕ)
    (y : GL (Fin m) F) : thH c m (thH c' m y) = y := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show c (c' (y⁻¹⁻¹.val a.rev.rev b.rev.rev)) = y.val a b
  rw [hcc, inv_inv, Fin.rev_rev, Fin.rev_rev]
end LeviEmbeddingFactorization
theorem LeviEmbeddingFactorization.iwahoriFactorization_holds : LeviDoubleCosetStatements.LeviIwahoriFactorization := by
  intro _ L _ _ l q U Λ Λ₂ hd n M k hk
  have hki := NormFunctor.PermutationDoubleCosets.mem_iwahoriPowerSubgroupPi.1 hk
  choose a ha x hx y hy b hb e using fun i => IntegralDuality.facDq _ _ Valued.v _ _ (k i) (hki i)
  let m : GQ (Λ₂.w n) Rank.r := Fin.addCases (motive := fun j => TameTaylorWilesSystems.Gv (Λ₂.w n j) Rank.r)
    (fun i => trP (hd.fst n i).fst Rank.r (x i)) (fun i => thH (UnitaryLift.cL (hd.snd n i).fst) Rank.r (y i))
  refine ⟨a, ha, m, ?_, b, hb, ?_⟩
  · rw [NormFunctor.PermutationDoubleCosets.mem_iwahoriPowerSubgroupPi, Fin.forall_fin_add]
    constructor
    · intro i
      simp only [m, Fin.addCases_left]
      exact (LeviEmbeddingLevelMembership.transport_mem_level_iff _ _ _ _).2 (hx i)
    · intro i
      simp only [m, Fin.addCases_right]
      exact (LeviEmbeddingLevelMembership.conjDual_mem_level_iff _ _ _ _).2 (hy i)
  · funext i
    show k i = a i * IntegralDuality.UnitaryBlockComponents.blk (trP (hd.fst n i).fst.symm Rank.r (m (Fin.castAdd q i)),
      thH (UnitaryLift.cL (IntegralDuality.PlaceTransportTheta.cPc hd n i)) Rank.r (m (Fin.natAdd q i))) * b i
    simp only [m, Fin.addCases_left, Fin.addCases_right, LeviEmbeddingFactorization.transport_symm_transport₂,
      LeviEmbeddingFactorization.conjDual_conjDual _ _ (fun x => UnitaryLift.cL_cL' _ _ x)]
    exact e i
end Classicality
end
end
