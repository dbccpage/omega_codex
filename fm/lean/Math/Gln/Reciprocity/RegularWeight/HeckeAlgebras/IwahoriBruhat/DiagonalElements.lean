import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriBruhat.RepresentativeTransport
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.CharacterTwist
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriFaces.UnipotentConjugates
import Gln.Reciprocity.RegularWeight.Families.Classicality.ChangeOfCoefficients
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.GroupActions
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.ParabolicSubgroup
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriBruhat.UnipotentLeftInvariance
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.LevelMapAlgebra
section

open Matrix
open NormFunctor.MonomialFactorization (IwahoriPowerDiagonalSubgroup)
open IntegralDuality.UnitaryBlockComponents (eB blk blk_val thM)
open IntegralDuality.PlaceTransportTheta (trP thH)
open IntegralDuality.IntegralBlockUnipotent IntegralDuality.IntegralBlockMatrix
open scoped Classical

noncomputable section
namespace IntegralDuality.BlockDiagonalTransport
section gen
variable {F : Type} [Field F] {m : ℕ}

def sc (π : Fˣ) : GL (Fin m) F := du fun _ => π
theorem sc_comm (π : Fˣ) (x : GL (Fin m) F) : sc π * x = x * sc π := by
  ext1; ext i j; simp [sc, du, Units.val_mul, diagonal_mul, mul_diagonal, mul_comm]
theorem sc_mul (π π' : Fˣ) : (sc π : GL (Fin m) F) * sc π' = sc (π * π') := by
  ext1; simp [sc, du, diagonal_mul_diagonal]
theorem sc_one : (sc 1 : GL (Fin m) F) = 1 := by ext1; simp [sc, du]

theorem dgp_eq_blk (π : Fˣ) (k : ℕ) :
    (dgp π k : GL (Fin (2 * m)) F) = blk (dgp π (min k m), dgp π (k - min k m)) := by
  ext1
  rw [blk_val]
  ext x y
  obtain ⟨s, rfl⟩ := (eB m).surjective x
  obtain ⟨t, rfl⟩ := (eB m).surjective y
  rw [re_app]
  simp only [dgp, du, diagonal_apply, (eB m).injective.eq_iff]
  rcases s with s | s <;> rcases t with t | t <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, diagonal_apply,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, Matrix.zero_apply]
  · by_cases h : s = t
    · subst h; have := s.isLt; simp only [if_true, initialSegmentUnit, blockEquiv_inl_val]; split_ifs <;> first | rfl | (exfalso; omega)
    · simp [h]
  · by_cases h : s = t
    · subst h; have := s.isLt; simp only [if_true, initialSegmentUnit, blockEquiv_inr_val]; split_ifs <;> first | rfl | (exfalso; omega)
    · simp [h]

theorem theta_diagonalUnits {F' : Type} [Field F'] (c : F →+* F') (d : Fin m → Fˣ) :
    thH c m (du d) = du fun a => (Units.map c (d a.rev))⁻¹ := by
  ext1
  show thM c (du d) = _
  ext a b
  simp only [thM, Matrix.of_apply, du, Units.inv_mk, diagonal_apply, Fin.rev_inj]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]
theorem dgp_zero_eq_one (π : Fˣ) : (dgp π 0 : GL (Fin m) F) = 1 := by ext1; ext i j; simp [dgp, du, initialSegmentUnit, diagonal_apply, one_apply]
theorem dgp_top_eq_sc (π : Fˣ) : (dgp π m : GL (Fin m) F) = sc π := by
  ext1; ext i j; simp [dgp, du, initialSegmentUnit, sc, i.isLt]
end gen

section loc
variable {K : Type} [Field K] [NumberField K] {m M : ℕ}
theorem diagonalPowerOnSet_firstS_eq {v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)} (π : (TameTaylorWilesSystems.Fv v)ˣ) (a : ℕ) :
    TameTaylorWilesSystems.diagonalPowerOnSet π (TameTaylorWilesSystems.firstS m a) = (dgp π a : GL (Fin m) (TameTaylorWilesSystems.Fv v)) := by
  ext1; ext i j
  simp only [TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂, TameTaylorWilesSystems.firstS, dgp, du, initialSegmentUnit, diagonal_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : i = j
  · subst h; split_ifs <;> simp
  · simp [h]
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] {u w : AdelicSymplecticBasics.Pl L}
theorem placeTransport_mem_iff (h : u = w) (y : GL (Fin m) (AdelicSymplecticBasics.Fv L u)) : trP h m y ∈ IwahoriPowerDiagonalSubgroup Valued.v m M ↔ y ∈ IwahoriPowerDiagonalSubgroup Valued.v m M := by
  subst h; rfl
theorem trP_surjective (h : u = w) : Function.Surjective (trP h m) := by subst h; exact fun y => ⟨y, rfl⟩
theorem placeTransport_injective (h : u = w) : Function.Injective (trP h m) := by subst h; exact fun a b e => e
theorem trP_symm_diS (h : u = w) (π : (AdelicSymplecticBasics.Fv L u)ˣ) (S : Finset (Fin m)) :
    trP h.symm m (TameTaylorWilesSystems.diagonalPowerOnSet (v := w) (h ▸ π) S) = TameTaylorWilesSystems.diagonalPowerOnSet (v := u) π S := by
  subst h; rfl
theorem trP_symm_diS_of_eq_cast (h : u = w) (π : (AdelicSymplecticBasics.Fv L u)ˣ) (π' : (AdelicSymplecticBasics.Fv L w)ˣ) (e : π' = h ▸ π) (S : Finset (Fin m)) :
    trP h.symm m (TameTaylorWilesSystems.diagonalPowerOnSet (v := w) π' S) = TameTaylorWilesSystems.diagonalPowerOnSet (v := u) π S := by
  subst e; exact trP_symm_diS h π S
end loc
end IntegralDuality.BlockDiagonalTransport
end
end
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open NormFunctor (GQ IwahoriPowerSubgroupPi HyperspecialFactorData)
open Classicality (AuxiliaryLocalData IsDbl)
open NormFunctor.MonomialFactorization (IwahoriPowerDiagonalSubgroup)
open IntegralDuality.UnitaryBlockComponents (blk)
open IntegralDuality.PlaceTransportTheta (trP thH leviEmbedding cPc)
open IntegralDuality.CosetSystemFibreSum (IsDoubleCosetSystem)
open IntegralDuality.BlockDiagonalTransport
open scoped Classical

noncomputable section
namespace IntegralDuality.SinglePlaceLevel
section gen
variable {F : Type} [Field F] [NumberField F] {q m M : ℕ} {w : Fin q → IsDedekindDomain.HeightOneSpectrum (𝓞 F)}

theorem mem_lev {𝒢 : Type} [Group 𝒢] {K : Subgroup 𝒢} (D : HyperspecialFactorData w m 𝒢 K) {y : GQ w m} (hy : y ∈ IwahoriPowerSubgroupPi w m M) :
    D.j y ∈ D.lev (IwahoriPowerSubgroupPi w m M) :=
  Subgroup.mem_inf.2 ⟨D.jK y (NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ (NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroupPi_le_iwahoriPi M hy)), by
    show D.p (D.j y) ∈ IwahoriPowerSubgroupPi w m M; rw [D.pj]; exact hy⟩

theorem single_mem {i : Fin q} {x : TameTaylorWilesSystems.Gv (w i) m} (hx : x ∈ IwahoriPowerDiagonalSubgroup Valued.v m M) : Pi.mulSingle i x ∈ IwahoriPowerSubgroupPi w m M := by
  rw [NormFunctor.PermutationDoubleCosets.mem_iwahoriPowerSubgroupPi]; intro i'
  by_cases h : i' = i
  · subst h; simpa using hx
  · rw [Pi.mulSingle_eq_of_ne h]; exact (IwahoriPowerDiagonalSubgroup _ _ _).one_mem

theorem update_one_mem_iwahoriPowerSubgroupPi {y : GQ w m} (hy : y ∈ IwahoriPowerSubgroupPi w m M) (i : Fin q) : Function.update y i 1 ∈ IwahoriPowerSubgroupPi w m M := by
  rw [NormFunctor.PermutationDoubleCosets.mem_iwahoriPowerSubgroupPi] at hy ⊢; intro i'
  by_cases h : i' = i
  · subst h; simp only [Function.update_self]; exact (IwahoriPowerDiagonalSubgroup _ _ _).one_mem
  · rw [Function.update_of_ne h]; exact hy i'

theorem mul_single (y : GQ w m) (i : Fin q) (x : TameTaylorWilesSystems.Gv (w i) m) :
    y * Pi.mulSingle i x = Pi.mulSingle i (y i * x) * Function.update y i 1 := by
  funext i'
  by_cases h : i' = i
  · subst h; simp
  · simp [Pi.mulSingle_eq_of_ne h, Function.update_of_ne h]
end gen

theorem cosetSystem_singleton_of_central {G : Type} [Group G] {J : Subgroup G} {t : G} (ht : ∀ x, t * x = x * t) : IsDoubleCosetSystem J t {t} := by
  refine ⟨fun z hz => ⟨1, J.one_mem, 1, J.one_mem, by rw [Finset.mem_singleton.1 hz]; simp⟩, fun c hc => ⟨t, ⟨Finset.mem_singleton_self _, ?_⟩,
    fun y hy => Finset.mem_singleton.1 hy.1⟩⟩
  rw [← ht c, ← mul_assoc, inv_mul_cancel, one_mul]; exact hc

section loc
variable {L : Fld} [NumberField L] [IsCMField L] {m M : ℕ} {u w : Pl L}
theorem cLe_eq (h : cP u = w) : (Classicality.HalfSetOfPlaces.cLe h : Fv L u →+* Fv L w) = UnitaryLift.cL h :=
  RingHom.ext (Classicality.HalfSetOfPlaces.cLe_apply h)
theorem th_mem (h : cP u = w) (y : GL (Fin m) (Fv L u)) : thH (UnitaryLift.cL h) m y ∈ IwahoriPowerDiagonalSubgroup Valued.v m M ↔ y ∈ IwahoriPowerDiagonalSubgroup Valued.v m M := by
  rw [← cLe_eq h]
  exact IntegralDuality.thMem _ _ _ Valued.v Valued.v (Classicality.HalfSetOfPlaces.cLe h) (Classicality.HalfSetOfPlaces.v_cLe h) m M y _ rfl
theorem th_inj (h : cP u = w) : Function.Injective (thH (UnitaryLift.cL h) m) := fun a b e => by
  rw [← cLe_eq h] at e
  rw [← IntegralDuality.RepresentativeTransport.th_back' (Classicality.HalfSetOfPlaces.cLe h) a, ← IntegralDuality.RepresentativeTransport.th_back' (Classicality.HalfSetOfPlaces.cLe h) b, e]
theorem thH_surjective (h : cP u = w) : Function.Surjective (thH (UnitaryLift.cL h) m) := fun y => by
  rw [← cLe_eq h]
  refine ⟨thH ((Classicality.HalfSetOfPlaces.cLe h).symm : Fv L w →+* Fv L u) m y, ?_⟩
  have := IntegralDuality.RepresentativeTransport.th_back' (Classicality.HalfSetOfPlaces.cLe h).symm y
  rwa [RingEquiv.symm_symm] at this
end loc

section levl
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {Λ₂ : AuxiliaryLocalData L l (q + q) U}

theorem can {q : ℕ} (a b : Fin q) : Fin.castAdd q a ≠ Fin.natAdd q b := fun e => by
  have := congrArg Fin.val e; simp at this; omega

theorem leviEmbedding_mulSingle (hd : IsDbl Λ Λ₂) (n : ℕ) (i : Fin q) (x : TameTaylorWilesSystems.Gv (Λ₂.w n (Fin.castAdd q i)) Rank.r)
    (y : TameTaylorWilesSystems.Gv (Λ₂.w n (Fin.natAdd q i)) Rank.r) :
    leviEmbedding hd n (Pi.mulSingle (Fin.castAdd q i) x * Pi.mulSingle (Fin.natAdd q i) y) =
      Pi.mulSingle i (blk (trP (hd.fst n i).fst.symm Rank.r x, thH (UnitaryLift.cL (cPc hd n i)) Rank.r y)) := by
  funext i'
  by_cases h : i' = i
  · subst h
    simp [leviEmbedding, Pi.mulSingle_eq_of_ne (can i' i'),
      Pi.mulSingle_eq_of_ne (can i' i').symm]
  · have h1 : Fin.castAdd q i' ≠ Fin.castAdd q i := fun e => h (Fin.castAdd_injective _ _ e)
    have h2 : Fin.natAdd q i' ≠ Fin.natAdd q i := fun e => h (Fin.natAdd_injective _ _ e)
    have h3 : Fin.castAdd q i' ≠ Fin.natAdd q i := can _ _
    have h4 : Fin.natAdd q i' ≠ Fin.castAdd q i := (can _ _).symm
    simp [leviEmbedding, Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h1, Pi.mulSingle_eq_of_ne h2,
      Pi.mulSingle_eq_of_ne h3, Pi.mulSingle_eq_of_ne h4]
    exact map_one _

theorem leviEmbedding_mem_iwahoriPowerSubgroupPi (hd : IsDbl Λ Λ₂) (n : ℕ) {M : ℕ} {y : GQ (Λ₂.w n) Rank.r} (hy : y ∈ IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r M) :
    leviEmbedding hd n y ∈ IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) M := by
  rw [NormFunctor.PermutationDoubleCosets.mem_iwahoriPowerSubgroupPi] at hy ⊢
  intro i
  show blk (trP (hd.fst n i).fst.symm Rank.r (y (Fin.castAdd q i)), thH (UnitaryLift.cL (cPc hd n i)) Rank.r (y (Fin.natAdd q i))) ∈ _
  rw [IntegralDuality.blkMem]
  exact ⟨(placeTransport_mem_iff _ _).2 (hy _), (th_mem _ _).2 (hy _)⟩
end levl
end IntegralDuality.SinglePlaceLevel
end
end
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa siegel)
open NormFunctor (GQ IwahoriPowerSubgroupPi HyperspecialFactorData LvJ)
open Classicality (AuxiliaryLocalData GlobalLevelData IsDbl UnitaryGlobalData GeneralLinearGlobalData hU OpenSiegelOrbit)
open Classicality.SectionRestrictionMapDefs (siegelSectionPoint)
open IntegralDuality (UnipotentInSiegelParabolic ResidueFieldRepresentatives ValuationIsDiscrete ThetaDiagonalFormula)
open NormFunctor.MonomialFactorization (IwahoriPowerDiagonalSubgroup)
open IntegralDuality.UnitaryBlockComponents (blk Nup)
open IntegralDuality.PlaceTransportTheta (trP thH leviEmbedding cPc)
open Matrix
open IntegralDuality.IntegralBlockUnipotent IntegralDuality.CosetSystemFibreSum IntegralDuality.IntegralBlockMatrix IntegralDuality.CosetSystemSum IntegralDuality.LocalDoubleCosetSplitting IntegralDuality.BlockDiagonalTransport IntegralDuality.SinglePlaceLevel
open scoped Classical

noncomputable section
namespace IntegralDuality.BasePointAction
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {Λ₂ : AuxiliaryLocalData L l (q + q) U} {S : Finset (Pl L)} {Jl : LvJ L Rank.r} {Jt : AutomorphicCohomology.LocalLevelFamily L} {𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)}
  {𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)} {twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ} {ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool}

theorem zj (hSaJ : PlaceTransportTheta.SaJ) (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r) (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L))
    (isSiegelProjectionA : WeightedShifting.IsSiegelProjection prA) (hsA : ∀ g, prA (sA g) = g ∧ (UnitaryLift.mat (sA g).1).toBlocks₁₂ = 0) (hd : IsDbl Λ Λ₂)
    (hUU : UnitaryGlobalData 𝒬t twistedPlaceIndex) (hGL : GeneralLinearGlobalData 𝒬₂ Jl ix₂) (n : ℕ) (G : GLa L Rank.r) (y : GQ (Λ₂.w n) Rank.r) :
    siegelSectionPoint sA (hU l S Jt) (G * (𝒬₂.D n).j y) = ((𝒬t.D n).j (leviEmbedding hd n y))⁻¹ • siegelSectionPoint sA (hU l S Jt) G := by
  apply Subtype.ext
  show (sA (G * (𝒬₂.D n).j y)).1 = (sA G).1 * ((((𝒬t.D n).j (leviEmbedding hd n y))⁻¹ : hU l S Jt) : UUa L)⁻¹
  rw [map_mul, Subgroup.coe_mul, hSaJ L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ prA sA isSiegelProjectionA hsA hd hUU hGL n y,
    InvMemClass.coe_inv, inv_inv]

omit [Fact l.Prime] in
theorem comm_smul (H : Subgroup (UUa L)) (hh : H) (xx : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (z : OpenSiegelOrbit H) : hh • xx • z = xx • hh • z :=
  Subtype.ext (mul_assoc _ _ _)

omit [Fact l.Prime] in
theorem inv_smul_point_eq_conj_smul {H : Subgroup (UUa L)} (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (g : GLa L Rank.r) (x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L))
    (h : H) (hx : x.1 = (h : UUa L)) : h⁻¹ • siegelSectionPoint sA H g = (sA g * x * (sA g)⁻¹) • siegelSectionPoint sA H g := by
  apply Subtype.ext
  show (sA g).1 * ((h⁻¹ : H) : UUa L)⁻¹ = (sA g * x * (sA g)⁻¹).1 * (sA g).1
  rw [InvMemClass.coe_inv, inv_inv, ← hx]
  simp [mul_assoc]

set_option maxHeartbeats 800000 in
theorem core (hSaJ : PlaceTransportTheta.SaJ) (hNup : UnipotentInSiegelParabolic) (hRho : ResidueFieldRepresentatives) (hDisc : ValuationIsDiscrete) (hTh : ThetaDiagonalFormula)
    (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r) (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L))
    (isSiegelProjectionA : WeightedShifting.IsSiegelProjection prA) (hsA : ∀ g, prA (sA g) = g ∧ (UnitaryLift.mat (sA g).1).toBlocks₁₂ = 0) (hd : IsDbl Λ Λ₂)
    (hUU : UnitaryGlobalData 𝒬t twistedPlaceIndex) (hGL : GeneralLinearGlobalData 𝒬₂ Jl ix₂) :
    ∀ (n : ℕ) (i : Fin q) (k : ℕ) (V : Type) [AddCommGroup V] (f : OpenSiegelOrbit (hU l S Jt) → V) (Y : Multiset (hU l S Jt))
    (Yc YA YB : Multiset (GLa L Rank.r)), 1 ≤ k → k ≤ 2 * Rank.r → (∀ v : V, Ideal.absNorm (Λ.w n i).asIdeal • v = v) →
    (∀ x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), prA x = 1 → ∀ z, f (x • z) = f z) →
    (∀ h ∈ (𝒬t.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)), ∀ z, f (h • z) = f z) →
    (𝒬t.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)) (NormFunctor.piQ (Λ.π n) i (TameTaylorWilesSystems.firstS (2 * Rank.r) k)) Y →
    (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)) (NormFunctor.piQ (Λ₂.π n) (Fin.natAdd q i) (TameTaylorWilesSystems.firstS Rank.r Rank.r)) Yc →
    (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)) (NormFunctor.piQ (Λ₂.π n) (Fin.castAdd q i) (TameTaylorWilesSystems.firstS Rank.r (min k Rank.r))) YA →
    (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)) (NormFunctor.piQ (Λ₂.π n) (Fin.natAdd q i)
      (TameTaylorWilesSystems.firstS Rank.r (2 * Rank.r - max k Rank.r))) YB →
    ∀ g : GLa L Rank.r, (Yc.map fun h' => (Y.map fun h => f (h⁻¹ • siegelSectionPoint sA (hU l S Jt) (g * h'))).sum).sum =
      (YA.map fun h₁ => (YB.map fun h₂ => f (siegelSectionPoint sA (hU l S Jt) (g * h₁ * h₂))).sum).sum := by
  intro n i k V _ f Y Yc YA YB hk1 hk2 hq hleft hlev hY hYc hYA hYB g
  have zj' := zj (𝒬t := 𝒬t) (𝒬₂ := 𝒬₂) hSaJ prA sA isSiegelProjectionA hsA hd hUU hGL n
  have linv : ∀ y ∈ IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n), ∀ z, f (((𝒬t.D n).j y)⁻¹ • z) = f z := fun y hy z =>
    hlev _ (Subgroup.inv_mem _ (mem_lev _ hy)) z
  have jsm : ∀ a b (z : OpenSiegelOrbit (hU l S Jt)), ((𝒬t.D n).j (a * b))⁻¹ • z = ((𝒬t.D n).j b)⁻¹ • ((𝒬t.D n).j a)⁻¹ • z :=
    fun a b z => by rw [map_mul, _root_.mul_inv_rev, mul_smul]
  let Φ0 : OpenSiegelOrbit (hU l S Jt) → TameTaylorWilesSystems.Gv (Λ.w n i) (2 * Rank.r) → V := fun z x => f (((𝒬t.D n).j (Pi.mulSingle i x))⁻¹ • z)
  have Φ0r : ∀ z x, ∀ k ∈ IwahoriPowerDiagonalSubgroup Valued.v (2 * Rank.r) (l ^ n), Φ0 z (x * k) = Φ0 z x := fun z x k hk => by
    show f _ = f _
    rw [Pi.mulSingle_mul, jsm, linv _ (single_mem hk)]
  have Φ0L : ∀ z (L' : GQ (Λ.w n) (2 * Rank.r)), L' ∈ IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n) → ∀ x,
      Φ0 (((𝒬t.D n).j L')⁻¹ • z) x = Φ0 z (L' i * x) := fun z L' hL x => by
    show f _ = f _
    rw [← jsm, mul_single, jsm, linv _ (update_one_mem_iwahoriPowerSubgroupPi hL i)]
  have Φ0S : ∀ z A x, Φ0 (((𝒬t.D n).j (Pi.mulSingle i A))⁻¹ • z) x = Φ0 z (A * x) := fun z A x => by
    show f _ = f _
    rw [← jsm, ← Pi.mulSingle_mul]
  obtain ⟨Zi, hZi, hsY⟩ := doubleCoset_sum_eq_local_sum (𝒬t.D n) hY
  have sumY : ∀ z0 : OpenSiegelOrbit (hU l S Jt), (Y.map fun h => f (h⁻¹ • z0)).sum = ∑ x ∈ Zi, Φ0 z0 x := fun z0 =>
    hsY V (fun h => f (h⁻¹ • z0)) fun x k hk => by
      show f _ = f _
      rw [_root_.mul_inv_rev, mul_smul, linv _ hk]
  obtain ⟨hw, hπ2, -⟩ := hd.fst n i
  obtain ⟨hw2, hπc, -⟩ := hd.snd n i
  have thT : ∀ b ≤ Rank.r, sc (Λ.π n i) * thH (UnitaryLift.cL (cPc hd n i)) Rank.r
      (TameTaylorWilesSystems.diagonalPowerOnSet (Λ₂.π n (Fin.natAdd q i)) (TameTaylorWilesSystems.firstS Rank.r b)) = dgp (Λ.π n i) (Rank.r - b) := fun b hb =>
    hTh L (Λ.w n i) (Λ₂.w n (Fin.natAdd q i)) (cPc hd n i) hw2 (Λ.π n i) (Λ₂.π n (Fin.natAdd q i)) hπc Rank.r b hb
  have thc : thH (UnitaryLift.cL (cPc hd n i)) Rank.r (TameTaylorWilesSystems.diagonalPowerOnSet (Λ₂.π n (Fin.natAdd q i)) (TameTaylorWilesSystems.firstS Rank.r Rank.r)) =
      (sc (Λ.π n i))⁻¹ := eq_inv_of_mul_eq_one_right (by rw [thT _ le_rfl, Nat.sub_self, dgp_zero_eq_one])
  let Ψ : GLa L Rank.r → V := fun h' => (Y.map fun h => f (h⁻¹ • siegelSectionPoint sA (hU l S Jt) (g * h'))).sum
  have Ψr : ∀ h' : GLa L Rank.r, ∀ k ∈ IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n), Ψ (h' * (𝒬₂.D n).j k) = Ψ h' := fun h' k hk => by
    show (Y.map fun h => f (h⁻¹ • siegelSectionPoint sA (hU l S Jt) (g * (h' * (𝒬₂.D n).j k)))).sum =
      (Y.map fun h => f (h⁻¹ • siegelSectionPoint sA (hU l S Jt) (g * h'))).sum
    rw [sumY, sumY, ← mul_assoc, zj']
    simp_rw [Φ0L _ _ (leviEmbedding_mem_iwahoriPowerSubgroupPi hd n hk)]
    exact sum_left hZi ((NormFunctor.PermutationDoubleCosets.mem_iwahoriPowerSubgroupPi.1 (leviEmbedding_mem_iwahoriPowerSubgroupPi hd n hk)) i) (Φ0r _)
  obtain ⟨Zc, hZc, hsYc⟩ := doubleCoset_sum_eq_local_sum (𝒬₂.D n) hYc
  have descentField1 : ∀ x, TameTaylorWilesSystems.diagonalPowerOnSet (Λ₂.π n (Fin.natAdd q i)) (TameTaylorWilesSystems.firstS Rank.r Rank.r) * x =
      x * TameTaylorWilesSystems.diagonalPowerOnSet (Λ₂.π n (Fin.natAdd q i)) (TameTaylorWilesSystems.firstS Rank.r Rank.r) := fun x => by
    rw [diagonalPowerOnSet_firstS_eq, dgp_top_eq_sc, sc_comm]
  have lhs : (Yc.map fun h' => (Y.map fun h => f (h⁻¹ • siegelSectionPoint sA (hU l S Jt) (g * h'))).sum).sum =
      ∑ x ∈ Zi, Φ0 (siegelSectionPoint sA (hU l S Jt) g) (blk (1, (sc (Λ.π n i))⁻¹) * x) := by
    refine (hsYc V Ψ Ψr).trans ?_
    rw [isDoubleCosetSystem_sum_eq hZc (cosetSystem_singleton_of_central descentField1) (Φ := fun x => Ψ ((𝒬₂.D n).j (Pi.mulSingle (Fin.natAdd q i) x)))
      (fun x k hk => by rw [Pi.mulSingle_mul, map_mul, Ψr _ _ (single_mem hk)]), Finset.sum_singleton]
    show (Y.map fun h => f (h⁻¹ • siegelSectionPoint sA (hU l S Jt) (g * _))).sum = _
    rw [sumY, zj']
    have e : (Pi.mulSingle (Fin.natAdd q i) (TameTaylorWilesSystems.diagonalPowerOnSet (Λ₂.π n (Fin.natAdd q i)) (TameTaylorWilesSystems.firstS Rank.r Rank.r)) : GQ (Λ₂.w n) Rank.r) =
        (Pi.mulSingle (Fin.castAdd q i) 1 : GQ (Λ₂.w n) Rank.r) *
          Pi.mulSingle (Fin.natAdd q i) (TameTaylorWilesSystems.diagonalPowerOnSet (Λ₂.π n (Fin.natAdd q i)) (TameTaylorWilesSystems.firstS Rank.r Rank.r)) := by
      rw [Pi.mulSingle_one, one_mul]
    rw [e, leviEmbedding_mulSingle, map_one, thc]
    simp_rw [Φ0S]
  obtain ⟨ZB, hZB, hsYB⟩ := doubleCoset_sum_eq_local_sum (𝒬₂.D n) hYB
  obtain ⟨ZA, hZA, hsYA⟩ := doubleCoset_sum_eq_local_sum (𝒬₂.D n) hYA
  have rinv2 : ∀ G, ∀ k ∈ IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n), f (siegelSectionPoint sA (hU l S Jt) (G * (𝒬₂.D n).j k)) =
      f (siegelSectionPoint sA (hU l S Jt) G) := fun G k hk => by rw [zj', linv _ (leviEmbedding_mem_iwahoriPowerSubgroupPi hd n hk)]
  let Ξ : GLa L Rank.r → V := fun h₁ =>
    ∑ y ∈ ZB, f (siegelSectionPoint sA (hU l S Jt) (g * h₁ * (𝒬₂.D n).j (Pi.mulSingle (Fin.natAdd q i) y)))
  have inner : ∀ h₁, (YB.map fun h₂ => f (siegelSectionPoint sA (hU l S Jt) (g * h₁ * h₂))).sum = Ξ h₁ := fun h₁ =>
    hsYB V _ fun x k hk => by
      show f _ = f _
      rw [← mul_assoc, rinv2 _ _ hk]
  have Ξr : ∀ h₁, ∀ k ∈ IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n), Ξ (h₁ * (𝒬₂.D n).j k) = Ξ h₁ := fun h₁ k hk => by
    have e : ∀ y, g * (h₁ * (𝒬₂.D n).j k) * (𝒬₂.D n).j (Pi.mulSingle (Fin.natAdd q i) y) =
        g * h₁ * (𝒬₂.D n).j (Pi.mulSingle (Fin.natAdd q i) (k (Fin.natAdd q i) * y)) *
          (𝒬₂.D n).j (Function.update k (Fin.natAdd q i) 1) := fun y => by
      simp only [mul_assoc, ← map_mul, ← mul_single]
    show ∑ y ∈ ZB, _ = ∑ y ∈ ZB, _
    simp_rw [e, rinv2 _ _ (update_one_mem_iwahoriPowerSubgroupPi hk _)]
    exact sum_left (Φ := fun y => f (siegelSectionPoint sA (hU l S Jt) (g * h₁ * (𝒬₂.D n).j (Pi.mulSingle (Fin.natAdd q i) y))))
      hZB ((NormFunctor.PermutationDoubleCosets.mem_iwahoriPowerSubgroupPi.1 hk) _) fun y k' hk' => by
        show f _ = f _
        rw [Pi.mulSingle_mul, map_mul, ← mul_assoc, rinv2 _ _ (single_mem hk')]
  have rhs : (YA.map fun h₁ => (YB.map fun h₂ => f (siegelSectionPoint sA (hU l S Jt) (g * h₁ * h₂))).sum).sum =
      ∑ x ∈ ZA, ∑ y ∈ ZB, Φ0 (siegelSectionPoint sA (hU l S Jt) g)
        (blk (trP (hd.fst n i).fst.symm Rank.r x, thH (UnitaryLift.cL (cPc hd n i)) Rank.r y)) := by
    simp_rw [inner]
    refine (hsYA V Ξ Ξr).trans ?_
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [mul_assoc, ← map_mul, zj', leviEmbedding_mulSingle]
  obtain ⟨ρ, hρ1, hρ2, hρ3, hcard⟩ := hRho L (Λ.w n i)
  have hun : Valued.v ((Λ.π n i : TameTaylorWilesSystems.Fv (Λ.w n i))) = WithZero.exp (-1 : ℤ) := (Λ.tw n i).unif
  have hπ : Valued.v ((Λ.π n i : TameTaylorWilesSystems.Fv (Λ.w n i))) < 1 := by
    rw [hun, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hdisc : ∀ x : TameTaylorWilesSystems.Fv (Λ.w n i), Valued.v x < 1 → Valued.v x ≤ Valued.v ((Λ.π n i : TameTaylorWilesSystems.Fv (Λ.w n i))) :=
    fun x hx => by rw [hun]; exact hDisc L (Λ.w n i) x hx
  have ha : min k Rank.r ≤ Rank.r := min_le_right _ _
  have hab : min k Rank.r = Rank.r ∨ k - min k Rank.r = 0 := by
    rcases le_total k Rank.r with h | h
    · right; rw [min_eq_left h, Nat.sub_self]
    · left; exact min_eq_right h
  have hb' : Rank.r - (2 * Rank.r - max k Rank.r) = k - min k Rank.r ∧ 2 * Rank.r - max k Rank.r ≤ Rank.r := by
    rcases le_total k Rank.r with h | h
    · rw [max_eq_right h, min_eq_left h]; omega
    · rw [max_eq_left h, min_eq_right h]; omega
  have hZi' : IsDoubleCosetSystem (IwahoriPowerDiagonalSubgroup Valued.v (2 * Rank.r) (l ^ n)) (blk (dgp (Λ.π n i) (min k Rank.r), dgp (Λ.π n i) (k - min k Rank.r))) Zi := by
    have := hZi; rwa [diagonalPowerOnSet_firstS_eq, dgp_eq_blk] at this
  have hZA' : IsDoubleCosetSystem (IwahoriPowerDiagonalSubgroup Valued.v Rank.r (l ^ n)) (dgp (Λ.π n i) (min k Rank.r)) (ZA.image (trP (hd.fst n i).fst.symm Rank.r)) := by
    have := isDoubleCosetSystem_image (trP (hd.fst n i).fst.symm Rank.r) (trP_surjective _) (fun y => placeTransport_mem_iff (M := l ^ n) _ y) hZA
    have et : trP (hd.fst n i).fst.symm Rank.r (TameTaylorWilesSystems.diagonalPowerOnSet (Λ₂.π n (Fin.castAdd q i)) (TameTaylorWilesSystems.firstS Rank.r (min k Rank.r))) =
        TameTaylorWilesSystems.diagonalPowerOnSet (Λ.π n i) (TameTaylorWilesSystems.firstS Rank.r (min k Rank.r)) := trP_symm_diS_of_eq_cast hw (Λ.π n i) _ hπ2 _
    rw [et, diagonalPowerOnSet_firstS_eq] at this; convert this
  have hZB' : IsDoubleCosetSystem (IwahoriPowerDiagonalSubgroup Valued.v Rank.r (l ^ n)) (dgp (Λ.π n i) (k - min k Rank.r))
      ((ZB.image (thH (UnitaryLift.cL (cPc hd n i)) Rank.r)).image (sc (Λ.π n i) * ·)) := by
    have := isDoubleCosetSystem_central_mul (isDoubleCosetSystem_image (thH (UnitaryLift.cL (cPc hd n i)) Rank.r) (thH_surjective _) (fun y => th_mem (M := l ^ n) _ y) hZB)
      (s := sc (Λ.π n i)) (sc_comm _)
    rw [thT _ hb'.2, hb'.1] at this; convert this
  let Φ : TameTaylorWilesSystems.Gv (Λ.w n i) (2 * Rank.r) → V := fun x => Φ0 (siegelSectionPoint sA (hU l S Jt) g) (blk (1, (sc (Λ.π n i))⁻¹) * x)
  have hJ : ∀ x, ∀ k ∈ IwahoriPowerDiagonalSubgroup Valued.v (2 * Rank.r) (l ^ n), Φ (x * k) = Φ x := fun x k hk => by
    show Φ0 _ _ = Φ0 _ _; rw [← mul_assoc, Φ0r _ _ _ hk]
  have nupI : ∀ B : Matrix (Fin Rank.r) (Fin Rank.r) (TameTaylorWilesSystems.Fv (Λ.w n i)), (∀ i j, Valued.v (B i j) ≤ 1) → ∀ y,
      Φ0 (siegelSectionPoint sA (hU l S Jt) g) (reindexedUpperUnipotent B * y) = Φ0 (siegelSectionPoint sA (hU l S Jt) g) y := fun B hB y => by
    obtain ⟨x', hx'1, hx'2⟩ := hNup L l q U Λ S Jt 𝒬t twistedPlaceIndex prA isSiegelProjectionA hUU n i (reindexedUpperUnipotent B) (upperUnipotent_mem_of_integral _ hB)
    show f _ = f _
    rw [Pi.mulSingle_mul, jsm]
    rw [inv_smul_point_eq_conj_smul sA g x' _ hx'2, comm_smul, hleft _ (by rw [map_mul, map_mul, hx'1, map_inv, (hsA g).1]; group)]
  have hsc : ∀ a b, Valued.v (((sc (Λ.π n i) : GL (Fin Rank.r) (TameTaylorWilesSystems.Fv (Λ.w n i))).val) a b) ≤ 1 := fun a b => by
    simp only [sc, du, diagonal_apply]; split_ifs
    · exact hπ.le
    · simp
  have hUn : ∀ B : Matrix (Fin Rank.r) (Fin Rank.r) (TameTaylorWilesSystems.Fv (Λ.w n i)), (∀ i j, Valued.v (B i j) ≤ 1) → ∀ x,
      Φ (reindexedUpperUnipotent B * x) = Φ x := fun B hB x => by
    have e : blk (1, (sc (Λ.π n i))⁻¹) * reindexedUpperUnipotent B = reindexedUpperUnipotent (B * (sc (Λ.π n i)).val) * blk (1, (sc (Λ.π n i))⁻¹) := by
      have h := blockDiagonal_conj_upperUnipotent (1 : GL (Fin Rank.r) (TameTaylorWilesSystems.Fv (Λ.w n i))) (sc (Λ.π n i))⁻¹ (B * (sc (Λ.π n i)).val)
      rw [inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at h
      rw [← h]; group
    show Φ0 _ _ = Φ0 _ _
    rw [← mul_assoc, e, mul_assoc, nupI _ (int_mul hB hsc)]
  have hpow : ∀ e (v : V), (Ideal.absNorm (Λ.w n i).asIdeal ^ e) • v = v := fun e v => by
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ, mul_smul, hq, ih]
  have hL := IntegralDuality.LowerBlockConjugationBound.loc_main IntegralDuality.blkMem IntegralDuality.facDq IntegralDuality.nMem hπ hdisc hρ1 hρ2 hρ3 ha hab hZi' hZA' hZB' hJ hUn
  rw [lhs, rhs]
  show ∑ x ∈ Zi, Φ x = _
  rw [hL, hcard, hpow, Finset.sum_image (fun a _ b _ e => placeTransport_injective _ e)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_image (fun a _ b _ e => mul_left_cancel e), Finset.sum_image (fun a _ b _ e => th_inj _ e)]
  refine Finset.sum_congr rfl fun y _ => ?_
  show Φ0 _ _ = Φ0 _ _
  rw [IntegralDuality.CosetSystemFibreSum.blk_mul, one_mul, inv_mul_cancel_left]
end IntegralDuality.BasePointAction
end
end
section

open NumberField Matrix
open IntegralDuality.IntegralBlockMatrix (du dgp initialSegmentUnit)
open IntegralDuality.PlaceTransportTheta (thH)

noncomputable section
namespace IntegralDuality.DiagonalMatrixIdentities

theorem rho_main (L : CharactersWithLocalConditions.Fld) [NumberField L] (w : AdelicSymplecticBasics.Pl L) : ∃ ρ : Finset (TameTaylorWilesSystems.Fv w), (∀ y ∈ ρ, Valued.v y ≤ 1) ∧
    (∀ x : TameTaylorWilesSystems.Fv w, Valued.v x ≤ 1 → ∃ y ∈ ρ, Valued.v (x - y) < 1) ∧
    (∀ y ∈ ρ, ∀ y' ∈ ρ, Valued.v (y - y') < 1 → y = y') ∧ ρ.card = Ideal.absNorm w.asIdeal := by
  obtain ⟨ρ, h1, h2, -, -, hc⟩ := UnitaryCusps.LeviBlockHecke.exists_residue_representatives_with_zero w
  refine ⟨ρ, fun y hy => (ArithmeticGroupCohomology.HeightProductBounds.norm_le_one_iff w y).1 (h1 y hy), fun x hx => ?_, fun y hy y' hy' hl => ?_, hc⟩
  · obtain ⟨y, ⟨hy, hxy⟩, -⟩ := h2 x ((ArithmeticGroupCohomology.HeightProductBounds.norm_le_one_iff w x).2 hx)
    exact ⟨y, hy, (UnitarySimilitudeShimura.B1.norm_lt_one_iff (w := w) (x - y)).1 hxy⟩
  · obtain ⟨z, -, hz⟩ := h2 y (h1 y hy)
    have e1 := hz y ⟨hy, by simp⟩
    have e2 := hz y' ⟨hy', (UnitarySimilitudeShimura.B1.norm_lt_one_iff (w := w) (y - y')).2 hl⟩
    rw [e1, e2]

theorem disc_main (L : CharactersWithLocalConditions.Fld) [NumberField L] (w : AdelicSymplecticBasics.Pl L) (x : TameTaylorWilesSystems.Fv w) (hx : Valued.v x < 1) :
    Valued.v x ≤ WithZero.exp (-1 : ℤ) := by
  by_cases h0 : x = 0
  · simp [h0]
  have e : Valued.v x = WithZero.exp (WithZero.log (Valued.v x)) :=
    (WithZero.exp_log ((Valuation.ne_zero_iff _).2 h0)).symm
  rw [e] at hx ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
  rw [WithZero.exp_le_exp]
  omega

theorem diagonalUnits_mul {F : Type} [Field F] {m : ℕ} (d e : Fin m → Fˣ) : (du d : GL (Fin m) F) * du e = du (d * e) := by
  ext1; ext i j
  by_cases h : i = j
  · subst h; simp [du]
  · simp [du, h]

theorem th_main (L : CharactersWithLocalConditions.Fld) [NumberField L] [IsCMField L] (w u : AdelicSymplecticBasics.Pl L) (h : UnitaryLift.cP u = w)
    (h' : UnitaryLift.cP w = u) (π : (TameTaylorWilesSystems.Fv w)ˣ) (π' : (TameTaylorWilesSystems.Fv u)ˣ) (hπ : (π' : TameTaylorWilesSystems.Fv u) = UnitaryLift.cL h' (π : TameTaylorWilesSystems.Fv w))
    (r b : ℕ) (hb : b ≤ r) :
    (du fun _ => π) * thH (UnitaryLift.cL h) r (TameTaylorWilesSystems.diagonalPowerOnSet π' (TameTaylorWilesSystems.firstS r b)) = dgp π (r - b) := by
  have hc : Units.map (UnitaryLift.cL h : TameTaylorWilesSystems.Fv u →* TameTaylorWilesSystems.Fv w) π' = π := by
    ext1; simp only [Units.coe_map, MonoidHom.coe_coe, hπ]; exact UnitaryLift.cL_cL' h' h _
  rw [BlockDiagonalTransport.diagonalPowerOnSet_firstS_eq, dgp, BlockDiagonalTransport.theta_diagonalUnits, diagonalUnits_mul, dgp]
  congr 1
  funext i
  have hr := i.rev.isLt
  have hv : i.rev.val = r - 1 - i.val := by simp [Fin.val_rev]; omega
  simp only [Pi.mul_apply, initialSegmentUnit, hv]
  have := i.isLt
  by_cases hi : i.val < r - b
  · rw [if_neg (by omega), if_pos hi]; simp
  · rw [if_pos (by omega), if_neg hi, hc]; simp

end IntegralDuality.DiagonalMatrixIdentities
end
end
section

noncomputable section
namespace IntegralDuality

theorem ruRho : ResidueFieldRepresentatives := fun L _ w => DiagonalMatrixIdentities.rho_main L w

theorem ruDisc : ValuationIsDiscrete := fun L _ w x hx => DiagonalMatrixIdentities.disc_main L w x hx

theorem thetaDiagonalFormula_holds : ThetaDiagonalFormula := fun L _ _ w u h h' π π' hπ r b hb => DiagonalMatrixIdentities.th_main L w u h h' π π' hπ r b hb

end IntegralDuality

end
end
