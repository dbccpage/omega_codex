import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GeneralLinearStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.DiagonalPermutation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
section

open ChangeOfWeight Filter
open AutomorphyLiftingStatement (Ql)
open scoped Classical

noncomputable section
namespace Classicality
namespace OccurrenceTransport
variable {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] {U : Ultrafilter ℕ}
theorem occurs_comp_ringEquiv {K : Type} [CommRing K] (T : ComplexTower₂ R) (T' : ComplexTower₂ R') (e : (∀ n, R n) ≃+* ∀ n, R' n)
    (h : ∀ j b, T.KillsCohomology₂ U j b ↔ T'.KillsCohomology₂ U j (e b)) (ζ : (∀ n, R n) →+* K) (ho : T.OccursInCohomology U (RingHom.ker ζ)) :
    T'.OccursInCohomology U (RingHom.ker (ζ.comp e.symm.toRingHom)) := by
  intro b hb
  have : ∀ j, T.KillsCohomology₂ U j (e.symm b) := fun j => (h j _).2 (by simpa using hb j)
  exact ho _ this
theorem occurs_of_kills_iff (T T' : ComplexTower₂ R) (h : ∀ j b, T.KillsCohomology₂ U j b ↔ T'.KillsCohomology₂ U j b) (z : Ideal (∀ n, R n)) (ho : T.OccursInCohomology U z) : T'.OccursInCohomology U z :=
  fun b hb => ho b fun j => (h j b).2 (hb j)
theorem nz_equiv {S : Type} [CommRing S] (z : Ideal S) {M M' : Type} [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M']
    (e : M ≃ₗ[S] M') (h : ¬ ZeroAt z M) : ¬ ZeroAt z M' := by
  intro h'
  apply h
  intro x
  obtain ⟨b, hb, hx⟩ := h' (e x)
  exact ⟨b, hb, e.injective (by rw [map_smul, hx, map_zero])⟩
section
variable {A Γ σ : Type} [CommRing A] [Group Γ] {𝒳 : PrimeToPFunctor A Γ U R} {𝒴 : PrimeToPFunctor A Γ U R'}
  (τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V) (τ' : ∀ n X, ((𝒴.F n).obj X).V →+ ((𝒳.F n).obj X).V)
theorem cor_zero (n : ℕ) : Cor τ τ' n 0 0 :=
  ⟨fun X v => by rw [zero_smul, zero_smul, map_zero], fun X v => by rw [zero_smul, zero_smul, map_zero]⟩
theorem cor_one (n : ℕ) : Cor τ τ' n 1 1 :=
  ⟨fun X v => by rw [one_smul, one_smul], fun X v => by rw [one_smul, one_smul]⟩
theorem polyRel_const (r : ∀ n, R n) (r' : ∀ n, R' n) (h : ∀ n, Cor τ τ' n (r n) (r' n)) :
    CoeffwiseRelated σ (Cor τ τ') (cR σ r) (cR σ r') := by
  intro n d
  show Cor τ τ' n (MvPolynomial.coeff d (MvPolynomial.C (r n))) (MvPolynomial.coeff d (MvPolynomial.C (r' n)))
  rw [CompatibilityTheory.MvPolynomial.coeff_C, CompatibilityTheory.MvPolynomial.coeff_C]
  split_ifs
  · exact h n
  · exact cor_zero τ τ' n
theorem relX (a : σ) : CoeffwiseRelated σ (Cor τ τ') (fun _ => (MvPolynomial.X a : MvPolynomial σ (R _))) (fun _ => MvPolynomial.X a) := by
  intro n d
  show Cor τ τ' n (MvPolynomial.coeff d (MvPolynomial.X a)) (MvPolynomial.coeff d (MvPolynomial.X a))
  rw [CompatibilityTheory.MvPolynomial.coeff_X', CompatibilityTheory.MvPolynomial.coeff_X']
  split_ifs
  · exact cor_one τ τ' n
  · exact cor_zero τ τ' n
end
theorem cor_mul {A Γ : Type} [CommRing A] [Group Γ] {𝒳 : PrimeToPFunctor A Γ U R} {𝒴 : PrimeToPFunctor A Γ U R'}
    (τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V) (τ' : ∀ n X, ((𝒴.F n).obj X).V →+ ((𝒳.F n).obj X).V) (n : ℕ)
    {a b : R n} {a' b' : R' n} (ha : Cor τ τ' n a a') (hb : Cor τ τ' n b b') : Cor τ τ' n (a * b) (a' * b') :=
  ⟨fun X v => by rw [mul_smul, ha.1, hb.1, mul_smul], fun X v => by rw [mul_smul, ha.2, hb.2, mul_smul]⟩
end OccurrenceTransport
end Classicality
end
end
section

open ChangeOfWeight NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa prodGL localComponentGL)
open NormFunctor (LvJ levelAwayFromPrime)
open scoped Classical

noncomputable section
namespace Classicality
namespace DiagonalFamilyEquivariance
theorem inv_inj (R W : Type) [CommRing R] [Group W] [MulSemiringAction W R] : Function.Injective (InvariantRing.val R W) :=
  Subtype.val_injective
theorem generalLinearAtP_of_le {L : Fld} [NumberField L] {m l : ℕ} {𝒢 σ : Type} [Group 𝒢] {jp : GLa L m →* 𝒢} {J J' : LvJ L m} {P : HeckeMonoidDatum (ArithmeticGroupCohomology.GLq L m) 𝒢 σ}
    (h : GeneralLinearAtP l jp J P) (hle : ∀ w, J' w ≤ J w) (hl : ∀ w ∈ UnitaryTraceFormula.ovP L l, J' w = J w) : GeneralLinearAtP l jp J' P := by
  refine ⟨h.sur, h.ker, h.iot, fun g => ?_⟩
  have hJ := h.lev g
  simp only [levelAwayFromPrime, prodGL, Subgroup.mem_iInf, Subgroup.mem_comap] at hJ ⊢
  constructor
  · intro hg
    refine ⟨fun w => ?_, (hJ.1 fun w => hle w (hg w)).2⟩
    split_ifs
    · exact Subgroup.mem_top _
    · exact hg w
  · rintro ⟨h1, h2⟩ w
    have hg := hJ.2 ⟨fun w' => ?_, h2⟩ w
    · by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
      · rw [hl w hw]; exact hg
      · have := h1 w; rwa [if_neg hw] at this
    · have := h1 w'
      split_ifs at this ⊢ with hw'
      · exact Subgroup.mem_top _
      · exact hle w' this
theorem character_uniformizer_diagonal_eq {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → IsDedekindDomain.HeightOneSpectrum (𝓞 F)} {𝒢 : Type} [Group 𝒢]
    {K : Subgroup 𝒢} (D : NormFunctor.HyperspecialFactorData w m 𝒢 K) {C : Type} [CommGroup C] (χ : 𝒢 →* C) (ϖ : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ) (i : Fin q) (a b : Fin m) :
    χ (D.j (NormFunctor.piQ ϖ i {a})) = χ (D.j (NormFunctor.piQ ϖ i {b})) := by
  have key : Pi.mulSingle i (NormFunctor.permutationElement₂ (w i) (Equiv.swap a b)) * NormFunctor.piQ ϖ i {a} =
      NormFunctor.piQ ϖ i {b} * Pi.mulSingle i (NormFunctor.permutationElement₂ (w i) (Equiv.swap a b)) := by
    simp only [NormFunctor.piQ]
    rw [← Pi.mulSingle_mul, ← Pi.mulSingle_mul, NormFunctor.DiagonalPermutationIdentities.prm_mul_diS]
    simp [Finset.map_singleton]
  have h2 := congrArg (fun g => χ (D.j g)) key
  simp only [map_mul] at h2
  exact mul_left_cancel (h2.trans (mul_comm _ _))
theorem eqv_diag {O : Type} [CommRing O] {q m : ℕ} (y : ℕ → Fin q → O) :
    Eqv (fun n (z : PlaceRankIndex q m) (a : Fin q) => if a = z.1 then (AddMonoidAlgebra.single (Pi.single z (-1)) (y n z.1) : LaurentRingAtQ O q m) else 0) := by
  intro n w z a
  have h1 : (w • z).1 = z.1 := rfl
  simp only [h1]
  split_ifs
  · rw [AddMonoidAlgebra.mapDomain_single]
    congr 1
    funext y'
    simp only [Pi.single_apply]
    have : (y' = w • z) ↔ (w⁻¹ • y' = z) := by
      constructor
      · rintro rfl; exact inv_smul_smul w z
      · rintro rfl; exact (smul_inv_smul w y').symm
    by_cases hy : y' = w • z
    · rw [if_pos hy, if_pos (this.1 hy)]
    · rw [if_neg hy, if_neg (fun h => hy (this.2 h))]
  · rw [AddMonoidAlgebra.mapDomain_zero]
theorem eqv_cStd (O : Type) [CommRing O] (q m : ℕ) : Eqv (cStd O q m) := by
  have : cStd O q m = fun n (z : PlaceRankIndex q m) (a : Fin q) =>
      if a = z.1 then (AddMonoidAlgebra.single (Pi.single z (-1)) ((fun _ _ => (1 : O)) n z.1) : LaurentRingAtQ O q m) else 0 := rfl
  rw [this]
  exact eqv_diag (O := O) (q := q) (m := m) fun _ _ => 1
end DiagonalFamilyEquivariance
end Classicality
end
end
section

open ChangeOfWeight NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa localComponentGL localToAdelicGL)
open scoped Classical

noncomputable section
namespace Classicality
namespace LocalComponentExt
variable {L : Fld} [NumberField L] {m : ℕ}
theorem cmp_loc (w : Pl L) (x : GL (Fin m) (Fv L w)) : localComponentGL w (localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)
theorem cmp_loc_ne {w w' : Pl L} (h : w' ≠ w) (x : GL (Fin m) (Fv L w)) : localComponentGL w' (localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))
theorem adelicGL_ext₂ (g g' : GLa L m) (h : ∀ w, localComponentGL w g = localComponentGL w g') : g = g' := by
  refine Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun u => ?_)
  have := congrArg (fun x : GL (Fin m) (Fv L u) => x.val a b) (h u)
  exact this
theorem j_single {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ m (GLa L m)} {J : NormFunctor.LvJ L m}
    {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool} (hd : GeneralLinearGlobalData 𝒬 J ix) (n : ℕ) (i : Fin q) (x : GL (Fin m) (Fv L (Λ.w n i))) :
    (𝒬.D n).j (Pi.mulSingle i x) = localToAdelicGL (Λ.w n i) x := by
  apply adelicGL_ext₂
  intro w
  by_cases hw : ∃ i', w = Λ.w n i'
  · obtain ⟨i', rfl⟩ := hw
    rw [← hd.proj, (𝒬.D n).pj]
    by_cases hi : i' = i
    · subst hi; rw [Pi.mulSingle_eq_same, cmp_loc]
    · rw [Pi.mulSingle_eq_of_ne hi, cmp_loc_ne (fun h => hi (hd.inj n h))]
  · push_neg at hw
    rw [hd.emb n _ w hw, cmp_loc_ne (hw i)]
end LocalComponentExt
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open scoped Classical

noncomputable section
namespace Classicality
namespace TwistedFamilyEquivariance
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] (J : Ideal A)
theorem val_alg (n : ℕ) (a : A) : InvariantRing.val _ _ (algebraMap A (𝒬.WeylInvariantLevelRing J n) a) = 𝒬.o J n a := rfl
theorem val_invariantsMap_X (n : ℕ) (i : 𝒬.I n) : InvariantRing.val _ _ (𝒬.tW J n (MvPolynomial.X i)) = 𝒬.op J n i := rfl
theorem val_s {O : Type} [CommRing O] [Algebra O A] {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {h : ℕ} {η : Fin h → A}
    {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} (Pk : CochainPackage 𝒬 J Γ Z η c) (n : ℕ) (a : A) : InvariantRing.val _ _ (Pk.𝒟.s n a) = 𝒬.o J n a := by
  rw [Pk.hD.hs, Pk.hE.s, Pk.hC.s]
theorem s_eq {O : Type} [CommRing O] [Algebra O A] {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {h : ℕ} {η : Fin h → A}
    {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} (Pk : CochainPackage 𝒬 J Γ Z η c) (n : ℕ) (a : A) : Pk.𝒟.s n a = algebraMap A (𝒬.WeylInvariantLevelRing J n) a :=
  DiagonalFamilyEquivariance.inv_inj _ _ ((val_s J Pk n a).trans (val_alg J n a).symm)
def cTw {O : Type} [CommRing O] (q m : ℕ) (x : ℕ → Fin q → Oˣ) : ℕ → PlaceRankIndex q m → Fin q → LaurentRingAtQ O q m := fun n z a =>
  (cStd O q m n z a).coeff.sum fun e y => AddMonoidAlgebra.single e (y * ((∏ w : PlaceRankIndex q m, (x n w.1)⁻¹ ^ e w : Oˣ) : O))
theorem cTw_eq {O : Type} [CommRing O] (q m : ℕ) (x : ℕ → Fin q → Oˣ) : cTw q m x = fun n (z : PlaceRankIndex q m) (a : Fin q) =>
    if a = z.1 then (AddMonoidAlgebra.single (Pi.single z (-1)) ((fun n i => ((x n i : Oˣ) : O)) n z.1) : LaurentRingAtQ O q m) else 0 := by
  funext n z a
  simp only [cTw, cStd]
  split_ifs with h
  · have hp : (∏ w : PlaceRankIndex q m, (x n w.1)⁻¹ ^ (Pi.single z (-1) : PlaceRankIndex q m → ℤ) w) = x n z.1 := by
      rw [Fintype.prod_eq_single z (fun w hw => by rw [Pi.single_eq_of_ne hw, zpow_zero])]
      rw [Pi.single_eq_same, zpow_neg, zpow_one, inv_inv]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index, zero_mul, AddMonoidAlgebra.single_zero, one_mul, hp]
  · simp
theorem eqv_cTw {O : Type} [CommRing O] (q m : ℕ) (x : ℕ → Fin q → Oˣ) : Eqv (cTw (O := O) q m x) := by
  rw [cTw_eq]
  exact DiagonalFamilyEquivariance.eqv_diag (O := O) (q := q) (m := m) fun n i => ((x n i : Oˣ) : O)
theorem esymm_const_mul {R : Type} [CommRing R] {k : ℕ} (c : R) (t : Fin k → R) (j : ℕ) :
    NormFunctor.elementarySymmetricValue (fun a => c * t a) j = c ^ j * NormFunctor.elementarySymmetricValue t j := by
  simp only [NormFunctor.elementarySymmetricValue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]
end TwistedFamilyEquivariance
end Classicality
end
end
section

open ChangeOfWeight NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open scoped Classical

noncomputable section
namespace Classicality
namespace DoubledPlacesFamily
theorem eqv_gen {O : Type} [CommRing O] {q m h : ℕ} (g : ℕ → Fin q → Fin h → O) :
    Eqv (fun n (z : PlaceRankIndex q m) (a : Fin h) => (AddMonoidAlgebra.single (Pi.single z (-1)) (g n z.1 a) : LaurentRingAtQ O q m)) := by
  intro n w z a
  have h1 : (w • z).1 = z.1 := rfl
  simp only [h1]
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1
  funext y'
  simp only [Pi.single_apply]
  have : (y' = w • z) ↔ (w⁻¹ • y' = z) := by
    constructor
    · rintro rfl; exact inv_smul_smul w z
    · rintro rfl; exact (smul_inv_smul w y').symm
  by_cases hy : y' = w • z
  · rw [if_pos hy, if_pos (this.1 hy)]
  · rw [if_neg hy, if_neg (fun h => hy (this.2 h))]
def c2 {O : Type} [CommRing O] (q m : ℕ) (x : ℕ → Fin q → Oˣ) : ℕ → PlaceRankIndex (q + q) m → Fin q → LaurentRingAtQ O (q + q) m := fun n z a =>
  AddMonoidAlgebra.single (Pi.single z (-1)) (Fin.addCases (motive := fun _ => O) (fun i => if a = i then ((x n i : Oˣ) : O) else 0) (fun _ => 0) z.1)
theorem eqv_c2 {O : Type} [CommRing O] (q m : ℕ) (x : ℕ → Fin q → Oˣ) : Eqv (c2 (O := O) q m x) :=
  eqv_gen (q := q + q) (m := m) fun n i a => Fin.addCases (motive := fun _ => O) (fun i => if a = i then ((x n i : Oˣ) : O) else 0) (fun _ => 0) i
theorem c2_spec {O : Type} [CommRing O] (q m : ℕ) (x : ℕ → Fin q → Oˣ) (n : ℕ) (i : Fin q) (b : Fin m) (a : Fin q) :
    c2 q m x n (Fin.castAdd q i, b) a = extendLaurent (TwistedFamilyEquivariance.cTw q m x n (i, b) a) ∧ c2 q m x n (Fin.natAdd q i, b) a = 0 := by
  rw [TwistedFamilyEquivariance.cTw_eq]
  refine ⟨?_, ?_⟩
  · simp only [c2, Fin.addCases_left]
    split_ifs with h
    · rw [extendLaurent, AddMonoidAlgebra.mapDomain_single]
      congr 1
      funext y
      obtain ⟨y1, y2⟩ := y
      induction y1 using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left, Pi.single_apply, Prod.mk.injEq]
        by_cases hj : j = i
        · subst hj; simp
        · have : Fin.castAdd q j ≠ Fin.castAdd q i := fun h => hj (Fin.castAdd_injective _ _ h)
          simp [hj, this]
      | right j =>
        simp only [Fin.addCases_right, Pi.single_apply, Prod.mk.injEq]
        split_ifs with h
        · exfalso; have := congrArg Fin.val h.1; simp at this; omega
        · rfl
    · rw [AddMonoidAlgebra.single_zero, extendLaurent, AddMonoidAlgebra.mapDomain_zero]
  · simp only [c2, Fin.addCases_right, AddMonoidAlgebra.single_zero]
section
variable {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
theorem dbl_w (hd : IsDbl Λ Λ₂) (n : ℕ) (i : Fin q) :
    Λ₂.w n (Fin.castAdd q i) = Λ.w n i ∧ Λ₂.w n (Fin.natAdd q i) = cP (Λ.w n i) := by
  obtain ⟨h1, -⟩ := hd.fst n i
  obtain ⟨h2, -⟩ := hd.snd n i
  exact ⟨h1.symm, h2.symm⟩
theorem dbl_inj (hd : IsDbl Λ Λ₂) (hinj : ∀ n, Function.Injective (Λ.w n)) (n : ℕ) : Function.Injective (Λ₂.w n) := by
  intro i j h
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => rw [(dbl_w hd n i).1, (dbl_w hd n j).1] at h; rw [hinj n h]
    | right j => rw [(dbl_w hd n i).1, (dbl_w hd n j).2] at h; exact absurd h.symm (hd.sep n j i)
  | right i =>
    induction j using Fin.addCases with
    | left j => rw [(dbl_w hd n i).2, (dbl_w hd n j).1] at h; exact absurd h (hd.sep n i j)
    | right j =>
      rw [(dbl_w hd n i).2, (dbl_w hd n j).2] at h
      have := congrArg cP h
      rw [UnitaryLift.conjPlace_conjPlace₆, UnitaryLift.conjPlace_conjPlace₆] at this
      rw [hinj n this]
theorem dbl_off (hd : IsDbl Λ Λ₂) (S' : Finset (Pl L)) (hoff : ∀ n i, Λ.w n i ∉ S') (hcnj : ∀ w ∈ S', cP w ≠ w ∧ cP w ∈ S')
    (n : ℕ) (i : Fin (q + q)) : Λ₂.w n i ∉ S' := by
  induction i using Fin.addCases with
  | left i => rw [(dbl_w hd n i).1]; exact hoff n i
  | right i =>
    rw [(dbl_w hd n i).2]
    intro h
    have := (hcnj _ h).2
    rw [UnitaryLift.conjPlace_conjPlace₆] at this
    exact hoff n i this
end
end DoubledPlacesFamily
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ZeroFamilyPoint
theorem eqv_cZero {O : Type} [CommRing O] {q m : ℕ} (η' : Fin q → O) : Eqv (T.cZero (m := m) η') := by
  have : T.cZero (m := m) η' = fun n (z : PlaceRankIndex (q + q) m) (a : Fin 1) =>
      (AddMonoidAlgebra.single (Pi.single z (-1)) ((fun _ (i : Fin (q + q)) (_ : Fin 1) =>
        Fin.addCases (motive := fun _ => O) (fun i => η' i) (fun _ => 0) i) n z.1 a) : LaurentRingAtQ O (q + q) m) := by
    funext n z a
    simp only [T.cZero, ← Pi.single_neg]
    induction z.1 using Fin.addCases with
    | left i => simp only [Fin.addCases_left]
    | right i => simp only [Fin.addCases_right, AddMonoidAlgebra.single_zero]
  rw [this]
  exact DoubledPlacesFamily.eqv_gen (O := O) (q := q + q) (m := m) (h := 1) fun _ i _ => Fin.addCases (motive := fun _ => O) (fun i => η' i) (fun _ => 0) i
section
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] (J : Ideal A)
theorem o_eq (n : ℕ) {a b : A} (h : a - b ∈ J ^ Λ.κ n) : 𝒬.o J n a = 𝒬.o J n b := by
  simp only [GlobalLevelData.o, RingHom.comp_apply, Ideal.Quotient.eq.mpr h]
theorem laurent_single_eq_mul_single_one {O : Type} [CommRing O] [Algebra O A] (n : ℕ) (e : PlaceRankIndex q m → ℤ) (c : O) :
    𝒬.laurentToHecke J n (AddMonoidAlgebra.single e c) = 𝒬.o J n (algebraMap O A c) * 𝒬.laurentToHecke J n (AddMonoidAlgebra.single e (1 : O)) := by
  simp [GlobalLevelData.laurentToHecke, AddMonoidAlgebra.liftNCRingHom, AddMonoidAlgebra.liftNC_single]
end
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} [IsDiscreteValuationRing (OE E)]
theorem P_eq (X : GLmLevelInput l E L Λ 𝒬) (Λ₂ : AuxiliaryLocalData L l (q + q) U) (hd : IsDbl Λ Λ₂) (𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r))
    (x : ℕ → Fin q → (OE E)ˣ) (θ₀ : Fin q → (OE E)ˣ) (hx : ∀ n i, X.ϖ ^ Λ.κ n ∣ (x n i : OE E) - θ₀ i) (η' : Fin q → OE E)
    (heta : ∀ i, X.ϖ * η' i = X.η i * θ₀ i) :
    𝒬₂.P X.I X.η (DoubledPlacesFamily.c2 q Rank.r x) = 𝒬₂.P X.I (fun _ : Fin 1 => X.ϖ) (T.cZero η') := by
  funext n z
  obtain ⟨z1, z2⟩ := z
  simp only [GlobalLevelData.P, Fin.sum_univ_one]
  induction z1 using Fin.addCases with
  | left i =>
    rw [Finset.sum_eq_single i]
    · simp only [DoubledPlacesFamily.c2, T.cZero, Fin.addCases_left, ← Pi.single_neg]
      rw [if_pos trivial]
      rw [laurent_single_eq_mul_single_one, laurent_single_eq_mul_single_one (c := η' i), ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      congr 1
      try simp only [Algebra.algebraMap_self, RingHom.id_apply]
      rw [heta]
      apply o_eq
      rw [hd.κ, Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← mul_sub]
      exact dvd_mul_of_dvd_right (hx n i) _
    · intro a _ ha
      simp only [DoubledPlacesFamily.c2, Fin.addCases_left, if_neg ha, AddMonoidAlgebra.single_zero, map_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  | right i =>
    simp only [DoubledPlacesFamily.c2, T.cZero, Fin.addCases_right, AddMonoidAlgebra.single_zero, map_zero, mul_zero, Finset.sum_const_zero]
end
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} [IsDiscreteValuationRing (OE E)]
theorem k5 (hSame : T.PackagesWithSameRelations) (X : GLmLevelInput l E L Λ 𝒬) (hr : 0 < Rank.r) (Λ₂ : AuxiliaryLocalData L l (q + q) U) (𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r))
    (x : ℕ → Fin q → (OE E)ˣ) (Pk₂ : CochainPackage 𝒬₂ X.I (GLq L Rank.r) (AdelicGLBiSet L Rank.r) X.η (DoubledPlacesFamily.c2 q Rank.r x)) (η' : Fin q → OE E)
    (Pk₅ : CochainPackage 𝒬₂ X.I (GLq L Rank.r) (AdelicGLBiSet L Rank.r) (fun _ : Fin 1 => X.ϖ) (T.cZero (m := Rank.r) η'))
    (hP : 𝒬₂.P X.I X.η (DoubledPlacesFamily.c2 q Rank.r x) = 𝒬₂.P X.I (fun _ : Fin 1 => X.ϖ) (T.cZero η'))
    (M : ProfiniteCoefficientModule (OE E) X.PG.Δ) (u : OE E) (ζ : (∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (𝒬₂.WeylInvariantLevelRing X.I n)) →+* Ql l)
    (ho : ((Pk₂.𝒟.cy (Y := GLLines L Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).cone (Pk₂.𝒟.th (.inl ()) u)).OccursInCohomology U (RingHom.ker ζ)) :
    ((Pk₅.𝒟.cy (Y := GLLines L Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).cone (Pk₅.𝒟.th (.inl ()) u)).OccursInCohomology U (RingHom.ker ζ) ∧
      ∀ o, Pk₅.𝒟.al (IxG X.Lc.V Rank.r) o = Pk₂.𝒟.al _ o := by
  have hal : ∀ o, Pk₅.𝒟.al (IxG X.Lc.V Rank.r) o = Pk₂.𝒟.al _ o := fun o => by
    funext n
    show MvPolynomial.C (Pk₅.𝒟.s n o) = MvPolynomial.C (Pk₂.𝒟.s n o)
    rw [TwistedFamilyEquivariance.s_eq, TwistedFamilyEquivariance.s_eq]
  have hth : Pk₅.𝒟.th (Sum.inl () : IxG X.Lc.V Rank.r) u = Pk₂.𝒟.th (Sum.inl ()) u := by
    simp only [PrimeToPFunctor.th, hal]
  refine ⟨?_, hal⟩
  rw [hth]
  exact OccurrenceTransport.occurs_of_kills_iff _ _ (fun j b => hSame (OE E) (OE E) (GLq L Rank.r) L (GLa L Rank.r) (AdelicGLBiSet L Rank.r) l (q + q) Rank.r q U Λ₂ 𝒬₂
    X.I X.η _ Pk₂ 1 _ _ Pk₅ hr hP _ _ (GLLines L Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M _ j b) _ ho
end
end ZeroFamilyPoint
end Classicality
end
end
section

open ChangeOfWeight NumberField
open scoped Classical

noncomputable section
namespace Classicality
namespace EsymmPermutationInvariance
theorem esymm_comp_perm {R : Type} [CommRing R] {m : ℕ} (t : Fin m → R) (e : Equiv.Perm (Fin m)) (k : ℕ) :
    NormFunctor.elementarySymmetricValue (fun a => t (e a)) k = NormFunctor.elementarySymmetricValue t k := by
  simp only [NormFunctor.elementarySymmetricValue]
  rw [← Finset.esymm_map_val, ← Finset.esymm_map_val]
  congr 1
  have : (Finset.univ : Finset (Fin m)).val.map (fun a => t (e a)) = ((Finset.univ : Finset (Fin m)).val.map e).map t := by
    rw [Multiset.map_map]; rfl
  rw [this]
  congr 1
  have h2 := Finset.map_univ_equiv e
  exact congrArg Finset.val h2
section
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A)
theorem esymm_mem_fixedPoints (n : ℕ) (i : Fin q) (k : ℕ) :
    NormFunctor.elementarySymmetricValue (fun a => (𝒬.t J n (i, a) : 𝒬.R J n)) k ∈ FixedPoints.subring (𝒬.R J n) (NormFunctor.WQ q m) := by
  intro σ
  have hs : ∀ x : 𝒬.R J n, σ • x = MulSemiringAction.toRingHom _ _ σ x := fun x => rfl
  rw [hs]
  simp only [NormFunctor.elementarySymmetricValue, map_sum, map_prod]
  rw [← NormFunctor.elementarySymmetricValue, ← NormFunctor.elementarySymmetricValue]
  have : ∀ a, MulSemiringAction.toRingHom _ (𝒬.R J n) σ (𝒬.t J n (i, a) : 𝒬.R J n) = (𝒬.t J n (i, σ i a) : 𝒬.R J n) := fun a => by
    rw [← hs]
    exact NormFunctor.DiamondLaurentRing.smul_t (NormFunctor.WQ q m) σ (i, a)
  simp only [this]
  exact esymm_comp_perm (fun a => (𝒬.t J n (i, a) : 𝒬.R J n)) (σ i) k
def ek (n : ℕ) (i : Fin q) (k : ℕ) : 𝒬.WeylInvariantLevelRing J n := ⟨_, esymm_mem_fixedPoints 𝒬 J n i k⟩
theorem isE_ek (n : ℕ) (i : Fin q) (k : ℕ) : 𝒬.IsElementarySymmetricInvariant J n i k (ek 𝒬 J n i k) := rfl
theorem eq_of_isEsymm (n : ℕ) (i : Fin q) (k : ℕ) (y : 𝒬.WeylInvariantLevelRing J n) (h : 𝒬.IsElementarySymmetricInvariant J n i k y) : y = ek 𝒬 J n i k :=
  DiagonalFamilyEquivariance.inv_inj _ _ h
end
section
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A) {O : Type} [CommRing O] [Algebra O A]
theorem laurent_single_single_eq_t (n : ℕ) (z : PlaceRankIndex q m) :
    𝒬.laurentToHecke J n (AddMonoidAlgebra.single (Pi.single z 1) (1 : O)) = (𝒬.t J n z : 𝒬.R J n) := by
  show AddMonoidAlgebra.liftNC _ _ (AddMonoidAlgebra.single _ _) = _
  rw [AddMonoidAlgebra.liftNC_single]
  have h1 : (((𝒬.o J n).comp (algebraMap O A) : O →+* 𝒬.R J n) : O →+ 𝒬.R J n) 1 = 1 := map_one ((𝒬.o J n).comp (algebraMap O A))
  rw [h1, one_mul]
  show ((∏ z' : PlaceRankIndex q m, 𝒬.t J n z' ^ (Multiplicative.toAdd (Multiplicative.ofAdd (Pi.single z (1 : ℤ) : PlaceRankIndex q m → ℤ))) z' : (𝒬.R J n)ˣ) : 𝒬.R J n) = _
  rw [toAdd_ofAdd]
  rw [Fintype.prod_eq_single z (fun w hw => by rw [Pi.single_eq_of_ne hw, zpow_zero])]
  simp
theorem laurent_esy_single (n : ℕ) (i : Fin q) (k : ℕ) :
    𝒬.laurentToHecke J n (NormFunctor.elementarySymmetricValue (fun a => (AddMonoidAlgebra.single (Pi.single (i, a) 1) (1 : O) : LaurentRingAtQ O q m)) k) =
      NormFunctor.elementarySymmetricValue (fun a => (𝒬.t J n (i, a) : 𝒬.R J n)) k := by
  simp only [NormFunctor.elementarySymmetricValue, map_sum, map_prod, laurent_single_single_eq_t]
end
def extendExponent (q m : ℕ) : (PlaceRankIndex q m → ℤ) →+ (PlaceRankIndex (q + q) m → ℤ) where
  toFun e y := Fin.addCases (motive := fun _ => ℤ) (fun i => e (i, y.2)) (fun _ => 0) y.1
  map_zero' := by
    funext y; obtain ⟨y1, y2⟩ := y
    induction y1 using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right, Pi.zero_apply]
  map_add' e e' := by
    funext y; obtain ⟨y1, y2⟩ := y
    induction y1 using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right, Pi.add_apply, add_zero]
theorem extendLaurent_eq_mapDomain {O : Type} [CommRing O] {q m : ℕ} (x : LaurentRingAtQ O q m) : extendLaurent x = AddMonoidAlgebra.mapDomainRingHom O (extendExponent q m) x := rfl
theorem extendExponent_single {q m : ℕ} (i : Fin q) (a : Fin m) : extendExponent q m (Pi.single (i, a) 1) = Pi.single (Fin.castAdd q i, a) 1 := by
  funext y
  obtain ⟨y1, y2⟩ := y
  show Fin.addCases (motive := fun _ => ℤ) (fun i' => (Pi.single (i, a) (1 : ℤ) : PlaceRankIndex q m → ℤ) (i', y2)) (fun _ => 0) y1 = _
  induction y1 using Fin.addCases with
  | left j =>
    simp only [Fin.addCases_left, Pi.single_apply, Prod.mk.injEq]
    by_cases hj : j = i
    · subst hj; simp
    · have : Fin.castAdd q j ≠ Fin.castAdd q i := fun h => hj (Fin.castAdd_injective _ _ h)
      simp [hj, this]
  | right j =>
    simp only [Fin.addCases_right, Pi.single_apply, Prod.mk.injEq]
    split_ifs with h
    · exfalso; have := congrArg Fin.val h.1; simp at this; omega
    · rfl
theorem extendLaurent_esymm {O : Type} [CommRing O] {q m : ℕ} (i : Fin q) (k : ℕ) :
    extendLaurent (NormFunctor.elementarySymmetricValue (fun a => (AddMonoidAlgebra.single (Pi.single (i, a) 1) (1 : O) : LaurentRingAtQ O q m)) k) =
      NormFunctor.elementarySymmetricValue (fun a => (AddMonoidAlgebra.single (Pi.single (Fin.castAdd q i, a) 1) (1 : O) : LaurentRingAtQ O (q + q) m)) k := by
  rw [extendLaurent_eq_mapDomain]
  simp only [NormFunctor.elementarySymmetricValue, map_sum, map_prod, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, extendExponent_single]
end EsymmPermutationInvariance
end Classicality
end
end
