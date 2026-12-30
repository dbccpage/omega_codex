import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.PatchedFunctorExistence
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalBase
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LatticeReductionWeights
import Gln.Functoriality.SmallRank.Algebra.Ultrapatching.Ultralimits
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SiegelParabolic.BlockCalculus
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.GroupActions
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.KernelMapStatements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.LevelChangedAtSplitPlaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SiegelParabolic.TaylorWilesData
section

open ChangeOfWeight Classicality Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NormFunctor.ConcreteFunctorBaseChange

theorem max_comap {A A' : Type} [CommRing A] [CommRing A'] [IsLocalRing A] [IsLocalRing A']
    [Finite (ResidueField A')] (f : A →+* A') : maximalIdeal A ≤ (maximalIdeal A').comap f := by
  intro x hx
  rw [Ideal.mem_comap]
  by_contra h
  let _ := Fintype.ofFinite (ResidueField A')
  have hne : residue A' (f x) ≠ 0 := by rwa [ne_eq, residue_eq_zero_iff]
  have hN := FiniteField.pow_card_sub_one_eq_one (residue A' (f x)) hne
  have hc : 1 < Fintype.card (ResidueField A') := Fintype.one_lt_card
  have hxN : x ^ (Fintype.card (ResidueField A') - 1) ∈ maximalIdeal A :=
    Ideal.pow_mem_of_mem _ hx _ (by omega)
  have h1 : IsUnit (1 - x ^ (Fintype.card (ResidueField A') - 1)) := by
    have := (mem_maximalIdeal _).1 hxN
    exact IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ this
  have h2 := h1.map f
  have h3 : residue A' (f (1 - x ^ (Fintype.card (ResidueField A') - 1))) = 0 := by
    rw [map_sub, map_one, map_pow, map_sub, map_one, map_pow, hN, sub_self]
  rw [residue_eq_zero_iff, mem_maximalIdeal] at h3
  exact h3 h2

theorem alg_max' {σ R : Type} [CommRing R] [IsLocalRing (MvPowerSeries σ R)] (o : R) (ho : ¬ IsUnit o) :
    algebraMap R (MvPowerSeries σ R) o ∈ maximalIdeal (MvPowerSeries σ R) := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  apply ho
  have := hu.map (MvPowerSeries.constantCoeff (σ := σ) (R := R))
  rwa [← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.constantCoeff_C] at this

section pk
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A)

theorem laurentMap_single₂ (O : Type) [CommRing O] [Algebra O A] (n : ℕ) (x : PlaceRankIndex q m → ℤ) :
    𝒬.laurentToHecke (O := O) J n (AddMonoidAlgebra.single x 1) =
      ((∏ z, 𝒬.t J n z ^ Multiplicative.toAdd (Multiplicative.ofAdd x) z : (𝒬.R J n)ˣ) : 𝒬.R J n) := by
  simp [GlobalLevelData.laurentToHecke, AddMonoidAlgebra.liftNCRingHom, AddMonoidAlgebra.liftNC_single]

theorem P_cStd (O O' : Type) [CommRing O] [CommRing O'] [Algebra O A] [Algebra O' A] (η : Fin q → A) :
    𝒬.P J η (cStd O q m) = 𝒬.P J η (cStd O' q m) := by
  funext n z
  unfold GlobalLevelData.P cStd
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · rw [laurentMap_single₂, laurentMap_single₂]
  · simp

theorem clsE_congr {Γ : Type} [Group Γ] {𝒞 ℰ : PrimeToPFunctor A Γ U (𝒬.R J)} {M : ℕ → ℕ}
    (P₁ P₂ : ∀ n, PlaceRankIndex q m → 𝒬.R J n) (h₁ : IsElim 𝒞 ℰ M (𝒬.δ J) P₁) (h₂ : IsElim 𝒞 ℰ M (𝒬.δ J) P₂) (hP : P₁ = P₂) :
    eliminationClass h₁ = eliminationClass h₂ := by
  subst hP; rfl

theorem recast {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {O O' : Type} [CommRing O] [CommRing O'] [Algebra O A]
    [Algebra O' A] {h : ℕ} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c' : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O' q m}
    (Pk : CochainPackage 𝒬 J Γ Z η c) (hP : 𝒬.P J η c = 𝒬.P J η c') : Nonempty (CochainPackage 𝒬 J Γ Z η c') := by
  have hE : IsElim Pk.𝒞 Pk.ℰ (l ^ ·) (𝒬.δ J) (𝒬.P J η c') := hP ▸ Pk.hE
  refine ⟨⟨Pk.𝒞, Pk.e, Pk.hC, Pk.ℰ, hE, Pk.𝒟, Pk.s, Pk.i, Pk.hD, ?_, Pk.g, Pk.g_inj, ?_⟩⟩
  · rw [← clsE_congr 𝒬 J _ _ Pk.hE hE hP]; exact Pk.weylOperator₃
  · rw [← clsE_congr 𝒬 J _ _ Pk.hE hE hP]; exact Pk.g_val

theorem cochainPackage_val_s₂ {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {O : Type} [CommRing O] [Algebra O A] {h : ℕ}
    {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} (Pk : CochainPackage 𝒬 J Γ Z η c) (n : ℕ) (a : A) :
    InvariantRing.val _ _ (Pk.𝒟.s n a) = 𝒬.o J n a := by
  rw [Pk.hD.hs, Pk.hE.s, Pk.hC.s]

theorem bc_s {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {O O₂ : Type} [CommRing O] [Algebra O A] {h h₂ : ℕ}
    {A' : Type} [CommRing A'] [CommRing O₂] [Algebra O₂ A'] {J' : Ideal A'}
    {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} (Pk : CochainPackage 𝒬 J Γ Z η c)
    {η' : Fin h₂ → A'} {c' : ℕ → PlaceRankIndex q m → Fin h₂ → LaurentRingAtQ O₂ q m} (Pk' : CochainPackage 𝒬 J' Γ Z η' c') (f : A →+* A')
    (ρ : ∀ n, 𝒬.WeylInvariantLevelRing J n →+* 𝒬.WeylInvariantLevelRing J' n) (hb : 𝒬.IsCoeffBaseChange J J' f ρ) (n : ℕ) (a : A) :
    ρ n (Pk.𝒟.s n a) = Pk'.𝒟.s n (f a) := by
  obtain ⟨ρ', h1, h2, -, -⟩ := hb n
  apply (FixedPoints.subring (𝒬.R J' n) (NormFunctor.WQ q m)).subtype_injective
  show InvariantRing.val _ _ (ρ n (Pk.𝒟.s n a)) = InvariantRing.val _ _ (Pk'.𝒟.s n (f a))
  rw [h1, cochainPackage_val_s₂, cochainPackage_val_s₂, h2]
end pk

section tr
variable {A A' Δ Δ' Tp Tp' : Type} [CommRing A] [CommRing A'] [Monoid Δ] [Monoid Δ'] [One Tp] [One Tp'] {U : Ultrafilter ℕ}
  {𝔇 : PatchedFunctor A Δ Tp U} {𝔇' : PatchedFunctor A' Δ' Tp' U} {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)]
  (φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n) (φ' : ∀ n, MvPolynomial Tp' (R' n) ≃+* 𝔇'.H n)
  (ρ : ∀ n, R n →+* R' n) (c : Tp ≃ Tp')

def heckeRingMapAtLevel (n : ℕ) : 𝔇.H n →+* 𝔇'.H n :=
  (φ' n).toRingHom.comp ((MvPolynomial.rename c).toRingHom.comp ((MvPolynomial.map (ρ n)).comp (φ n).symm.toRingHom))

def piMap : (∀ n, 𝔇.H n) →+* (∀ n, 𝔇'.H n) := RingHom.pi fun n => (heckeRingMapAtLevel φ φ' ρ c n).comp (Pi.evalRingHom _ n)

theorem piMap_apply_polynomial (b : ∀ n, MvPolynomial Tp (R n)) : piMap φ φ' ρ c (fun n => φ n (b n)) =
    fun n => φ' n (MvPolynomial.rename c (MvPolynomial.map (ρ n) (b n))) := by
  funext n
  show heckeRingMapAtLevel φ φ' ρ c n (φ n (b n)) = _
  simp [heckeRingMapAtLevel]

theorem piMap_C (r : ∀ n, R n) : piMap φ φ' ρ c (fun n => φ n (MvPolynomial.C (r n))) =
    fun n => φ' n (MvPolynomial.C (ρ n (r n))) := by
  funext n
  show heckeRingMapAtLevel φ φ' ρ c n (φ n (MvPolynomial.C (r n))) = _
  simp [heckeRingMapAtLevel]

theorem piMap_X (t : Tp) : piMap φ φ' ρ c (fun n => φ n (MvPolynomial.X t)) = fun n => φ' n (MvPolynomial.X (c t)) := by
  funext n
  show heckeRingMapAtLevel φ φ' ρ c n (φ n (MvPolynomial.X t)) = _
  simp [heckeRingMapAtLevel]

def trMap (p : ℕ) : 𝔇.Tr p →+* 𝔇'.Tr p :=
  IsLocalization.Away.lift (S := 𝔇.Tr p) ((p : ℕ) : ∀ n, 𝔇.H n) (g := (algebraMap _ (𝔇'.Tr p)).comp (piMap φ φ' ρ c))
    (by rw [RingHom.comp_apply, map_natCast]; exact IsLocalization.Away.algebraMap_isUnit _)

theorem trMap_algebraMap (p : ℕ) (x : ∀ n, 𝔇.H n) :
    trMap φ φ' ρ c p (algebraMap _ (𝔇.Tr p) x) = algebraMap _ (𝔇'.Tr p) (piMap φ φ' ρ c x) := by
  unfold trMap
  rw [IsLocalization.Away.lift, IsLocalization.lift_eq]
  rfl
theorem trMap_C (p : ℕ) (r : ∀ n, R n) :
    trMap φ φ' ρ c p (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) fun n => φ n (MvPolynomial.C (r n))) =
      algebraMap (∀ n, 𝔇'.H n) (𝔇'.Tr p) fun n => φ' n (MvPolynomial.C (ρ n (r n))) := by
  rw [trMap_algebraMap, piMap_C]

theorem trMap_X (p : ℕ) (t : Tp) :
    trMap φ φ' ρ c p (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) fun n => φ n (MvPolynomial.X t)) =
      algebraMap (∀ n, 𝔇'.H n) (𝔇'.Tr p) fun n => φ' n (MvPolynomial.X (c t)) := by
  rw [trMap_algebraMap, piMap_X]

theorem trMap_algebraMap_polynomial (p : ℕ) (b : ∀ n, MvPolynomial Tp (R n)) :
    trMap φ φ' ρ c p (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) fun n => φ n (b n)) =
      algebraMap (∀ n, 𝔇'.H n) (𝔇'.Tr p) fun n => φ' n (MvPolynomial.rename c (MvPolynomial.map (ρ n) (b n))) := by
  rw [trMap_algebraMap, piMap_apply_polynomial]
end tr
section pkex
theorem eqv_std (O : Type) [CommRing O] (q m : ℕ) : Eqv (cStd O q m) := by
  intro n w z a
  unfold cStd
  have h1 : (w • z).1 = z.1 := rfl
  rw [h1]
  split_ifs
  · rw [AddMonoidAlgebra.mapDomain_single]
    congr 1
    funext y
    simp only [Pi.single_apply, inv_smul_eq_iff]
  · simp
theorem tame_G {L : Fld} [NumberField L] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} (𝒬 : GlobalLevelData Λ m (ArithmeticGroupCohomology.GLa L m)) :
    𝒬.Tame (AdelicGLBiSet L m) := by
  intro n z k hk x hx e
  have h1 : (𝒬.D n).j k = x := inv_injective (mul_left_cancel (a := (show ArithmeticGroupCohomology.GLa L m from z)) e)
  have hp : (𝒬.D n).p x = 1 := Subgroup.mem_bot.1 hx.2
  have : k = 1 := by rw [← (𝒬.D n).pj k, h1, hp]
  subst this
  refine ⟨1, Nat.coprime_one_left _, fun i a b => ?_⟩
  simp
theorem comm_G (L : Fld) [NumberField L] (m : ℕ) : SMulCommClass (ArithmeticGroupCohomology.GLq L m) (ArithmeticGroupCohomology.GLa L m) (AdelicGLBiSet L m) :=
  ⟨fun γ h z => (mul_assoc (ArithmeticGroupCohomology.rationalToAdelicGL₅ L m γ) (show ArithmeticGroupCohomology.GLa L m from z) h⁻¹).symm⟩
theorem nonempty_cochainPackage_of_hasPackages {L : Fld} [NumberField L] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} (𝒬 : GlobalLevelData Λ m (ArithmeticGroupCohomology.GLa L m))
    (O A : Type) [CommRing O] [CommRing A] [Algebra O A] (J : Ideal A) (η : Fin q → A) (hP : HasPackages Λ O J η) (hm : 0 < m) :
    Nonempty (CochainPackage 𝒬 J (ArithmeticGroupCohomology.GLq L m) (AdelicGLBiSet L m) η (Classicality.cStd O q m)) := by
  have := comm_G L m
  exact hP.2 m (ArithmeticGroupCohomology.GLa L m) (ArithmeticGroupCohomology.GLq L m) (AdelicGLBiSet L m) 𝒬 _ hm (tame_G 𝒬) (eqv_std O q m)
end pkex
end NormFunctor.ConcreteFunctorBaseChange
end
end
section

open ChangeOfWeight Classicality Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NormFunctor.LocalDatumCoefficientChange

section bc
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l}

theorem coefficientIntegers_mono (h : E ≤ E') : OE E ≤ OE E' := fun x hx => ⟨h hx.1, hx.2⟩

theorem not_unit (h : E ≤ E') (y : OE E) (y' : OE E') (hy : (y' : Ql l) = y) (hn : ¬ IsUnit y) : ¬ IsUnit y' := by
  rintro ⟨u, hu⟩
  apply hn
  have hu1 : (y' : Ql l) * ((u⁻¹ : (OE E')ˣ) : OE E') = 1 := by
    rw [← hu]; exact congrArg Subtype.val u.mul_inv
  have hz : (((u⁻¹ : (OE E')ˣ) : OE E') : Ql l) = (y : Ql l)⁻¹ := by
    rw [hy] at hu1; exact (eq_inv_of_mul_eq_one_right hu1)
  have hyne : (y : Ql l) ≠ 0 := by
    intro h0; rw [hy, h0, zero_mul] at hu1; exact zero_ne_one hu1
  have hmem : (y : Ql l)⁻¹ ∈ OE E := by
    refine ⟨?_, ?_⟩
    · exact E.inv_mem y.2.1
    · rw [← hz]; exact (((u⁻¹ : (OE E')ˣ) : OE E')).2.2
  have hmul : y * ⟨_, hmem⟩ = 1 := Subtype.ext (by
    show (y : Ql l) * (y : Ql l)⁻¹ = 1
    exact mul_inv_cancel₀ hyne)
  exact IsUnit.of_mul_eq_one _ hmul

abbrev localDatumBaseChange (LA : LocalDataAtPrime l (OE E) E) (h : E ≤ E') : LocalDataAtPrime l (OE E') E' where
  V := LA.V
  K := LA.K
  Ov := LA.Ov
  ϖ := LA.ϖ
  mem := LA.mem
  fac := LA.fac
  d := LA.d
  bs := LA.bs
  int := LA.int
  Emb := LA.Emb
  pl := LA.pl
  τ e := (IntermediateField.inclusion h).comp (LA.τ e)
  τint e x hx := by
    obtain ⟨y, hy⟩ := LA.τint e x hx
    refine ⟨⟨y.1, coefficientIntegers_mono h y.2⟩, Subtype.ext ?_⟩
    have := congrArg Subtype.val hy
    exact this
  τϖ e y hy := by
    obtain ⟨y₀, hy₀⟩ := LA.τint e _ (LA.mem (LA.pl e)).1
    refine not_unit h y₀ y ?_ (LA.τϖ e y₀ hy₀)
    have h1 := congrArg Subtype.val hy
    have h2 := congrArg Subtype.val hy₀
    exact h1.trans h2.symm
  nrm v x := by
    have := congrArg (IntermediateField.inclusion h) (LA.nrm v x)
    rw [map_prod] at this
    refine Eq.trans ?_ this
    exact (IntermediateField.inclusion h).commutes _ |>.symm

end bc

theorem dict_embedding_uniformizer_eq {p : ℕ} [Fact p.Prime] {O F : Type} [CommRing O] [Field F] [Algebra O F] [Algebra ℚ_[p] F] {O' : Subring F}
    {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O F} (D : PhiModuleTheory.D.LocalDataDictionary O' LB LC) (e : LB.Emb) :
    ((LB.τ e LB.ϖp : O') : F) = LC.τ (D.em e) (LC.ϖ (LC.pl (D.em e)) : LC.K (LC.pl (D.em e))) := by
  rw [D.τ_eq]
  congr 1
  exact D.op_ϖ _


section mat
variable {m : ℕ} {R R' : Type} [CommRing R] [CommRing R'] (ψ : R ≃+* R') {ϖ : R} {ϖ' : R'} (hψ : ψ ϖ = ϖ')

def iwahoriMatrixSet (m : ℕ) (ϖ : R) : Set (Matrix (Fin m) (Fin m) R) := {g | IsUnit g.det ∧ ∀ i j : Fin m, j < i → g i j ∈ Ideal.span {ϖ}}
def dominantDiagonalMatrixSet (m : ℕ) (ϖ : R) : Set (Matrix (Fin m) (Fin m) R) := {g | ∃ (d : Fin m → R) (k : ℕ),
  (∀ i j : Fin m, i ≤ j → d j ∣ d i) ∧ (∀ i, d i ∣ ϖ ^ k) ∧ g = Matrix.diagonal d}

include hψ in
theorem mapMatrix_mem_iwahoriMatrixSet (g : Matrix (Fin m) (Fin m) R) (hg : g ∈ iwahoriMatrixSet m ϖ) : RingEquiv.mapMatrix ψ g ∈ iwahoriMatrixSet m ϖ' := by
  obtain ⟨h1, h2⟩ := hg
  refine ⟨?_, fun i j hij => ?_⟩
  · have h := h1.map (ψ : R →+* R')
    rw [RingHom.map_det] at h
    exact h
  · have := h2 i j hij
    rw [Ideal.mem_span_singleton] at this ⊢
    show ϖ' ∣ ψ (g i j)
    rw [← hψ]; exact map_dvd ψ this

include hψ in
theorem mapMatrix_mem_dominantDiagonalSet (g : Matrix (Fin m) (Fin m) R) (hg : g ∈ dominantDiagonalMatrixSet m ϖ) : RingEquiv.mapMatrix ψ g ∈ dominantDiagonalMatrixSet m ϖ' := by
  obtain ⟨d, k, h1, h2, rfl⟩ := hg
  refine ⟨fun i => ψ (d i), k, fun i j hij => map_dvd ψ (h1 i j hij), fun i => ?_, ?_⟩
  · rw [← hψ, ← map_pow]; exact map_dvd ψ (h2 i)
  · show (Matrix.diagonal d).map ψ = _
    exact Matrix.diagonal_map (map_zero ψ)

include hψ in
theorem mapMatrix_mem_closure_iwahori_dominant (g : Matrix (Fin m) (Fin m) R) (hg : g ∈ Submonoid.closure (iwahoriMatrixSet m ϖ ∪ dominantDiagonalMatrixSet m ϖ)) :
    RingEquiv.mapMatrix ψ g ∈ Submonoid.closure (iwahoriMatrixSet m ϖ' ∪ dominantDiagonalMatrixSet m ϖ') := by
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    refine Submonoid.subset_closure ?_
    rcases hx with hx | hx
    · exact Or.inl (mapMatrix_mem_iwahoriMatrixSet ψ hψ x hx)
    · exact Or.inr (mapMatrix_mem_dominantDiagonalSet ψ hψ x hx)
  | one => rw [map_one]; exact one_mem _
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

include hψ in
theorem symm_ϖ : ψ.symm ϖ' = ϖ := by rw [← hψ, RingEquiv.symm_apply_apply]
end mat

section dc
variable {O₁ O₂ : Type} [CommRing O₁] [CommRing O₂] (LB : LocalDataAtP O₁) {Op' Emb' : Type} [CommRing Op'] [Fintype Emb']
  [DecidableEq Emb'] (ϖp' : Op') (τ' : Emb' → Op' →+* O₂) (ψ : LB.Op ≃+* Op') (hψ : ψ LB.ϖp = ϖp')

abbrev TransportedLocalBase : LocalDataAtP O₂ := ⟨LB.m, Op', ϖp', Emb', τ'⟩

def heckeMonoidEquiv : LB.IwahoriTorusMonoid ≃* (TransportedLocalBase LB ϖp' τ').IwahoriTorusMonoid where
  toFun δ := ⟨RingEquiv.mapMatrix ψ δ.1, mapMatrix_mem_closure_iwahori_dominant ψ hψ δ.1 δ.2⟩
  invFun δ := ⟨RingEquiv.mapMatrix ψ.symm δ.1, mapMatrix_mem_closure_iwahori_dominant ψ.symm (symm_ϖ ψ hψ) δ.1 δ.2⟩
  left_inv δ := Subtype.ext (by ext i j; simp)
  right_inv δ := Subtype.ext (by ext i j; simp)
  map_mul' δ δ' := Subtype.ext (map_mul _ _ _)

theorem heckeMonoidEquiv_apply_entry (δ : LB.IwahoriTorusMonoid) (i j : Fin LB.m) :
    ((heckeMonoidEquiv LB ϖp' τ' ψ hψ δ : (TransportedLocalBase LB ϖp' τ').IwahoriTorusMonoid) : (TransportedLocalBase LB ϖp' τ').IntegralMatrix₂) i j = ψ ((δ : LB.IntegralMatrix₂) i j) := rfl

theorem doubleCosetRel_heckeMonoidEquiv (δ δ' : LB.IwahoriTorusMonoid) (h : LB.DcR δ δ') :
    (TransportedLocalBase LB ϖp' τ').DcR (heckeMonoidEquiv LB ϖp' τ' ψ hψ δ) (heckeMonoidEquiv LB ϖp' τ' ψ hψ δ') := by
  obtain ⟨k, hk, k', hk', e⟩ := h
  refine ⟨_, mapMatrix_mem_iwahoriMatrixSet ψ hψ k hk, _, mapMatrix_mem_iwahoriMatrixSet ψ hψ k' hk', ?_⟩
  show RingEquiv.mapMatrix ψ δ'.1 = _
  rw [e, map_mul, map_mul]
  rfl

theorem doubleCosetRel_heckeMonoidEquiv_symm (δ δ' : (TransportedLocalBase LB ϖp' τ').IwahoriTorusMonoid) (h : (TransportedLocalBase LB ϖp' τ').DcR δ δ') :
    LB.DcR ((heckeMonoidEquiv LB ϖp' τ' ψ hψ).symm δ) ((heckeMonoidEquiv LB ϖp' τ' ψ hψ).symm δ') := by
  obtain ⟨k, hk, k', hk', e⟩ := h
  refine ⟨_, mapMatrix_mem_iwahoriMatrixSet ψ.symm (symm_ϖ ψ hψ) k hk, _, mapMatrix_mem_iwahoriMatrixSet ψ.symm (symm_ϖ ψ hψ) k' hk', ?_⟩
  show RingEquiv.mapMatrix ψ.symm δ'.1 = _
  rw [e, map_mul, map_mul]
  rfl

def doubleCosetEquiv : LB.IwahoriDoubleCoset₃ ≃ (TransportedLocalBase LB ϖp' τ').IwahoriDoubleCoset₃ where
  toFun := Quot.map (heckeMonoidEquiv LB ϖp' τ' ψ hψ) (doubleCosetRel_heckeMonoidEquiv LB ϖp' τ' ψ hψ)
  invFun := Quot.map (heckeMonoidEquiv LB ϖp' τ' ψ hψ).symm (doubleCosetRel_heckeMonoidEquiv_symm LB ϖp' τ' ψ hψ)
  left_inv := by
    rintro ⟨δ⟩
    exact congrArg (Quot.mk _) ((heckeMonoidEquiv LB ϖp' τ' ψ hψ).symm_apply_apply δ)
  right_inv := by
    rintro ⟨δ⟩
    exact congrArg (Quot.mk _) ((heckeMonoidEquiv LB ϖp' τ' ψ hψ).apply_symm_apply δ)

theorem doubleCosetEquiv_cls (δ : LB.IwahoriTorusMonoid) : doubleCosetEquiv LB ϖp' τ' ψ hψ (LB.cls δ) = (TransportedLocalBase LB ϖp' τ').cls (heckeMonoidEquiv LB ϖp' τ' ψ hψ δ) := rfl

theorem doubleCosetEquiv_t0c : (TransportedLocalBase LB ϖp' τ').t0c = doubleCosetEquiv LB ϖp' τ' ψ hψ LB.t0c := by
  show Quot.mk _ _ = Quot.mk _ _
  congr 1
  apply Subtype.ext
  show Matrix.diagonal _ = (Matrix.diagonal fun i : Fin LB.m => LB.ϖp ^ (LB.m - 1 - (i : ℕ))).map ψ
  rw [Matrix.diagonal_map (map_zero ψ)]
  simp [map_pow, hψ]
end dc

section ps
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {O₁ : Subring E} {O₂ : Subring E'} {LB : LocalDataAtP O₁} {LB' : LocalDataAtP O₂}
  {LA : LocalDataAtPrime l (OE E) E} {h : E ≤ E'} (D : PhiModuleTheory.D.LocalDataDictionary O₁ LB LA) (D' : PhiModuleTheory.D.LocalDataDictionary O₂ LB' (localDatumBaseChange LA h))

def psiOp : LB.Op ≃+* LB'.Op := D.op.trans D'.op.symm

theorem psi_ϖ : psiOp D D' LB.ϖp = LB'.ϖp := by
  show D'.op.symm (D.op LB.ϖp) = LB'.ϖp
  rw [RingEquiv.symm_apply_eq]
  funext v
  apply Subtype.ext
  rw [D.op_ϖ]
  exact (D'.op_ϖ v).symm

theorem psi_op (x : LB.Op) (v : LA.V) :
    ((D'.op (psiOp D D' x) v : LA.Ov v) : LA.K v) = ((D.op x v : LA.Ov v) : LA.K v) := by
  show ((D'.op (D'.op.symm (D.op x)) v : LA.Ov v) : LA.K v) = _
  rw [RingEquiv.apply_symm_apply]
end ps

section ph
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {O₁ : Subring E} {O₂ : Subring E'} {LB : LocalDataAtP O₁} {Op' Emb' : Type}
  [CommRing Op'] [Fintype Emb'] [DecidableEq Emb'] {ϖp' : Op'} {τ' : Emb' → Op' →+* O₂}
  {LA : LocalDataAtPrime l (OE E) E} {h : E ≤ E'} (D : PhiModuleTheory.D.LocalDataDictionary O₁ LB LA) (D' : PhiModuleTheory.D.LocalDataDictionary O₂ (TransportedLocalBase LB ϖp' τ') (localDatumBaseChange LA h))
  (hψ : psiOp D D' LB.ϖp = ϖp')

theorem phi_heckeMonoidEquiv (δ : LB.IwahoriTorusMonoid) :
    ((D'.φ (heckeMonoidEquiv LB ϖp' τ' (psiOp D D') hψ δ) : (localDatumBaseChange LA h).G LB.m) : LA.G LB.m) = (D.φ δ : LA.G LB.m) := by
  funext v
  apply Units.ext
  ext i j
  refine (D'.φ_eq _ v i j).trans ?_
  refine Eq.trans ?_ (D.φ_eq δ v i j).symm
  exact psi_op D D' _ v
end ph

end NormFunctor.LocalDatumCoefficientChange
end
end
section

open ChangeOfWeight Classicality Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor.C

theorem cmpExM (h1 : ReciprocityAssembly.A.ConcretePatchedFunctorExists) (h2 : Classicality.T.BaseCh) (h3 : ChangeOfWeight.T.LocBEx) : ReciprocityAssembly.A.CmpEx := by
  intro _ l _ E E' L _ _ q U _ _ Λ 𝒬 ix J S hA _ _ O₁ _ LB 𝔇 W ϖ ϖ' f hfd hEE hok hok' hσ hr hg hd hJ hHP hf hη
  have _ : FiniteDimensional ℚ_[l] E' := hfd
  have _ : Finite (ResidueField (OE E')) := TameTaylorWilesSystems.Fr.fin_res E'
  have _ : Finite (ResidueField (PS E' 0)) := Ultrapatching.finite_residue_ps
  have hloc : maximalIdeal (PS E hA) ≤ (maximalIdeal (PS E' 0)).comap f := NormFunctor.ConcreteFunctorBaseChange.max_comap f
  have hσ' : ∀ (σ : L →+* Ql l) x, σ x ∈ E' := fun σ x => hEE (hσ σ x)
  have hϖ' : algebraMap (OE E') (PS E' 0) ϖ' ∈ maximalIdeal (PS E' 0) := NormFunctor.ConcreteFunctorBaseChange.alg_max' ϖ' hok'.irr.not_isUnit
  have hPk' := hHP (PS E' 0) (maximalIdeal (PS E' 0)) (fun a => f (W.η a)) hη hϖ'
  obtain ⟨Pk₀⟩ := NormFunctor.ConcreteFunctorBaseChange.nonempty_cochainPackage_of_hasPackages 𝒬 (OE E') (PS E' 0) _ _ hPk' hr
  obtain ⟨PkZ⟩ := NormFunctor.ConcreteFunctorBaseChange.recast 𝒬 _ W.Pk (NormFunctor.ConcreteFunctorBaseChange.P_cStd 𝒬 _ (OE E) ℤ W.η)
  obtain ⟨PkZ'⟩ := NormFunctor.ConcreteFunctorBaseChange.recast 𝒬 _ Pk₀ (NormFunctor.ConcreteFunctorBaseChange.P_cStd 𝒬 _ (OE E') ℤ (fun a => f (W.η a)))
  have hcomm : ∀ r : ℤ, f (algebraMap ℤ (PS E hA) r) = algebraMap ℤ (PS E' 0) r := fun r => by
    rw [eq_intCast (algebraMap ℤ (PS E hA)) r, eq_intCast (algebraMap ℤ (PS E' 0)) r]
    exact map_intCast f r
  let fZ : PS E hA →ₐ[ℤ] PS E' 0 := AlgHom.mk f hcomm
  obtain ⟨ρ, hbc, -⟩ := h2 ℤ (PS E hA) (GLq L Rank.r) L (GLa L Rank.r) (AdelicGLBiSet L Rank.r) l q Rank.r q U Λ 𝒬
    (maximalIdeal (PS E hA)) W.η (cStd ℤ q Rank.r) PkZ (PS E' 0) (maximalIdeal (PS E' 0)) fZ PkZ' hloc
  obtain ⟨O₂', hO₂, LB', D', hm, hLok, -, -⟩ := h3 l (OE E') E' ϖ' (NormFunctor.LocalDatumCoefficientChange.localDatumBaseChange W.LA hEE) LB.m hok'
  rcases LB' with ⟨m', Op', ϖp', Emb', τ'⟩
  subst hm
  have hloc' : IsLocA (NormFunctor.LocalDatumCoefficientChange.localDatumBaseChange W.LA hEE) W.pa W.κa := ⟨W.loc.inj, W.loc.mem, W.loc.spl, W.loc.int, W.loc.cj⟩
  obtain ⟨𝔇', W', hLA, hpa, hκa, hD', hη', -, -, -⟩ := h1 l E' L q U Λ 𝒬 ix J S 𝒬 (fun n i => i) ix 0 ϖ'
    (NormFunctor.LocalDatumCoefficientChange.localDatumBaseChange W.LA hEE) W.pa W.κa O₂' _ D' (fun a => f (W.η a)) hfd hok' hσ' hr hg hd hd hHP hJ hloc' W.rk hLok hη
    rfl HEq.rfl (fun n => Function.injective_id) (fun n i => rfl)
  rcases W' with ⟨LAw, paw, κaw, localCondition₂, rkw, Dw, jw, hjw, Pw, atgw, kkw, ew, hew, torw, tclw, ηw, Pkw, φw, εw, patw, clsw⟩
  obtain rfl : LAw = NormFunctor.LocalDatumCoefficientChange.localDatumBaseChange W.LA hEE := hLA
  obtain rfl : paw = W.pa := eq_of_heq hpa
  obtain rfl : κaw = W.κa := eq_of_heq hκa
  obtain rfl : D' = Dw := (eq_of_heq hD').symm
  obtain rfl : ηw = fun a => f (W.η a) := hη'
  have hψ : NormFunctor.LocalDatumCoefficientChange.psiOp W.D D' LB.ϖp = ϖp' := NormFunctor.LocalDatumCoefficientChange.psi_ϖ W.D D'
  refine ⟨O₂', hO₂, _, 𝔇', ⟨NormFunctor.LocalDatumCoefficientChange.localDatumBaseChange W.LA hEE, W.pa, W.κa, localCondition₂, rkw, D', jw, hjw, Pw, atgw, kkw, ew, hew, torw, tclw,
    fun a => f (W.η a), Pkw, φw, εw, patw, clsw⟩,
    ⟨⟨Equiv.refl _, rfl, W.D.em.trans D'.em.symm, ρ, NormFunctor.LocalDatumCoefficientChange.doubleCosetEquiv LB ϖp' τ' (NormFunctor.LocalDatumCoefficientChange.psiOp W.D D') hψ,
      NormFunctor.ConcreteFunctorBaseChange.trMap W.φ φw ρ (NormFunctor.LocalDatumCoefficientChange.doubleCosetEquiv LB ϖp' τ' (NormFunctor.LocalDatumCoefficientChange.psiOp W.D D') hψ) l⟩, ?_⟩, fun s hs => hLok s hs⟩
  refine {
    pa := fun v => rfl
    d := fun v => rfl
    pl := ?_
    τ := ?_
    τp := ?_
    ϖ := fun v => HEq.rfl
    bc := hbc
    tor := ?_
    η := fun a => rfl
    t0 := NormFunctor.LocalDatumCoefficientChange.doubleCosetEquiv_t0c LB ϖp' τ' (NormFunctor.LocalDatumCoefficientChange.psiOp W.D D') hψ
    alg := ?_
    ut := ?_
    hk := ?_
    all := ?_ }
  · intro e
    show W.LA.pl (D'.em (D'.em.symm (W.D.em e))) = W.LA.pl (W.D.em e)
    rw [Equiv.apply_symm_apply]
  · intro e x
    exact congrArg (fun e₀ => ((W.LA.τ e₀ ((W.κa (W.LA.pl e₀)).symm
      (algebraMap L (Fv L (W.pa (W.LA.pl e₀))) x)) : E) : Ql l)) (D'.em.apply_symm_apply (W.D.em e))
  · intro e
    have h1 := congrArg (fun y : E' => (y : Ql l)) (NormFunctor.LocalDatumCoefficientChange.dict_embedding_uniformizer_eq D' (D'.em.symm (W.D.em e)))
    have h2 := congrArg (fun y : E => (y : Ql l)) (NormFunctor.LocalDatumCoefficientChange.dict_embedding_uniformizer_eq W.D e)
    refine h1.trans (Eq.trans ?_ h2.symm)
    exact congrArg (fun e₀ => ((W.LA.τ e₀ (W.LA.ϖ (W.LA.pl e₀) : W.LA.K (W.LA.pl e₀)) : E) : Ql l))
      (D'.em.apply_symm_apply (W.D.em e))
  · intro δ a hδ
    refine ⟨NormFunctor.LocalDatumCoefficientChange.heckeMonoidEquiv LB ϖp' τ' (NormFunctor.LocalDatumCoefficientChange.psiOp W.D D') hψ δ, a, rfl, (NormFunctor.LocalDatumCoefficientChange.phi_heckeMonoidEquiv W.D D' hψ δ).trans hδ,
      fun v i i' hii => ?_⟩
    obtain rfl : i = i' := Fin.ext hii
    rfl
  · intro a
    have e1 : (fun n => 𝔇.s n a) = fun n => W.φ n (MvPolynomial.C (W.Pk.𝒟.s n a)) := funext fun n => W.pat.s n a
    have e2 : (fun n => 𝔇'.s n (f a)) = fun n => φw n (MvPolynomial.C (Pkw.𝒟.s n (f a))) :=
      funext fun n => patw.s n (f a)
    have e3 : (fun n => φw n (MvPolynomial.C (ρ n (W.Pk.𝒟.s n a)))) = fun n => φw n (MvPolynomial.C (Pkw.𝒟.s n (f a))) :=
      funext fun n => congrArg (fun y => φw n (MvPolynomial.C y)) (NormFunctor.ConcreteFunctorBaseChange.bc_s 𝒬 (maximalIdeal (PS E hA)) W.Pk Pkw f ρ hbc n a)
    show NormFunctor.ConcreteFunctorBaseChange.trMap W.φ φw ρ (NormFunctor.LocalDatumCoefficientChange.doubleCosetEquiv LB ϖp' τ' (NormFunctor.LocalDatumCoefficientChange.psiOp W.D D') hψ) l (algebraMap _ _ (fun n => 𝔇.s n a)) =
      algebraMap _ _ (fun n => 𝔇'.s n (f a))
    exact (congrArg (NormFunctor.ConcreteFunctorBaseChange.trMap W.φ φw ρ (NormFunctor.LocalDatumCoefficientChange.doubleCosetEquiv LB ϖp' τ' (NormFunctor.LocalDatumCoefficientChange.psiOp W.D D') hψ) l) (congrArg (algebraMap _ _) e1)).trans
      ((NormFunctor.ConcreteFunctorBaseChange.trMap_C W.φ φw ρ (NormFunctor.LocalDatumCoefficientChange.doubleCosetEquiv LB ϖp' τ' (NormFunctor.LocalDatumCoefficientChange.psiOp W.D D') hψ) l _).trans (congrArg (algebraMap _ _) (e3.trans e2.symm)))
  · intro t
    have e1 : (fun n => 𝔇.ut n t) = fun n => W.φ n (MvPolynomial.X t) := funext fun n => W.pat.ut n t
    have e2 : (fun n => 𝔇'.ut n ((NormFunctor.LocalDatumCoefficientChange.doubleCosetEquiv LB ϖp' τ' (NormFunctor.LocalDatumCoefficientChange.psiOp W.D D') hψ) t)) = fun n => φw n (MvPolynomial.X ((NormFunctor.LocalDatumCoefficientChange.doubleCosetEquiv LB ϖp' τ' (NormFunctor.LocalDatumCoefficientChange.psiOp W.D D') hψ) t)) := funext fun n => patw.ut n _
    show NormFunctor.ConcreteFunctorBaseChange.trMap W.φ φw ρ (NormFunctor.LocalDatumCoefficientChange.doubleCosetEquiv LB ϖp' τ' (NormFunctor.LocalDatumCoefficientChange.psiOp W.D D') hψ) l (algebraMap _ _ (fun n => 𝔇.ut n t)) =
      algebraMap _ _ (fun n => 𝔇'.ut n ((NormFunctor.LocalDatumCoefficientChange.doubleCosetEquiv LB ϖp' τ' (NormFunctor.LocalDatumCoefficientChange.psiOp W.D D') hψ) t))
    exact (congrArg (NormFunctor.ConcreteFunctorBaseChange.trMap W.φ φw ρ (NormFunctor.LocalDatumCoefficientChange.doubleCosetEquiv LB ϖp' τ' (NormFunctor.LocalDatumCoefficientChange.psiOp W.D D') hψ) l) (congrArg (algebraMap _ _) e1)).trans
      ((NormFunctor.ConcreteFunctorBaseChange.trMap_X W.φ φw ρ (NormFunctor.LocalDatumCoefficientChange.doubleCosetEquiv LB ϖp' τ' (NormFunctor.LocalDatumCoefficientChange.psiOp W.D D') hψ) l t).trans (congrArg (algebraMap _ _) e2.symm))
  · intro r
    exact NormFunctor.ConcreteFunctorBaseChange.trMap_C W.φ φw ρ (NormFunctor.LocalDatumCoefficientChange.doubleCosetEquiv LB ϖp' τ' (NormFunctor.LocalDatumCoefficientChange.psiOp W.D D') hψ) l r
  · intro b
    exact NormFunctor.ConcreteFunctorBaseChange.trMap_algebraMap_polynomial W.φ φw ρ (NormFunctor.LocalDatumCoefficientChange.doubleCosetEquiv LB ϖp' τ' (NormFunctor.LocalDatumCoefficientChange.psiOp W.D D') hψ) l b

end NormFunctor.C
end
end
section

open ChangeOfWeight Classicality Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor.LevelDatumComparisonStatements
def LevelDatumComparison : Prop := ∀ (F : Type) [Field F] [NumberField F] (l q m : ℕ) (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData F l q U)
  (ℋ : Type) [Group ℋ] (𝒬 𝒬b : GlobalLevelData Λ m ℋ) (ιb : ∀ n, 𝒬.I n → 𝒬b.I n) (A : Type) [CommRing A] (J : Ideal A)
  (O : Type) [CommRing O] [Algebra O A] (Γ Z : Type) [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] (h : ℕ) (η : Fin h → A)
  (c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m) (Pk : CochainPackage 𝒬 J Γ Z η c) (Pkb : CochainPackage 𝒬b J Γ Z η c),
  𝒬b.K = 𝒬.K → HEq 𝒬b.D 𝒬.D → (∀ n, Function.Injective (ιb n)) → (∀ n i, 𝒬b.X n (ιb n i) = 𝒬.X n i) →
    ∃ (ρR : ∀ n, 𝒬.R J n →+* 𝒬b.R J n) (ρ : ∀ n, 𝒬.WeylInvariantLevelRing J n →+* 𝒬b.WeylInvariantLevelRing J n) (τ : _) (τ' : _),
      (∀ n i, ρR n (𝒬.op J n i) = 𝒬b.op J n (ιb n i)) ∧
      (∀ n a, ρR n (𝒬.o J n a) = 𝒬b.o J n a) ∧
      (∀ n z, ρR n ((𝒬.δ J n z : (𝒬.R J n)ˣ) : 𝒬.R J n) = ((𝒬b.δ J n z : (𝒬b.R J n)ˣ) : 𝒬b.R J n) ∧
        ρR n ((𝒬.t J n z : (𝒬.R J n)ˣ) : 𝒬.R J n) = ((𝒬b.t J n z : (𝒬b.R J n)ˣ) : 𝒬b.R J n)) ∧
      (∀ n r, InvariantRing.val _ _ (ρ n r) = ρR n (InvariantRing.val _ _ r)) ∧
      Classicality.SemilinearNatMap Pk.𝒟 Pkb.𝒟 (fun n r r' => r' = ρ n r) τ ∧ Classicality.SemilinearNatMap Pkb.𝒟 Pk.𝒟 (fun n r' r => r' = ρ n r) τ' ∧
      (∀ n X v, τ' n X (τ n X v) = v) ∧ (∀ n X v, τ n X (τ' n X v) = v)
def HyperspecialDatumStatement : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L]
  [IsDiscreteValuationRing (OE E)] (J : LvJ L Rank.r) (S : Finset (AdelicSymplecticBasics.Pl L)) (LA : Classicality.LocalDataAtPrime l (OE E) E)
  (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* Fv L (pa v)) (m : ℕ) (rk : m = Rank.r) (j : GLa L Rank.r →* LA.G m)
  (σ : Type) (P : Classicality.HeckeMonoidDatum (GLq L Rank.r) (LA.G m) σ),
  FiniteDimensional ℚ_[l] E → 0 < Rank.r → IsHyperspecialOutsideLevel l J S → IsLocA LA pa κa →
  (∀ g v a b, κa v ((j g v).val a b) = (localComponentGL (pa v) g).val (a.cast rk) (b.cast rk)) → Classicality.GeneralLinearAtP l j J P →
  ∃ P' : Classicality.HeckeMonoidDatum (GLq L Rank.r) (LA.G m) Unit, P'.K = ReciprocityAssembly.A.hyperspecialSubgroup LA m ∧ (P'.Δ : Set (LA.G m)) = ReciprocityAssembly.A.hyperspecialSubgroup LA m ∧
    Classicality.GeneralLinearAtP l j (ReciprocityAssembly.A.hyperspecialAtResidueCharLevel l J) P'
end NormFunctor.LevelDatumComparisonStatements
end
end
section

open ChangeOfWeight Classicality NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open ArithmeticGroupCohomology (GLa GLq localComponentGL localToAdelicGL prodGL)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace NormFunctor.IwahoriLevelProjection
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L]
  {LA : Classicality.LocalDataAtPrime l (OE E) E} {pa : LA.V → AdelicSymplecticBasics.Pl L} {κa : ∀ v, LA.K v ≃+* Fv L (pa v)}

variable (LA pa κa) in
def localProjectionAtRank : GLa L Rank.r →* LA.G Rank.r :=
  MonoidHom.pi fun v => (Units.map ((κa v).symm.toRingHom.mapMatrix :
    Matrix (Fin Rank.r) (Fin Rank.r) (Fv L (pa v)) →+* _).toMonoidHom).comp (localComponentGL (pa v))

variable (LA pa κa) in
def jProj (N : ℕ) (h : N = Rank.r) : GLa L Rank.r →* LA.G N := by
  subst h; exact localProjectionAtRank LA pa κa

theorem jProj_ent (N : ℕ) (h : N = Rank.r) (g : GLa L Rank.r) (v : LA.V) (a b : Fin N) :
    κa v ((jProj LA pa κa N h g v).val a b) = (localComponentGL (pa v) g).val (a.cast h) (b.cast h) := by
  subst h
  simp [jProj, localProjectionAtRank]

theorem one_iff_of {K F : Type} [Field K] [Field F] (κ : K ≃+* F) {N : ℕ} (x : GL (Fin N) K) (y : GL (Fin N) F)
    (hxy : ∀ a b, κ (x.val a b) = y.val a b) : x = 1 ↔ y = 1 := by
  constructor
  · intro hx
    refine Units.ext (Matrix.ext fun a b => ?_)
    rw [← hxy, hx]
    by_cases hab : a = b <;> simp [hab]
  · intro hy
    refine Units.ext (Matrix.ext fun a b => κ.injective ?_)
    rw [hxy, hy]
    by_cases hab : a = b <;> simp [hab]

theorem jProj_one_iff (hA : IsLocA LA pa κa) (N : ℕ) (h : N = Rank.r) (g : GLa L Rank.r) :
    jProj LA pa κa N h g = 1 ↔ ∀ w ∈ UnitaryTraceFormula.ovP L l, localComponentGL w g = 1 := by
  subst h
  have key : ∀ v, jProj LA pa κa Rank.r rfl g v = 1 ↔ localComponentGL (pa v) g = 1 := fun v =>
    one_iff_of (κa v) _ _ fun a b => by rw [jProj_ent]; simp
  rw [funext_iff]
  simp only [Pi.one_apply, key]
  constructor
  · intro hv w hw
    obtain ⟨v, rfl⟩ := (hA.mem w).1 hw
    exact hv v
  · intro hw v
    exact hw _ ((hA.mem _).2 ⟨v, rfl⟩)

theorem jProj_surjective (hA : IsLocA LA pa κa) (N : ℕ) (h : N = Rank.r) : Function.Surjective (jProj LA pa κa N h) := by
  subst h
  intro y
  let y' : ∀ v, GL (Fin Rank.r) (Fv L (pa v)) := fun v => Units.map ((κa v).toRingHom.mapMatrix :
    Matrix (Fin Rank.r) (Fin Rank.r) (LA.K v) →+* _).toMonoidHom (y v)
  have hy' : ∀ v a b, (y' v).val a b = κa v ((y v).val a b) := fun v a b => rfl
  refine ⟨((Finset.univ.toList).map fun v => localToAdelicGL (pa v) (y' v)).prod, ?_⟩
  have hc : ∀ v, localComponentGL (pa v) (((Finset.univ.toList).map fun v => localToAdelicGL (pa v) (y' v)).prod) = y' v := by
    intro v
    rw [UnitaryCusps.SiegelParabolicBlockCalculus.map_list_prod_eq_ite_of_nodup (fun v => localToAdelicGL (pa v) (y' v)) (localComponentGL (pa v)) v _ (Finset.nodup_toList _) fun u hu =>
      IwahoriModel.VC.UnitaryInvolutionComparison.cmp_loc_ne (fun e => hu (hA.inj e).symm) _]
    simp only [Finset.mem_toList, Finset.mem_univ, if_true, IwahoriModel.VC.UnitaryInvolutionComparison.cmp_loc]
  funext v
  refine Units.ext (Matrix.ext fun a b => (κa v).injective ?_)
  rw [jProj_ent, hc, hy']
  simp

theorem lt_iff (hA : IsLocA LA pa κa) (v : LA.V) (x : LA.K v) :
    x * (((LA.ϖ v)⁻¹ : (LA.K v)ˣ) : LA.K v) ∈ LA.Ov v ↔ ‖κa v x‖ < 1 := by
  have hn : ∀ y : LA.K v, y ∈ LA.Ov v ↔ ‖κa v y‖ ≤ 1 := fun y => by
    rw [hA.int, ArithmeticGroupCohomology.HeightProductBounds.norm_le_one_iff]
  have hp1 : ‖κa v (LA.ϖ v : LA.K v)‖ ≤ 1 := (hn _).1 (LA.mem v).1
  have hp2 : 1 < ‖κa v (((LA.ϖ v)⁻¹ : (LA.K v)ˣ) : LA.K v)‖ := lt_of_not_ge fun h => (LA.mem v).2 ((hn _).2 h)
  have hprod : ‖κa v (LA.ϖ v : LA.K v)‖ * ‖κa v (((LA.ϖ v)⁻¹ : (LA.K v)ˣ) : LA.K v)‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  have hp0 : 0 < ‖κa v (LA.ϖ v : LA.K v)‖ := by
    rcases (norm_nonneg (κa v (LA.ϖ v : LA.K v))).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hprod; exact absurd hprod zero_ne_one
  rw [hn, map_mul, norm_mul]
  constructor
  · intro h
    nlinarith [norm_nonneg (κa v x)]
  · intro h
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨k, u, hu1, hu2, hxu⟩ := LA.fac v (Units.mk0 x hx)
    have hxv : x = (LA.ϖ v : LA.K v) ^ k * (u : LA.K v) := by
      have := congrArg Units.val hxu
      simpa [Units.val_zpow_eq_zpow_val] using this
    have hu : ‖κa v (u : LA.K v)‖ = 1 := by
      have a1 := (hn _).1 hu1
      have a2 := (hn _).1 hu2
      have : ‖κa v (u : LA.K v)‖ * ‖κa v ((u⁻¹ : (LA.K v)ˣ) : LA.K v)‖ = 1 := by
        rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
      nlinarith [norm_nonneg (κa v (u : LA.K v)), norm_nonneg (κa v ((u⁻¹ : (LA.K v)ˣ) : LA.K v))]
    rw [hxv, map_mul, map_zpow₀, norm_mul, norm_zpow, hu, mul_one] at h ⊢
    have hk : 1 ≤ k := by
      by_contra hk
      replace hk := not_le.1 hk
      have : 1 ≤ ‖κa v (LA.ϖ v : LA.K v)‖ ^ k := one_le_zpow_of_nonpos₀ hp0 hp1 (by omega)
      linarith
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
    rw [zpow_add₀ hp0.ne', zpow_one, zpow_natCast, mul_assoc, hprod, mul_one]
    exact pow_le_one₀ (norm_nonneg _) hp1

theorem localProjection_mem_iwahori_iff (hA : IsLocA LA pa κa) (N : ℕ) (h : N = Rank.r) (g : GLa L Rank.r) :
    jProj LA pa κa N h g ∈ LA.SemilocalIwahoriSubgroup N ↔ ∀ v, localComponentGL (pa v) g ∈ AutomorphicRepresentationsGL.Iw (pa v) Rank.r := by
  subst h
  let Ψ : LA.G Rank.r ≃* (∀ v, GL (Fin Rank.r) (Fv L (pa v))) :=
    MulEquiv.piCongrRight fun v => Units.mapEquiv ((κa v).mapMatrix.toMulEquiv)
  have hΨ : ∀ y v a b, (Ψ y v).val a b = κa v ((y v).val a b) := fun _ _ _ _ => rfl
  have hΨi : ∀ y v a b, ((Ψ y v)⁻¹).val a b = κa v ((y v)⁻¹.val a b) := fun _ _ _ _ => rfl
  let S : ∀ v, Set (GL (Fin Rank.r) (Fv L (pa v))) :=
    fun v => {g | g ∈ SymplecticTransfer.IntegralGLSubgroup (pa v) (Fin Rank.r) ∧ ∀ a b, b < a → ‖g.val a b‖ < 1}
  have hS1 : ∀ v, (1 : GL (Fin Rank.r) (Fv L (pa v))) ∈ S v :=
    fun v => ⟨one_mem _, fun a b hab => by simp [hab.ne']⟩
  have hn : ∀ v (z : LA.K v), ‖κa v z‖ ≤ 1 ↔ z ∈ LA.Ov v := fun v z => by
    rw [hA.int, ArithmeticGroupCohomology.HeightProductBounds.norm_le_one_iff]
  have hT : ∀ y : LA.G Rank.r, (∀ v i j, (y v).val i j ∈ LA.Ov v ∧ (y v)⁻¹.val i j ∈ LA.Ov v ∧
      (j < i → (y v).val i j * (((LA.ϖ v)⁻¹ : (LA.K v)ˣ) : LA.K v) ∈ LA.Ov v)) ↔ Ψ y ∈ Set.univ.pi S := by
    intro y
    simp only [Set.mem_univ_pi, S, Set.mem_ofPred_eq, SymplecticTransfer.mem_integralGLSubgroup, SymplecticTransfer.IsIntegralMatrix₃, hΨ, hΨi, hn, lt_iff hA]
    constructor
    · intro H v
      exact ⟨⟨fun i j => (H v i j).1, fun i j => (H v i j).2.1⟩, fun a b hab => (H v a b).2.2 hab⟩
    · intro H v i j
      exact ⟨(H v).1.1 i j, (H v).1.2 i j, fun hji => (H v).2 i j hji⟩
  have hIw : LA.SemilocalIwahoriSubgroup Rank.r = (Subgroup.closure (Set.univ.pi S)).map Ψ.symm.toMonoidHom := by
    rw [MonoidHom.map_closure]
    unfold LocalDataAtPrime.SemilocalIwahoriSubgroup
    congr 1
    ext y
    rw [Set.mem_ofPred_eq, hT]
    constructor
    · intro hy
      exact ⟨Ψ y, hy, by simp⟩
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
  have hj : Ψ (jProj LA pa κa Rank.r rfl g) = fun v => localComponentGL (pa v) g := by
    funext v
    refine Units.ext (Matrix.ext fun a b => ?_)
    rw [hΨ, jProj_ent]
    simp
  rw [hIw, Subgroup.mem_map_equiv, MulEquiv.symm_symm, Subgroup.closure_pi hS1, Subgroup.mem_pi, hj]
  simp only [Set.mem_univ, true_implies]
  exact Iff.rfl

theorem generalLinearAtP_of_iwahori (hA : IsLocA LA pa κa) (N : ℕ) (h : N = Rank.r) (J : NormFunctor.LvJ L Rank.r)
    (hJ : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r) {σ : Type} (P : Classicality.HeckeMonoidDatum (GLq L Rank.r) (LA.G N) σ)
    (hι : P.ι = (jProj LA pa κa N h).comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ L Rank.r)) (hK : P.K = LA.SemilocalIwahoriSubgroup N) : GeneralLinearAtP l (jProj LA pa κa N h) J P := by
  have mp : ∀ (J : NormFunctor.LvJ L Rank.r) (g : GLa L Rank.r), g ∈ prodGL J ↔ ∀ v, localComponentGL v g ∈ J v := fun J g => by
    unfold prodGL; simp only [Subgroup.mem_iInf, Subgroup.mem_comap]
  refine ⟨jProj_surjective hA N h, jProj_one_iff hA N h, hι, fun g => ?_⟩
  rw [hK, localProjection_mem_iwahori_iff hA N h, NormFunctor.levelAwayFromPrime, mp, mp]
  constructor
  · intro hg
    refine ⟨fun w => ?_, fun v => ?_⟩
    · split_ifs with hw
      · trivial
      · exact hg w
    · rw [← hJ _ ((hA.mem _).2 ⟨v, rfl⟩)]
      exact hg _
  · rintro ⟨h1, h2⟩ w
    by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
    · obtain ⟨v, rfl⟩ := (hA.mem w).1 hw
      rw [hJ _ hw]
      exact h2 v
    · have := h1 w
      rwa [if_neg hw] at this
end
end NormFunctor.IwahoriLevelProjection
end
end
section

open ChangeOfWeight Classicality Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open ArithmeticGroupCohomology (GLa GLq localComponentGL prodGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NormFunctor.PatchedFunctorAtDatum

theorem eqv_cStd (O : Type) [CommRing O] (q m : ℕ) : Classicality.Eqv (Classicality.cStd O q m) := by
  intro n w z a
  have hz : (w • z).1 = z.1 := rfl
  simp only [Classicality.cStd, hz]
  split_ifs with h
  · rw [AddMonoidAlgebra.mapDomain_single]
    congr 1
    funext y
    simp only [Pi.single_apply, inv_smul_eq_iff]
  · simp

theorem alg_max {l : ℕ} [Fact l.Prime] (E : Cf l) (hA : ℕ) [IsLocalRing (PS E hA)] (o : OE E) (ho : ¬ IsUnit o) :
    algebraMap (OE E) (PS E hA) o ∈ maximalIdeal (PS E hA) := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  apply ho
  have := MvPowerSeries.isUnit_iff_constantCoeff.1 hu
  simpa [MvPowerSeries.algebraMap_apply] using this

theorem exists_maximalIdeal_pow_smul_top_eq_bot (A : Type) [CommRing A] [IsLocalRing A] {Δ : Type} [Monoid Δ] (a : FiniteCoefficientModule A Δ) :
    ∃ k, (maximalIdeal A ^ k • ⊤ : Submodule A a.X) = ⊥ := by
  have := a.fin
  have : IsArtinian A a.X := isArtinian_of_finite
  let f : ℕ →o (Submodule A a.X)ᵒᵈ := ⟨fun k => OrderDual.toDual (maximalIdeal A ^ k • ⊤), fun i j hij =>
    OrderDual.toDual_le_toDual.2 (Submodule.smul_mono_left (Ideal.pow_le_pow_right hij))⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes f
  refine ⟨n, Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal A) _ (IsNoetherian.noetherian _) ?_
    (IsLocalRing.maximalIdeal_le_jacobson _)⟩
  have e : maximalIdeal A ^ n • (⊤ : Submodule A a.X) = maximalIdeal A ^ (n + 1) • ⊤ := hn (n + 1) (Nat.le_succ n)
  rw [← Submodule.mul_smul, ← pow_succ', ← e]

theorem cochainPackage_ideal_eq₂ {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
    {𝒬 : GlobalLevelData Λ m ℋ} {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z]
    [MulAction Γ Z] {h : ℕ} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} (Pk : CochainPackage 𝒬 J Γ Z η c) : Pk.𝒟.I = J :=
  Pk.hD.I.trans (Pk.hE.I.trans Pk.hC.I)

theorem nonempty_cochainPackage {L : Fld} [NumberField L] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} (𝒬 : GlobalLevelData Λ m (GLa L m))
    (O A : Type) [CommRing O] [CommRing A] [Algebra O A] (J : Ideal A) (η : Fin q → A) (hP : HasPackages Λ O J η) (hm : 0 < m) :
    Nonempty (CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η (Classicality.cStd O q m)) := by
  have := UnitaryCusps.AuxiliaryPlacesGeneralLinearData.comm_G L m
  exact hP.2 m (GLa L m) (GLq L m) (AdelicGLBiSet L m) 𝒬 _ hm (UnitaryCusps.AuxiliaryPlacesGeneralLinearData.tame_free 𝒬 (UnitaryCusps.AuxiliaryPlacesGeneralLinearData.free_G L m)) (eqv_cStd O q m)

theorem generalLinearGlobalData_hyperspecialLevel {L : Fld} [NumberField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ m (GLa L m)}
    {J : LvJ L m} {ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool} (hd : GeneralLinearGlobalData 𝒬 J ix) : GeneralLinearGlobalData 𝒬 (ReciprocityAssembly.A.hyperspecialAtResidueCharLevel l J) ix := by
  have e : ∀ w, w ∉ UnitaryTraceFormula.ovP L l → ReciprocityAssembly.A.hyperspecialAtResidueCharLevel l J w = J w := fun w hw => by simp [ReciprocityAssembly.A.hyperspecialAtResidueCharLevel, hw]
  refine ⟨?_, hd.proj, hd.emb, hd.inj, fun n i => ?_, fun n i => ?_⟩
  · rw [hd.K]
    unfold NormFunctor.levelAwayFromPrime
    congr 1
    funext w
    by_cases hw : w ∈ UnitaryTraceFormula.ovP L l <;> simp [ReciprocityAssembly.A.hyperspecialAtResidueCharLevel, hw]
  · exact ⟨(hd.off n i).1, (e _ (hd.off n i).1).trans (hd.off n i).2⟩
  · obtain ⟨h1, h2, h3⟩ := hd.ops n i
    exact ⟨h1, (e _ h1).trans h2, h3⟩

def trivialOperatorDatum {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K₀ : Subgroup 𝒢) : Classicality.HeckeMonoidDatum Γ 𝒢 Unit where
  ι := ι
  K := K₀
  Δ := K₀.toSubmonoid
  le := fun k hk => hk
  t := fun _ => 1
  rep := fun _ => {1}
  dc := fun _ x hx => ⟨1, one_mem _, 1, one_mem _, by rw [Finset.mem_singleton.1 hx]; simp⟩
  uniq := fun _ k hk => ⟨1, ⟨Finset.mem_singleton_self _, by simpa using hk⟩, fun y hy => Finset.mem_singleton.1 hy.1⟩
  comm := fun _ _ => ⟨Equiv.prodComm _ _, fun z =>
    mul_mem (inv_mem (mul_mem (z.1 : K₀.toSubmonoid).2 (z.2 : K₀.toSubmonoid).2))
      (mul_mem ((Equiv.prodComm _ _ z).1 : K₀.toSubmonoid).2 ((Equiv.prodComm _ _ z).2 : K₀.toSubmonoid).2)⟩

theorem trivialOperatorDatum_uniq {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K₀ : Subgroup 𝒢) :
    ∀ δ : (trivialOperatorDatum ι K₀).Δ, ∃! t, ∃ k ∈ (trivialOperatorDatum ι K₀).K, ∃ k' ∈ (trivialOperatorDatum ι K₀).K, (δ : 𝒢) = k * (trivialOperatorDatum ι K₀).t t * k' :=
  fun δ => ⟨(), ⟨δ, δ.2, 1, one_mem _, by simp [trivialOperatorDatum]⟩, fun _ _ => rfl⟩

theorem atLevel_of_eq {L : Fld} [NumberField L] {m l : ℕ} {𝒢 σ σ' : Type} [Group 𝒢] {jp : GLa L m →* 𝒢} {J : LvJ L m}
    {P : Classicality.HeckeMonoidDatum (GLq L m) 𝒢 σ} (ha : GeneralLinearAtP l jp J P) (P₂ : Classicality.HeckeMonoidDatum (GLq L m) 𝒢 σ') (hι : P₂.ι = P.ι) (hK : P₂.K = P.K) :
    GeneralLinearAtP l jp J P₂ :=
  ⟨ha.sur, ha.ker, hι.trans ha.iot, fun g => by rw [hK]; exact ha.lev g⟩

theorem exists_patchedFunctor_at (hPat : Classicality.T.PatchedFunctorExists) (braidFactB : Classicality.T.BrF) (hBnd : Classicality.T.GeneralLinearCohomologyBounds) {L : Fld} [NumberField L] [IsCMField L]
    {m l q h : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ m (GLa L m)} {Jl : LvJ L m}
    {S : Finset (AdelicSymplecticBasics.Pl L)} {ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool} {O A 𝒢 σ Δ : Type} [CommRing O] [CommRing A]
    [Algebra O A] [Group 𝒢] [One σ] [Monoid Δ] {J : Ideal A} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}
    (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c) (P : Classicality.HeckeMonoidDatum (GLq L m) 𝒢 σ) (jp : GLa L m →* 𝒢) (e : P.Δ ≃* Δ)
    (hm : 0 < m) (hd : GeneralLinearGlobalData 𝒬 Jl ix) (hg : IsHyperspecialOutsideLevel l Jl S) (ha : GeneralLinearAtP l jp Jl P) (hη : ∀ a, η a ∈ J) (hl : (l : A) ∈ J)
    (hu : ∀ δ : P.Δ, ∃! t, ∃ k ∈ P.K, ∃ k' ∈ P.K, (δ : 𝒢) = k * P.t t * k') (h1 : (P.t 1 : 𝒢) = 1)
    (hnil : ∀ a : FiniteCoefficientModule A Δ, ∃ k, (J ^ k • ⊤ : Submodule A a.X) = ⊥) :
    ∃ (𝔇 : PatchedFunctor A Δ σ U) (φ : _) (ε : _), Classicality.IsPatchedFunctor (Y := GLLines L m) Pk.𝒟 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp e 𝔇 φ ε ∧
      𝔇.TopDegree = Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1 ∧ 𝔇.I = J := by
  obtain ⟨hF, -, -, hY⟩ := hBnd L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hd hg ha hη hl
  have : Nonempty (GLLines L m) := IntegralDuality.GeneralLinearInducedModel.nonempty_YG L m hm
  have hT := (hY (GLLines L m)).2
  have hBd := (braidFactB A (GLq L m) 𝒢 σ (GLLines L m) U _ Pk.𝒟 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).1 _ hF
  obtain ⟨𝔇, φ, ε, hP, hD⟩ := hPat A (GLq L m) 𝒢 Δ σ (GLLines L m) U _ Pk.𝒟 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp e _ hu h1
    (by rw [cochainPackage_ideal_eq₂]; exact hnil) hBd hT
  exact ⟨𝔇, φ, ε, hP, hD, hP.I.trans (cochainPackage_ideal_eq₂ Pk)⟩

end NormFunctor.PatchedFunctorAtDatum
end
end
section

open ChangeOfWeight Classicality Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open NormFunctor.IwahoriLevelProjection NormFunctor.PatchedFunctorAtDatum
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor.C

theorem concreteFunctor_exists (hPat : Classicality.T.PatchedFunctorExists) (braidFactB : Classicality.T.BrF) (hBnd : Classicality.T.GeneralLinearCohomologyBounds) (hTop : Classicality.T.VanishingAboveDimension₂) (hLoc : ChangeOfWeight.T.LocPEx)
    (hCmp : NormFunctor.LevelDatumComparisonStatements.LevelDatumComparison) (hHyp : NormFunctor.LevelDatumComparisonStatements.HyperspecialDatumStatement) : ReciprocityAssembly.A.ConcretePatchedFunctorExists := by
  intro _ l _ E L _ _ q U _ Λ 𝒬 ix J S 𝒬b ιb ixb hA _ ϖ LA pa κa O' _ LB D η hfd hok hσ hr hg hd hdb hHP hJ hloc hm
    hLO hη hK hDD hinj hX
  have hϖ : algebraMap (OE E) (PS E hA) ϖ ∈ maximalIdeal (PS E hA) := alg_max E hA ϖ hok.irr.not_isUnit
  have hl : ((l : ℕ) : PS E hA) ∈ maximalIdeal (PS E hA) := by
    have := alg_max E hA ((l : ℕ) : OE E) ((mem_maximalIdeal _).1 hok.pm)
    rwa [map_natCast] at this
  have hPk := hHP (PS E hA) (maximalIdeal (PS E hA)) η hη hϖ
  let Pk := (nonempty_cochainPackage 𝒬 (OE E) (PS E hA) (maximalIdeal (PS E hA)) η hPk hr).some
  let Pkb := (nonempty_cochainPackage 𝒬b (OE E) (PS E hA) (maximalIdeal (PS E hA)) η hPk hr).some
  have hL := hLoc l (OE E) E O' LB LA D (GLq L Rank.r) ((jProj LA pa κa LB.m hm).comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ L Rank.r))
  obtain ⟨P, e, hrest⟩ := hL
  have hι := hrest.1
  have hKP := hrest.2.1
  have he := hrest.2.2.1
  have htor := hrest.2.2.2.1
  have htcl := hrest.2.2.2.2.1
  have hcls := hrest.2.2.2.2.2.1
  have h1 := hrest.2.2.2.2.2.2.1
  have hatg : GeneralLinearAtP l (jProj LA pa κa LB.m hm) J P := generalLinearAtP_of_iwahori hloc LB.m hm J hJ P hι hKP
  have hpa := exists_patchedFunctor_at hPat braidFactB hBnd Pk P (jProj LA pa κa LB.m hm) e hr hd hg hatg hη hl
    (fun δ => ⟨LB.cls (e δ), (hcls δ _).2 rfl, fun t ht => ((hcls δ t).1 ht).symm⟩) h1 (exists_maximalIdeal_pow_smul_top_eq_bot _)
  obtain ⟨𝔇, φ, ε, hpr⟩ := hpa
  have hP := hpr.1
  have hDt := hpr.2.1
  have hI := hpr.2.2
  have hc : 𝔇.cls = LB.cls := funext fun δ' => by
    obtain ⟨δ, rfl⟩ := e.surjective δ'
    exact (hP.cls δ _).2 ((hcls δ _).2 rfl)
  let W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇 :=
    ⟨LA, pa, κa, hloc, hm, D, jProj LA pa κa LB.m hm, jProj_ent LB.m hm, P, hatg, hKP, e, he, htor, htcl, η, Pk, φ, ε, hP, hc⟩
  have hcm := hCmp L l q Rank.r U Λ (GLa L Rank.r) 𝒬 𝒬b ιb (PS E hA) (maximalIdeal (PS E hA)) (OE E) (GLq L Rank.r)
    (AdelicGLBiSet L Rank.r) q η (cStd (OE E) q Rank.r) Pk Pkb hK hDD hinj hX
  obtain ⟨ρR, ρ, τ, τ', hcq⟩ := hcm
  refine ⟨𝔇, W, rfl, HEq.rfl, HEq.rfl, HEq.rfl, rfl, hI, hDt, Pkb, ρR, ρ, τ, τ', hcq.1, hcq.2.1, hcq.2.2.1, hcq.2.2.2.1,
    hcq.2.2.2.2.1, hcq.2.2.2.2.2.1, hcq.2.2.2.2.2.2.1, hcq.2.2.2.2.2.2.2, ?_⟩
  intro J' K' hJK hg'
  have hex : ∃ P₀ : Classicality.HeckeMonoidDatum (GLq L Rank.r) (LA.G LB.m) Unit, P₀.K = K' ∧
      GeneralLinearAtP l (jProj LA pa κa LB.m hm) J' P₀ ∧ GeneralLinearGlobalData 𝒬 J' ix ∧ GeneralLinearGlobalData 𝒬b J' ixb := by
    rcases hJK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hy := hHyp l E L J S LA pa κa LB.m hm (jProj LA pa κa LB.m hm) _ P hfd hr hg hloc (jProj_ent LB.m hm) hatg
      obtain ⟨P', hy'⟩ := hy
      exact ⟨P', hy'.1, hy'.2.2, generalLinearGlobalData_hyperspecialLevel hd, generalLinearGlobalData_hyperspecialLevel hdb⟩
    · exact ⟨trivialOperatorDatum P.ι P.K, hKP, atLevel_of_eq hatg _ rfl rfl, hd, hdb⟩
  obtain ⟨P₀, hx⟩ := hex
  let P' := trivialOperatorDatum P₀.ι P₀.K
  have ha' : GeneralLinearAtP l (jProj LA pa κa LB.m hm) J' P' := atLevel_of_eq hx.2.1 _ rfl rfl
  have h2 := exists_patchedFunctor_at hPat braidFactB hBnd Pk P' (jProj LA pa κa LB.m hm) (MulEquiv.refl _) hr hx.2.2.1 hg' ha'
    hη hl (trivialOperatorDatum_uniq _ _) rfl (exists_maximalIdeal_pow_smul_top_eq_bot _)
  have h3 := exists_patchedFunctor_at hPat braidFactB hBnd Pkb P' (jProj LA pa κa LB.m hm) (MulEquiv.refl _) hr hx.2.2.2 hg' ha'
    hη hl (trivialOperatorDatum_uniq _ _) rfl (exists_maximalIdeal_pow_smul_top_eq_bot _)
  obtain ⟨𝔇', φ', ε', h2'⟩ := h2
  obtain ⟨𝔇b, φb, εb, h3'⟩ := h3
  have hT := hTop L Rank.r l q q U Λ 𝒬b J' S ixb (OE E) (PS E hA) (LA.G LB.m) Unit (maximalIdeal (PS E hA)) η
    (cStd (OE E) q Rank.r) Pkb P' (jProj LA pa κa LB.m hm) hr hx.2.2.2 hg' ha' hη hl
  exact ⟨P', 𝔇', φ', ε', 𝔇b, φb, εb, hx.1, (by rw [← hx.1]; rfl), ha', h2'.1, h2'.2.2, h3'.1, h3'.2.2, _, hT.2.2⟩

end NormFunctor.C
end
end
section

open ChangeOfWeight Classicality Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

noncomputable section
namespace NormFunctor.HyperspecialDatum
section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (LA : Classicality.LocalDataAtPrime p O E) (N : ℕ)

def intSub : Subgroup (LA.G N) where
  carrier := {g | ∀ v i j, (g v).val i j ∈ LA.Ov v ∧ (g v)⁻¹.val i j ∈ LA.Ov v}
  one_mem' := fun v i j => by
    simp only [Pi.one_apply, inv_one, Units.val_one, and_self]
    by_cases h : i = j
    · simp [Matrix.one_apply, h, (LA.Ov v).one_mem]
    · simp [h, (LA.Ov v).zero_mem]
  mul_mem' := fun {a b} ha hb v i j => by
    refine ⟨?_, ?_⟩
    · simp only [Pi.mul_apply, Units.val_mul, Matrix.mul_apply]
      exact Subring.sum_mem (LA.Ov v).toSubring fun c _ => Subring.mul_mem _ (ha v i c).1 (hb v c j).1
    · simp only [Pi.mul_apply, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_apply]
      exact Subring.sum_mem (LA.Ov v).toSubring fun c _ => Subring.mul_mem _ (hb v i c).2 (ha v c j).2
  inv_mem' := fun {a} ha v i j => by
    simp only [Pi.inv_apply, inv_inv]
    exact ⟨(ha v i j).2, (ha v i j).1⟩

theorem mem_hyperspecialSubgroup_iff {g : LA.G N} :
    g ∈ ReciprocityAssembly.A.hyperspecialSubgroup LA N ↔ ∀ v i j, (g v).val i j ∈ LA.Ov v ∧ (g v)⁻¹.val i j ∈ LA.Ov v :=
  SetLike.ext_iff.1 (intSub LA N).closure_eq g

def singleOperatorDatum {Γ : Type} [Group Γ] (ι : Γ →* LA.G N) : Classicality.HeckeMonoidDatum Γ (LA.G N) Unit where
  ι := ι
  K := ReciprocityAssembly.A.hyperspecialSubgroup LA N
  Δ := (ReciprocityAssembly.A.hyperspecialSubgroup LA N).toSubmonoid
  le := fun k hk => hk
  t := fun _ => 1
  rep := fun _ => {1}
  dc := fun _ x hx => ⟨1, one_mem _, 1, one_mem _, by rw [Finset.mem_singleton.1 hx]; simp⟩
  uniq := fun _ k hk => ⟨1, ⟨Finset.mem_singleton_self _, by simpa using hk⟩, fun y hy => Finset.mem_singleton.1 hy.1⟩
  comm := fun _ _ => ⟨Equiv.prodComm _ _, fun z =>
    mul_mem (inv_mem (mul_mem (z.1 : (ReciprocityAssembly.A.hyperspecialSubgroup LA N).toSubmonoid).2 (z.2 : (ReciprocityAssembly.A.hyperspecialSubgroup LA N).toSubmonoid).2))
      (mul_mem ((Equiv.prodComm _ _ z).1 : (ReciprocityAssembly.A.hyperspecialSubgroup LA N).toSubmonoid).2
        ((Equiv.prodComm _ _ z).2 : (ReciprocityAssembly.A.hyperspecialSubgroup LA N).toSubmonoid).2)⟩
end

theorem projection_mem_hyperspecialSubgroup_iff [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L]
    {LA : Classicality.LocalDataAtPrime l (OE E) E} {pa : LA.V → AdelicSymplecticBasics.Pl L} {κa : ∀ v, LA.K v ≃+* Fv L (pa v)}
    (hA : IsLocA LA pa κa) (j : GLa L Rank.r →* LA.G Rank.r)
    (hj : ∀ g v a b, κa v ((j g v).val a b) = (localComponentGL (pa v) g).val (a.cast rfl) (b.cast rfl)) (g : GLa L Rank.r) :
    j g ∈ ReciprocityAssembly.A.hyperspecialSubgroup LA Rank.r ↔ ∀ v, localComponentGL (pa v) g ∈ SymplecticTransfer.IntegralGLSubgroup (pa v) (Fin Rank.r) := by
  rw [mem_hyperspecialSubgroup_iff]
  refine forall_congr' fun v => ?_
  rw [SymplecticTransfer.mem_integralGLSubgroup]
  have e1 : ∀ a b, (j g v).val a b ∈ LA.Ov v ↔ ‖(localComponentGL (pa v) g).val a b‖ ≤ 1 := fun a b => by
    rw [hA.int, hj, ArithmeticGroupCohomology.HeightProductBounds.norm_le_one_iff]
    rfl
  have e2 : ∀ a b, (j g v)⁻¹.val a b ∈ LA.Ov v ↔ ‖(localComponentGL (pa v) g)⁻¹.val a b‖ ≤ 1 := fun a b => by
    have e : (j g v)⁻¹ = j g⁻¹ v := by rw [map_inv]; rfl
    rw [e, hA.int, hj, map_inv, ArithmeticGroupCohomology.HeightProductBounds.norm_le_one_iff]
    rfl
  simp only [SymplecticTransfer.IsIntegralMatrix₃, e1, e2]
  exact ⟨fun h => ⟨fun a b => (h a b).1, fun a b => (h a b).2⟩, fun h a b => ⟨h.1 a b, h.2 a b⟩⟩

end NormFunctor.HyperspecialDatum

open NormFunctor.HyperspecialDatum in
theorem NormFunctor.C.hypP_holds : NormFunctor.LevelDatumComparisonStatements.HyperspecialDatumStatement := by
  intro _ l _ E L _ _ _ J S LA pa κa m rk j σ P _ _ _ hA hj hP
  subst rk
  refine ⟨singleOperatorDatum LA Rank.r (j.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ L Rank.r)), rfl, rfl, hP.sur, hP.ker, rfl, fun g => ?_⟩
  show _ ↔ _ ∧ j g ∈ ReciprocityAssembly.A.hyperspecialSubgroup LA Rank.r
  rw [projection_mem_hyperspecialSubgroup_iff hA j hj g]
  simp only [ArithmeticGroupCohomology.prodGL, NormFunctor.levelAwayFromPrime, Subgroup.mem_iInf, Subgroup.mem_comap, ReciprocityAssembly.A.hyperspecialAtResidueCharLevel]
  constructor
  · intro h
    refine ⟨fun w => ?_, fun v => ?_⟩
    · by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
      · simp [hw]
      · simpa [hw] using h w
    · simpa [(hA.mem _).2 ⟨v, rfl⟩] using h (pa v)
  · rintro ⟨h1, h2⟩ w
    by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
    · obtain ⟨v, rfl⟩ := (hA.mem w).1 hw
      simpa [hw] using h2 v
    · simpa [hw] using h1 w
end
end
