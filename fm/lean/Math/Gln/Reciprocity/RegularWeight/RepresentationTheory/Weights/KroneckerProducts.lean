import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AlgebraicFormsDefs
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.TypeOperator
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.NewtonHodge.OneFactor
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriFaces.CellFiltration
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GlobalData
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.FiniteOrbits
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.DiagonalBlocks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.TangentSpaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.GlobalData
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.BlockFrameInvariance
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.ProductLevels
section

open scoped Matrix
open WeilDeligneTheory (Mat)

set_option linter.unusedSectionVars false
noncomputable section
namespace NearbyCycles
namespace PiKroneckerProduct

section kron
variable {Ix : Type} [Fintype Ix] [DecidableEq Ix] {dd : Ix → ℕ}

def kron (X : ∀ e, Mat (dd e) ℂ) : Matrix (∀ e, Fin (dd e)) (∀ e, Fin (dd e)) ℂ :=
  Matrix.of fun a b => ∏ e, X e (a e) (b e)

theorem kron_mul (X Y : ∀ e, Mat (dd e) ℂ) : kron X * kron Y = kron fun e => X e * Y e := by
  ext a c
  simp only [kron, Matrix.mul_apply, Matrix.of_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.prod_mul_distrib]

theorem kron_one : kron (fun e => (1 : Mat (dd e) ℂ)) = 1 := by
  ext a b
  by_cases h : a = b
  · subst h; simp [kron]
  · obtain ⟨e, he⟩ := Function.ne_iff.1 h
    simp only [kron, Matrix.of_apply, Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ e) (Matrix.one_apply_ne he)
end kron

def inverseTranspose₄ {N : ℕ} : GL (Fin N) ℂ →* GL (Fin N) ℂ where
  toFun g := ⟨(g⁻¹).valᵀ, g.valᵀ, by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  map_one' := Units.ext (by simp)
  map_mul' g h := Units.ext (by simp [Matrix.transpose_mul])

theorem inverseTranspose_val₃ {N : ℕ} (g : GL (Fin N) ℂ) : (inverseTranspose₄ g).val = (g⁻¹).valᵀ := rfl

theorem isHighestWeight_comp_inverseTranspose {N d : ℕ} {a : Fin N → ℤ} {ξ : GL (Fin N) ℂ →* Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) :
    DefiniteUnitaryGroup.IsHighestWeightRep (fun j => -a j.rev) (ξ.comp inverseTranspose₄) :=
  NonPolarizableAndCovers.hwD_holds N d a ξ (ξ.comp inverseTranspose₄) h fun g g' hg => by
    show ξ (inverseTranspose₄ g) = ξ g'
    exact congrArg ξ (Units.ext hg.symm)

theorem perm_cmp {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (π : A ≃ B) :
    ∃ (P : Matrix B A ℂ) (P' : Matrix A B ℂ), P * P' = 1 ∧ P' * P = 1 ∧ ∀ (M : Matrix B B ℂ) (M' : Matrix A A ℂ),
      (∀ a a', M' a a' = M (π a) (π a')) → M * P = P * M' := by
  refine ⟨(1 : Matrix B B ℂ).submatrix id π, (1 : Matrix B B ℂ).submatrix π id, ?_, ?_, fun M M' h => ?_⟩
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_id_id]
  · rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_one, Matrix.submatrix_one_equiv]
  · have hM' : M' = M.submatrix π π := by ext a a'; exact h a a'
    subst hM'
    have e1 := Matrix.submatrix_mul M (1 : Matrix B B ℂ) id id π Function.bijective_id
    rw [Matrix.submatrix_id_id] at e1
    have e2 := Matrix.submatrix_mul (1 : Matrix B B ℂ) M id π π π.bijective
    rw [← e1, ← e2, Matrix.mul_one, Matrix.one_mul]

section ix
variable {Ix C : Type} [Fintype Ix] [DecidableEq Ix] [Fintype C] [DecidableEq C]

variable (dd : Ix → ℕ) in
abbrev factorDim : Option (Ix × Bool) → ℕ
  | none => 1
  | some p => dd p.1

variable {dd : Ix → ℕ}

theorem factorDim_some {o : Option (Ix × Bool)} {p : Ix × Bool} (h : o = some p) : factorDim dd o = dd p.1 := by
  subst h; rfl

theorem factorDim_none {o : Option (Ix × Bool)} (h : o = none) : factorDim dd o = 1 := by
  subst h; rfl

def coordAtFactor : ∀ o : Option (Ix × Bool), (∀ e, Fin (dd e)) → Fin (factorDim dd o)
  | none, _ => ⟨0, Nat.one_pos⟩
  | some p, b => b p.1

theorem coordAtFactor_some {o : Option (Ix × Bool)} {p : Ix × Bool} (h : o = some p) (b : ∀ e, Fin (dd e)) :
    (coordAtFactor o b).val = (b p.1).val := by
  subst h; rfl

variable (g : C → Option (Ix × Bool)) (Φ : Ix → C)

structure IsUniquePlaceMatching : Prop where
  hit : ∀ e, ∃ b, g (Φ e) = some (e, b)
  only : ∀ i e b, g i = some (e, b) → i = Φ e

variable {g Φ} (hm : IsUniquePlaceMatching g Φ)
include hm

theorem IsUniquePlaceMatching.inj : Function.Injective Φ := fun e e' h => by
  obtain ⟨b, hb⟩ := hm.hit e
  obtain ⟨b', hb'⟩ := hm.hit e'
  rw [h, hb'] at hb
  exact (Prod.mk.inj (Option.some_injective _ hb)).1.symm

theorem IsUniquePlaceMatching.none_of {i : C} (hi : i ∉ Set.range Φ) : g i = none := by
  rcases Option.eq_none_or_eq_some (g i) with h | ⟨⟨e, b⟩, h⟩
  · exact h
  · exact absurd ⟨e, (hm.only i e b h).symm⟩ hi

omit hm in
def reindexFactorsFun (hm : IsUniquePlaceMatching g Φ) (a : ∀ i, Fin (factorDim dd (g i))) (e : Ix) : Fin (dd e) :=
  ⟨(a (Φ e)).val, by
    obtain ⟨b, hb⟩ := hm.hit e
    exact lt_of_lt_of_eq (a (Φ e)).isLt (factorDim_some hb)⟩

omit hm in
def reindexFactorsEquiv (hm : IsUniquePlaceMatching g Φ) : (∀ i, Fin (factorDim dd (g i))) ≃ ∀ e, Fin (dd e) where
  toFun := reindexFactorsFun hm
  invFun b i := coordAtFactor (g i) b
  left_inv a := by
    funext i
    apply Fin.ext
    rcases Option.eq_none_or_eq_some (g i) with h | ⟨⟨e, b⟩, h⟩
    · have h1 := lt_of_lt_of_eq (a i).isLt (factorDim_none h)
      have h2 := lt_of_lt_of_eq (coordAtFactor (g i) (reindexFactorsFun hm a)).isLt (factorDim_none h)
      show (coordAtFactor (g i) (reindexFactorsFun hm a)).val = (a i).val
      omega
    · have := hm.only i e b h
      subst this
      rw [coordAtFactor_some h]
      rfl
  right_inv b := by
    funext e
    apply Fin.ext
    obtain ⟨b', hb⟩ := hm.hit e
    show (coordAtFactor (g (Φ e)) b).val = (b e).val
    rw [coordAtFactor_some hb]

theorem reindexFactorsEquiv_val (a : ∀ i, Fin (factorDim dd (g i))) (e : Ix) : (reindexFactorsEquiv hm a e).val = (a (Φ e)).val := rfl

theorem prod_eqv (X : ∀ e, Mat (dd e) ℂ) (Y : ∀ i, Mat (factorDim dd (g i)) ℂ)
    (h1 : ∀ i, g i = none → ∀ x y, Y i x y = 1)
    (h2 : ∀ e x y (x' y' : Fin (dd e)), x.val = x'.val → y.val = y'.val → Y (Φ e) x y = X e x' y')
    (a a' : ∀ i, Fin (factorDim dd (g i))) :
    ∏ i, Y i (a i) (a' i) = ∏ e, X e (reindexFactorsEquiv hm a e) (reindexFactorsEquiv hm a' e) := by
  symm
  refine Fintype.prod_of_injective Φ hm.inj _ _ (fun i hi => h1 i (hm.none_of hi) _ _) fun e => ?_
  exact (h2 e _ _ _ _ rfl rfl).symm
end ix

section fac
variable {Ix : Type} {dd : Ix → ℕ} {N : ℕ} (ξ : ∀ e, GL (Fin N) ℂ →* Mat (dd e) ℂ)

def tensorFactorRep : ∀ o : Option (Ix × Bool), GL (Fin N) ℂ →* Mat (factorDim dd o) ℂ
  | none => 1
  | some (e, false) => ξ e
  | some (e, true) => (ξ e).comp inverseTranspose₄

def wtOf (μ : Ix → Fin N → ℤ) : Option (Ix × Bool) → Fin N → ℤ
  | none => 0
  | some (e, false) => fun i => μ e i.rev
  | some (e, true) => fun i => -μ e i

theorem isHighestWeight_tensorFactorRep (μ : Ix → Fin N → ℤ) (h : ∀ e, DefiniteUnitaryGroup.IsHighestWeightRep (fun i => μ e i.rev) (ξ e)) :
    ∀ o, DefiniteUnitaryGroup.IsHighestWeightRep (wtOf μ o) (tensorFactorRep ξ o)
  | none => UnitarySimilitudeShimura.Cl.isHighestWeight_zero_one
  | some (e, false) => h e
  | some (e, true) => by
      have := isHighestWeight_comp_inverseTranspose (h e)
      simp only [Fin.rev_rev] at this
      exact this

theorem antitone_wtOf (μ : Ix → Fin N → ℤ) (h : ∀ e, Monotone (μ e)) : ∀ o, Antitone (wtOf μ o)
  | none => fun _ _ _ => le_rfl
  | some (e, false) => fun _ _ hij => h e (Fin.rev_le_rev.2 hij)
  | some (e, true) => fun _ _ hij => neg_le_neg (h e hij)

theorem wtOf_flip (μ : Ix → Fin N → ℤ) : ∀ (o : Option (Ix × Bool)) (i : Fin N),
    wtOf μ (o.map fun p => (p.1, !p.2)) i = -wtOf μ o i.rev
  | none, i => by simp [wtOf]
  | some (e, false), i => by simp [wtOf, Fin.rev_rev]
  | some (e, true), i => by simp [wtOf]

theorem tensorFactorRep_none {o : Option (Ix × Bool)} (h : o = none) (G : GL (Fin N) ℂ) (x y : Fin (factorDim dd o)) : tensorFactorRep ξ o G x y = 1 := by
  subst h
  obtain rfl : x = y := Fin.ext (by
    have hx := x.isLt
    have hy := y.isLt
    change _ < 1 at hx hy
    omega)
  simp [tensorFactorRep]

theorem tensorFactorRep_some {o : Option (Ix × Bool)} {e : Ix} {b : Bool} (h : o = some (e, b)) (G : GL (Fin N) ℂ)
    (x y : Fin (factorDim dd o)) (x' y' : Fin (dd e)) (hx : x.val = x'.val) (hy : y.val = y'.val) :
    tensorFactorRep ξ o G x y = tensorFactorRep ξ (some (e, b)) G x' y' := by
  subst h
  obtain rfl : x = x' := Fin.ext hx
  obtain rfl : y = y' := Fin.ext hy
  rfl
end fac

end PiKroneckerProduct
end NearbyCycles
end
end
section

open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions

noncomputable section
namespace NearbyCycles
namespace GoodIwahoriLevel
variable {L : Fld} [NumberField L] [IsCMField L] {m : ℕ}
theorem goodLevel_iwahori_of_integral (l : ℕ) (J : NormFunctor.LvJ L m) (S : Finset (Pl L)) (hJ : NormFunctor.IsHyperspecialOutsideLevel l J S)
    (hH : NormFunctor.IsHyperspecialOutsideLevel l (fun w => if w ∈ UnitaryTraceFormula.ovP L l then SymplecticTransfer.IntegralGLSubgroup w (Fin m) else J w) S) :
    NormFunctor.IsHyperspecialOutsideLevel l (fun w => if w ∈ UnitaryTraceFormula.ovP L l then AutomorphicRepresentationsGL.Iw w m else J w) S := by
  refine ⟨⟨fun w => ?_, ?_⟩, ?_, ?_, hH.ell⟩
  · by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
    · simp only [hw, if_true]; exact ⟨UnitaryCusps.IwahoriOpenLevel.isOpen_iwahori₅ w m, UnitaryCusps.IwahoriOpenLevel.iwahori_le_integralGL₁₁ w m⟩
    · simp only [hw, if_false]; exact hJ.lev.1 w
  · apply (hJ.lev.2.union S.finite_toSet).subset
    intro w hw
    by_cases h : w ∈ UnitaryTraceFormula.ovP L l
    · exact Or.inr (hH.ell w h)
    · left; simpa [h] using hw
  · intro g γ hγ hfin
    refine hH.neat g γ ?_ hfin
    simp only [ArithmeticGroupCohomology.prodGL, Subgroup.mem_iInf, Subgroup.mem_comap] at hγ ⊢
    intro w
    have := hγ w
    by_cases h : w ∈ UnitaryTraceFormula.ovP L l
    · simp only [h, if_true] at this ⊢; exact UnitaryCusps.IwahoriOpenLevel.iwahori_le_integralGL₁₁ w m this
    · simpa [h] using this
  · intro w hw
    have : w ∉ UnitaryTraceFormula.ovP L l := fun h => hw (hH.ell w h)
    simp only [this, if_false]; exact hJ.off w hw
end GoodIwahoriLevel
end NearbyCycles
end
end
section

open scoped Classical
open NumberField Classicality
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa)

noncomputable section
namespace NearbyCycles
namespace SubfamilyGlobalData
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ]
def sub (𝒬 : GlobalLevelData Λ m ℋ) (p : ∀ n, 𝒬.I n → Prop) : GlobalLevelData Λ m ℋ where
  K := 𝒬.K
  D := 𝒬.D
  I n := {i : 𝒬.I n // p n i}
  X n i := 𝒬.X n i.1
  away n i := 𝒬.away n i.1
  sys := fun n S _ => by
    obtain ⟨a, ha⟩ := 𝒬.sys n S
    refine ⟨⟨fun t => a.op (MvPolynomial.rename Subtype.val t), fun t => a.mem _, fun s t => ?_, fun s t => ?_,
      fun s => ?_⟩, fun i => ?_⟩
    · rw [map_add]; exact a.add _ _
    · rw [map_mul]; exact a.mul _ _
    · rw [AlgHom.commutes]; exact a.alg s
    · show a.op (MvPolynomial.rename Subtype.val (MvPolynomial.X i)) - _ ∈ _
      rw [MvPolynomial.rename_X]; exact ha i.1
theorem generalLinearGlobalData_sub {L : Fld} [NumberField L] {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ m (GLa L m)} {J : NormFunctor.LvJ L m}
    {ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool} (h : GeneralLinearGlobalData 𝒬 J ix) (p : ∀ n, 𝒬.I n → Prop) :
    GeneralLinearGlobalData (sub 𝒬 p) J (fun n i => ix n i.1) :=
  ⟨h.K, h.proj, h.emb, h.inj, h.off, fun n i => h.ops n i.1⟩
end SubfamilyGlobalData
end NearbyCycles
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation.DiagonalBlockLift FramedDeformation.VanishingLocusPoints FramedDeformation.DerivationDeterminedByBlocks FramedDeformation.TangentSpaceBlockBound

noncomputable section
namespace NearbyCycles
namespace InvariantCut

theorem exists_invariant_ideal_cutting_local_conditions {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} (D : FramedDeformation.GlobalLiftingData l E m) (C : FramedDeformation.LocalRepCondition l m)
    (hInv : C.Inv) (hCut : C.Cut) (hok : D.Ok) (fdL : FiniteDimensional ℚ D.L)
    (hLF : Gal D.L ≤ Gal D.F)
    (hlarge : ∀ P ∈ D.T, (l : Zb) ∈ P → Large E D.L P)
    (hr : ∀ P ∈ D.T, (l : Zb) ∈ P → ∀ g ∈ AutomorphyLiftingStatement.loc D.L P, ∀ s u, ‖(((D.R' g - 1) s u : OE E) : Ql l)‖ < 1) :
    ∃ J : Ideal D.R₀.R, (∀ y : Pt D.R₀, y ∈ V D.R₀ J ↔
      ∀ P : D.T, (l : Zb) ∈ P.1 → C.up2 D.L P.1 fun g => (D.ρ (Sum.inl P) g).map y) ∧
      FramedDeformation.IsFrameInvariantIdeal D.pol (FramedDeformation.dgp D.F D.T D.c) D.ρ J := by
  have fE := hok.fd
  have hle : ∀ i : {P : D.T // (l : Zb) ∈ P.1}, AutomorphyLiftingStatement.loc D.L i.1.1 = AutomorphyLiftingStatement.loc D.F i.1.1 := fun i =>
    le_antisymm (inf_le_inf_left _ hLF) (le_inf inf_le_left (hok.split _ i.1.2))
  have hHL : ∀ i : {P : D.T // (l : Zb) ∈ P.1}, AutomorphyLiftingStatement.loc D.L i.1.1 ≤ Gal D.L := fun i => inf_le_right
  have hL : ∀ i : {P : D.T // (l : Zb) ∈ P.1}, FramedDeformation.IsContinuousLift D.pol D.L D.a D.R' (AutomorphyLiftingStatement.loc D.L i.1.1) D.R₀ (D.ρ (Sum.inl i.1)) :=
    fun i => by rw [hle i]; exact hok.locR.1 (Sum.inl i.1)
  have hlift : ∀ p : {P : D.T // (l : Zb) ∈ P.1} × Bool, IsLift E (AutomorphyLiftingStatement.loc D.L p.1.1.1) (fun _ => 1)
      (maximalIdeal D.R₀.R) (bu p.2 (D.ρ (Sum.inl p.1.1)) (AutomorphyLiftingStatement.loc D.L p.1.1.1)) := fun p =>
    isLift_diagBlockUnit (hL p.1) (hHL p.1) (hr _ p.1.1.2 p.1.2) p.2
  choose Ru ρu hU using fun p : {P : D.T // (l : Zb) ∈ P.1} × Bool =>
    univ_exists l m E D.L p.1.1.1 (fun _ => 1) fE fdL (hok.reps.1 _ p.1.1.2) (over_one E _)
  choose f hf using fun p => ((hU p).2 D.R₀ _ (hlift p)).exists
  have hS : ∀ p, PerfectRingCohomology.UniversalLiftingRingData D.L p.1.1.1 E (fun _ => 1) (Ru p) (ρu p) := fun p =>
    ⟨⟨fdL, hok.reps.1 _ p.1.1.2, p.1.2⟩, fE, hlarge _ p.1.1.2 p.1.2, hU p⟩
  choose I hI using fun p => hCut D.L p.1.1.1 E (Ru p) (ρu p) (hS p)
  have hpush : ∀ p (y : Pt D.R₀), ∀ g ∈ AutomorphyLiftingStatement.loc D.L p.1.1.1,
      (push ((y.comp (f p) : (Ru p).R →ₐ[OE E] Ql l) : (Ru p).R →+* Ql l) (ρu p) g).val =
        bk p.2 ((D.ρ (Sum.inl p.1.1) g).map y) := by
    intro p y g hg
    rw [AlgHom.comp_toRingHom, push_comp]
    show ((push (f p : (Ru p).R →+* D.R₀.R) (ρu p) g).val).map y = _
    rw [hf p g hg, bu_val_eq_bk (hL p.1).gh (hHL p.1) p.2 hg]
    exact (diagBlock_map (y : D.R₀.R →+* Ql l) p.2 (D.ρ (Sum.inl p.1.1) g)).symm
  have hpt : ∀ p (y : Pt D.R₀), y.comp (f p) ∈ V _ (I p) ↔ ∃ ρ' : Rep m (Ol l),
      (∀ g ∈ AutomorphyLiftingStatement.loc D.L p.1.1.1, (gen ρ' g).val = bk p.2 ((D.ρ (Sum.inl p.1.1) g).map y)) ∧ C D.L p.1.1.1 ρ' :=
    fun p y => pt_iff C hInv (hS p) (hI p) _ _ (hpush p y)
  have hV : ∀ y : Pt D.R₀, y ∈ V D.R₀ (⨆ p, (van (Ru p) (V (Ru p) (I p))).map (f p)) ↔
      ∀ P : D.T, (l : Zb) ∈ P.1 → C.up2 D.L P.1 fun g => (D.ρ (Sum.inl P) g).map y := by
    intro y
    rw [mem_V_iSup]
    simp only [V_van]
    constructor
    · intro h P hP
      exact ⟨(hpt (⟨P, hP⟩, true) y).1 (h _), (hpt (⟨P, hP⟩, false) y).1 (h _)⟩
    · rintro h ⟨⟨P, hP⟩, b⟩
      cases b
      · exact (hpt _ y).2 (h P hP).2
      · exact (hpt _ y).2 (h P hP).1
  refine ⟨_, hV, fun y y' α hα hcomm hy => (hV y').2 fun P hP => ?_⟩
  refine FramedDeformation.IntegralLiftCongruence.localCondition_congr (NormFunctor.BlockFrameInvariance.bothBlocks_invariant D.pol C hInv) D.L P.1 (α (Sum.inl P)) (hα _)
    (fun g hg => hcomm (Sum.inl P) g ?_) (fun g _ i j => FramedDeformation.IntegralLiftCongruence.pt_le fE y' _) ((hV y).1 hy P hP)
  show g ∈ AutomorphyLiftingStatement.loc D.F P.1
  rw [← hle ⟨P, hP⟩]
  exact hg

end InvariantCut
end NearbyCycles
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles
namespace ExistsIntegralHeckeValues

theorem theta_ex {L : Fld} [NumberField L] [NumberField.IsCMField L] {m l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ}
    {wt : (L →+* ℂ) → Fin m → ℤ} {π' : AutomorphicRepresentationsGL.Cusp L (Fin m)} {J : NormFunctor.LvJ L m} {S : Finset (AdelicSymplecticBasics.Pl L)}
    {R' : Rep m (Ol l)} {E : LocalLiftingRing.Cf l} (hm : 0 < m) (hs : NormFunctor.SeedAt ι wt π' J S R')
    (hE : ∀ g ∈ Gal L, ∀ i j, (gen R' g).val i j ∈ LocalLiftingRing.OE E) :
    ∃ θ' : NormFunctor.IxS m S → LocalLiftingRing.OE E, ∀ x, NormFunctor.IsHeckeEigenvalueOfRep R' x.1.1 (x.2.val + 1) (θ' x) := by
  choose y hy0 hyJ using hs.fix
  have hyK : ∀ w ∉ S, ∀ z ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m), (π'.loc w).π z (y w) = y w := fun w hw z hz =>
    hyJ w z (by rw [hs.good.off w hw]; exact hz)
  have key : ∀ i : NormFunctor.IxS m S, ∃ o : LocalLiftingRing.OE E, NormFunctor.IsHeckeEigenvalueOfRep R' i.1.1 (i.2.val + 1) (o : Ql l) := fun i =>
    (NormFunctor.TrivialLevelPlacesOver.seed_val hm hs hE i.1.1 i.1.2 ⟨y i.1.1, hy0 _, hyK _ i.1.2⟩ _ i.2.2).imp fun _ h => h.2
  choose θ' hT using key
  exact ⟨θ', hT⟩

end ExistsIntegralHeckeValues
end NearbyCycles
end
end
