import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Statements
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.MatrixFrames
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
section
open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace TwistedComplexByRepresentation
open LocallySymmetricDeRham (RepComplex Acyc RetractAcyclic Cmp)
variable {Γ δ : Type} [Group Γ] [Fintype δ] [DecidableEq δ]
def twR (M : Rep.{0} ℂ Γ) (U : Γ →* Matrix δ δ ℂ) : Representation ℂ Γ (δ → M) where
  toFun γ :=
    { toFun := fun F a => ∑ b, U γ a b • M.ρ γ (F b)
      map_add' := fun F F' => by funext a; simp [Finset.sum_add_distrib, smul_add]
      map_smul' := fun s F => by funext a; simp [Finset.smul_sum, smul_comm s] }
  map_one' := LinearMap.ext fun F => funext fun a => by
    simp [Matrix.one_apply, ite_smul]
  map_mul' x y := LinearMap.ext fun F => funext fun a => by
    show ∑ b, U (x * y) a b • M.ρ (x * y) (F b) = ∑ e, U x a e • M.ρ x (∑ b, U y e b • M.ρ y (F b))
    simp only [map_mul, Matrix.mul_apply, Module.End.mul_apply, map_sum, map_smul, Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
theorem twistRep_apply₄ (M : Rep.{0} ℂ Γ) (U : Γ →* Matrix δ δ ℂ) (γ : Γ) (F : δ → M) (a : δ) :
    twR M U γ F a = ∑ b, U γ a b • M.ρ γ (F b) := rfl
abbrev twX (M : Rep.{0} ℂ Γ) (U : Γ →* Matrix δ δ ℂ) : Rep.{0} ℂ Γ := Rep.of (twR M U)
def mapL {M N : Rep.{0} ℂ Γ} (e : M ⟶ N) : (δ → M) →ₗ[ℂ] (δ → N) where
  toFun F a := e.hom (F a)
  map_add' F F' := by funext a; simp
  map_smul' s F := by funext a; simp
theorem mapL_apply {M N : Rep.{0} ℂ Γ} (e : M ⟶ N) (F : δ → M) (a : δ) : mapL e F a = e.hom (F a) := rfl
def twMap {M N : Rep.{0} ℂ Γ} (e : M ⟶ N) (U : Γ →* Matrix δ δ ℂ) : twX M U ⟶ twX N U :=
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap (twR M U) (twR N U) (mapL e) fun γ F => by
    funext a
    simp only [mapL_apply, twistRep_apply₄, map_sum, map_smul, Rep.hom_comm_apply])
theorem twMap_apply {M N : Rep.{0} ℂ Γ} (e : M ⟶ N) (U : Γ →* Matrix δ δ ℂ) (F : δ → M) (a : δ) :
    (twMap e U).hom F a = e.hom (F a) := rfl
def tw (R : RepComplex ℂ Γ) (U : Γ →* Matrix δ δ ℂ) : RepComplex ℂ Γ where
  X k := twX (R.X k) U
  d k := twMap (R.d k) U
  sq k v := funext fun a => R.sq k (v a)
theorem acyc_tw (hA : RetractAcyclic) (M : Rep.{0} ℂ Γ) (U : Γ →* Matrix δ δ ℂ) (σ : (Γ → M) →+ M) (hs : ∀ (s : ℂ) F, σ (s • F) = s • σ F)
    (he : ∀ (F : Γ → M) γ₀, σ (fun γ => M.ρ γ₀ (F (γ₀⁻¹ * γ))) = M.ρ γ₀ (σ F)) (h1 : ∀ v, σ (fun _ => v) = v) :
    Acyc (twX M U) := by
  let σ' : (Γ → twX M U) →+ twX M U := AddMonoidHom.mk' (fun F a => σ (fun γ => (F γ : δ → M) a))
    fun F F' => funext fun a => map_add σ (fun γ => (F γ : δ → M) a) (fun γ => (F' γ : δ → M) a)
  refine hA ℂ Γ (twX M U) σ' (fun F γ₀ => ?_) fun v => funext fun a => h1 _
  funext a
  show σ (fun γ => ∑ b, U γ₀ a b • M.ρ γ₀ ((F (γ₀⁻¹ * γ) : δ → M) b)) = ∑ b, U γ₀ a b • M.ρ γ₀ (σ fun γ => (F γ : δ → M) b)
  have e : (fun γ => ∑ b, U γ₀ a b • M.ρ γ₀ ((F (γ₀⁻¹ * γ) : δ → M) b)) =
      ∑ b, U γ₀ a b • fun γ => M.ρ γ₀ ((F (γ₀⁻¹ * γ) : δ → M) b) := by
    funext γ; simp [Finset.sum_apply]
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hs, he (fun γ => (F γ : δ → M) b)]
theorem cmp_tw (hCmp : Cmp) (R R' : RepComplex ℂ Γ) (f : ∀ k, R.X k ⟶ R'.X k) (U : Γ →* Matrix δ δ ℂ)
    (hf : ∀ k v, (f (k + 1)).hom ((R.d k).hom v) = (R'.d k).hom ((f k).hom v))
    (hA : ∀ k, Acyc (twX (R.X k) U) ∧ Acyc (twX (R'.X k) U))
    (hR : ∀ k v, (R.d (k + 1)).hom v = 0 → v ∈ Set.range (R.d k).hom)
    (hR' : ∀ k v, (R'.d (k + 1)).hom v = 0 → v ∈ Set.range (R'.d k).hom)
    (h0 : ∀ v, (R.d 0).hom v = 0 → (f 0).hom v = 0 → v = 0)
    (h0' : ∀ v', (R'.d 0).hom v' = 0 → ∃ v, (R.d 0).hom v = 0 ∧ (f 0).hom v = v') (k : ℕ)
    (v : δ → R.X (k + 1)) (u' : δ → R'.X k) (hv : ∀ γ, twR (R.X (k + 1)) U γ v = v) (hd : ∀ a, (R.d (k + 1)).hom (v a) = 0)
    (hu : ∀ γ, twR (R'.X k) U γ u' = u') (hdu : ∀ a, (R'.d k).hom (u' a) = (f (k + 1)).hom (v a)) :
    ∃ u : δ → R.X k, (∀ γ, twR (R.X k) U γ u = u) ∧ ∀ a, (R.d k).hom (u a) = v a := by
  have key := hCmp Γ (tw R U) (tw R' U) (fun k => twMap (f k) U) (fun k v => funext fun a => hf k (v a)) hA
    (fun k v hv => by
      have : ∀ a, ∃ w, (R.d k).hom w = (v : δ → R.X (k + 1)) a := fun a => hR k _ (congrFun hv a)
      choose w hw using this
      exact ⟨w, funext hw⟩)
    (fun k v hv => by
      have : ∀ a, ∃ w, (R'.d k).hom w = (v : δ → R'.X (k + 1)) a := fun a => hR' k _ (congrFun hv a)
      choose w hw using this
      exact ⟨w, funext hw⟩)
    (fun v h1 h2 => funext fun a => h0 _ (congrFun h1 a) (congrFun h2 a))
    (fun v' h1 => by
      have : ∀ a, ∃ w, (R.d 0).hom w = 0 ∧ (f 0).hom w = (v' : δ → R'.X 0) a := fun a => h0' _ (congrFun h1 a)
      choose w hw1 hw2 using this
      exact ⟨w, funext hw1, funext hw2⟩)
  obtain ⟨u, hu1, hu2⟩ := key.2 k v u' hv (funext hd) hu (funext hdu)
  exact ⟨u, hu1, fun a => congrFun hu2 a⟩
end TwistedComplexByRepresentation
end AutomorphicCohomology
end
end
section
open IwahoriModel (Rank)
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (EvenUnitaryIndex EvenFormMatrix)
open UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.IntegralHermitianFactorization
variable [Rank]
def MatrixWithHermitianInvolution (A : Type) : Type := Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) A
section ms
variable {A : Type} [CommRing A] [StarRing A]
instance : Ring (MatrixWithHermitianInvolution A) := inferInstanceAs (Ring (Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) A))
instance {R : Type} [CommRing R] [Algebra R A] : Algebra R (MatrixWithHermitianInvolution A) := inferInstanceAs (Algebra R (Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) A))
abbrev MatrixWithHermitianInvolution.m (x : MatrixWithHermitianInvolution A) : Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) A := x
instance : StarRing (MatrixWithHermitianInvolution A) where
  star x := EvenFormMatrix Rank.r A * x.mᴴ * EvenFormMatrix Rank.r A
  star_involutive x := by
    show EvenFormMatrix Rank.r A * (EvenFormMatrix Rank.r A * x.mᴴ * EvenFormMatrix Rank.r A)ᴴ * EvenFormMatrix Rank.r A = x.m
    simp only [Matrix.conjTranspose_mul, UnitaryLift.evenFormMatrix_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, UnitaryLift.evenFormMatrix_mul_self,
      Matrix.mul_one]
    rw [← Matrix.mul_assoc, UnitaryLift.evenFormMatrix_mul_self, Matrix.one_mul]
  star_mul x y := by
    show EvenFormMatrix Rank.r A * (x.m * y.m)ᴴ * EvenFormMatrix Rank.r A = EvenFormMatrix Rank.r A * y.mᴴ * EvenFormMatrix Rank.r A * (EvenFormMatrix Rank.r A * x.mᴴ * EvenFormMatrix Rank.r A)
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (EvenFormMatrix Rank.r A) (EvenFormMatrix Rank.r A), UnitaryLift.evenFormMatrix_mul_self, Matrix.one_mul]
  star_add x y := by
    show EvenFormMatrix Rank.r A * (x.m + y.m)ᴴ * EvenFormMatrix Rank.r A = EvenFormMatrix Rank.r A * x.mᴴ * EvenFormMatrix Rank.r A + EvenFormMatrix Rank.r A * y.mᴴ * EvenFormMatrix Rank.r A
    rw [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
end ms
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
instance : StarModule E (MatrixWithHermitianInvolution E) := ⟨fun r x => by
  show EvenFormMatrix Rank.r E * (r • x.m)ᴴ * EvenFormMatrix Rank.r E = star r • (EvenFormMatrix Rank.r E * x.mᴴ * EvenFormMatrix Rank.r E)
  rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]⟩
instance : FiniteDimensional E (MatrixWithHermitianInvolution E) := inferInstanceAs (FiniteDimensional E (Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) E))
def TensorMatrixAlgEquiv (A : Type) [CommRing A] [Algebra E A] : A ⊗[E] MatrixWithHermitianInvolution E ≃ₐ[A] Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) A :=
  AlgEquiv.ofRingEquiv (f := (matrixEquivTensor (EvenUnitaryIndex Rank.r) E A).symm.toRingEquiv) fun a => by
    show (matrixEquivTensor (EvenUnitaryIndex Rank.r) E A).symm (a ⊗ₜ 1) = _
    rw [matrixEquivTensor_apply_symm, Matrix.map_one _ (map_zero _) (map_one _), Algebra.algebraMap_eq_smul_one]
theorem tensorMatrixAlgEquiv_tmul (A : Type) [CommRing A] [Algebra E A] (a : A) (m : MatrixWithHermitianInvolution E) :
    TensorMatrixAlgEquiv A (a ⊗ₜ m) = a • m.m.map (algebraMap E A) := rfl
instance instIsModuleTopologyAdelic : IsModuleTopology (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (FiniteAdelicAlgebra E (MatrixWithHermitianInvolution E)) := ⟨rfl⟩
instance instIsModuleTopologyOverRing (A : Type) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    IsModuleTopology A (Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) A) :=
  inferInstanceAs (IsModuleTopology A (EvenUnitaryIndex Rank.r → EvenUnitaryIndex Rank.r → A))
theorem tensorMatrixAlgEquiv_star (x : FiniteAdelicAlgebra E (MatrixWithHermitianInvolution E)) : TensorMatrixAlgEquiv (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star x) = EvenFormMatrix Rank.r _ * (TensorMatrixAlgEquiv (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x)ᴴ * EvenFormMatrix Rank.r _ := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [star_add, map_add, map_add, hx, hy, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
  | tmul a m =>
    rw [TensorProduct.star_tmul, tensorMatrixAlgEquiv_tmul, tensorMatrixAlgEquiv_tmul]
    show star a • (EvenFormMatrix Rank.r E * m.mᴴ * EvenFormMatrix Rank.r E).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) =
      EvenFormMatrix Rank.r _ * (a • m.m.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))ᴴ * EvenFormMatrix Rank.r _
    rw [Matrix.map_mul, Matrix.map_mul, UnitaryLift.evenFormMatrix_map, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.conjTranspose_map _ MatrixAlgebraFrames.alg_star]
def eG : FiniteAdelicUnits₃ E (MatrixWithHermitianInvolution E) ≃ₜ* GL (EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := MatrixAlgebraFrames.hU (TensorMatrixAlgEquiv (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
theorem unitary_condition_left_iff_right {A : Type} [CommRing A] [StarRing A] (M : Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) A) :
    EvenFormMatrix Rank.r _ * Mᴴ * EvenFormMatrix Rank.r _ * M = 1 ↔ M * EvenFormMatrix Rank.r _ * Mᴴ = EvenFormMatrix Rank.r _ := by
  constructor
  · intro h
    have h' := mul_eq_one_comm.1 h
    calc M * EvenFormMatrix Rank.r _ * Mᴴ = M * (EvenFormMatrix Rank.r _ * Mᴴ * EvenFormMatrix Rank.r _) * EvenFormMatrix Rank.r _ := by
          simp only [Matrix.mul_assoc, UnitaryLift.evenFormMatrix_mul_self, Matrix.mul_one]
      _ = EvenFormMatrix Rank.r _ := by rw [h', Matrix.one_mul]
  · intro h
    refine mul_eq_one_comm.1 ?_
    calc M * (EvenFormMatrix Rank.r _ * Mᴴ * EvenFormMatrix Rank.r _) = (M * EvenFormMatrix Rank.r _ * Mᴴ) * EvenFormMatrix Rank.r _ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h, UnitaryLift.evenFormMatrix_mul_self]
theorem star_mul_self_eq_one_iff_mem_unitary (x : FiniteAdelicUnits₃ E (MatrixWithHermitianInvolution E)) : star x * x = 1 ↔ eG x ∈ UnitaryLift.EvenUnitaryGroup Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := by
  change _ ↔ (TensorMatrixAlgEquiv (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val) * EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (TensorMatrixAlgEquiv (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val)ᴴ = EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
  rw [← unitary_condition_left_iff_right, ← tensorMatrixAlgEquiv_star, ← map_mul]
  have e : star x * x = 1 ↔ star x.val * x.val = 1 :=
    ⟨fun h => by show (star x * x).val = (1 : FiniteAdelicUnits₃ E (MatrixWithHermitianInvolution E)).val; rw [h], fun h => Units.ext h⟩
  rw [e]
  exact ⟨fun h => by rw [h, map_one], fun h => (TensorMatrixAlgEquiv (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).injective (by rw [h, map_one])⟩
def eGF : FiniteAdelicUnitaryGroup₃ E (MatrixWithHermitianInvolution E) ≃ₜ* UnitaryLift.EvenUnitaryGroup Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) where
  toFun x := ⟨eG x.1, (star_mul_self_eq_one_iff_mem_unitary x.1).1 x.2⟩
  invFun g := ⟨eG.symm g.1, (star_mul_self_eq_one_iff_mem_unitary _).2 (by rw [ContinuousMulEquiv.apply_symm_apply]; exact g.2)⟩
  left_inv x := Subtype.ext (eG.symm_apply_apply x.1)
  right_inv g := Subtype.ext (eG.apply_symm_apply g.1)
  map_mul' x y := Subtype.ext (map_mul eG x.1 y.1)
  continuous_toFun := ((map_continuous eG).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((map_continuous eG.symm).comp continuous_subtype_val).subtype_mk _
theorem finiteAdelicUnitaryEquiv_val (x : FiniteAdelicUnitaryGroup₃ E (MatrixWithHermitianInvolution E)) : (eGF x).1.val = TensorMatrixAlgEquiv (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.1.val := rfl
theorem mem_unitary_iff_mem_unitaryGroup (b : (MatrixWithHermitianInvolution E)ˣ) : b ∈ UnitarySubgroupOfUnits (MatrixWithHermitianInvolution E) ↔ (show GL (EvenUnitaryIndex Rank.r) E from b) ∈ UnitaryLift.UG (EvenFormMatrix Rank.r E) := by
  set M : Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) E := b.val with hM
  have e : b ∈ UnitarySubgroupOfUnits (MatrixWithHermitianInvolution E) ↔ EvenFormMatrix Rank.r E * Mᴴ * EvenFormMatrix Rank.r E * M = 1 :=
    ⟨fun h => by have := congrArg Units.val (show star b * b = 1 from h); exact this,
      fun h => show star b * b = 1 from Units.ext h⟩
  rw [e, unitary_condition_left_iff_right]
  rfl
def eQ : UnitarySubgroupOfUnits (MatrixWithHermitianInvolution E) ≃* UnitaryLift.EvenUnitaryGroup Rank.r E where
  toFun b := ⟨(b.1 : GL (EvenUnitaryIndex Rank.r) E), (mem_unitary_iff_mem_unitaryGroup _).1 b.2⟩
  invFun b := ⟨(b.1 : (MatrixWithHermitianInvolution E)ˣ), (mem_unitary_iff_mem_unitaryGroup _).2 b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
theorem eQ_val (b : UnitarySubgroupOfUnits (MatrixWithHermitianInvolution E)) : (eQ b).1.val = b.1.val := rfl
theorem finiteAdelicUnitaryEquiv_rational (b : UnitarySubgroupOfUnits (MatrixWithHermitianInvolution E)) : eGF (rationalUnitaryInclusion b) = IwahoriModel.VH.rationalToAdelicUnitary₂ E (eQ b) := by
  refine Subtype.ext (Units.ext ?_)
  rw [finiteAdelicUnitaryEquiv_val]
  show TensorMatrixAlgEquiv (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ b.1.val) = (b.1.val : Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) E).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
  rw [tensorMatrixAlgEquiv_tmul, one_smul]
end AutomorphicCohomology.IntegralHermitianFactorization
end
end
section
open scoped Classical Topology
open NumberField MeasureTheory Filter
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DegreeProjectionDecomposition
section deg
variable {A Gf ι δ : Type} [Group Gf] [Fintype ι] [Fintype δ] {M : Rp Gf} (h : M.Y →ₗ[ℂ] Frm A Gf ι δ)
def FormDegreeVectors (k : ℕ) : Submodule ℂ M.Y where
  carrier := {y | HasFormDegree k (h y)}
  add_mem' := fun {a b} ha hb x P e => by
    rw [map_add]; show h a x P + h b x P = 0; rw [ha x P e, hb x P e, add_zero]
  zero_mem' := fun x P e => by rw [map_zero]; rfl
  smul_mem' := fun c a ha x P e => by
    rw [map_smul]; show c • h a x P = 0; rw [ha x P e, smul_zero]
variable {h} (inj : Function.Injective h) (eqv : ∀ u y (x : A × Gf), h (M.π u y) x = h y (x.1, x.2 * u))
  (cm : ∀ y k, ∃ y', h y' = fun x P => if P.1.card = k then h y x P else 0)
include eqv in
theorem degreePart_invariant (k : ℕ) (g : Gf) (y : M.Y) (hy : y ∈ FormDegreeVectors h k) : M.π g y ∈ FormDegreeVectors h k := fun x P e => by
  rw [eqv]; exact hy _ P e
theorem choose_degreeComponent_spec (y : M.Y) (k : ℕ) (x : A × Gf) (P : Finset ι × δ) :
    h (cm y k).choose x P = if P.1.card = k then h y x P else 0 :=
  congrFun (congrFun (cm y k).choose_spec x) P
def pk (k : ℕ) : Module.End ℂ M.Y where
  toFun y := (cm y k).choose
  map_add' a b := inj (by
    funext x P
    refine Eq.trans ?_ (congrFun (congrFun (map_add h (cm a k).choose (cm b k).choose) x) P).symm
    show h (cm (a + b) k).choose x P = h (cm a k).choose x P + h (cm b k).choose x P
    rw [choose_degreeComponent_spec cm, choose_degreeComponent_spec cm, choose_degreeComponent_spec cm, show h (a + b) x P = h a x P + h b x P from congrFun (congrFun (map_add h a b) x) P]
    split_ifs
    · rfl
    · simp)
  map_smul' c a := inj (by
    funext x P
    refine Eq.trans ?_ (congrFun (congrFun (map_smul h c (cm a k).choose) x) P).symm
    show h (cm (c • a) k).choose x P = c • h (cm a k).choose x P
    rw [choose_degreeComponent_spec cm, choose_degreeComponent_spec cm, show h (c • a) x P = c • h a x P from congrFun (congrFun (map_smul h c a) x) P]
    split_ifs
    · rfl
    · simp)
theorem degreeProjection_spec (k : ℕ) (y : M.Y) (x : A × Gf) (P : Finset ι × δ) : h (pk inj cm k y) x P = if P.1.card = k then h y x P else 0 :=
  choose_degreeComponent_spec cm y k x P
theorem degreeProjection_mem (k : ℕ) (y : M.Y) : pk inj cm k y ∈ FormDegreeVectors h k := fun x P e => by
  rw [degreeProjection_spec, if_neg e]
theorem degreeProjection_eq_self_of_mem (k : ℕ) (y : M.Y) (hy : y ∈ FormDegreeVectors h k) : pk inj cm k y = y := inj (by
  funext x P
  rw [degreeProjection_spec]
  split_ifs with e
  · rfl
  · exact (hy x P e).symm)
include eqv in
theorem degreeProjection_equivariant (k : ℕ) (g : Gf) (y : M.Y) : pk inj cm k (M.π g y) = M.π g (pk inj cm k y) := inj (by
  funext x P
  rw [degreeProjection_spec, eqv, eqv, degreeProjection_spec])
theorem sum_degreeProjection (y : M.Y) : ∑ j : Fin (Fintype.card ι + 1), pk inj cm j.val y = y := inj (by
  funext x P
  rw [map_sum]
  have e : (∑ j : Fin (Fintype.card ι + 1), h (pk inj cm j.val y)) x P =
      ∑ j : Fin (Fintype.card ι + 1), h (pk inj cm j.val y) x P := by
    simp only [Finset.sum_apply]
  rw [e]
  simp only [degreeProjection_spec]
  have hc : P.1.card < Fintype.card ι + 1 := Nat.lt_succ_of_le (Finset.card_le_univ P.1)
  rw [Finset.sum_eq_single (⟨P.1.card, hc⟩ : Fin (Fintype.card ι + 1))]
  · simp
  · intro b _ hb
    exact if_neg fun q => hb (Fin.ext q.symm)
  · simp)
end deg
end DegreeProjectionDecomposition
end AutomorphicCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace AnnihilationTransport
open ArithmeticGroupCohomology

variable {Λ T 𝒢 : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group 𝒢] {L : Level Λ 𝒢}

theorem kills_equiv {M M' : Type} [AddCommGroup M] [Module T M] [AddCommGroup M'] [Module T M'] (u : M ≃ₗ[T] M')
    (c : T) (h : ∀ x : M, c • x = 0) (y : M') : c • y = 0 := by
  apply u.symm.injective; rw [map_smul, h, map_zero]

theorem kills_triv {Γ : Type} [Group Γ] (a : L.Act T) (ι : Γ →* 𝒢) (b : ℕ) (c : T)
    (h : ∀ x : coh a Λ ι b, c • x = 0) (x : coefficientCohomology a (1 : Representation Λ Γ Λ) ι b) : c • x = 0 := h x

theorem kills_triv' {Γ : Type} [Group Γ] (a : L.Act T) (ι : Γ →* 𝒢) (b : ℕ) (c : T)
    (h : ∀ x : coefficientCohomology a (1 : Representation Λ Γ Λ) ι b, c • x = 0) (x : coh a Λ ι b) : c • x = 0 := h x

theorem kills_grp {Γ₁ Γ₂ N : Type} [Group Γ₁] [Group Γ₂] [AddCommGroup N] [Module Λ N] (a : L.Act T)
    (φ : Γ₁ ≃* Γ₂) (ι₁ : Γ₁ →* 𝒢) (ι₂ : Γ₂ →* 𝒢) (hι : ∀ g, ι₁ g = ι₂ (φ g)) (b : ℕ) (c : T)
    (h : ∀ x : coh a N ι₂ b, c • x = 0) (x : coh a N ι₁ b) : c • x = 0 := by
  let e' : (coef a N ι₁).V ≃ₗ[T] (coef a N ι₂).V := LinearEquiv.refl T (ArithmeticGroupCohomology.Fn a N)
  have he : ∀ g, e'.toLinearMap ∘ₗ (coef a N ι₁).ρ g = (coef a N ι₂).ρ (φ g) ∘ₗ e'.toLinearMap := by
    intro g; apply LinearMap.ext; intro f
    exact ArithmeticGroupCohomology.Fn.ext (a := a) (N := N) fun y => by
      show ArithmeticGroupCohomology.Fn.val (a := a) f ((ι₁ g)⁻¹ * y) = ArithmeticGroupCohomology.Fn.val (a := a) f ((ι₂ (φ g))⁻¹ * y)
      rw [hι]
  let I := groupCohomology.mapIso (A := coef a N ι₂) (B := coef a N ι₁) φ e' he b
  exact kills_equiv I.toLinearEquiv.symm c h x

theorem kills_sub {Γ N : Type} [Group Γ] [AddCommGroup N] [Module Λ N] (a : L.Act T) (ι : Γ →* 𝒢)
    {H K : Subgroup Γ} (hHK : H ≤ K) (b : ℕ) (c : T) (h : ∀ x : coh a N (ι.comp H.subtype) b, c • x = 0) :
    ∀ x : coh a N ((ι.comp K.subtype).comp (H.subgroupOf K).subtype) b, c • x = 0 :=
  kills_grp a (Subgroup.subgroupOfEquivOfLe hHK) _ _ (fun g => rfl) b c h

end AnnihilationTransport
end AutomorphicCohomology
end
end
