import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Datum
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Group.Matrix

noncomputable section

namespace SteinbergRankThree

open Module TensorProduct Topology

abbrev M3 (K : Type*) := Matrix (Fin 3) (Fin 3) K

variable [Datum]

theorem exists_basisD : ∃ b : Basis (Fin 9) E D, ∀ i j k, IsIntegral ℤ (b.repr (b i * b j) k) := by
  let b := finBasisOfFinrankEq E D finrank_D
  classical
  have : Algebra.IsAlgebraic ℤ E := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance
  obtain ⟨n, z, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ
    (Finset.univ.image fun p : Fin 9 × Fin 9 × Fin 9 => b.repr (b p.1 * b p.2.1) p.2.2)
  have z' : (n : E) ≠ 0 := by exact_mod_cast z
  refine ⟨b.unitsSMul fun _ => .mk0 _ z', fun i j k => ?_⟩
  convert h _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j, k))) using 1
  simp [Basis.unitsSMul_apply, Units.smul_def, z']

def basisD : Basis (Fin 9) E D := exists_basisD.choose

theorem isIntegral_basisD (i j k) : IsIntegral ℤ (basisD.repr (basisD i * basisD j) k) := exists_basisD.choose_spec i j k

def divisionReducedTrace : D →ₗ[E] E := (3 : E)⁻¹ • (LinearMap.trace E D ∘ₗ (Algebra.lmul E D).toLinearMap)

variable (R : Type) {S A : Type} [CommRing R] [Algebra E R] [CommRing S] [Ring A]

def Alg : Type := R ⊗[E] D

instance : Ring (Alg R) := inferInstanceAs (Ring (R ⊗[E] D))
instance : Algebra R (Alg R) := inferInstanceAs (Algebra R (R ⊗[E] D))

namespace Alg

def of : D →+* Alg R := (Algebra.TensorProduct.includeRight (R := E) (A := R) (B := D)).toRingHom

def basis : Basis (Fin 9) R (Alg R) := Algebra.TensorProduct.basis R basisD

instance instFinite : Module.Finite R (Alg R) := .of_basis (basis R)
instance instFree : Module.Free R (Alg R) := .of_basis (basis R)

variable {R}

@[simp] theorem of_algebraMap (a : E) : of R (algebraMap E D a) = algebraMap R _ (algebraMap E R a) :=
  (Algebra.TensorProduct.includeRight (R := E) (A := R) (B := D)).commutes a

theorem smul_of (r : R) (d : D) : r • of R d = r ⊗ₜ[E] d := show r • ((1 : R) ⊗ₜ[E] d) = r ⊗ₜ[E] d by rw [smul_tmul', smul_eq_mul, mul_one]
theorem of_smul (a : E) (x : D) : of R (a • x) = algebraMap E R a • of R x := by simp [Algebra.smul_def]
theorem basis_apply (i) : basis R i = of R (basisD i) := Algebra.TensorProduct.basis_apply (A := R) basisD i

@[simp] theorem repr_of (x : D) (i) : (basis R).repr (of R x) i = algebraMap E R (basisD.repr x i) := by
  conv_lhs => rw [← basisD.sum_repr x, map_sum]
  simp only [of_smul, ← basis_apply, Basis.repr_sum_self]

@[elab_as_elim] theorem induction {P : Alg R → Prop} (smul : ∀ (r : R) d, P (r • of R d)) (add : ∀ x y, P x → P y → P (x + y)) (x) : P x := by
  rw [← (basis R).sum_repr x]
  exact Finset.sum_induction _ P add (by simpa using smul 0 0) fun i _ => basis_apply (R := R) i ▸ smul _ _

def lift [Algebra S A] (φ : R →+* S) (ρ : D →+* A) (h : ∀ a, ρ (algebraMap E D a) = algebraMap S A (φ (algebraMap E R a))) : Alg R →+* A :=
  letI : Algebra E A := Algebra.compHom A (φ.comp (algebraMap E R))
  (Algebra.TensorProduct.lift (R := E) (S := E) (A := R) (B := D) ⟨(algebraMap S A).comp φ, fun _ => rfl⟩ ⟨ρ, h⟩
    fun _ _ => Algebra.commutes _ _).toRingHom

theorem lift_smul_of [Algebra S A] (φ : R →+* S) (ρ : D →+* A) (h) (r : R) (x) : lift φ ρ h (r • of R x) = φ r • ρ x := by
  rw [smul_of, Algebra.smul_def]; rfl

@[simp] theorem lift_of [Algebra S A] (φ : R →+* S) (ρ : D →+* A) (h x) : lift φ ρ h (of R x) = ρ x := by simpa using lift_smul_of φ ρ h 1 x

@[simp] theorem lift_algebraMap [Algebra S A] (φ : R →+* S) (ρ : D →+* A) (h r) : lift φ ρ h (algebraMap R _ r) = algebraMap S A (φ r) := by
  simpa [Algebra.smul_def] using lift_smul_of φ ρ h r 1

@[simp] theorem lift_smul [Algebra S A] (φ : R →+* S) (ρ : D →+* A) (h) (r : R) (x) : lift φ ρ h (r • x) = φ r • lift φ ρ h x := by simp [Algebra.smul_def]

section
variable [Algebra E S] (φ : R →ₐ[E] S)

def map : Alg R →+* Alg S := lift φ.toRingHom (of S) (by simp)

@[simp] theorem map_of (x) : map φ (of R x) = of S x := lift_of ..
@[simp] theorem map_algebraMap (r) : map φ (algebraMap R _ r) = algebraMap S _ (φ r) := lift_algebraMap ..
@[simp] protected theorem map_smul (r : R) (x) : map φ (r • x) = φ r • map φ x := lift_smul ..
@[simp] theorem repr_map (x i) : (basis S).repr (map φ x) i = φ ((basis R).repr x i) := by induction x using induction <;> simp [*]

end

end Alg

variable {R}

def trd : Alg R →ₗ[R] R := (Alg.basis R).constr R fun i => algebraMap E R (divisionReducedTrace (basisD i))

@[simp] theorem reducedTrace_of (x : D) : trd (Alg.of R x) = algebraMap E R (divisionReducedTrace x) := by
  conv_rhs => rw [← basisD.sum_repr x, map_sum, map_sum]
  simp [trd]

@[simp] theorem divisionReducedTrace_one : divisionReducedTrace 1 = 3 := by
  rw [divisionReducedTrace, LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, LinearMap.trace_one, finrank_D]; norm_num

theorem divisionReducedTrace_comm (x y : D) : divisionReducedTrace (x * y) = divisionReducedTrace (y * x) := by
  simp only [divisionReducedTrace, LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]; rw [LinearMap.trace_mul_comm]

theorem eq_zero_of_divisionReducedTrace {x : D} (h : ∀ y, divisionReducedTrace (x * y) = 0) : x = 0 := by_contra fun n => by simpa [n] using h x⁻¹

theorem exists_eq_divisionReducedTrace (f : D →ₗ[E] E) : ∃ c, ∀ x, f x = divisionReducedTrace (c * x) := by
  have i : Function.Injective ((LinearMap.mul E D).compr₂ divisionReducedTrace) :=
    (injective_iff_map_eq_zero _).2 fun x h => eq_zero_of_divisionReducedTrace fun y => LinearMap.congr_fun h y
  obtain ⟨c, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq (K := E) (V := D)).symm).1 i f
  exact ⟨c, fun _ => rfl⟩

theorem trace_unique {V : Type*} [AddCommGroup V] [Module E V] (f : D →ₗ[E] V) (h : ∀ x y, f (x * y) = f (y * x)) (x) :
    (3 : E) • f x = divisionReducedTrace x • f 1 := by
  rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff E]; intro φ
  obtain ⟨c, e⟩ := exists_eq_divisionReducedTrace (φ ∘ₗ f)
  simp only [LinearMap.comp_apply] at e
  obtain ⟨a, rfl⟩ := (Algebra.IsCentral.mem_center_iff E (x := c)).1 <| Subalgebra.mem_center_iff.2 fun x =>
    sub_eq_zero.1 <| eq_zero_of_divisionReducedTrace fun y => by rw [sub_mul, map_sub, mul_assoc, divisionReducedTrace_comm, mul_assoc, mul_assoc, ← e, ← e, h, sub_self]
  simp only [← Algebra.smul_def, map_smul] at e
  simp only [map_sub, map_smul, e, divisionReducedTrace_one, smul_eq_mul]; ring

@[simp] theorem reducedTrace_one₂ : trd (1 : Alg R) = 3 := by rw [← map_one (Alg.of R), reducedTrace_of, divisionReducedTrace_one, map_ofNat]

theorem reducedTrace_comm (x y : Alg R) : trd (x * y) = trd (y * x) := by
  induction x using Alg.induction with
  | add => simp [add_mul, mul_add, *]
  | smul r x => induction y using Alg.induction with
    | add _ _ a b => simp only [add_mul, mul_add, map_add, a, b]
    | smul s y => simp only [smul_mul_smul_comm, ← map_mul, map_smul, reducedTrace_of, divisionReducedTrace_comm x, mul_comm r]

@[simp] theorem reducedTrace_map [Algebra E S] (φ : R →ₐ[E] S) (x) : trd (Alg.map φ x) = φ (trd x) := by induction x using Alg.induction <;> simp [*]

def reducedMiddleCoeff (x : Alg R) : R := algebraMap E R 2⁻¹ * (trd x ^ 2 - trd (x ^ 2))

def Alg.newton (x : Alg R) : R := algebraMap E R 6⁻¹ * (trd x ^ 3 - 3 * trd x * trd (x ^ 2) + 2 * trd (x ^ 3))

theorem algebraMap_inv_mul (n : ℕ) [n.AtLeastTwo] : algebraMap E R (OfNat.ofNat n)⁻¹ * OfNat.ofNat n = 1 := by
  rw [← map_ofNat (algebraMap E R) n, ← map_mul, inv_mul_cancel₀ (OfNat.ofNat_ne_zero n), map_one]

section
variable {K : Type} [CommRing K] (ρ : Alg R →+* M3 K) (φ : R →+* K) (h : ∀ r, ρ (algebraMap R _ r) = algebraMap K _ (φ r)) (x : Alg R)
include h

theorem Alg.hom_smul (r : R) : ρ (r • x) = φ r • ρ x := by simp [Algebra.smul_def, h]

theorem trace_eq_reducedTrace : (ρ x).trace = φ (trd x) := by
  induction x using Alg.induction with
  | add => simp [*]
  | smul r x =>
    let := (φ.comp (algebraMap E R)).toAlgebra
    have := trace_unique (V := K) ⟨⟨fun x => (ρ (Alg.of R x)).trace, by simp⟩, fun a x => by
      simp only [Alg.of_smul, Alg.hom_smul ρ φ h, Matrix.trace_smul]; rfl⟩ (fun x y => by simpa using Matrix.trace_mul_comm _ _) x
    have e : (ρ (Alg.of R x)).trace = φ (algebraMap E R (divisionReducedTrace x)) := smul_right_injective K (three_ne_zero (α := E)) <| this.trans <| by
      simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_ofNat, mul_comm]
    simp [Alg.hom_smul ρ φ h, e]

theorem det_eq_newton : (ρ x).det = φ x.newton := by
  have e := congrArg φ (algebraMap_inv_mul (R := R) 6)
  simp only [Alg.newton, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, ← trace_eq_reducedTrace ρ φ h] at e ⊢
  rw [← one_mul (ρ x).det, ← e, mul_assoc]; congr 1
  simp only [Matrix.det_fin_three, Matrix.trace_fin_three, pow_three, sq, Matrix.mul_apply, Fin.sum_univ_three]; ring

theorem trace_adjugate_eq_reducedMiddleCoeff : (ρ x).adjugate.trace = φ (reducedMiddleCoeff x) := by
  have e := congrArg φ (algebraMap_inv_mul (R := R) 2)
  simp only [reducedMiddleCoeff, map_mul, map_sub, map_pow, map_ofNat, map_one, ← trace_eq_reducedTrace ρ φ h] at e ⊢
  rw [← one_mul (ρ x).adjugate.trace, ← e, mul_assoc]; congr 1
  simp [Matrix.adjugate_fin_three, Matrix.trace_fin_three, sq, Matrix.mul_apply, Fin.sum_univ_three]; ring

end

variable (R) in
theorem Alg.exists_matrices : ∃ (K : Type) (_ : CommRing K) (ρ : Alg R →+* M3 K) (φ : R →+* K),
    (∀ r, ρ (algebraMap R _ r) = algebraMap K _ (φ r)) ∧ Function.Injective φ := by
  let := embL.toAlgebra
  refine ⟨R ⊗[E] ℚ_[ℓ], inferInstance, lift (Algebra.TensorProduct.includeLeft (R := E) (S := E) (A := R) (B := ℚ_[ℓ])).toRingHom
    ((Algebra.TensorProduct.includeRight (R := E) (A := R) (B := ℚ_[ℓ])).toRingHom.mapMatrix.comp matL) fun a => ?_, _, lift_algebraMap _ _ _,
    Algebra.TensorProduct.includeLeft_injective embL.injective⟩
  ext i j
  simp only [RingHom.comp_apply, matL_algebraMap, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply]
  split
  · exact (Algebra.TensorProduct.includeRight (R := E) (A := R) (B := ℚ_[ℓ])).commutes a
  · exact map_zero _

theorem Alg.exists_repr_eq (i) : ∃ c : D, ∀ (R : Type) [CommRing R] [Algebra E R] (x : Alg R), (basis R).repr x i = trd (x * of R c) := by
  obtain ⟨c, h⟩ := exists_eq_divisionReducedTrace (basisD.coord i)
  refine ⟨c, fun R _ _ x => ?_⟩
  induction x using induction with
  | add => simp [add_mul, *]
  | smul r x => simp [← map_mul, divisionReducedTrace_comm x, ← h]

theorem Alg.eq_zero_of_reducedTrace {x : Alg R} (h : ∀ d, trd (x * of R d) = 0) : x = 0 :=
  (basis R).ext_elem fun i => by obtain ⟨c, e⟩ := exists_repr_eq i; rw [e, h]; simp

theorem Alg.injective {K : Type} [CommRing K] (ρ : Alg R →+* M3 K) (φ : R →+* K) (h : ∀ r, ρ (algebraMap R _ r) = algebraMap K _ (φ r))
    (i : Function.Injective φ) : Function.Injective ρ :=
  (injective_iff_map_eq_zero ρ).2 fun x z => eq_zero_of_reducedTrace fun d => i (by simp [← trace_eq_reducedTrace ρ φ h, z])

def reducedNorm₂ : Alg R →* R where
  toFun := Alg.newton
  map_one' := by obtain ⟨K, _, ρ, φ, h, i⟩ := Alg.exists_matrices R; exact i (by simp [← det_eq_newton ρ φ h])
  map_mul' x y := by obtain ⟨K, _, ρ, φ, h, i⟩ := Alg.exists_matrices R; exact i (by simp [← det_eq_newton ρ φ h])

theorem reducedNorm_apply (x : Alg R) : reducedNorm₂ x = algebraMap E R 6⁻¹ * (trd x ^ 3 - 3 * trd x * trd (x ^ 2) + 2 * trd (x ^ 3)) := rfl

theorem det_eq_reducedNorm {K : Type} [CommRing K] (ρ : Alg R →+* M3 K) (φ : R →+* K) (h : ∀ r, ρ (algebraMap R _ r) = algebraMap K _ (φ r)) (x : Alg R) :
    (ρ x).det = φ (reducedNorm₂ x) := det_eq_newton ρ φ h x

def reducedSecondCoeffBase (x : D) : E := reducedMiddleCoeff (Alg.of E x)
def divisionReducedNorm : D →* E := reducedNorm₂.comp (Alg.of E).toMonoidHom

@[simp] theorem reducedMiddleCoeff_map [Algebra E S] (φ : R →ₐ[E] S) (x) : reducedMiddleCoeff (Alg.map φ x) = φ (reducedMiddleCoeff x) := by
  simp only [reducedMiddleCoeff, ← map_pow (Alg.map φ), reducedTrace_map]; simp

@[simp] theorem reducedNorm_map₂ [Algebra E S] (φ : R →ₐ[E] S) (x) : reducedNorm₂ (Alg.map φ x) = φ (reducedNorm₂ x) := by
  simp only [reducedNorm_apply, ← map_pow (Alg.map φ), reducedTrace_map]; simp [map_ofNat]

@[simp] theorem reducedMiddleCoeff_of (x : D) : reducedMiddleCoeff (Alg.of R x) = algebraMap E R (reducedSecondCoeffBase x) := by rw [← Alg.map_of (Algebra.ofId E R), reducedMiddleCoeff_map]; rfl
@[simp] theorem reducedNorm_of (x : D) : reducedNorm₂ (Alg.of R x) = algebraMap E R (divisionReducedNorm x) := by rw [← Alg.map_of (Algebra.ofId E R), reducedNorm_map₂]; rfl

@[simp] theorem reducedNorm_algebraMap₄ (r : R) : reducedNorm₂ (algebraMap R (Alg R) r) = r ^ 3 := by
  obtain ⟨K, _, ρ, φ, h, i⟩ := Alg.exists_matrices R
  exact i (by rw [← det_eq_reducedNorm ρ φ h, h, Algebra.algebraMap_eq_smul_one]; simp)

@[simp] theorem reducedTrace_algebraMap₂ (r : R) : trd (algebraMap R (Alg R) r) = 3 * r := by simp [Algebra.algebraMap_eq_smul_one, mul_comm]
theorem reducedNorm_smul (r : R) (x : Alg R) : reducedNorm₂ (r • x) = r ^ 3 * reducedNorm₂ x := by simp [Algebra.smul_def]
@[simp] theorem reducedNorm_zero₂ : reducedNorm₂ (0 : Alg R) = 0 := by simpa using reducedNorm_smul (0 : R) 0

theorem Alg.cube (x : Alg R) : x ^ 3 = trd x • x ^ 2 - reducedMiddleCoeff x • x + algebraMap R _ (reducedNorm₂ x) := by
  obtain ⟨K, _, ρ, φ, h, i⟩ := Alg.exists_matrices R
  apply injective ρ φ h i
  simp only [map_add, map_sub, map_pow, hom_smul ρ φ h, h, ← det_eq_reducedNorm ρ φ h, ← trace_eq_reducedTrace ρ φ h, ← trace_adjugate_eq_reducedMiddleCoeff ρ φ h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_three, Matrix.trace_fin_three, Matrix.det_fin_three, pow_three, sq, Matrix.mul_apply,
    Fin.sum_univ_three, Matrix.algebraMap_matrix_apply] <;> ring

def Alg.adj (x : Alg R) : Alg R := x ^ 2 - trd x • x + reducedMiddleCoeff x • 1

theorem Alg.mul_adj (x : Alg R) : x * x.adj = algebraMap R _ (reducedNorm₂ x) := by
  simp only [adj, mul_add, mul_sub, mul_smul_comm, mul_one, ← pow_succ', ← sq]; rw [cube]; abel

theorem Alg.adj_mul (x : Alg R) : x.adj * x = algebraMap R _ (reducedNorm₂ x) := by
  simp only [adj, add_mul, sub_mul, smul_mul_assoc, one_mul, ← pow_succ, ← sq]; rw [cube]; abel

theorem isUnit_reducedNorm {x : Alg R} : IsUnit (reducedNorm₂ x) ↔ IsUnit x := by
  refine ⟨fun ⟨u, e⟩ => ⟨⟨x, u⁻¹.1 • x.adj, ?_, ?_⟩, rfl⟩, fun h => h.map _⟩
  · rw [mul_smul_comm, Alg.mul_adj, ← e, Algebra.smul_def, ← map_mul]; simp
  · rw [smul_mul_assoc, Alg.adj_mul, ← e, Algebra.smul_def, ← map_mul]; simp

@[simp] theorem trace_matL (x : D) : (matL x).trace = embL (divisionReducedTrace x) := by
  simpa using trace_eq_reducedTrace (Alg.lift embL matL matL_algebraMap) embL (Alg.lift_algebraMap _ _ _) (Alg.of E x)

@[simp] theorem det_matL (x : D) : (matL x).det = embL (divisionReducedNorm x) := by
  simpa using det_eq_reducedNorm (Alg.lift embL matL matL_algebraMap) embL (Alg.lift_algebraMap _ _ _) (Alg.of E x)

@[simp] theorem divisionReducedNorm_algebraMap (a : E) : divisionReducedNorm (algebraMap E D a) = a ^ 3 := show reducedNorm₂ (Alg.of E _) = _ by rw [Alg.of_algebraMap, reducedNorm_algebraMap₄]; rfl
@[simp] theorem divisionReducedTrace_algebraMap (a : E) : divisionReducedTrace (algebraMap E D a) = 3 * a := by simp [Algebra.algebraMap_eq_smul_one, mul_comm]
@[simp] theorem divisionReducedNorm_zero : divisionReducedNorm 0 = 0 := by simpa using divisionReducedNorm_algebraMap 0
@[simp] theorem divisionReducedNorm_eq_zero {x : D} : divisionReducedNorm x = 0 ↔ x = 0 := ⟨fun h => by_contra fun n => ((Ne.isUnit n).map divisionReducedNorm).ne_zero h, by simp +contextual⟩

variable [TopologicalSpace R]

instance : TopologicalSpace (Alg R) := moduleTopology R _
instance : IsModuleTopology R (Alg R) := ⟨rfl⟩
instance : MeasurableSpace (Alg R) := borel _
instance : BorelSpace (Alg R) := ⟨rfl⟩

variable [IsTopologicalRing R]

instance : IsTopologicalRing (Alg R) := IsModuleTopology.isTopologicalRing R _

def Alg.coords : Alg R ≃L[R] (Fin 9 → R) :=
  ⟨(Alg.basis R).equivFun, IsModuleTopology.continuous_of_linearMap (Alg.basis R).equivFun.toLinearMap,
    IsModuleTopology.continuous_of_linearMap (Alg.basis R).equivFun.symm.toLinearMap⟩

theorem Alg.coords_apply (x : Alg R) (i) : coords x i = (basis R).repr x i := rfl

instance [T2Space R] : T2Space (Alg R) := (Alg.coords (R := R)).toHomeomorph.isEmbedding.t2Space
instance [LocallyCompactSpace R] : LocallyCompactSpace (Alg R) := (Alg.coords (R := R)).toHomeomorph.isClosedEmbedding.locallyCompactSpace
instance [SecondCountableTopology R] : SecondCountableTopology (Alg R) := (Alg.coords (R := R)).toHomeomorph.secondCountableTopology

@[fun_prop] theorem continuous_reducedTrace : Continuous (trd (R := R)) := IsModuleTopology.continuous_of_linearMap _
@[fun_prop] theorem continuous_reducedMiddleCoeff : Continuous (reducedMiddleCoeff (R := R)) := by unfold reducedMiddleCoeff; fun_prop
@[fun_prop] theorem continuous_reducedNorm₂ : Continuous (reducedNorm₂ (R := R)) := by rw [funext reducedNorm_apply]; fun_prop

theorem Alg.continuous_map [Algebra E S] [TopologicalSpace S] [IsTopologicalRing S] {φ : R →ₐ[E] S} (h : Continuous φ) : Continuous (map φ) :=
  IsModuleTopology.continuous_of_ringHom (R := R) _ (((continuous_algebraMap S (Alg S)).comp h).congr fun _ => by simp)

end SteinbergRankThree
