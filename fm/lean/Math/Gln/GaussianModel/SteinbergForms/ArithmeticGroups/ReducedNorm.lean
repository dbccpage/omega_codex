import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.CyclicAlgebras
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.NewtonIdentities
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Group.Matrix

noncomputable section

namespace SteinbergForms

open Module TensorProduct Topology

set_option linter.unusedSectionVars false

variable [Base] (B : Type) [DivisionRing B] [Algebra F B] [Cyclic B]

theorem exists_basisD : ∃ b : Basis (Fin (n ^ 2)) F B, ∀ i j k, IsIntegral ℤ (b.repr (b i * b j) k) := by
  let b := finBasisOfFinrankEq F B Cyclic.finrank_eq
  classical
  have : Algebra.IsAlgebraic ℤ F := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance
  obtain ⟨n, z, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ
    (Finset.univ.image fun p : Fin (n ^ 2) × Fin (n ^ 2) × Fin (n ^ 2) => b.repr (b p.1 * b p.2.1) p.2.2)
  have z' : (n : F) ≠ 0 := by exact_mod_cast z
  refine ⟨b.unitsSMul fun _ => .mk0 _ z', fun i j k => ?_⟩
  convert h _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j, k))) using 1
  simp [Basis.unitsSMul_apply, Units.smul_def, z']

def basisD : Basis (Fin (n ^ 2)) F B := (exists_basisD B).choose

theorem isIntegral_basisD (i j k) : IsIntegral ℤ ((basisD B).repr ((basisD B) i * (basisD B) j) k) := (exists_basisD B).choose_spec i j k

variable {B}

def baseReducedTrace : B →ₗ[F] F := (n : F)⁻¹ • (LinearMap.trace F B ∘ₗ (Algebra.lmul F B).toLinearMap)

variable (R : Type) {S A : Type} [CommRing R] [Algebra F R] [CommRing S] [Ring A]

variable (B) in
def Alg : Type := R ⊗[F] B

instance : Ring (Alg B R) := inferInstanceAs (Ring (R ⊗[F] B))
instance : Algebra R (Alg B R) := inferInstanceAs (Algebra R (R ⊗[F] B))

namespace Alg

def of : B →+* Alg B R := (Algebra.TensorProduct.includeRight (R := F) (A := R) (B := B)).toRingHom

variable (B) in
def basis : Basis (Fin (n ^ 2)) R (Alg B R) := Algebra.TensorProduct.basis R (basisD B)

instance instFinite : Module.Finite R (Alg B R) := .of_basis (basis B R)
instance instFree : Module.Free R (Alg B R) := .of_basis (basis B R)

variable {R}

@[simp] theorem of_algebraMap (a : F) : of R (algebraMap F B a) = algebraMap R _ (algebraMap F R a) :=
  (Algebra.TensorProduct.includeRight (R := F) (A := R) (B := B)).commutes a

theorem smul_of (r : R) (d : B) : r • of R d = r ⊗ₜ[F] d := show r • ((1 : R) ⊗ₜ[F] d) = r ⊗ₜ[F] d by rw [smul_tmul', smul_eq_mul, mul_one]
theorem of_smul (a : F) (x : B) : of R (a • x) = algebraMap F R a • of R x := by simp [Algebra.smul_def]
theorem basis_apply (i) : basis B R i = of R ((basisD B) i) := Algebra.TensorProduct.basis_apply (A := R) (basisD B) i

@[simp] theorem repr_of (x : B) (i) : (basis B R).repr (of R x) i = algebraMap F R ((basisD B).repr x i) := by
  conv_lhs => rw [← (basisD B).sum_repr x, map_sum]
  simp only [of_smul, ← basis_apply, Basis.repr_sum_self]

@[elab_as_elim] theorem induction {P : Alg B R → Prop} (smul : ∀ (r : R) d, P (r • of R d)) (add : ∀ x y, P x → P y → P (x + y)) (x) : P x := by
  rw [← (basis B R).sum_repr x]
  exact Finset.sum_induction _ P add (by simpa using smul 0 0) fun i _ => basis_apply (B := B) (R := R) i ▸ smul _ _

def lift [Algebra S A] (φ : R →+* S) (ρ : B →+* A) (h : ∀ a, ρ (algebraMap F B a) = algebraMap S A (φ (algebraMap F R a))) : Alg B R →+* A :=
  letI : Algebra F A := Algebra.compHom A (φ.comp (algebraMap F R))
  (Algebra.TensorProduct.lift (R := F) (S := F) (A := R) (B := B) ⟨(algebraMap S A).comp φ, fun _ => rfl⟩ ⟨ρ, h⟩
    fun _ _ => Algebra.commutes _ _).toRingHom

theorem lift_smul_of [Algebra S A] (φ : R →+* S) (ρ : B →+* A) (h) (r : R) (x) : lift φ ρ h (r • of R x) = φ r • ρ x := by
  rw [smul_of, Algebra.smul_def]; rfl

@[simp] theorem lift_of [Algebra S A] (φ : R →+* S) (ρ : B →+* A) (h x) : lift φ ρ h (of R x) = ρ x := by simpa using lift_smul_of φ ρ h 1 x

@[simp] theorem lift_algebraMap [Algebra S A] (φ : R →+* S) (ρ : B →+* A) (h r) : lift φ ρ h (algebraMap R _ r) = algebraMap S A (φ r) := by
  simpa [Algebra.smul_def] using lift_smul_of φ ρ h r 1

@[simp] theorem lift_smul [Algebra S A] (φ : R →+* S) (ρ : B →+* A) (h) (r : R) (x) : lift φ ρ h (r • x) = φ r • lift φ ρ h x := by simp [Algebra.smul_def]

section
variable [Algebra F S] (φ : R →ₐ[F] S)

def map : Alg B R →+* Alg B S := lift φ.toRingHom (of S) (by simp)

@[simp] theorem map_of (x : B) : map φ (of R x) = of S x := lift_of ..
@[simp] theorem map_algebraMap (r) : map φ (algebraMap R (Alg B R) r) = algebraMap S _ (φ r) := lift_algebraMap ..
@[simp] protected theorem map_smul (r : R) (x : Alg B R) : map φ (r • x) = φ r • map φ x := lift_smul ..
@[simp] theorem repr_map (x i) : (basis B S).repr (map φ x) i = φ ((basis B R).repr x i) := by induction x using induction <;> simp [*]

end

end Alg

variable {R}

def trd : Alg B R →ₗ[R] R := (Alg.basis B R).constr R fun i => algebraMap F R (baseReducedTrace ((basisD B) i))

@[simp] theorem reducedTrace_of₂ (x : B) : trd (Alg.of R x) = algebraMap F R (baseReducedTrace x) := by
  conv_rhs => rw [← (basisD B).sum_repr x, map_sum, map_sum]
  simp [trd]

@[simp] theorem baseReducedTrace_one : baseReducedTrace (1 : B) = n := by
  rw [baseReducedTrace, LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, LinearMap.trace_one, Cyclic.finrank_eq, smul_eq_mul, Nat.cast_pow, sq,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 n_ne_zero)]

theorem baseReducedTrace_mul_comm (x y : B) : baseReducedTrace (x * y) = baseReducedTrace (y * x) := by
  simp only [baseReducedTrace, LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]; rw [LinearMap.trace_mul_comm]

theorem eq_zero_of_baseReducedTrace {x : B} (h : ∀ y, baseReducedTrace (x * y) = 0) : x = 0 := by_contra fun n => by simpa [n, Nat.cast_add_one_ne_zero] using h x⁻¹

theorem exists_eq_baseReducedTrace (f : B →ₗ[F] F) : ∃ c, ∀ x, f x = baseReducedTrace (c * x) := by
  have i : Function.Injective ((LinearMap.mul F B).compr₂ baseReducedTrace) :=
    (injective_iff_map_eq_zero _).2 fun x h => eq_zero_of_baseReducedTrace fun y => LinearMap.congr_fun h y
  obtain ⟨c, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq (K := F) (V := B)).symm).1 i f
  exact ⟨c, fun _ => rfl⟩

theorem trace_unique {V : Type*} [AddCommGroup V] [Module F V] (f : B →ₗ[F] V) (h : ∀ x y, f (x * y) = f (y * x)) (x) :
    (n : F) • f x = baseReducedTrace x • f 1 := by
  rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff F]; intro φ
  obtain ⟨c, e⟩ := exists_eq_baseReducedTrace (φ ∘ₗ f)
  simp only [LinearMap.comp_apply] at e
  obtain ⟨a, rfl⟩ := (Algebra.IsCentral.mem_center_iff F (x := c)).1 <| Subalgebra.mem_center_iff.2 fun x =>
    sub_eq_zero.1 <| eq_zero_of_baseReducedTrace fun y => by rw [sub_mul, map_sub, mul_assoc, baseReducedTrace_mul_comm, mul_assoc, mul_assoc, ← e, ← e, h, sub_self]
  simp only [← Algebra.smul_def, map_smul] at e
  simp only [map_sub, map_smul, e, baseReducedTrace_one, smul_eq_mul]; ring

@[simp] theorem reducedTrace_one : trd (1 : Alg B R) = n := by rw [← map_one (Alg.of R), reducedTrace_of₂, baseReducedTrace_one, map_natCast]

theorem reducedTrace_mul_comm (x y : Alg B R) : trd (x * y) = trd (y * x) := by
  induction x using Alg.induction with
  | add => simp [add_mul, mul_add, *]
  | smul r x => induction y using Alg.induction with
    | add _ _ a b => simp only [add_mul, mul_add, map_add, a, b]
    | smul s y => simp only [smul_mul_smul_comm, ← map_mul, map_smul, reducedTrace_of₂, baseReducedTrace_mul_comm x, mul_comm r]

@[simp] theorem reducedTrace_map₂ [Algebra F S] (φ : R →ₐ[F] S) (x : Alg B R) : trd (Alg.map φ x) = φ (trd x) := by induction x using Alg.induction <;> simp [*]

def Alg.newton (x : Alg B R) : ℕ → R
  | 0 => 1
  | k + 1 => -(∑ i ∈ Finset.range (k + 1), x.newton (k - i) * trd (x ^ (1 + i))) * algebraMap F R (k + 1)⁻¹

def reducedCharpoly (x : Alg B R) : Polynomial R := ∑ k ∈ Finset.range (n + 1), .monomial k (x.newton (n - k))

theorem coeff_reducedCharpoly (x : Alg B R) (k) : (reducedCharpoly x).coeff k = if k ≤ n then x.newton (n - k) else 0 := by
  simp only [reducedCharpoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]

section
variable {K : Type} [CommRing K] (ρ : Alg B R →+* Mat K) (φ : R →+* K) (h : ∀ r, ρ (algebraMap R _ r) = algebraMap K _ (φ r)) (x : Alg B R)
include h

theorem Alg.hom_smul (r : R) : ρ (r • x) = φ r • ρ x := by simp [Algebra.smul_def, h]

theorem trace_eq_reducedTrace₂ : (ρ x).trace = φ (trd x) := by
  induction x using Alg.induction with
  | add => simp [*]
  | smul r x =>
    let := (φ.comp (algebraMap F R)).toAlgebra
    have := trace_unique (V := K) ⟨⟨fun x => (ρ (Alg.of R x)).trace, by simp⟩, fun a x => by
      simp only [Alg.of_smul, Alg.hom_smul ρ φ h, Matrix.trace_smul]; rfl⟩ (fun x y => by simpa using Matrix.trace_mul_comm _ _) x
    have e : (ρ (Alg.of R x)).trace = φ (algebraMap F R (baseReducedTrace x)) := smul_right_injective K ((Nat.cast_ne_zero (R := F)).2 n_ne_zero) <| this.trans <| by
      simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm]
    simp [Alg.hom_smul ρ φ h, e]

theorem coeff_charpolyRev_eq (k) : (ρ x).charpolyRev.coeff k = φ (x.newton k) := by
  induction k using Nat.strong_induction_on with | _ k ih
  obtain _ | k := k
  · simp [Alg.newton, Polynomial.coeff_zero_eq_eval_zero]
  have e := congrArg (φ.comp (algebraMap F R)) (mul_inv_cancel₀ (Nat.cast_add_one_ne_zero (R := F) k))
  simp only [map_mul, map_add, map_natCast, map_one, RingHom.comp_apply] at e
  rw [← mul_one ((ρ x).charpolyRev.coeff _), ← e, ← mul_assoc, charpolyRev_newton, Alg.newton]
  simp only [map_mul, map_neg, map_sum, ← trace_eq_reducedTrace₂ ρ φ h, map_pow, ih _ (Nat.sub_lt_succ ..)]

theorem charpoly_eq_map_reducedCharpoly : (ρ x).charpoly = (reducedCharpoly x).map φ := by
  nontriviality K
  have d : (ρ x).charpoly.natDegree = n := by simp
  ext k
  rw [Polynomial.coeff_map, coeff_reducedCharpoly]; split
  · rw [← coeff_charpolyRev_eq ρ φ h, ← Matrix.reverse_charpoly, Polynomial.coeff_reverse, d, Polynomial.revAt_le (Nat.sub_le ..), Nat.sub_sub_self ‹_›]
  · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

theorem det_eq_coeff : (ρ x).det = φ ((-1) ^ n * (reducedCharpoly x).coeff 0) := by simp [Matrix.det_eq_sign_charpoly_coeff, charpoly_eq_map_reducedCharpoly ρ φ h]

end

variable (B R) in
theorem Alg.exists_matrices : ∃ (K : Type) (_ : CommRing K) (ρ : Alg B R →+* Mat K) (φ : R →+* K),
    (∀ r, ρ (algebraMap R _ r) = algebraMap K _ (φ r)) ∧ Function.Injective φ := by
  refine ⟨R ⊗[F] M, inferInstance, lift (Algebra.TensorProduct.includeLeft (R := F) (S := F) (A := R) (B := M)).toRingHom
    ((Algebra.TensorProduct.includeRight (R := F) (A := R) (B := M)).toRingHom.mapMatrix.comp (matM (B := B) : B →+* Mat M)) fun a => ?_, _, lift_algebraMap _ _ _,
    Algebra.TensorProduct.includeLeft_injective (algebraMap F M).injective⟩
  ext i j
  simp only [RingHom.comp_apply, RingHom.coe_coe, AlgHom.commutes, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply]
  split
  · exact (Algebra.TensorProduct.includeRight (R := F) (A := R) (B := M)).commutes a
  · exact map_zero _

theorem Alg.exists_repr_eq (i) : ∃ c : B, ∀ (R : Type) [CommRing R] [Algebra F R] (x : Alg B R), (basis B R).repr x i = trd (x * of R c) := by
  obtain ⟨c, h⟩ := exists_eq_baseReducedTrace ((basisD B).coord i)
  refine ⟨c, fun R _ _ x => ?_⟩
  induction x using induction with
  | add => simp [add_mul, *]
  | smul r x => simp [← map_mul, baseReducedTrace_mul_comm x, ← h]

theorem Alg.eq_zero_of_reducedTrace_mul {x : Alg B R} (h : ∀ d, trd (x * of R d) = 0) : x = 0 :=
  (basis B R).ext_elem fun i => by obtain ⟨c, e⟩ := exists_repr_eq (B := B) i; rw [e, h]; simp

theorem Alg.injective {K : Type} [CommRing K] (ρ : Alg B R →+* Mat K) (φ : R →+* K) (h : ∀ r, ρ (algebraMap R _ r) = algebraMap K _ (φ r))
    (i : Function.Injective φ) : Function.Injective ρ :=
  (injective_iff_map_eq_zero ρ).2 fun x z => eq_zero_of_reducedTrace_mul fun d => i (by simp [← trace_eq_reducedTrace₂ ρ φ h, z])

def reducedNorm₂ : Alg B R →* R where
  toFun x := (-1) ^ n * (reducedCharpoly x).coeff 0
  map_one' := by obtain ⟨K, _, ρ, φ, h, i⟩ := Alg.exists_matrices B R; exact i (by rw [← det_eq_coeff ρ φ h]; simp)
  map_mul' x y := by
    obtain ⟨K, _, ρ, φ, h, i⟩ := Alg.exists_matrices B R
    exact i (by rw [← det_eq_coeff ρ φ h, map_mul φ, ← det_eq_coeff ρ φ h, ← det_eq_coeff ρ φ h]; simp)

theorem reducedNorm_apply₂ (x : Alg B R) : reducedNorm₂ x = (-1) ^ n * (reducedCharpoly x).coeff 0 := rfl

theorem det_eq_reducedNorm₂ {K : Type} [CommRing K] (ρ : Alg B R →+* Mat K) (φ : R →+* K) (h : ∀ r, ρ (algebraMap R _ r) = algebraMap K _ (φ r)) (x : Alg B R) :
    (ρ x).det = φ (reducedNorm₂ x) := det_eq_coeff ρ φ h x

def baseReducedCharpoly (x : B) : Polynomial F := reducedCharpoly (Alg.of F x)
def baseReducedNorm : B →* F := reducedNorm₂.comp (Alg.of F).toMonoidHom

@[simp] theorem reducedCharpoly_map [Algebra F S] (ψ : R →ₐ[F] S) (x : Alg B R) : reducedCharpoly (Alg.map ψ x) = (reducedCharpoly x).map ψ := by
  obtain ⟨K, _, ρ, φ, h, i⟩ := Alg.exists_matrices B S
  apply Polynomial.map_injective φ i
  rw [← charpoly_eq_map_reducedCharpoly ρ φ h, Polynomial.map_map]; exact charpoly_eq_map_reducedCharpoly (ρ.comp (Alg.map ψ)) _ (by simp [h]) x

@[simp] theorem reducedNorm_map₃ [Algebra F S] (φ : R →ₐ[F] S) (x : Alg B R) : reducedNorm₂ (Alg.map φ x) = φ (reducedNorm₂ x) := by simp [reducedNorm_apply₂]
@[simp] theorem reducedCharpoly_of (x : B) : reducedCharpoly (Alg.of R x) = (baseReducedCharpoly x).map (algebraMap F R) := by rw [← Alg.map_of (Algebra.ofId F R), reducedCharpoly_map]; rfl
@[simp] theorem reducedNorm_of₂ (x : B) : reducedNorm₂ (Alg.of R x) = algebraMap F R (baseReducedNorm x) := by rw [← Alg.map_of (Algebra.ofId F R), reducedNorm_map₃]; rfl

@[simp] theorem reducedNorm_algebraMap₅ (r : R) : reducedNorm₂ (algebraMap R (Alg B R) r) = r ^ n := by
  obtain ⟨K, _, ρ, φ, h, i⟩ := Alg.exists_matrices B R
  exact i (by rw [← det_eq_reducedNorm₂ ρ φ h, h, Algebra.algebraMap_eq_smul_one]; simp)

@[simp] theorem reducedTrace_algebraMap₃ (r : R) : trd (algebraMap R (Alg B R) r) = n * r := by simp [Algebra.algebraMap_eq_smul_one, mul_comm]
theorem reducedNorm_smul₂ (r : R) (x : Alg B R) : reducedNorm₂ (r • x) = r ^ n * reducedNorm₂ x := by simp [Algebra.smul_def]
@[simp] theorem reducedNorm_zero₄ : reducedNorm₂ (0 : Alg B R) = 0 := by simpa using reducedNorm_smul₂ (0 : R) (0 : Alg B R)

theorem monic_reducedCharpoly (x : Alg B R) : (reducedCharpoly x).Monic := by
  obtain ⟨K, _, ρ, φ, h, i⟩ := Alg.exists_matrices B R
  exact Polynomial.monic_of_injective i (charpoly_eq_map_reducedCharpoly ρ φ h x ▸ Matrix.charpoly_monic _)

@[simp] theorem natDegree_reducedCharpoly [Nontrivial R] (x : Alg B R) : (reducedCharpoly x).natDegree = n := by
  obtain ⟨K, _, ρ, φ, h, i⟩ := Alg.exists_matrices B R
  have := i.nontrivial
  rw [← Polynomial.natDegree_map_eq_of_injective i, ← charpoly_eq_map_reducedCharpoly ρ φ h]; simp

@[simp] theorem aeval_self_reducedCharpoly (x : Alg B R) : (reducedCharpoly x).aeval x = 0 := by
  obtain ⟨K, _, ρ, φ, h, i⟩ := Alg.exists_matrices B R
  apply Alg.injective ρ φ h i
  rw [Polynomial.map_aeval_eq_aeval_map (φ := φ) (RingHom.ext fun r => (h r).symm), ← charpoly_eq_map_reducedCharpoly ρ φ h, Matrix.aeval_self_charpoly, map_zero]

def Alg.adj (x : Alg B R) : Alg B R := (-(-1) ^ n : R) • ∑ k ∈ Finset.range n, (reducedCharpoly x).coeff (k + 1) • x ^ k

theorem Alg.adj_mul (x : Alg B R) : x.adj * x = algebraMap R _ (reducedNorm₂ x) := by
  have := aeval_self_reducedCharpoly x
  rw [Polynomial.aeval_eq_sum_range' (n := n + 1) (Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k h => by rw [coeff_reducedCharpoly, ite_eq_right h.not_ge])),
    Finset.sum_range_succ', ← eq_neg_iff_add_eq_zero] at this
  simp only [adj, smul_mul_assoc, Finset.sum_mul, ← pow_succ, this]
  simp [reducedNorm_apply₂, Algebra.algebraMap_eq_smul_one, smul_smul]

theorem Alg.commute_adj (x : Alg B R) : Commute x x.adj := .smul_right (.sum_right _ _ _ fun _ _ => .smul_right (.self_pow ..) _) _

theorem Alg.mul_adj (x : Alg B R) : x * x.adj = algebraMap R _ (reducedNorm₂ x) := x.commute_adj.eq.trans x.adj_mul

theorem isUnit_reducedNorm₂ {x : Alg B R} : IsUnit (reducedNorm₂ x) ↔ IsUnit x := by
  refine ⟨fun ⟨u, e⟩ => ⟨⟨x, u⁻¹.1 • x.adj, ?_, ?_⟩, rfl⟩, fun h => h.map _⟩
  · rw [mul_smul_comm, Alg.mul_adj, ← e, Algebra.smul_def, ← map_mul]; simp
  · rw [smul_mul_assoc, Alg.adj_mul, ← e, Algebra.smul_def, ← map_mul]; simp

section

variable {K : Type} [CommRing K] (ρ : B →+* Mat K) (φ : F →+* K) (h : ∀ r, ρ (algebraMap F _ r) = algebraMap K _ (φ r)) (x : B)
include h

theorem trace_eq_map_reducedTrace : (ρ x).trace = φ (baseReducedTrace x) := by simpa using trace_eq_reducedTrace₂ (Alg.lift φ ρ h) φ (Alg.lift_algebraMap _ _ _) (Alg.of F x)
theorem det_eq_map_reducedNorm : (ρ x).det = φ (baseReducedNorm x) := by simpa using det_eq_reducedNorm₂ (Alg.lift φ ρ h) φ (Alg.lift_algebraMap _ _ _) (Alg.of F x)

theorem charpoly_eq_map_reducedCharpoly_base : (ρ x).charpoly = (baseReducedCharpoly x).map φ := by
  simpa using charpoly_eq_map_reducedCharpoly (Alg.lift φ ρ h) φ (Alg.lift_algebraMap _ _ _) (Alg.of F x)

end

namespace SplitPrime

variable {p : ℕ} [Fact p.Prime] (P : SplitPrime B p) (x : B)

@[simp] theorem trace_mat : (P.mat x).trace = P.emb (baseReducedTrace x) := trace_eq_map_reducedTrace _ _ P.mat_algebraMap x
@[simp] theorem det_mat : (P.mat x).det = P.emb (baseReducedNorm x) := det_eq_map_reducedNorm _ _ P.mat_algebraMap x
theorem mat_smul (a : F) : P.mat (a • x) = P.emb a • P.mat x := by simp [Algebra.smul_def]

end SplitPrime

@[simp] theorem baseReducedNorm_algebraMap (a : F) : baseReducedNorm (algebraMap F B a) = a ^ n := show reducedNorm₂ (Alg.of F _) = _ by rw [Alg.of_algebraMap, reducedNorm_algebraMap₅]; rfl
@[simp] theorem baseReducedTrace_algebraMap (a : F) : baseReducedTrace (algebraMap F B a) = n * a := by simp [Algebra.algebraMap_eq_smul_one, mul_comm]
@[simp] theorem baseReducedNorm_zero : baseReducedNorm (0 : B) = 0 := by simpa using baseReducedNorm_algebraMap (B := B) 0
@[simp] theorem baseReducedNorm_eq_zero {x : B} : baseReducedNorm x = 0 ↔ x = 0 := ⟨fun h => by_contra fun n => ((Ne.isUnit n).map baseReducedNorm).ne_zero h, by simp +contextual⟩

variable [TopologicalSpace R]

instance : TopologicalSpace (Alg B R) := moduleTopology R _
instance : IsModuleTopology R (Alg B R) := ⟨rfl⟩
instance : MeasurableSpace (Alg B R) := borel _
instance : BorelSpace (Alg B R) := ⟨rfl⟩

variable [IsTopologicalRing R]

instance : IsTopologicalRing (Alg B R) := IsModuleTopology.isTopologicalRing R _

def Alg.coords : Alg B R ≃L[R] (Fin (n ^ 2) → R) :=
  ⟨(Alg.basis B R).equivFun, IsModuleTopology.continuous_of_linearMap (Alg.basis B R).equivFun.toLinearMap,
    IsModuleTopology.continuous_of_linearMap (Alg.basis B R).equivFun.symm.toLinearMap⟩

theorem Alg.coords_apply (x : Alg B R) (i) : coords x i = (basis B R).repr x i := rfl

instance [T2Space R] : T2Space (Alg B R) := (Alg.coords (B := B) (R := R)).toHomeomorph.isEmbedding.t2Space
instance [LocallyCompactSpace R] : LocallyCompactSpace (Alg B R) := (Alg.coords (B := B) (R := R)).toHomeomorph.isClosedEmbedding.locallyCompactSpace
instance [SecondCountableTopology R] : SecondCountableTopology (Alg B R) := (Alg.coords (B := B) (R := R)).toHomeomorph.secondCountableTopology

@[fun_prop] theorem continuous_reducedTrace₂ : Continuous (trd (B := B) (R := R)) := IsModuleTopology.continuous_of_linearMap _
@[fun_prop] theorem Alg.continuous_newton (k) : Continuous fun x : Alg B R => x.newton k := by
  induction k using Nat.strong_induction_on with | _ k ih
  obtain _ | k := k <;> simp only [Alg.newton]
  · fun_prop
  · exact (continuous_finsetSum _ fun i _ => (ih _ (Nat.sub_lt_succ ..)).mul (by fun_prop)).neg.mul continuous_const

@[fun_prop] theorem continuous_coeff_reducedCharpoly (k) : Continuous fun x : Alg B R => (reducedCharpoly x).coeff k := by simp only [coeff_reducedCharpoly]; split <;> fun_prop

@[fun_prop] theorem continuous_reducedNorm₃ : Continuous (reducedNorm₂ (B := B) (R := R)) := continuous_const.mul (continuous_coeff_reducedCharpoly 0)

@[fun_prop] theorem Alg.continuous_adj : Continuous (adj (B := B) (R := R)) := by unfold adj; fun_prop

theorem Alg.continuous_map [Algebra F S] [TopologicalSpace S] [IsTopologicalRing S] {φ : R →ₐ[F] S} (h : Continuous φ) : Continuous (map (B := B) φ) :=
  IsModuleTopology.continuous_of_ringHom (R := R) _ (((continuous_algebraMap S (Alg B S)).comp h).congr fun _ => by simp)

end SteinbergForms
