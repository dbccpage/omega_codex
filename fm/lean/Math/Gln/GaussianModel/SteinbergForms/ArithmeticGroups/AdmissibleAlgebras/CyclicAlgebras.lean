import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HasseNorm.Norm
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Central.Basic

noncomputable section
namespace SteinbergForms.Hasse
open Module TensorProduct Finset Function
set_option linter.unusedSectionVars false

variable {F K A A' : Type} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [Ring A] [Algebra F A] [Ring A'] [Algebra F A']

structure Pres (σ : Gal(K/F)) (n : ℕ) (a : F) (A : Type) [Ring A] [Algebra F A] where
  ι : K →ₐ[F] A
  j : A
  j_mul (x) : j * ι x = ι (σ x) * j
  j_pow : j ^ n = algebraMap F A a

variable {σ : Gal(K/F)} {n : ℕ} {a b : F}

theorem Generates.exists_moved (h : Generates σ n) : ∃ θ : K, Injective fun i : Fin n => (σ ^ i.1) θ :=
  have := h.isGalois
  ⟨IsGalois.normalBasis F K 1, by simp only [← IsGalois.normalBasis_apply]; exact (Basis.injective _).comp h.bijective.1⟩

theorem Generates.exists_det (h : Generates σ n) {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (J : V →+ V)
    (s : ∀ (c : K) v, J (c • v) = σ c • J v) (p : ∀ v, J^[n] v = algebraMap F K a • v) : ∃ x : K, Algebra.norm F x = a ^ finrank K V := by
  have := h.isGalois
  let e := finBasis K V
  have step (v) : e.det (J ∘ v) = e.det (J ∘ e) * σ (e.det v) := by
    simp only [Basis.det_apply]
    rw [σ.map_det, ← Matrix.det_mul]; congr 1; ext i k
    rw [Basis.toMatrix_apply, comp_apply, ← e.sum_repr (v k)]
    simp [-Basis.sum_repr, s, Matrix.mul_apply, Basis.toMatrix_apply, mul_comm]
  have all (k) : e.det (J^[k] ∘ e) = ∏ i ∈ range k, (σ ^ i) (e.det (J ∘ e)) := by
    induction k with
    | zero => simp [e.det_self]
    | succ k ih => rw [iterate_succ', comp_assoc, step, ih, prod_range_succ', mul_comm]; simp only [map_prod, pow_succ']; rfl
  refine ⟨e.det (J ∘ e), (algebraMap F K).injective ?_⟩
  rw [Algebra.norm_eq_prod_automorphisms, ← h.prod, ← all]
  simp [comp_def, p, e.det.map_smul_univ, e.det_self]

namespace Pres
variable (P : Pres σ n a A) (Q : Pres σ n a A')

@[simps] def map (f : A →ₐ[F] A') : Pres σ n a A' := ⟨f.comp P.ι, f P.j, fun x => by simp [← map_mul, P.j_mul], by simp [← map_pow, P.j_pow]⟩

theorem pow_mul (k : ℕ) (x) : P.j ^ k * P.ι x = P.ι ((σ ^ k) x) * P.j ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, P.j_mul, mul_assoc, pow_succ']; rfl

theorem mul_mul (k l : ℕ) (x y) : P.ι x * P.j ^ k * (P.ι y * P.j ^ l) = P.ι (x * (σ ^ k) y) * P.j ^ (k + l) := by
  rw [mul_assoc, ← mul_assoc (_ ^ k), P.pow_mul, map_mul, pow_add]; simp only [mul_assoc]

theorem isUnit (h : Generates σ n) (z : a ≠ 0) : IsUnit P.j := (isUnit_pow_iff h.pos.ne').1 (P.j_pow ▸ z.isUnit.map _)

def lin : (Fin n → K) →ₗ[F] A where
  toFun c := ∑ i, P.ι (c i) * P.j ^ i.1
  map_add' := by simp [add_mul, sum_add_distrib]
  map_smul' := by simp [smul_sum]

theorem lin_apply (c) : P.lin c = ∑ i, P.ι (c i) * P.j ^ i.1 := rfl

theorem lin_single (i x) : P.lin (Pi.single i x) = P.ι x * P.j ^ i.1 := by
  rw [lin_apply, Fintype.sum_eq_single i] <;> simp +contextual

theorem monomial (p : 0 < n) (x k) : P.ι x * P.j ^ k = P.lin (Pi.single ⟨k % n, k.mod_lt p⟩ (a ^ (k / n) • x)) := by
  rw [lin_single, map_smul, smul_mul_assoc, ← mul_smul_comm, Algebra.smul_def, map_pow, ← P.j_pow, ← _root_.pow_mul, ← pow_add, Nat.div_add_mod]

theorem injective [Nontrivial A] (h : Generates σ n) (z : a ≠ 0) : Injective P.lin := (injective_iff_map_eq_zero _).2 fun c e => by
  obtain ⟨θ, i⟩ := h.exists_moved
  let : Module K A := .compHom A P.ι.toRingHom
  let f : End K A := ⟨⟨(· * P.ι θ), fun _ _ => add_mul ..⟩, fun x _ => mul_assoc (P.ι x) ..⟩
  exact funext (Fintype.linearIndependent_iff.1 (f.eigenvectors_linearIndependent' _ i (fun i => P.j ^ i.1)
    fun i => ⟨End.mem_eigenspace_iff.2 (P.pow_mul ..), ((P.isUnit h z).pow _).ne_zero⟩) c e)

theorem bijective (h : Generates σ n) (z : a ≠ 0) (d : finrank F A = n ^ 2) : Bijective P.lin := by
  have p : 0 < finrank F A := d ▸ pow_pos h.pos 2
  have := nontrivial_of_finrank_pos p
  have := finite_of_finrank_pos p
  exact ⟨P.injective h z, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [d, finrank_pi_fintype, h.1, sq])).1 (P.injective h z)⟩

theorem ext {C : Type} [Ring C] (s : Surjective P.lin) {f g : A →+* C} (ι : ∀ x, f (P.ι x) = g (P.ι x)) (j : f P.j = g P.j) : f = g :=
  RingHom.ext (s.forall.2 fun c => by simp [lin_apply, ι, j])

theorem exists_lift (p : 0 < n) (s : Bijective P.lin) : ∃ f : A →ₐ[F] A', (∀ x, f (P.ι x) = Q.ι x) ∧ f P.j = Q.j := by
  obtain ⟨f, e⟩ : ∃ f : A →ₗ[F] A', ∀ c, f (P.lin c) = Q.lin c := ⟨Q.lin ∘ₗ (LinearEquiv.ofBijective _ s).symm, by simp⟩
  have m (x) (k : ℕ) : f (P.ι x * P.j ^ k) = Q.ι x * Q.j ^ k := by rw [P.monomial p, Q.monomial p, e]
  refine ⟨.ofLinearMap f (by simpa using m 1 0) (s.2.forall₂.2 fun c d => ?_), fun x => by simpa using m x 0, by simpa using m 1 1⟩
  simp only [lin_apply, sum_mul_sum, map_sum, mul_mul, m]

theorem exists_centraliser (h : Generates σ n) (s : Bijective P.lin) : ∃ θ, ∀ y, y * P.ι θ = P.ι θ * y → ∃ x, P.ι x = y := by
  obtain ⟨θ, i⟩ := h.exists_moved
  refine ⟨θ, s.2.forall.2 fun c e => ⟨c ⟨0, h.pos⟩, ?_⟩⟩
  have : (fun i => c i * (σ ^ i.1) θ) = fun i => θ * c i := s.1 (by simpa only [lin_apply, sum_mul, mul_sum, mul_assoc, P.pow_mul, map_mul] using e)
  rw [lin_apply, Fintype.sum_eq_single ⟨0, h.pos⟩ fun k ne => ?_]
  · simp
  rw [(mul_eq_mul_left_iff.1 ((congrFun this k).trans (mul_comm ..))).resolve_left fun e => ne (i e)]; simp

theorem isCentral [Nontrivial A] (h : Generates σ n) (z : a ≠ 0) (s : Bijective P.lin) : Algebra.IsCentral F A := ⟨fun y m => by
  rw [Subalgebra.mem_center_iff] at m
  obtain ⟨θ, c⟩ := P.exists_centraliser h s
  obtain ⟨x, rfl⟩ := c y (m _).symm
  obtain ⟨r, rfl⟩ := h.fixed (x := x) (P.ι.toRingHom.injective ((P.isUnit h z).mul_right_cancel ((P.j_mul x).symm.trans (m _))))
  exact ⟨r, (P.ι.commutes r).symm⟩⟩

theorem exists_inverse (h : Generates σ n) (s : Surjective P.lin) (o : ∀ (x : K) d, Algebra.norm F x = a ^ d → n ∣ d) {x : A} (z : x ≠ 0) :
    ∃ y, y * x = 1 := by
  let : Module K A := .compHom A P.ι.toRingHom
  have t : Surjective (Fintype.linearCombination K fun i : Fin n => P.j ^ i.1) := s
  have := Module.Finite.of_surjective _ t
  let f : End K A := ⟨⟨(· * x), fun _ _ => add_mul ..⟩, fun x _ => mul_assoc (P.ι x) ..⟩
  let J : f.range →+ f.range := .mk' (fun v => ⟨P.j * v, have ⟨y, e⟩ := v.2; ⟨P.j * y, (mul_assoc ..).trans (congrArg _ e)⟩⟩) fun _ _ => Subtype.ext (mul_add ..)
  have it (k v) : (J^[k] v).1 = P.j ^ k * v := by
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply', pow_succ', mul_assoc, ← ih]; rfl
  obtain ⟨δ, e⟩ := h.exists_det (a := a) J (fun c v => Subtype.ext (show P.j * (P.ι c * v) = P.ι (σ c) * (P.j * v) by simp only [← mul_assoc, P.j_mul]))
    fun v => Subtype.ext (by rw [it, P.j_pow, ← P.ι.commutes]; rfl)
  have p : finrank K f.range ≠ 0 := fun e => z ((Submodule.finrank_eq_zero.1 e).le ⟨1, one_mul x⟩)
  have l : finrank K A ≤ n := by simpa using LinearMap.finrank_le_finrank_of_surjective t
  exact (Submodule.eq_top_of_finrank_eq (f.range.finrank_le.antisymm (l.trans (Nat.le_of_dvd p.bot_lt (o _ _ e))))).ge (x := 1) trivial

def matrix [NeZero n] (h : σ ^ n = 1) (a : F) : Pres σ n a (Matrix (Fin n) (Fin n) K) where
  ι := (Matrix.diagonalAlgHom F).comp (AlgHom.pi fun i => (σ ^ i.1).toAlgHom)
  j := .of fun i j => if j = i + 1 then if j = 0 then algebraMap F K a else 1 else 0
  j_mul x := by
    show _ * Matrix.diagonal (fun i : Fin n => (σ ^ i.1) x) = Matrix.diagonal (fun i : Fin n => (σ ^ i.1) (σ x)) * _
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    obtain rfl | e := eq_or_ne j (i + 1)
    · rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, ← pow_eq_pow_mod _ h]; rfl
    · simp [e]
  j_pow := by
    set J : Matrix (Fin n) (Fin n) K := .of _
    refine Matrix.ext_iff_mulVec.2 fun v => ?_
    have p := NeZero.pos n
    obtain ⟨f, e, s⟩ : ∃ f : ℕ → K, (∀ i : Fin n, f i = v i) ∧ ∀ k, f (k + n) = algebraMap F K a * f k :=
      ⟨fun k => algebraMap F K a ^ (k / n) * v ⟨k % n, k.mod_lt p⟩, fun i => by simp [Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2],
        fun k => by simp [Nat.add_div_right k p, pow_succ', mul_assoc]⟩
    have (k : ℕ) : (J ^ k).mulVec v = fun i : Fin n => f (i + k) := by
      induction k with
      | zero => simp [e]
      | succ k ih =>
        ext i
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
        simp only [Matrix.mulVec, dotProduct, J, Matrix.of_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
        simp only [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
        obtain l | l := Nat.lt_or_eq_of_le (show i.1 + 1 ≤ n from i.2)
        · simp [Nat.mod_eq_of_lt l, add_assoc, add_comm 1]
        · rw [show i + (k + 1) = k + n by omega]; simp [l, s]
    ext i; simp [this, s, e, Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal]

variable (R : Type) [CommRing R] [Algebra F R] [Algebra R A] [IsScalarTower F R A]

def torus : R ⊗[F] K →ₐ[R] A := Algebra.TensorProduct.lift (Algebra.ofId R A) P.ι fun _ _ => Algebra.commutes ..

variable {R}

@[simp] theorem torus_tmul (r : R) (x) : P.torus R (r ⊗ₜ x) = r • P.ι x := (Algebra.smul_def ..).symm

theorem commute_torus (t x) : Commute (P.torus R t) (P.ι x) := by simpa using (Commute.all t (1 ⊗ₜ x)).map (P.torus R)

theorem j_torus (t) : P.j * P.torus R t = P.torus R (act R σ t) * P.j := by
  induction t using TensorProduct.inductionOn <;> simp [P.j_mul, mul_add, add_mul, *]

theorem twist_pow (h : Generates σ n) (t) : (P.torus R t * P.j) ^ n = algebraMap R A (Algebra.norm R t * algebraMap F R a) := by
  have := h.isGalois
  have e (k) : (P.torus R t * P.j) ^ k = P.torus R (∏ i ∈ range k, act R (σ ^ i) t) * P.j ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ih, mul_assoc, ← mul_assoc P.j, j_torus, prod_range_succ', mul_comm _ (act R _ t), map_mul, map_prod (act R σ)]
      simp only [act_act, pow_succ', mul_assoc, pow_zero, map_one, AlgHom.one_apply]
  rw [e, h.prod (act R · t), ← algebraMap_norm, P.j_pow, AlgHom.commutes, map_mul, ← IsScalarTower.algebraMap_apply]

@[simps] def twist (h : Generates σ n) (t : R ⊗[F] K) (e : Algebra.norm R t * algebraMap F R a = algebraMap F R b) : Pres σ n b A where
  ι := P.ι
  j := P.torus R t * P.j
  j_mul x := by rw [mul_assoc, P.j_mul, (P.commute_torus ..).left_comm]
  j_pow := by rw [P.twist_pow h, e, ← IsScalarTower.algebraMap_apply]

variable (R) in
def split (h : σ ^ n = 1) : Pres σ n 1 (End R (R ⊗[F] K)) where
  ι := ((Algebra.lmul R _).restrictScalars F).comp Algebra.TensorProduct.includeRight
  j := AlgHom.toEnd (act R σ)
  j_mul x := LinearMap.ext fun t => map_mul (act R σ) (1 ⊗ₜ x) t
  j_pow := by rw [← map_pow, ← map_pow, h, map_one, map_one, map_one]

end Pres

theorem Generates.exists_algebra (h : Generates σ n) (z : a ≠ 0) (o : ∀ (x : K) d, Algebra.norm F x = a ^ d → n ∣ d) :
    ∃ (B : Type) (_ : DivisionRing B) (_ : Algebra F B), finrank F B = n ^ 2 ∧ Nonempty (Pres σ n a B) := by
  have := NeZero.of_pos h.pos
  let P := Pres.matrix h.pow_eq a
  have m (x) (k : ℕ) : P.ι x * P.j ^ k ∈ P.lin.range := ⟨_, (P.monomial h.pos ..).symm⟩
  let S := P.lin.range.toSubalgebra (by simpa using m 1 0) <| by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    simp only [P.lin_apply, sum_mul_sum, P.mul_mul]; exact sum_mem fun _ _ => sum_mem fun _ _ => m ..
  let Q : Pres σ n a S := ⟨P.ι.codRestrict S fun x => show _ ∈ P.lin.range by simpa using m x 0, ⟨P.j, show _ ∈ P.lin.range by simpa using m 1 1⟩,
    fun x => Subtype.ext (P.j_mul x), Subtype.ext P.j_pow⟩
  have s : Surjective Q.lin := fun ⟨_, c, e⟩ => ⟨c, Subtype.ext ((map_sum S.val ..).trans e)⟩
  have : NoZeroDivisors S := ⟨fun {x y} e => or_iff_not_imp_left.2 fun z => by
    obtain ⟨w, i⟩ := Q.exists_inverse h s o z
    rw [← one_mul y, ← i, mul_assoc, e, mul_zero]⟩
  have := NoZeroDivisors.to_isDomain S
  exact ⟨S, divisionRingOfFiniteDimensional F _, S.algebra,
    (LinearEquiv.ofBijective _ ⟨Q.injective h z, s⟩).finrank_eq.symm.trans (by simp [finrank_pi_fintype, h.1, sq]), ⟨Q⟩⟩

end SteinbergForms.Hasse
