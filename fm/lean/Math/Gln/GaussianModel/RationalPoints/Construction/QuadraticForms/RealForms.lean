import Gln.GaussianModel.RationalPoints.Construction.QuadraticForms.PositiveMixture
import Gln.GaussianModel.RationalPoints.Construction.QuadraticForms.IntegerForms

noncomputable section
namespace GaussianFoundations.Points.Construction
open Zeros Zeros.Spectrum Probe Matrix Mixture
open scoped RealInnerProductSpace NNReal
variable {Z : Flow} {S : Spectrum Z} {E I J : Type*} [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] [Fintype I] [Fintype J] {π : S.Zero} {e : S.N}

variable (E) in
def ShiftEquivariantMap.dot (t : J → ℝ) : ShiftEquivariantMap (J → E) E := ∑ j, t j • .proj (M := fun _ => E) j

variable (E) in
def ShiftEquivariantMap.ofMatrix {I : Type*} (A : Matrix I J ℝ) : ShiftEquivariantMap (J → E) (I → E) := .pi fun i => .dot E (A i)

@[simp] theorem ShiftEquivariantMap.dot_apply (t : J → ℝ) (x : J → E) : dot E t x = ∑ j, t j • x j := by simp [dot]
@[simp] theorem ShiftEquivariantMap.ofMatrix_apply {I : Type*} (A : Matrix I J ℝ) (x : J → E) (i) : ofMatrix E A x i = ∑ j, A i j • x j := dot_apply ..

variable (e) in
def ShiftEquivariantMap.lists {I : Type*} : ShiftEquivariantMap (I → e.ideal) (I → S.N) := .pi fun i => (subtype _).comp (.proj (M := fun _ => e.ideal) i)

@[simp] theorem ShiftEquivariantMap.lists_apply {I : Type*} (x : I → e.ideal) (i) : lists e x i = x i := rfl

variable (e) in
def realVectorEmbedding {I : Type*} : (I → ℝ) →ₗ[ℝ] I → e.ideal := (LinearMap.toSpanSingleton ℝ e.ideal ⟨e, e.self_mem_ideal⟩).compLeft I

@[simp] theorem realVectorEmbedding_apply {I : Type*} (s : I → ℝ) (i) : (realVectorEmbedding e s i).1 = s i • e := rfl
theorem ofMatrix_realVectorEmbedding {I : Type*} (A : Matrix I J ℝ) (s) : ShiftEquivariantMap.ofMatrix e.ideal A (realVectorEmbedding e s) = realVectorEmbedding e (A *ᵥ s) := 
  funext fun i => Subtype.ext (by simp [mulVec, dotProduct, Finset.sum_smul, smul_smul])

theorem norm_sq_pos (h : N.Minimal π e) : 0 < ‖e‖ ^ 2 := pow_pos (norm_pos_iff.2 fun k => h.ne_zero (by simp [k])) 2
theorem mul_of_mem_ideal (h : N.Minimal π e) {x : S.N} (m : x ∈ e.ideal) : e * x = x := by obtain ⟨a, rfl⟩ := m; simp [← mul_assoc, h.mul_self]
theorem star_mul_of_mem_ideal (h : N.Minimal π e) {x : S.N} (m : x ∈ e.ideal) : star x * e = star x := by simpa [h.star_eq] using congrArg star (mul_of_mem_ideal h m)

theorem eq_smul_minimal (h : N.Minimal π e) {x : S.N} (m : x ∈ e.ideal) (s : star x = x) : x = (N.τ x / ‖e‖ ^ 2) • e := by
  obtain ⟨c, k⟩ := h.minimal x s
  rw [mul_of_mem_ideal h m, ← s, star_mul_of_mem_ideal h m, s] at k
  have : N.τ e = ‖e‖ ^ 2 := by rw [N.norm_sq, h.star_eq, h.mul_self]
  rw [k, map_smul, this, smul_eq_mul, mul_div_cancel_right₀ _ (norm_sq_pos h).ne']

theorem mul_star_self (h : N.Minimal π e) {x : S.N} (m : x ∈ e.ideal) : x * star x = (‖x‖ ^ 2 / ‖e‖ ^ 2) • e := by
  rw [N.norm_sq x, N.τ_comm]
  exact eq_smul_minimal h (IsProbeSpace.mul_mem m (star x)) (by simp)

theorem norm_star_mul (h : N.Minimal π e) {x v : S.N} (m : x ∈ e.ideal) (n : v ∈ e.ideal) : ‖star x * v‖ = ‖x‖ * ‖v‖ / ‖e‖ := by
  refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
  rw [← real_inner_self_eq_norm_sq, N.inner_mul_left, star_star, ← mul_assoc, mul_star_self h m, smul_mul_assoc, mul_of_mem_ideal h n, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

theorem mul_realVectorEmbedding {I : Type*} (h : N.Minimal π e) (s : I → ℝ) : mul (realVectorEmbedding e s) e = realVectorEmbedding e s := funext fun i => Subtype.ext (by simp [h.mul_self])

variable [DecidableEq I] [DecidableEq J]

theorem sum_mul_realVectorEmbedding {x : I → e.ideal} {a : I → S.N} (h : ∀ i, e * a i = x i) : ∑ i, mul (realVectorEmbedding e (Pi.single i 1)) (a i) = x :=
  funext fun i => Subtype.ext <| by
    simp only [Finset.sum_apply, Submodule.coe_sum, Probe.mul_apply, IsProbeSpace.coe_mul, realVectorEmbedding_apply, mul_class, smul_mul_assoc, h]
    simp [Pi.single_apply]

theorem span_realVectorEmbedding : span (Set.range fun i : I => realVectorEmbedding e (Pi.single i 1)) = ⊤ := by
  have : IsProbeSpace (span (Set.range fun i : I => realVectorEmbedding e (Pi.single i 1))) := ⟨inferInstance, fun z _ => shift_mem_span z⟩
  refine top_unique fun x _ => ?_
  choose a h using fun i => (x i).2
  rw [← sum_mul_realVectorEmbedding (x := x) (a := a) h]
  exact sum_mem fun i _ => IsProbeSpace.mul_mem (subset_span (Set.mem_range_self (f := fun i : I => realVectorEmbedding e (Pi.single i 1)) i)) _

theorem Mixture.positive_real : Positive (forms (I → e.ideal)) (∑ i, dirac (realVectorEmbedding e (Pi.single i 1))) := positive_sum span_realVectorEmbedding

namespace Form
variable (g : Form (I → e.ideal)) (A : Matrix I I ℝ) (x v : I → e.ideal) (s t : I → ℝ)

variable (e I) in
def sumSq : Form (I → e.ideal) := pi fun _ => comap (.subtype _) (normSq S)

@[simp] theorem sumSq_apply : sumSq I e x = ∑ i, ‖(x i).1‖ ^ 2 := by simp [sumSq]
theorem posDef_sumSq : (sumSq I e).PosDef := .pi fun _ => posDef_normSq.comap Subtype.val_injective

def matrix : Form (I → e.ideal) →ₗ[ℝ] Matrix I I ℝ where
  toFun g := .of fun i j => g.bil (realVectorEmbedding e (Pi.single i 1)) (realVectorEmbedding e (Pi.single j 1))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

variable (e) in
def ofMatrix : Matrix I I ℝ →ₗ[ℝ] Form (I → e.ideal) where
  toFun A := ⟨fun x => ∑ i, ∑ j, A i j / ‖e‖ ^ 2 * ⟪(x i).1, (x j).1⟫, by
    let p (i : I) := (ShiftEquivariantMap.subtype e.ideal).comp (.proj (M := fun _ => e.ideal) i)
    convert (∑ i, ∑ j, (A i j / ‖e‖ ^ 2) • ofBil ((innerₗ S.N).compl₁₂ (p i).1 (p j).1) (by simp)).mem using 1
    ext; simp only [sum_apply]; rfl⟩
  map_add' _ _ := by ext; simp [add_div, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum, mul_div_assoc, mul_assoc]

def realPart : Form (I → e.ideal) →ₗ[ℝ] Form (I → e.ideal) := ofMatrix e ∘ₗ matrix

def defect : ℝ := ∑ i, ∑ j, (‖g.kappa (realVectorEmbedding e (Pi.single i 1)) (realVectorEmbedding e (Pi.single j 1))‖ ^ 2 - g.matrix i j ^ 2 / ‖e‖ ^ 2)

theorem ofMatrix_apply : ofMatrix e A x = ∑ i, ∑ j, A i j / ‖e‖ ^ 2 * ⟪(x i).1, (x j).1⟫ := rfl
theorem realPart_eq : g.realPart = ofMatrix e g.matrix := rfl
theorem isSymm_matrix : g.matrix.IsSymm := .ext fun _ _ => bil_comm ..
theorem bil_realVectorEmbedding : g.bil (realVectorEmbedding e s) (realVectorEmbedding e t) = s ⬝ᵥ g.matrix *ᵥ t := by
  rw [← toLinearMap₂'_apply', show g.matrix = LinearMap.toMatrix₂' ℝ (g.bil.compl₁₂ (realVectorEmbedding e) (realVectorEmbedding e)) from rfl, toLinearMap₂'_toMatrix']; rfl
theorem apply_realVectorEmbedding : g (realVectorEmbedding e s) = quad g.matrix s := (g.bil_self _).symm.trans (bil_realVectorEmbedding ..)
theorem matrix_comap (B : Matrix I J ℝ) : (comap (.ofMatrix _ B) g).matrix = Bᵀ * g.matrix * B := by
  ext i j
  refine (bil_comap ..).trans ?_
  rw [ofMatrix_realVectorEmbedding, ofMatrix_realVectorEmbedding, bil_realVectorEmbedding, mulVec_single_one, mulVec_single_one, Matrix.mul_assoc]; rfl

theorem comap_ofMatrix (B : Matrix I J ℝ) : comap (.ofMatrix _ B) (ofMatrix e A) = ofMatrix e (Bᵀ * A * B) := by
  ext x
  simp only [comap_apply, ofMatrix_apply, ShiftEquivariantMap.ofMatrix_apply, Submodule.coe_sum, Submodule.coe_smul, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, Matrix.mul_assoc, Matrix.mul_apply, transpose_apply, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm_cycle]
  congr! 1
  rw [Finset.sum_comm, Finset.sum_comm_cycle]
  congr! 3; ring

variable {A}

theorem bil_ofMatrix (k : A.IsSymm) : (ofMatrix e A).bil x v = ∑ i, ∑ j, A i j / ‖e‖ ^ 2 * ⟪(x i).1, (v j).1⟫ := by
  have : ∑ i, ∑ j, A i j / ‖e‖ ^ 2 * ⟪(v i).1, (x j).1⟫ = ∑ i, ∑ j, A i j / ‖e‖ ^ 2 * ⟪(x i).1, (v j).1⟫ := by
    rw [Finset.sum_comm]; congr! 2; rw [k.apply, real_inner_comm]
  simp only [bil_eq, ofMatrix_apply, Pi.add_apply, Submodule.coe_add, inner_add_left, inner_add_right, mul_add, Finset.sum_add_distrib, this]
  ring

theorem kappa_sub [FiniteDimensional ℝ E] (g h : Form E) (x v : E) : (g - h).kappa x v = g.kappa x v - h.kappa x v :=
  eq_sub_of_add_eq (by rw [← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add, sub_add_cancel])

theorem kappa_ofMatrix (k : A.IsSymm) : (ofMatrix e A).kappa x v = ∑ i, ∑ j, (A i j / ‖e‖ ^ 2) • (star (x i).1 * (v j).1) := 
  ext_inner_right ℝ fun a => by
    simp only [inner_kappa, bil_ofMatrix _ _ k, sum_inner, real_inner_smul_left]
    congr! 3
    rw [N.inner_mul_left, star_star, real_inner_comm]; rfl

theorem matrix_ofMatrix (h : N.Minimal π e) (k : A.IsSymm) : (ofMatrix e A).matrix = A := by
  ext i j
  refine (bil_ofMatrix _ _ k).trans ?_
  simp only [realVectorEmbedding_apply, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp [Pi.single_apply, div_mul_cancel₀ _ (norm_sq_pos h).ne']

theorem kappa_real (h : N.Minimal π e) (k : A.IsSymm) : (ofMatrix e A).kappa (realVectorEmbedding e s) (realVectorEmbedding e t) = (s ⬝ᵥ A *ᵥ t / ‖e‖ ^ 2) • e := by
  simp only [kappa_ofMatrix _ _ k, realVectorEmbedding_apply, star_smul, star_trivial, h.star_eq, smul_mul_smul_comm, h.mul_self, smul_smul, dotProduct, mulVec, Finset.mul_sum, Finset.sum_div, Finset.sum_smul]
  congr! 3; ring

theorem norm_kappa_real (h : N.Minimal π e) (k : A.IsSymm) : ‖(ofMatrix e A).kappa (realVectorEmbedding e s) (realVectorEmbedding e t)‖ ^ 2 = (s ⬝ᵥ A *ᵥ t) ^ 2 / ‖e‖ ^ 2 := by
  rw [kappa_real s t h k, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; field_simp

theorem kappa_mem (h : N.Minimal π e) : g.kappa (realVectorEmbedding e s) v ∈ e.ideal := by rw [← mul_realVectorEmbedding h, kappa_mul_left, h.star_eq]; exact ⟨_, rfl⟩

theorem norm_kappa_rest (h : N.Minimal π e) : ‖(g - g.realPart).kappa (realVectorEmbedding e s) (realVectorEmbedding e t)‖ ^ 2 =
    ‖g.kappa (realVectorEmbedding e s) (realVectorEmbedding e t)‖ ^ 2 - (s ⬝ᵥ g.matrix *ᵥ t) ^ 2 / ‖e‖ ^ 2 := by
  rw [kappa_sub, norm_sub_sq_real, realPart_eq, norm_kappa_real s t h g.isSymm_matrix, kappa_real s t h g.isSymm_matrix,
    real_inner_smul_right, inner_kappa, mul_realVectorEmbedding h, bil_realVectorEmbedding]
  ring

theorem bil_sq_le_kappa (h : N.Minimal π e) : (s ⬝ᵥ g.matrix *ᵥ t) ^ 2 / ‖e‖ ^ 2 ≤ ‖g.kappa (realVectorEmbedding e s) (realVectorEmbedding e t)‖ ^ 2 := 
  sub_nonneg.1 ((sq_nonneg _).trans_eq (g.norm_kappa_rest s t h))

theorem kappa_self (h : N.Minimal π e) : g.kappa (realVectorEmbedding e s) (realVectorEmbedding e s) = (quad g.matrix s / ‖e‖ ^ 2) • e := 
  (eq_smul_minimal h (g.kappa_mem _ s h) (star_kappa ..)).trans (by rw [τ_kappa, bil_self, apply_realVectorEmbedding])

theorem defect_eq (h : N.Minimal π e) : g.defect = ∑ i, ∑ j, ‖(g - g.realPart).kappa (realVectorEmbedding e (Pi.single i 1)) (realVectorEmbedding e (Pi.single j 1))‖ ^ 2 := by
  simp only [defect, norm_kappa_rest _ _ _ h, mulVec_single_one, single_one_dotProduct, col_apply]

theorem defect_nonneg (h : N.Minimal π e) : 0 ≤ g.defect := by rw [g.defect_eq h]; positivity

theorem kappa_eq_sum (h : N.Minimal π e) : g.kappa x v = ∑ i, ∑ j, star (x i).1 * (g.kappa (realVectorEmbedding e (Pi.single i 1)) (realVectorEmbedding e (Pi.single j 1)) * (v j).1) := by
  have k (x : I → e.ideal) := sum_mul_realVectorEmbedding fun i => mul_of_mem_ideal h (x i).2
  simp only [← kappa_mul_right, ← kappa_mul_left, ← map_sum, ← LinearMap.sum_apply, k]

theorem norm_kappa_mul (h : N.Minimal π e) (a : e.ideal) : ‖g.kappa x (realVectorEmbedding e t) * a.1‖ = ‖g.kappa x (realVectorEmbedding e t)‖ * ‖a.1‖ / ‖e‖ := by
  rw [← star_kappa, norm_star_mul h (g.kappa_mem x t h) a.2, norm_star]

omit [DecidableEq I] in
theorem sum_sq_le {a b : I → ℝ} {K : I → I → ℝ} {r c : ℝ} (p : 0 ≤ r) (h : r ≤ ∑ i, ∑ j, K i j * (a i * b j) / c) :
    r ^ 2 ≤ (∑ i, ∑ j, K i j ^ 2) * ((∑ i, a i ^ 2) * ∑ j, b j ^ 2) / c ^ 2 := by
  refine (pow_le_pow_left₀ p h 2).trans ?_
  rw [Finset.sum_mul_sum _ _ (a · ^ 2)]
  simp only [← Finset.sum_div, div_pow]
  gcongr
  simpa only [Fintype.sum_prod_type, mul_pow] using Finset.sum_mul_sq_le_sq_mul_sq .univ (fun p : I × I => K p.1 p.2) fun p => a p.1 * b p.2

theorem kappa_sub_realPart (h : N.Minimal π e) : ‖g.kappa x v - g.realPart.kappa x v‖ ^ 2 ≤ g.defect * (sumSq I e x * sumSq I e v) / ‖e‖ ^ 4 := by
  rw [g.defect_eq h, ← kappa_sub, kappa_eq_sum _ x v h, sumSq_apply, sumSq_apply, pow_mul _ 2 2]
  refine sum_sq_le (norm_nonneg _) (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => le_of_eq ?_)
  rw [norm_star_mul h (x i).2 (by rw [← kappa_mul_right]; exact kappa_mem _ _ _ h), norm_kappa_mul _ _ _ h]; ring

theorem sub_realPart (h : N.Minimal π e) : (g x - g.realPart x) ^ 2 ≤ g.defect * sumSq I e x ^ 2 / ‖e‖ ^ 2 := by
  rw [g.defect_eq h, ← sub_apply, ← bil_self, ← τ_kappa, kappa_eq_sum _ x x h, sq (sumSq I e x), sumSq_apply, ← sq_abs, ← Real.norm_eq_abs]
  simp only [map_sum, ← N.inner_eq]
  refine sum_sq_le (norm_nonneg _) (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => (norm_inner_le_norm _ _).trans_eq ?_)
  rw [norm_kappa_mul _ _ _ h]; ring

end Form

theorem Mixture.exists_real {X : Matrix I I ℝ} (h : X.PosSemidef) : ∃ P : Mixture (I → ℝ), (∀ i j, (P.eval fun s => s i * s j) = X i j) ∧
    (∀ g : Form (I → e.ideal), (map (realVectorEmbedding e) P).eval g = (g.matrix * X).trace) ∧ (X.PosDef → Positive (forms _) (map (realVectorEmbedding e) P)) := by
  obtain ⟨P, m⟩ := exists_of_posSemidef h
  have key {P : Mixture (I → ℝ)} {X : Matrix I I ℝ} (m : ∀ i j, (P.eval fun s => s i * s j) = X i j) (g : Form (I → e.ideal)) :
      (map (realVectorEmbedding e) P).eval g = (g.matrix * X).trace := by simpa [Form.apply_realVectorEmbedding] using eval_quad P id m g.matrix
  refine ⟨P, m, key m, fun p => ?_⟩
  obtain ⟨c, pos, k⟩ := exists_sub_posSemidef p
  obtain ⟨R, r⟩ := exists_of_posSemidef k
  refine (positive_real.smul pos).mono ⟨map (realVectorEmbedding e) R, agree_iff.2 fun g => ?_⟩
  have : g.matrix.trace = ∑ i, g (realVectorEmbedding e (Pi.single i 1)) := Finset.sum_congr rfl fun _ _ => g.bil_self _
  rw [eval_add, key m, key r]; simp [mul_sub, this]

end GaussianFoundations.Points.Construction
