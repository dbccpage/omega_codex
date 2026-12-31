import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Defs

noncomputable section
namespace ShtukaTheory.Abelian.Order
open Matrix Module Submodule

theorem exists_free {Z M : Type} [CommRing Z] [IsDomain Z] [AddCommGroup M] [Module Z M]
    (tf : ∀ (c : Z) (x : M), c • x = 0 → c = 0 ∨ x = 0)
    (bezout : ∀ a b : Z, ∃ g x y s t : Z, a = g * x ∧ b = g * y ∧ x * s + y * t = 1) {N : Submodule Z M} (fg : N.FG) :
    ∃ (n : ℕ) (e : Fin n → M), LinearIndependent Z e ∧ span Z (Set.range e) = N := by
  have step (n : ℕ) (v : Fin (n + 1) → M) (c : Fin (n + 1) → Z) : ∃ (x : M) (v' : Fin n → M) (d : Z),
      span Z {x} ⊔ span Z (Set.range v') = span Z (Set.range v) ∧ ∑ k, c k • v k = d • x ∧ (d = 0 → ∀ k, c k = 0) := by
    induction n with
    | zero => exact ⟨v 0, Fin.tail v, c 0, by rw [Fin.range_fin_succ v, span_insert], by simp, by simp⟩
    | succ n ih =>
      obtain ⟨x, v', d, sp, sum, zero⟩ := ih (Fin.tail v) (Fin.tail c)
      obtain ⟨g, a, b, s, t, ea, rfl, one⟩ := bezout (c 0) d
      refine ⟨a • v 0 + b • x, Fin.cons (-t • v 0 + s • x) v', g, ?_, ?_, ?_⟩
      · rw [Fin.range_fin_succ v, Fin.range_cons, span_insert, span_insert, ← sp, ← sup_assoc, ← sup_assoc,
          ← span_insert, ← span_insert]
        congr 1
        refine le_antisymm (span_le.2 (Set.pair_subset ?_ ?_)) (span_le.2 (Set.pair_subset ?_ ?_)) <;>
          refine mem_span_pair.2 ?_
        exacts [⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨s, -b, by linear_combination (norm := module) one • v 0⟩,
          ⟨t, a, by linear_combination (norm := module) one • x⟩]
      · rw [Fin.sum_univ_succ, ea]; erw [sum]; module
      · rintro rfl
        exact Fin.cases (by simp [ea]) (zero (by simp))
  obtain ⟨n, v, rfl⟩ := fg_iff_exists_fin_generating_family.1 fg
  clear fg
  induction n with
  | zero => exact ⟨0, v, linearIndependent_empty_type, rfl⟩
  | succ n ih =>
    by_cases li : LinearIndependent Z v
    · exact ⟨_, v, li, rfl⟩
    obtain ⟨c, e, k, ne⟩ := Fintype.not_linearIndependent_iff.1 li
    obtain ⟨x, v', d, sp, sum, zero⟩ := step n v c
    obtain rfl := (tf _ _ (sum ▸ e)).resolve_left fun h => ne (zero h k)
    simpa [← sp] using ih v'

section Blk
variable {n : ℕ} {S : Type} [CommRing S] (A B A' B' : Matrix (Fin n) (Fin n) S)

theorem blk_mul' : blk A B * blk A' B' = blk (A * A') (B * B') := by
  simp [blk, fromBlocks_multiply, blockDiagonal_mul]

theorem blk_one' : blk (1 : Matrix (Fin n) (Fin n) S) 1 = 1 := by
  simp [blk, ← Pi.one_def]

theorem blk_cases (a b : HomologyBasisIndex (4 * n)) : (∀ (S : Type) [Zero S] (A B : Matrix _ _ S), blk A B a b = 0) ∨ ∃ k l,
    (∀ (S : Type) [Zero S] (A B : Matrix _ _ S), blk A B a b = A k l) ∨
    ∀ (S : Type) [Zero S] (A B : Matrix _ _ S), blk A B a b = B k l := by
  obtain ⟨a | a, rfl⟩ := (eight n).surjective a <;> obtain ⟨b | b, rfl⟩ := (eight n).surjective b <;>
    by_cases e : a.2 = b.2 <;>
    first
    | left; simp [blk, blockDiagonal_apply, e]; done
    | exact .inr ⟨a.1, b.1, by simp [blk, blockDiagonal_apply, e]⟩

theorem blk_add' : blk (A + A') (B + B') = blk A B + blk A' B' := by
  ext a b; rcases blk_cases a b with h | ⟨k, l, h | h⟩ <;> simp [h]

theorem blk_smul' (c : S) : blk (c • A) (c • B) = c • blk A B := by
  ext a b; rcases blk_cases a b with h | ⟨k, l, h | h⟩ <;> simp [h]

theorem trace_blk' : (blk A B).trace = 4 * A.trace + 4 * B.trace := by
  rw [Matrix.trace, ← (eight n).sum_comp]
  simp [blk, Matrix.trace, Fintype.sum_prod_type, Finset.mul_sum]

end Blk

structure Frob (K E : Type) [Field K] [Ring E] [Algebra K E] where
  tr : E →ₗ[K] K
  dag : E →ₗ[K] E
  comm (x y) : tr (x * y) = tr (y * x)
  daggerMul (x y) : dag (x * y) = dag y * dag x
  daggerDagger (x) : dag (dag x) = x
  trace_involution₂ (x) : tr (dag x) = tr x
  r : ℕ
  α : Fin r → E
  β : Fin r → E
  expand (x) : ∑ k, tr (β k * x) • α k = x

namespace Frob
variable {K E : Type} [Field K] [Ring E] [Algebra K E] (A : Frob K E) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem ext {x y : E} (h : ∀ z, A.tr (z * x) = A.tr (z * y)) : x = y := by
  rw [← A.expand x, ← A.expand y]; simp only [h]

theorem involution_one₂ : A.dag 1 = 1 := by simpa [A.daggerDagger] using (A.daggerMul (A.dag 1) 1).symm

theorem trace_involution₂_mul (x y : E) : A.tr (A.dag x * y) = A.tr (A.dag y * x) := by rw [← A.trace_involution₂, A.daggerMul, A.daggerDagger]

def IsDual (a b : ι → E) : Prop := ∀ x y, ∑ k, A.tr (x * a k) * A.tr (y * b k) = A.tr (x * y)

theorem isDual_of {a b : ι → E} (h : ∀ x, ∑ k, A.tr (b k * x) • a k = x) : A.IsDual a b := fun x y => by
  conv_rhs => rw [← h y]
  simp [Finset.mul_sum, A.comm y, mul_comm]

theorem isDual : A.IsDual A.α A.β := A.isDual_of A.expand

variable {A} in
theorem IsDual.symm {a b : ι → E} (h : A.IsDual a b) : A.IsDual b a := fun x y => by
  rw [A.comm, ← h]; simp only [mul_comm]

variable {A} in
theorem IsDual.dag {a b : ι → E} (h : A.IsDual a b) : A.IsDual (fun k => A.dag (a k)) fun k => A.dag (b k) := fun x y => by
  simp only [A.comm _ (A.dag _), A.trace_involution₂_mul _ x, A.trace_involution₂_mul _ y]
  rw [h, ← A.daggerMul, A.trace_involution₂, A.comm]

theorem sum_eq {M : Type} [AddCommGroup M] [Module K M] (B : E →ₗ[K] E →ₗ[K] M) {a b : ι → E} {a' b' : κ → E}
    (h : ∀ x y, ∑ k, A.tr (x * a k) * A.tr (y * b k) = ∑ k, A.tr (x * a' k) * A.tr (y * b' k)) :
    ∑ k, B (a k) (b k) = ∑ k, B (a' k) (b' k) := by
  have key {ι : Type} [Fintype ι] (a b : ι → E) : ∑ k, B (a k) (b k) =
      ∑ x : _ × _, (∑ k, A.tr (A.β x.1 * a k) * A.tr (A.β x.2 * b k)) • B (A.α x.1) (A.α x.2) := by
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => rw [← A.expand (a k), ← A.expand (b k)]
    simp [Fintype.sum_prod_type_right, Finset.smul_sum, smul_smul, mul_comm]
  rw [key, key a']; simp only [h]

section Sandwich
variable {M : Type} [Ring M] [Algebra K M] (φ : E →ₐ[K] M)

theorem sum_eq' (u : M) {a b : ι → E} {a' b' : κ → E}
    (h : ∀ x y, ∑ k, A.tr (x * a k) * A.tr (y * b k) = ∑ k, A.tr (x * a' k) * A.tr (y * b' k)) :
    ∑ k, φ (a k) * u * φ (b k) = ∑ k, φ (a' k) * u * φ (b' k) :=
  A.sum_eq ((LinearMap.mul K M).compl₁₂ (LinearMap.mulRight K u ∘ₗ φ.toLinearMap) φ.toLinearMap) h

def S : M →ₗ[K] M where
  toFun u := ∑ k, φ (A.α k) * u * φ (A.β k)
  map_add' _ _ := by simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

variable {A} in
theorem IsDual.S_eq {a b : ι → E} (h : A.IsDual a b) (u : M) : A.S φ u = ∑ k, φ (a k) * u * φ (b k) :=
  A.sum_eq' φ u (a := A.α) (b := A.β) (a' := a) (b' := b) fun x y => by rw [h, A.isDual]

theorem S_comm (d : E) (u : M) : φ d * A.S φ u = A.S φ u * φ d := by
  have := A.sum_eq' φ u (a := fun k => d * A.α k) (b := A.β) (a' := A.α) (b' := fun k => A.β k * d) fun x y => by
    simp only [← mul_assoc, A.comm (y * _) d, A.isDual _ _]
  simpa [A.isDual.S_eq, Finset.mul_sum, Finset.sum_mul, mul_assoc] using this

theorem S_mul {c : M} (h : ∀ d, φ d * c = c * φ d) (u : M) : A.S φ (c * u) = c * A.S φ u := by
  simp [A.isDual.S_eq, Finset.mul_sum, ← mul_assoc, h]

def z : E := ∑ k, A.α k * A.β k

theorem S_one : A.S φ 1 = φ A.z := by simp [A.isDual.S_eq, z]

theorem z_comm (d : E) : d * A.z = A.z * d := by simpa [S_one] using A.S_comm (.id K E) d 1

variable {A} in
theorem IsDual.z_eq {a b : ι → E} (h : A.IsDual a b) : A.z = ∑ k, a k * b k := by simpa [S_one] using h.S_eq (.id K E) 1

theorem involution_z : A.dag A.z = A.z := by
  conv_rhs => rw [A.isDual.symm.dag.z_eq]
  simp [z, A.daggerMul]

theorem S_S (u : M) : A.S φ (A.S φ u) = φ A.z * A.S φ u := by
  simpa [S_one, S_comm] using A.S_mul φ (A.S_comm φ · u) 1

variable {A} {w : E}

theorem w_comm (h : A.z * w = 1) (d : E) : d * w = w * d :=
  Commute.units_inv_right (u := ⟨A.z, w, h, (A.z_comm w).trans h⟩) (A.z_comm d)

theorem involution_inverse_z (h : A.z * w = 1) : A.dag w = w :=
  left_inv_eq_right_inv (by rw [← A.involution_z, ← A.daggerMul, h, A.involution_one₂]) h

end Sandwich

section Basis
variable {n : ℕ} (e : Basis (Fin n) K E)

def dual (k : Fin n) : E := ∑ l, e.repr (A.α l) k • A.β l

theorem tr_dual (k : Fin n) (x : E) : A.tr (A.dual e k * x) = e.repr x k := by
  conv_rhs => rw [← A.expand x]
  simp [dual, Finset.sum_mul, mul_comm]

theorem isDual_basis : A.IsDual e (A.dual e) := A.isDual_of fun x => by simp [tr_dual]

theorem trace_left (x : E) : (Algebra.leftMulMatrix e x).trace = A.tr (x * A.z) := by
  simp only [(A.isDual_basis e).z_eq, Finset.mul_sum, map_sum, Matrix.trace, diag, Algebra.leftMulMatrix_eq_repr_mul,
    ← A.tr_dual]
  exact Finset.sum_congr rfl fun k _ => by rw [A.comm, mul_assoc]

def φ : E →ₐ[K] Matrix (HomologyBasisIndex (4 * n)) (HomologyBasisIndex (4 * n)) K := .ofLinearMap
  { toFun d := blk (Algebra.leftMulMatrix e (A.dag d))ᵀ (Algebra.leftMulMatrix e d)
    map_add' _ _ := by simp [blk_add']
    map_smul' _ _ := by simp [blk_smul'] }
  (by simp [A.involution_one₂, blk_one']) fun _ _ => by simp [A.daggerMul, blk_mul']

theorem φ_apply (d : E) : A.φ e d = blk (Algebra.leftMulMatrix e (A.dag d))ᵀ (Algebra.leftMulMatrix e d) := rfl

theorem trace_φ (d : E) : (A.φ e d).trace = 8 * A.tr (d * A.z) := by
  rw [φ_apply, trace_blk', trace_transpose, A.trace_left, A.trace_left, A.trace_involution₂_mul, involution_z, z_comm]; ring

def gram : Matrix (Fin n) (Fin n) K := .of fun k l => A.tr (A.dag (e k) * e l)

theorem gram_symm : (A.gram e)ᵀ = A.gram e := Matrix.ext fun _ _ => A.trace_involution₂_mul _ _

theorem gram_adj {f g : E →ₗ[K] E} (h : ∀ x y, A.tr (A.dag (f x) * y) = A.tr (A.dag x * g y)) :
    (LinearMap.toMatrix e e f)ᵀ * A.gram e = A.gram e * LinearMap.toMatrix e e g := by
  ext k l
  have := h (e k) (e l)
  rw [← e.sum_repr (f _), ← e.sum_repr (g _)] at this
  simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_eq_mul] at this
  simpa [Matrix.mul_apply, gram, LinearMap.toMatrix_apply, mul_comm] using this

theorem gram_left (d : E) : (Algebra.leftMulMatrix e d)ᵀ * A.gram e = A.gram e * Algebra.leftMulMatrix e (A.dag d) :=
  A.gram_adj e fun x y => by simp [A.daggerMul, mul_assoc]

def right (d : E) : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix e e (.mulRight K d)

theorem right_apply (d : E) (k l) : right e d k l = e.repr (e l * d) k := LinearMap.toMatrix_apply ..

theorem right_mul (d d' : E) : right e d * right e d' = right e (d' * d) := by
  rw [right, right, right, ← LinearMap.toMatrix_comp, LinearMap.mulRight_mul]

theorem left_right (d d' : E) : Algebra.leftMulMatrix e d * right e d' = right e d' * Algebra.leftMulMatrix e d := by
  rw [right, Algebra.leftMulMatrix_apply, ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul]
  exact congrArg _ (LinearMap.ext fun x => (mul_assoc _ _ _).symm)

def rightT : E →ₐ[K] Matrix (Fin n) (Fin n) K := .ofLinearMap
  { toFun d := (right e d)ᵀ
    map_add' _ _ := by ext; simp [right_apply, mul_add]
    map_smul' _ _ := by ext; simp [right_apply] }
  (by simp [right]) fun _ _ => by simp [← right_mul]

theorem rightT_apply (d : E) : rightT e d = (right e d)ᵀ := rfl

theorem gram_right (d : E) : (right e d)ᵀ * A.gram e = A.gram e * right e (A.dag d) :=
  A.gram_adj e fun x y => by simp only [LinearMap.mulRight_apply, A.daggerMul]; rw [mul_assoc, A.comm, mul_assoc]

end Basis

section Tensors
variable {ν : Type}

def app (X : Matrix ν ν E) (z : E) : Matrix ν ν K := X.map fun y => A.tr (z * y)

theorem app_injective : Function.Injective (A.app (ν := ν)) := fun _ _ h =>
  Matrix.ext fun a b => A.ext fun z => congrFun₂ (congrFun h z) a b

theorem exists_app (χ : E →ₗ[K] Matrix ν ν K) : ∃ X, ∀ z, A.app X z = χ z :=
  ⟨.of fun a b => ∑ k, χ (A.α k) a b • A.β k, fun z => by
    conv_rhs => rw [← A.expand z]
    ext a b
    simp [app, Finset.sum_mul, Matrix.sum_apply, A.comm z, mul_comm]⟩

theorem app_smul (c : K) (X : Matrix ν ν E) (z : E) : A.app (c • X) z = c • A.app X z := by ext; simp [app]

theorem app_sandwich (f : Matrix ν ι K) (X : Matrix ι ι E) (g : Matrix ι ν K) (z : E) :
    A.app (f.map (algebraMap K E) * X * g.map (algebraMap K E)) z = f * A.app X z * g := by
  ext
  simp [app, Matrix.mul_apply, Finset.mul_sum, Algebra.algebraMap_eq_smul_one, mul_comm]

variable [DecidableEq ι]

theorem app_left (f : Matrix ι ι K) (X : Matrix ι ι E) (z : E) : A.app (f.map (algebraMap K E) * X) z = f * A.app X z := by
  simpa using A.app_sandwich f X 1 z

theorem app_right (f : Matrix ι ι K) (X : Matrix ι ι E) (z : E) : A.app (X * f.map (algebraMap K E)) z = A.app X z * f := by
  simpa using A.app_sandwich 1 X f z

theorem app_scalar_left (d : E) (X : Matrix ι ι E) (z : E) : A.app (scalar ι d * X) z = A.app X (z * d) := by
  ext; simp [app, mul_assoc]

theorem app_scalar_right (d : E) (X : Matrix ι ι E) (z : E) : A.app (X * scalar ι d) z = A.app X (d * z) := by
  ext; simp only [app, map_apply, scalar_apply, mul_diagonal]; rw [← mul_assoc, A.comm, mul_assoc]

omit [DecidableEq ι] in
theorem quad (ψ ψ' : Matrix ι ι K) (X : Matrix ι ι E) :
    A.tr (ψ'.map (algebraMap K E) * Xᵀ.map A.dag * ψ.map (algebraMap K E) * X).trace =
      ∑ k, (ψ' * (A.app X (A.dag (A.α k)))ᵀ * ψ * A.app X (A.β k)).trace := by
  have e (Y : Matrix ι ι E) : A.tr (Y * X).trace = ∑ k, (A.app Y (A.α k) * A.app X (A.β k)).trace := by
    simp only [Matrix.trace, diag, Matrix.mul_apply, map_sum, app, map_apply, A.comm (A.α _), A.comm (A.β _)]
    rw [Finset.sum_comm (γ := Fin _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    simp only [A.isDual _ _]
  have t (z) : A.app (Xᵀ.map A.dag) z = (A.app X (A.dag z))ᵀ := Matrix.ext fun a b => (A.comm _ _).trans (A.trace_involution₂_mul _ _)
  simp only [e, app_sandwich, t]

end Tensors
end Frob
end ShtukaTheory.Abelian.Order
