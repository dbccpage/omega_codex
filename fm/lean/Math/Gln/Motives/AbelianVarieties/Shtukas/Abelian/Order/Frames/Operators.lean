import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Frames.Casimir

noncomputable section
namespace ShtukaTheory.Abelian.Order
open Matrix Polynomial Filter Finset WeilPolynomialFrames
open scoped TensorProduct

variable {h : ℕ} {c₀ : ℝ} {I : Index}

namespace Ops
variable {S S' C : Type} [Ring S] [Ring S'] [CommRing C]

def bez (w : Weil h c₀) (a b : S) : S :=
  ∑ k ∈ range (2 * h), w.P.coeff (k + 1) • ∑ l ∈ range (k + 1), a ^ l * b ^ (k - l)

def half (w : Weil h c₀) (χ : ℤ[X]) (a b : S) : S := aeval (aeval a (derivative w.P)) χ.divX * bez w a b

theorem map_half (w : Weil h c₀) (χ) (f : S →+* S') (a b : S) : f (half w χ a b) = half w χ (f a) (f b) := by
  simp [half, bez, WeilPolynomialFrames.map_aeval]

theorem sub_mul_bezoutian (w : Weil h c₀) (a b : C) : (a - b) * bez w a b = aeval a w.P - aeval b w.P := by
  rw [aeval_eq, aeval_eq, ← sum_sub_distrib, sum_range_succ', bez, Finset.mul_sum, pow_zero, pow_zero, sub_self, add_zero]
  exact sum_congr rfl fun k _ => by rw [mul_smul_comm, ← smul_sub, ← geom_sum₂_mul, mul_comm]; rfl

theorem bezoutian_self (w : Weil h c₀) (a : C) : bez w a a = aeval a (derivative w.P) := by
  rw [aeval_eq_sum_range' (n := 2 * h + 1) (by have := natDegree_derivative_le w.P; rw [w.degree] at this; omega),
    sum_range_succ, coeff_derivative, coeff_eq_zero_of_natDegree_lt (by simp [w.degree]), zero_mul, zero_smul, add_zero]
  refine sum_congr rfl fun k _ => ?_
  have := geom_sum₂_self a (k + 1)
  simp only [Nat.add_sub_cancel] at this
  simp [this, coeff_derivative, mul_assoc]

theorem half_self (w : Weil h c₀) {χ : ℤ[X]} {a : C} (e : aeval a (χ.comp (derivative w.P)) = 0) :
    half w χ a a = -χ.coeff 0 := by
  rw [aeval_comp, ← χ.divX_mul_X_add] at e
  rw [half, bezoutian_self, eq_neg_iff_add_eq_zero, ← e]
  simp

section
variable (R : Type) [CommRing R] [Algebra R S] (w : Weil h c₀)

structure Sides (Ψ Ψ' Φ Φ' : S) (Θ : C →+* Module.End R S) (τ : C →+* C) (ψ ψ' φ φ' : C) : Prop where
  invol (c) : τ (τ c) = c
  adj (t : S →+ R) : (∀ x y, t (x * y) = t (y * x)) → ∀ c x y, t (Θ c x * y) = t (x * Θ (τ c) y)
  pair : Pair w ψ ψ' φ φ'
  kill (q : ℤ[X]) : aeval Ψ q = 0 → aeval ψ q = 0
  val : Θ ψ = .mulLeft R Ψ ∧ Θ ψ' = .mulLeft R Ψ' ∧ Θ φ = .mulRight R Φ ∧ Θ φ' = .mulRight R Φ' ∧
    Θ (τ ψ) = .mulRight R Ψ ∧ Θ (τ ψ') = .mulRight R Ψ' ∧ Θ (τ φ) = .mulLeft R Φ ∧ Θ (τ φ') = .mulLeft R Φ'

variable {w} {Ψ Ψ' Φ Φ' : S}

theorem exists_sides (r : Pair w Ψ Ψ' Φ Φ') :
    ∃ (C : Type) (_ : CommRing C) (Θ : C →+* Module.End R S) (τ : C →+* C) (ψ ψ' φ φ' : C), Sides R w Ψ Ψ' Φ Φ' Θ τ ψ ψ' φ φ' := by
  obtain ⟨C, _, f, a, b, c, d, i, rfl, rfl, rfl, rfl⟩ := exists_comm r.fst.commute r.snd.commute r.FF r.FV r.VerschiebungFrobeniusCommute r.VV
  let L : C →+* Module.End R S := (Algebra.lmul R S).toRingHom.comp f
  let L' : C →+* Module.End R S :=
    (Module.toModuleEnd R (S := Sᵐᵒᵖ) S).comp (f.toOpposite fun x y => (Commute.all x y).map f)
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : C ⊗[ℤ] C →+* Module.End R S, ∀ u v x, Θ (u ⊗ₜ v) x = f u * (x * f v) :=
    ⟨(Algebra.TensorProduct.lift L.toIntAlgHom L'.toIntAlgHom fun u v =>
      LinearMap.commute_mulLeft_right (R := R) (f u) (f v)).toRingHom, fun _ _ _ => rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : C ⊗[ℤ] C →+* C ⊗[ℤ] C, ∀ u v, τ (u ⊗ₜ v) = v ⊗ₜ u :=
    ⟨(Algebra.TensorProduct.comm ℤ C C).toRingHom, fun _ _ => rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : C →+* C ⊗[ℤ] C, ∀ u, l u = u ⊗ₜ 1 := ⟨Algebra.TensorProduct.includeLeftRingHom, fun _ => rfl⟩
  refine ⟨C ⊗[ℤ] C, inferInstance, Θ, τ, l a, l b, τ (l c), τ (l d), fun k => ?_, fun t ht k x y => ?_,
    ⟨(r.fst.of_map i).map l, ((r.snd.of_map i).map l).map τ, mul_comm _ _, mul_comm _ _, mul_comm _ _, mul_comm _ _⟩,
    fun q e => ?_, by simp [LinearMap.ext_iff, hl, hτ, hΘ]⟩
  · induction k <;> simp only [map_zero, map_add, *]
  · induction k with
    | tmul u v => simp only [hτ, hΘ, mul_assoc, ht (f u)]
    | add u v a b => simp [add_mul, mul_add, a, b]
  · exact (WeilPolynomialFrames.map_aeval l a q).symm.trans (by rw [show aeval a q = 0 from i (by rw [WeilPolynomialFrames.map_aeval, e, map_zero]), map_zero])

variable {R} {Θ : C →+* Module.End R S} {τ : C →+* C} {ψ ψ' φ φ' : C} (s : Sides R w Ψ Ψ' Φ Φ' Θ τ ψ ψ' φ φ')

variable (Ψ Φ) in
def Good (f : Module.End R S) : Prop := (∀ x, Ψ * f x = f x * Φ ∧ Φ * f x = f x * Ψ) ∧
  ∀ t : S →+ R, (∀ x y, t (x * y) = t (y * x)) → ∀ x y, t (f x * y) = t (x * f y)

include s in
theorem Sides.good {k : C} (e : ψ * k = φ * k) : Good Ψ Φ (Θ (k * τ k)) := by
  refine ⟨fun x => ⟨?_, ?_⟩, fun t ht x y => by rw [s.adj t ht, map_mul τ, s.invol, mul_comm k]⟩
  · simpa [s.val] using congrArg (fun c => Θ (c * τ k) x) e
  · have : τ φ * (k * τ k) = τ ψ * (k * τ k) := by
      rw [mul_left_comm, ← map_mul, ← e, map_mul, mul_left_comm]
    simpa [s.val] using congrArg (Θ · x) this

variable (R)

theorem good_casimir_mul_casimir (r : Pair w Ψ Ψ' Φ Φ') : Good Ψ Φ
    (casimir w (LinearMap.mulLeft R Ψ) (.mulLeft R Ψ') (.mulRight R Φ) (.mulRight R Φ') *
      casimir w (LinearMap.mulRight R Ψ) (.mulRight R Ψ') (.mulLeft R Φ) (.mulLeft R Φ')) := by
  obtain ⟨C, _, Θ, τ, ψ, ψ', φ, φ', s⟩ := exists_sides R r
  simpa only [map_mul, map_casimir, s.val] using s.good s.pair.mul_eq

variable (w) in
def proj (χ : ℤ[X]) (Ψ Φ : S) : Module.End R S :=
  half w χ (LinearMap.mulLeft R Ψ) (.mulRight R Φ) * half w χ (LinearMap.mulRight R Ψ) (.mulLeft R Φ)

theorem good_proj (r : Pair w Ψ Ψ' Φ Φ') {χ : ℤ[X]} (e : aeval Ψ (χ.comp (derivative w.P)) = 0) :
    Good Ψ Φ (proj R w χ Ψ Φ) ∧ ∀ x, Ψ * x = x * Φ → Φ * x = x * Ψ → proj R w χ Ψ Φ x = χ.coeff 0 ^ 2 • x := by
  obtain ⟨C, _, Θ, τ, ψ, ψ', φ, φ', s⟩ := exists_sides R r
  rw [show proj R w χ Ψ Φ = Θ (half w χ ψ φ * τ (half w χ ψ φ)) by simp only [proj, map_mul, map_half, s.val]]
  refine ⟨s.good ?_, fun x a b => ?_⟩
  · have := sub_mul_bezoutian w ψ φ
    rw [s.pair.fst.root, s.pair.snd.root] at this
    rw [half]
    linear_combination aeval (aeval ψ (derivative w.P)) χ.divX * this
  let J : Ideal C :=
    { carrier := {c | Θ c x = 0}
      zero_mem' := by simp
      add_mem' := by simp +contextual
      smul_mem' := by simp +contextual }
  have eq (c d : C) : Ideal.Quotient.mk J c = Ideal.Quotient.mk J d ↔ Θ c x = Θ d x :=
    Ideal.Quotient.eq.trans (by simp [J, sub_eq_zero])
  have key (π : C →+* C ⧸ J) (k : π φ = π ψ) : π (half w χ ψ φ) = -χ.coeff 0 := by
    rw [map_half, k, ← map_half, half_self w (s.kill _ e)]; simp
  rw [(eq _ (χ.coeff 0 ^ 2 : ℤ)).1, map_intCast, Module.End.intCast_apply]
  rw [map_mul, key _ ((eq _ _).2 (by simp [s.val, a])), ← RingHom.comp_apply _ τ,
    key ((Ideal.Quotient.mk J).comp τ) ((eq (τ φ) (τ ψ)).2 (by simp [s.val, b]))]
  simp [sq]

end

def HasWeightedCoeffSizeBound (q : I → ℤ[X]) (b c : ℝ) : Prop := ∀ k : ℕ, I.SizeLE (fun i => (q i).coeff k) (c - k * b)

section
variable {B : (I → S) → ℝ → Prop} (c : Calculus B) {f g f' g' : I → S} {a b : ℝ}
include c

theorem size_zsmul {m : I → ℤ} (k : I.SizeLE (fun i => m i) a) (l : B f b) : B (fun i => m i • f i) (a + b) := by
  simpa only [zsmul_eq_mul, Pi.mul_def] using c.mul (c.int k) l

theorem size_sum {κ : Type} {s : Finset κ} {f : κ → I → S} (k : ∀ k ∈ s, B (f k) a) : B (fun i => ∑ k ∈ s, f k i) a := by
  rw [← Finset.sum_fn]
  exact sum_induction f (B · a) (fun _ _ => c.add)
    (by simpa [Pi.zero_def] using c.int (m := fun _ => 0) (by simpa using Index.SizeLE.zero a)) k

theorem size_pow (k : B f a) : ∀ n : ℕ, B (fun i => f i ^ n) (n * a)
  | 0 => by simpa using c.int (m := fun _ => 1) (Index.SizeLE.const _)
  | n + 1 => by simpa [pow_succ, add_mul, Pi.mul_def] using c.mul (size_pow k n) k

theorem size_geom (k : B f a) (l : B g a) (n : ℕ) : B (fun i => ∑ m ∈ range (n + 1), f i ^ m * g i ^ (n - m)) (n * a) :=
  size_sum c fun m hm => c.mono (c.mul (size_pow c k m) (size_pow c l (n - m)))
    (by rw [Nat.cast_sub (mem_range_succ_iff.1 hm)]; linarith)

theorem size_aeval {q : I → ℤ[X]} {n : ℕ} (k : B f b) (wt : HasWeightedCoeffSizeBound q b a) (d : ∀ i, (q i).natDegree ≤ n) :
    B (fun i => aeval (f i) (q i)) a := by
  simp only [fun i => aeval_eq_sum_range' (Nat.lt_succ_of_le (d i)) (f i)]
  exact size_sum c fun m _ => c.mono (size_zsmul c (wt m) (size_pow c k m)) (by linarith)

variable {w : I → Weil h c₀} (wt : HasWeightedCoeffSizeBound (fun i => (w i).P) b ((2 * h : ℕ) * b))
include wt

theorem size_casimir (k : B f b) (l : B g b) (k' : B f' b) (l' : B g' b) :
    B (fun i => casimir (w i) (f i) (g i) (f' i) (g' i)) (h * b) := by
  have d {e f g : I → S} (j : B e b) (k : B f b) (l : B g b) : B (fun i => e i * divDiff (w i) (f i) (g i)) (h * b) :=
    c.mono (c.mul j (size_sum c (a := h * b - b) fun m _ =>
      c.mono (size_zsmul c (wt (h + m + 1)) (size_geom c k l m)) (by push_cast; linarith))) (by linarith)
  simpa [casimir, sub_eq_add_neg, Pi.add_def] using
    c.add (d k' k k') (c.mono (size_zsmul c (m := fun _ => -1) (Index.SizeLE.const _) (d l l l')) (zero_add _).le)

theorem size_half {χ : I → ℤ[X]} {n : ℕ} (k : B f b) (l : B g b) (wχ : HasWeightedCoeffSizeBound χ ((2 * h - 1) * b) a)
    (d : ∀ i, (χ i).natDegree ≤ n) : B (fun i => half (w i) (χ i) (f i) (g i)) a := by
  have x : B (fun i => aeval (f i) (derivative (w i).P)) ((2 * h - 1) * b) :=
    size_aeval c k (n := 2 * h) (fun m => ((wt (m + 1)).const_mul (m + 1)).cast
      (fun i => by simp [coeff_derivative, mul_comm]) (by push_cast; linarith))
      fun i => (natDegree_derivative_le _).trans (by simp [(w i).degree])
  have y : B (fun i => bez (w i) (f i) (g i)) ((2 * h - 1) * b) :=
    size_sum c fun m _ => c.mono (size_zsmul c (wt (m + 1)) (size_geom c k l m)) (by push_cast; linarith)
  exact c.mono (c.mul (size_aeval c x (q := fun i => (χ i).divX) (a := a - (2 * h - 1) * b)
    (fun m => (wχ (m + 1)).cast (fun i => by simp) (by push_cast; linarith)) fun i => natDegree_divX_le.trans (d i)) y)
    (by linarith)

end

theorem wt_of_roots {q : I → ℤ[X]} {n : ℕ} {r : I → ℝ} {b : ℝ} (m : ∀ i, (q i).Monic) (d : ∀ i, (q i).natDegree = n)
    (s : I.SizeLE r b) (le : ∀ i (z : ℂ), aeval z (q i) = 0 → ‖z‖ ≤ r i) : HasWeightedCoeffSizeBound q b (n * b) := fun k => by
  rcases le_or_gt k n with l | l
  · refine (((s.pow (n - k)).const_mul (n.choose k)).mono (by rw [Nat.cast_sub l]; linarith)).of_le (.of_forall fun i => ?_)
    simpa [d, mul_comm] using coeff_le_of_roots_le (f := algebraMap ℤ ℂ) k (m i) (IsAlgClosed.splits _)
      fun z hz => le i z (mem_aroots.1 hz).2
  · simpa [coeff_eq_zero_of_natDegree_lt ((d _).trans_lt l)] using Index.SizeLE.zero _

theorem norm_prod_mem {s : Multiset ℂ} {a b : ℝ} (p : 0 ≤ a) (k : ∀ z ∈ s, ‖z‖ ∈ Set.Icc a b) :
    ‖s.prod‖ ∈ Set.Icc (a ^ s.card) (b ^ s.card) := by
  induction s using Multiset.induction with
  | empty => simp
  | cons z s ih =>
    obtain ⟨x, y⟩ := Multiset.forall_mem_cons.1 k
    rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ', pow_succ']
    exact ⟨mul_le_mul x.1 (ih y).1 (by positivity) (norm_nonneg _),
      mul_le_mul x.2 (ih y).2 (norm_nonneg _) ((norm_nonneg _).trans x.2)⟩

theorem norm_root (w : Weil h c₀) {z : ℂ} (hz : aeval z w.P = 0) : ‖z‖ = √w.p := by
  rw [← w.ordinary.weil z hz, Real.sqrt_sq (norm_nonneg _)]

theorem norm_different (hc : 0 < c₀) (w : Weil h c₀) {z : ℂ} (hz : aeval z w.P = 0) :
    ‖aeval z (derivative w.P)‖ ∈ Set.Icc ((c₀ * √w.p) ^ (2 * h - 1)) ((2 * √w.p) ^ (2 * h - 1)) := by
  have m := w.ordinary.monic
  have sp := IsAlgClosed.splits (w.P.map (algebraMap ℤ ℂ))
  have mem : z ∈ w.P.aroots ℂ := mem_aroots.2 ⟨m.ne_zero, hz⟩
  have nd : (w.P.aroots ℂ).Nodup := nodup_roots (by
    simpa only [Polynomial.map_map, Subsingleton.elim (RingHom.comp _ _) (algebraMap ℤ ℂ)]
      using w.ordinary.separable.map (f := algebraMap ℚ ℂ))
  rw [← eval_map_algebraMap, ← derivative_map, sp.eval_root_derivative (m.map _) mem]
  have := norm_prod_mem (s := ((w.P.aroots ℂ).erase z).map (z - ·)) (a := c₀ * √w.p) (b := 2 * √w.p) (by positivity)
    (Multiset.forall_mem_map_iff.2 fun y hy => by
      obtain ⟨ne, k⟩ := nd.mem_erase_iff.1 hy
      have k := (mem_aroots.1 k).2
      exact ⟨w.apart z y hz k ne.symm, by linarith [norm_sub_le z y, norm_root w hz, norm_root w k]⟩)
  rwa [Multiset.card_map, Multiset.card_erase_of_mem mem, ← sp.natDegree_eq_card_roots, m.natDegree_map, w.degree] at this

theorem exists_root {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {Ψ : Matrix ι ι ℤ} {P q : ℤ[X]}
    (root : aeval Ψ P = 0) {y : ℂ} (hy : aeval y (aeval Ψ q).charpoly = 0) : ∃ z : ℂ, aeval z P = 0 ∧ aeval z q = y := by
  have e (q : ℤ[X]) : (aeval Ψ q).map (algebraMap ℤ ℂ) = aeval (intMat ℂ Ψ) (q.map (algebraMap ℤ ℂ)) := by
    rw [aeval_map_algebraMap]; exact (aeval_algHom_apply (Algebra.ofId ℤ ℂ).mapMatrix Ψ q).symm
  rw [← eval_map_algebraMap, ← charpoly_map, e] at hy
  have := mem_spectrum_iff_isRoot_charpoly.2 hy
  rw [spectrum.map_polynomial_aeval_of_nonempty _ _ (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _)] at this
  obtain ⟨z, hz, rfl⟩ := this
  have := spectrum.subset_polynomial_aeval _ (P.map (algebraMap ℤ ℂ)) ⟨z, hz, rfl⟩
  rw [← e, root, Matrix.map_zero _ (map_zero _), spectrum.zero_eq] at this
  exact ⟨z, (eval_map_algebraMap _ _).symm.trans this, (eval_map_algebraMap _ _).symm⟩

theorem wt_weil {w : I → Weil h c₀} {a : ℝ} (s : I.HasSize (fun i => (w i).p) a) :
    HasWeightedCoeffSizeBound (fun i => (w i).P) (a / 2) ((2 * h : ℕ) * (a / 2)) :=
  wt_of_roots (fun i => (w i).ordinary.monic) (fun i => (w i).degree) s.sqrt.sizeLE fun i _ hz => (norm_root (w i) hz).le

theorem aeval_irrel (A : Algebra ℤ S) {x : S} {q : ℤ[X]} (e : @aeval ℤ S _ _ A x q = 0) :
    @aeval ℤ S _ _ (Ring.toIntAlgebra S) x q = 0 := by rwa [Subsingleton.elim A (Ring.toIntAlgebra S)] at e

theorem pair (H : Frames h c₀) {w : Weil h c₀} {F V : S} (r : IsRoot w F V) :
    Pair w (intMat S (H.D w).F) (intMat S (H.V w)) (scalar _ F) (scalar _ V) := by
  have ne := w.prime.ne_zero
  have reg {A : Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) ℤ} (k : A.det ≠ 0) :=
    (isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero k).left).left
  have d : (w.p : Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) ℤ).det ≠ 0 := by rw [← diagonal_natCast, det_diagonal]; simp [ne]
  have rel : Rel w (H.D w).F (H.V w) := .of_root (H.mul_V w)
    (reg (A := (H.D w).F) (left_ne_zero_of_mul (b := (H.V w).det) (by rwa [← det_mul, H.mul_V]))
      (by simp only [← mul_assoc, H.mul_V, Nat.cast_comm])) (aeval_irrel _ (H.D w).root) (reg d)
  have c (A : Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) ℤ) (x : S) : intMat S A * scalar _ x = scalar _ x * intMat S A := by
    ext; simp [Int.cast_comm]
  exact ⟨rel.map (Int.castRingHom S).mapMatrix, (Rel.of_isRoot r).map _, c _ _, c _ _, c _ _, c _ _⟩

end Ops

open Ops in
theorem operators {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [Ring O] [Algebra ℤ_[ℓ] O] (T : Traced ℓ O) (H : Frames h c₀)
    (w : I → Weil h c₀) (F : I → O) : Operators T H w F := fun root => by
  have into {Ψ : Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) ℤ} {F : O} {f} (g : Good (R := ℤ_[ℓ]) (intMat O Ψ) (scalar _ F) f) :
      IntoLinear T Ψ F f := by
    refine ⟨g.1, g.2 (T.tr.toAddMonoidHom.comp (traceAddMonoidHom _ O)) fun x y => ?_⟩
    obtain ⟨d, f, -, e⟩ := T.rep
    change T.tr (x * y).trace = T.tr (y * x).trace
    simp only [trace, diag_apply, Matrix.mul_apply, map_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => PadicInt.ext (by rw [e, e, map_mul, map_mul, trace_mul_comm])
  refine ⟨fun i => into (good_casimir_mul_casimir _ (pair H (root i))), fun a s => ?_⟩
  have pos := H.pos
  have pos' := H.pos'
  have : Nonempty (HomologyBasisIndex (8 * h)) := ⟨.inl ⟨0, by omega⟩⟩
  let χ (i : I) := (aeval (H.D (w i)).F (derivative (w i).P)).charpoly
  obtain ⟨n, d⟩ : ∃ n, ∀ i, (χ i).natDegree = n := ⟨_, fun i => charpoly_natDegree_eq_dim _⟩
  have m (i) : (χ i).Monic := charpoly_monic _
  have roots (i) (y : ℂ) (hy : aeval y (χ i) = 0) :
      ‖y‖ ∈ Set.Icc ((c₀ * √(w i).p) ^ (2 * h - 1)) ((2 * √(w i).p) ^ (2 * h - 1)) := by
    obtain ⟨z, hz, rfl⟩ := exists_root (H.D (w i)).root hy
    exact norm_different pos' _ hz
  have sz {c : ℝ} (p : 0 < c) : I.HasSize (fun i => (c * √(w i).p) ^ (2 * h - 1)) ((2 * h - 1) * (a / 2)) :=
    ((s.sqrt.const_mul p).pow _).cast (fun _ => rfl) (by rw [Nat.cast_sub (by omega)]; simp)
  have wχ := wt_of_roots m d (sz two_pos).sizeLE fun i y hy => (roots i y hy).2
  have const : I.HasSize (fun i => |((χ i).coeff 0 : ℝ)|) (n * ((2 * h - 1) * (a / 2))) := by
    refine ((sz pos').pow n).squeeze (.of_forall fun i => ?_) (by simpa using (wχ 0).abs)
    have sp := IsAlgClosed.splits ((χ i).map (algebraMap ℤ ℂ))
    have := (norm_prod_mem (s := (χ i).aroots ℂ) (by positivity) fun y hy => roots i y (mem_aroots.1 hy).2).1
    rw [← sp.natDegree_eq_card_roots, (m i).natDegree_map, d] at this
    exact this.trans_eq (by simpa [aroots] using congrArg norm (sp.coeff_zero_eq_prod_roots_of_monic ((m i).map _)).symm)
  refine ⟨fun i => proj _ (w i) (χ i) (intMat O (H.D (w i)).F) (scalar _ (F i)), fun i => (χ i).coeff 0 ^ 2, _,
    (const.mul const).cast (fun i => by simp [sq]) rfl, fun i => ?_, fun B c k => ?_⟩
  · have := good_proj ℤ_[ℓ] (pair H (root i)) (χ := χ i) <|
      (WeilPolynomialFrames.map_aeval (Int.castRingHom O).mapMatrix (H.D (w i)).F _).symm.trans <| by
        rw [aeval_irrel _ ((aeval_comp (H.D (w i)).F).trans (aeval_self_charpoly _)), map_zero]
    exact ⟨into this.1, fun x l => this.2 x l.1 l.2⟩
  simp only [List.forall_mem_cons] at k
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩, ⟨d₁, d₂⟩, -⟩ := k
  have wt := wt_weil s
  have : 0 ≤ h * a := mul_nonneg h.cast_nonneg (Index.HasSize.one.le s (.of_forall fun i => by exact_mod_cast p_pos (w i)))
  exact ⟨c.mono (c.mul (size_casimir c wt a₁ b₁ c₂ d₂) (size_casimir c wt a₂ b₂ c₁ d₁)) (by linarith),
    c.mul (size_half c wt a₁ c₂ wχ fun i => (d i).le) (size_half c wt a₂ c₁ wχ fun i => (d i).le)⟩

end ShtukaTheory.Abelian.Order
