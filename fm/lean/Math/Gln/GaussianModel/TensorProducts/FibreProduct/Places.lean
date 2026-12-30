import Gln.GaussianModel.TensorProducts.FibreProduct.LimitClasses
import Gln.GaussianModel.TensorProducts.FibreProduct.Lift
import Gln.GaussianModel.TensorProducts.FibreProduct.Rational
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.JointPlaces

noncomputable section
namespace GaussianTensorProducts.Product
open Grand Grand.Limit Finset Filter Topology Matrix
open Build (HasOrder maj size)
open FormsAsCovers.Graph (Stretches LivesOn IsMajorant)
open FormsAsCovers.Graph.Measure (Model)
open Chow (of)

attribute [local instance] ratField

section
variable {n : ℕ} (t : ℝ)

theorem coe_dilation : (dilation n t).1 = ((Real.exp (t / n), 1) : 𝔸) • 1 := by
  refine Matrix.ext fun i j => ?_
  by_cases e : i = j <;> simp [dilation, Chain.join, 𝔸.joinGL, stretch, e, Matrix.one_apply]

theorem distorts_dilation : ∃ A ≤ Real.exp (2 * |t|), Test.LevelSeminormBound ((dilation n t).1 *ᵥ ·) 1 A := by
  have le (s : ℝ) (e : |s| = |t|) : max 1 |Real.exp (s / n)| ≤ Real.exp |t| := max_le (by simp) <| by
    rw [Real.abs_exp, Real.exp_le_exp, ← e]; exact (div_le_div_of_nonneg_right (le_abs_self s) n.cast_nonneg).trans (div_nat_le_self_of_nonnneg (abs_nonneg s) n)
  have one : (1 : 𝔸f) ∈ 𝔸.multiples ((1 : ℕ) : ℚ)⁻¹ := by simp [one_mem]
  refine ⟨max 1 |Real.exp (-t / n)| * max 1 |Real.exp (t / n)|, by rw [two_mul, Real.exp_add]; gcongr <;> exact le _ (by simp), ?_⟩
  simp only [coe_dilation, smul_mulVec, one_mulVec]
  exact .of_idele (a := .mkOfMulEqOne (Real.exp (t / n), 1) (Real.exp (-t / n), 1) (by simp [← Real.exp_add, neg_div])) one_ne_zero one one

theorem stretches_dilation [NeZero n] : Stretches (Real.exp (2 * |t|)) (DistribSMul.toAddMonoidHom (Exponent n) (dilation n t)⁻¹) := by
  obtain ⟨A, l, a⟩ := distorts_dilation (n := n) t
  obtain ⟨B, k, b⟩ := distorts_dilation (n := n) (-t)
  refine FormsAsCovers.Graph.stretches_smul (D := 1) (D' := 1) (A := A) (A' := B) a ?_ (by simpa) (by simpa using k) ?_
  · rwa [show (𝔸.dualGL (dilation n t)⁻¹)⁻¹.1 = (dilation n t)⁻¹.1ᵀ from rfl, ← dilation_neg, coe_dilation, transpose_smul, transpose_one, ← coe_dilation]
  rw [← dilation_neg, absDet_dilation (NeZero.ne n), Real.abs_exp, Real.exp_le_exp]; linarith [neg_le_abs t, abs_nonneg t]

theorem hasOrder_dilation_and_maj_le [NeZero n] {c : Chain n} {s K : ℕ} (h : HasOrder s c) (l : s < K) :
    HasOrder s (dilation n t • c) ∧ maj s (dilation n t • c) ≤ Real.exp (2 * |t|) ^ K * maj s c :=
  have a := stretches_dilation (n := n) t
  h.map fun φ k => ⟨_, ((a.le s φ).trans (mul_le_of_le_one_right (by positivity) k)).trans (pow_le_pow_right₀ a.1 l), c.smul_val ..⟩

end

variable {J : Type} [Fintype J] {r : J → ℕ} [∀ j, NeZero (r j)] {S : Set (Tuple r)} {Z : ∀ j, Single (r j)} {k : ℕ} {O : ∀ j, SummableMajorantData (Z j) k}

variable (S O) in
@[ext] structure Point where
  c : Tuple r
  mem : c ∈ S
  order (j) : HasOrder (O j).weak (c j)
  ne_zero : val c ≠ 0

namespace Point
variable (p : Point S O)

def weak : ℝ := ∑ j, maj (O j).weak (p.c j)
def strong : ℝ := ∑ j, maj (O j).strong (p.c j)

theorem order' (j) : HasOrder (O j).strong (p.c j) := ((p.order j).mono (O j).le).1
theorem le_weak (j) : maj (O j).weak (p.c j) ≤ p.weak := single_le_sum (fun j _ => (p.order j).nonneg) (mem_univ j)
theorem le_strong (j) : maj (O j).strong (p.c j) ≤ p.strong := single_le_sum (fun j _ => (p.order' j).nonneg) (mem_univ j)
theorem strong_le : p.strong ≤ p.weak := sum_le_sum fun j _ => ((p.order j).mono (O j).le).2

theorem abs_le {j φ s} (h : size (O j).strong φ ≤ s) : |(p.c j).val φ| ≤ s * p.strong :=
  ((p.order' j).abs_le h).trans (mul_le_mul_of_nonneg_left (p.le_strong j) ((Build.size_nonneg ..).trans h))

theorem abs_val_le (φ : Exps r) : |val p.c φ| ≤ (∑ j, size (O j).strong (φ j)) * p.strong := by
  rw [val_apply, sum_mul]; exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => p.abs_le le_rfl)

instance [Nonempty (Point S O)] : Divisors (Point S O) := FormsAsCovers.Graph.Measure.divisors (val := fun p : Point S O => val p.c) (h := strong) (w := weak)
  (fun p => (sum_nonneg fun j _ => (p.order' j).nonneg).lt_of_ne' fun z : p.strong = 0 => p.ne_zero (AddMonoidHom.ext fun φ => by simpa [z] using p.abs_val_le φ))
  strong_le (fun p c φ => by simp [val_apply, mul_sum])
  (fun ε e => by
    classical
    choose Δ a x using fun j => (O j).approx ε e
    refine ⟨_, .fun_sum (s := univ) fun j _ => (a j).comp (inj r j), fun p => ?_⟩
    simp only [val_comp, strong, weak, ← sum_sub_distrib, mul_sum]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => x j _ (p.order j)))
  fun φ => ⟨_, (abs_val_le · φ)⟩

section
variable [Nonempty (Point S O)] [DecidableEq J]

theorem isChains (j) : IsChains fun p : Point S O => p.c j := by
  obtain ⟨l, C, -, h⟩ := Build.exists_exponent (NeZero.ne (r j)) (O j).strong
  choose ψ l e using h
  exact ⟨fun φ => ⟨Pi.single j (ψ φ), funext fun p => (val_single ..).trans (e ..).symm⟩, _, C, fun φ p => by rw [e, mul_comm C]; exact p.abs_le (l φ)⟩

omit [DecidableEq J] [Nonempty (Point S O)] in
theorem exists_iff (j) : (p.c j).val ≠ 0 ↔ ∃ q : (O j).Q, Limit.chain q = p.c j := by simp [(O j).mem, OverRat.isFixed, p.order]

omit [Nonempty (Point S O)] in
theorem close {j u Δ} (h : (O j).Near u Δ) {ε} (e : 0 < ε) :
    ∀ᶠ i in atTop, ∀ p : Point S O, |lift (fun p : Point S O => p.c j) u p - Δ i ((val p.c).comp (inj r j))| ≤ ε * p.weak := ((O j).close h ε e).mono fun i l p => by
  grw [val_comp, ← p.le_weak j]
  obtain ⟨q, a, b⟩ | ⟨a, b⟩ := lift_cases (O j).Q (fun p : Point S O => p.c j) p
  · rw [b, ← a]; exact l q
  · simpa [b, not_not.1 (mt (p.exists_iff j).1 a), ((O j).polytope h i).toric.map_zero, e] using (p.order j).nonneg

theorem isFactor (j) : IsFactor (O j).Q fun p : Point S O => p.c j := by
  refine ⟨(·.exists_iff j), fun {u} c => ⟨fun ε e => ?_, ?_⟩⟩
  · obtain ⟨Δ, h⟩ := (O j).exists_near c
    obtain ⟨i, l⟩ := (close (S := S) h e).exists
    exact ⟨_, ((O j).polytope h i).comp (inj r j), l⟩
  obtain ⟨M, pos, l⟩ := c.isDivisor.exists_le
  obtain ⟨C, z, e⟩ := (O j).majorant_eq
  refine ⟨M * C, fun p => ?_⟩
  grw [← p.le_strong j]
  obtain ⟨q, a, b⟩ | ⟨a, b⟩ := lift_cases (O j).Q (fun p : Point S O => p.c j) p
  · rw [b, ← a, mul_assoc, ← e]; exact l q
  · simpa [b, pos, z] using (p.order' j).nonneg

theorem exists_cover : ∃ Δ : ∀ j, (O j).Q → ℝ, (∀ j, IsConvex (Δ j)) ∧ ∀ p : Point S O, majorant p ≤ ∑ j, lift (fun p : Point S O => p.c j) (Δ j) p := by
  refine ⟨fun j q => maj (O j).strong (Limit.chain q), fun j => ?_, fun p => sum_le_sum fun j _ => ?_⟩
  · obtain ⟨C, z, e⟩ := (O j).majorant_eq
    exact (isConvex_majorant.div_const z.le).congr fun q => by rw [e, mul_div_cancel_left₀ _ z.ne']
  exact (congrFun ((isFactor j).lift_comp (maj (O j).strong) fun c e => by simp [maj, e]) p).ge

end

variable (inv : ∀ t, ∀ c ∈ S, (fun j => dilation (r j) t • c j) ∈ S) (t : ℝ)

omit [∀ j, NeZero (r j)] in
theorem val_dilation (c : Tuple r) : val (fun j => dilation (r j) t • c j) = (val c).comp (DistribSMul.toAddMonoidHom (Exps r) fun j => (dilation (r j) t)⁻¹) :=
  AddMonoidHom.ext fun φ => by simp only [AddMonoidHom.comp_apply, val_apply, Chain.smul_val]; rfl

def flow (p : Point S O) : Point S O := ⟨_, inv t _ p.mem, fun j => (hasOrder_dilation_and_maj_le t (p.order j) (lt_add_one _)).1, fun z => p.ne_zero (AddMonoidHom.ext fun φ => by
  simpa only [val_apply, Chain.smul_val, inv_smul_smul] using! DFunLike.congr_fun z fun j => dilation (r j) t • φ j)⟩

theorem exists_flow_le : ∃ C > 0, ∀ t (p : Point S O), (p.flow inv t).weak ≤ C * Real.exp (C * |t|) * p.weak ∧ (p.flow inv t).strong ≤ C * Real.exp (C * |t|) * p.strong := by
  obtain ⟨K, h⟩ := Finite.exists_le fun j => (O j).strong
  have key (t) {s : J → ℕ} {c : Tuple r} (o : ∀ j, HasOrder (s j) (c j)) (l : ∀ j, s j ≤ K) :
      ∑ j, maj (s j) (dilation (r j) t • c j) ≤ (K + 1) * 2 * Real.exp ((K + 1) * 2 * |t|) * ∑ j, maj (s j) (c j) := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => (hasOrder_dilation_and_maj_le t (o j) (Nat.lt_succ_of_le (l j))).2.trans (mul_le_mul_of_nonneg_right ?_ (o j).nonneg)
    rw [← Real.exp_nat_mul, Nat.cast_succ, ← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by linarith [K.cast_nonneg (α := ℝ)])
  exact ⟨_, by positivity, fun t p => ⟨key t p.order fun j => (O j).le.trans (h j), key t p.order' h⟩⟩

theorem isMap_flow [Nonempty (Point S O)] : IsMap (flow (O := O) inv t) := by
  obtain ⟨C, -, le⟩ := exists_flow_le (O := O) inv
  refine ⟨fun {u} c => ⟨fun ε z => ?_, ?_⟩, fun ⟨φ, e⟩ => ⟨_, funext fun p => (DFunLike.congr_fun (val_dilation t p.c) φ).symm.trans (congrFun e (p.flow inv t))⟩⟩
  · obtain ⟨δ, d, l⟩ := exists_pos_mul_lt z (C * Real.exp (C * |t|))
    obtain ⟨Δ, q, near⟩ := c.1 δ d
    refine ⟨_, q.comp (DistribSMul.toAddMonoidHom (Exps r) fun j => (dilation (r j) t)⁻¹), fun p => ?_⟩
    simp only [← val_dilation]
    exact (near (p.flow inv t)).trans (by nlinarith [(le t p).1, (majorant_pos p).trans_le p.strong_le])
  obtain ⟨B, z, l⟩ := c.isDivisor.exists_le
  exact ⟨B * _, fun p => (l _).trans ((mul_le_mul_of_nonneg_left (le t p).2 z.le).trans_eq (mul_assoc ..).symm)⟩

end Point

theorem summable_rows (e : ℕ ≃ J × ℕ) {f : J → ℕ → ℝ} (z : ∀ j i, 0 ≤ f j i) (h : ∀ j, Summable (f j)) : Summable fun i => f (e i).1 (e i).2 :=
  (e.summable_iff (f := f.uncurry)).2 ((summable_prod_of_nonneg (f := f.uncurry) fun i => z i.1 i.2).2 ⟨h, .of_finite⟩)

theorem exists_rows (e : ℕ ≃ J × ℕ) (f : J → ℕ → ℝ) {u} (h : HasSum (fun i => f (e i).1 (e i).2) u) : ∃ m : J → ℝ, (∀ j, HasSum (f j) (m j)) ∧ ∑ j, m j = u := by
  replace h := (e.hasSum_iff (f := f.uncurry)).1 h
  choose m row using h.summable.prod_factor
  exact ⟨m, row, (hasSum_fintype m).unique (h.prod_fiberwise row)⟩

theorem Geometry.exists_model [DecidableEq J] [Nonempty J] (𝓖 : Geometry S) : ∃ (k : ℕ) (O : ∀ j, SummableMajorantData (𝓖.own j) k) (_ : Nonempty (Point S O))
    (M : Model (Point S O) 𝓖.Y (2 * half r - 1) 𝓖.Q), M.val = (val ·.c) ∧ M.weak = Point.weak := by
  obtain ⟨k, C, below⟩ := 𝓖.size
  have dim : 2 * half r = 2 * half r - 1 + 1 := by unfold half; omega
  have O (j) := ((𝓖.own j).nonempty_limitClassData k).some
  obtain ⟨φ, major, w⟩ : ∃ φ, IsMajorant 𝓖.Y (2 * half r - 1) 𝓖.Q φ ∧ ∀ (c : Tuple r) u, HasSum (fun i => |val c (φ i)|) u →
      (∀ j, HasOrder (O j).weak (c j)) ∧ ∑ j, maj (O j).weak (c j) ≤ u := by
    choose φ s a using fun j => (O j).major
    obtain ⟨e⟩ : Nonempty (ℕ ≃ J × ℕ) := nonempty_equiv_of_countable
    have sum := (summable_rows e (f := fun j i => (φ j i).gauge k) (fun j i => Test.gauge_nonneg (φ j i).val k) s).mul_left C
    refine ⟨fun i => inj r _ (φ (e i).1 (e i).2), ⟨𝓖.polytope, _, sum, fun i => below _ (φ (e i).1 (e i).2)⟩, fun c u h => ?_⟩
    simp only [AddMonoidHom.single_apply, val_single] at h
    obtain ⟨m, row, rfl⟩ := exists_rows e (fun j i => |(c j).val (φ j i)|) h
    replace a (j) := @a j (c j) (m j) (row j)
    exact ⟨fun j => (a j).1, sum_le_sum fun j _ => by simpa using (a j).2⟩
  have lives : LivesOn 𝓖.Y (.range fun p : Point S O => val p.c) := (𝓖.lives.summable major dim).mono <| by
    rintro _ ⟨⟨c, m, rfl⟩, z, u, s⟩; exact ⟨⟨c, m, (w c u s).1, z⟩, rfl⟩
  have : Nonempty (Point S O) := not_isEmpty_iff.1 fun _ => by
    obtain ⟨H, p, o, e⟩ := Place.exists_nonneg 𝓖.polytope
    have := lives (D := fun _ => H) (fun _ => p.toric) (fun _ => o) antitone_const (by simp) (pow_mem (Place.of_mem_nef 𝓖.polytope) (2 * half r - 1))
    simp [e, ← pow_succ', ← dim, 𝓖.big.ne'] at this
  exact ⟨k, O, this, ⟨(val ·.c), (·.weak), dim, .rfl, Point.strong_le, (·.1), lives, φ, major, fun p u s => (w _ u s).2⟩, rfl, rfl⟩

end GaussianTensorProducts.Product
