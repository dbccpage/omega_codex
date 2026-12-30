import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Frames.Operators
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.CanonicalLifts.Defs

noncomputable section
namespace ShtukaTheory.Abelian.Order
open Matrix Polynomial Filter Finset WeilPolynomialFrames

variable {h : ℕ} {c₀ : ℝ}

namespace Ops
variable {I : Index} {ι κ O Z : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Ring O] [Ring Z]

omit [Fintype ι] [DecidableEq ι] in
theorem map_intMat (j : Z →+* O) (A : Matrix ι ι ℤ) : (intMat Z A).map j = intMat O A :=
  Matrix.ext fun _ _ => map_intCast j _

theorem map_scalar (j : Z →+* O) (A : Z) : (scalar ι A).map j = scalar ι (j A) := diagonal_map (map_zero j)

def Whole (j : Matrix κ κ ℤ →+* O) (y : I → Matrix ι ι O) : Prop :=
  ∃ x : I → Matrix ι ι (Matrix κ κ ℤ), (∀ a b, HasModerateEntries fun i => x i a b) ∧ ∀ i, (x i).map j = y i

variable {j : Matrix κ κ ℤ →+* O}

omit [DecidableEq ι] in
theorem Whole.mul {x y : I → Matrix ι ι O} : Whole j x → Whole j y → Whole j fun i => x i * y i
  | ⟨x, a, e⟩, ⟨y, b, e'⟩ =>
    ⟨fun i => x i * y i, fun k l => modM_sum fun m => modM_mul (a k m) (b m l), fun i => by rw [Matrix.map_mul, e, e']⟩

omit [Fintype ι] [DecidableEq ι] in
theorem Whole.int {A : I → Matrix ι ι ℤ} (a : HasModerateEntries A) : Whole j fun i => intMat O (A i) :=
  ⟨fun i => intMat _ (A i), fun k l => by
    simpa only [zsmul_one, map_apply] using modM_smul (a k l) (modM_const (1 : Matrix κ κ ℤ)), fun i => map_intMat j _⟩

theorem Whole.scalar {A : I → Matrix κ κ ℤ} (a : HasModerateEntries A) : Whole j fun i => scalar ι (j (A i)) :=
  ⟨fun i => Matrix.scalar ι (A i), fun k l => by by_cases e : k = l <;> simp [e, a, modM_const], fun i => map_scalar j _⟩

theorem Whole.av [Algebra ℤ_[2] O] {w : I → Weil h c₀} (mod : I.Moderate fun i => (w i).p) {Ψ Ψ' : I → Matrix ι ι ℤ}
    {F V : I → Matrix κ κ ℤ} (mΨ : HasModerateEntries Ψ) (mΨ' : HasModerateEntries Ψ') (mF : HasModerateEntries F) (mV : HasModerateEntries V) {y : I → Matrix ι ι O}
    (my : Whole j y) : Whole j fun i => av 2 (w i) (Ψ i) (Ψ' i) (j (F i)) (j (V i)) (y i) := by
  let B (f : I → Module.End ℤ_[2] (Matrix ι ι O)) (_ : ℝ) := ∀ x, Whole j x → Whole j fun i => f i (x i)
  have c : Calculus B := by
    refine ⟨fun k _ => k, fun k l x m => ?_, fun k l x m => k _ (l x m), ?_⟩
    · obtain ⟨⟨x, a, e⟩, y, b, e'⟩ := And.intro (k x m) (l x m)
      exact ⟨fun i => x i + y i, fun k l => modM_add (a k l) (b k l), fun i => by rw [Matrix.map_add _ (map_add j), e, e']; rfl⟩
    · rintro m _ s _ ⟨x, a, e⟩
      refine ⟨fun i => m i • x i, fun k l => modM_smul s.moderate (a k l), fun i => ?_⟩
      simp only [Module.End.intCast_apply, ← e]
      exact Matrix.ext fun _ _ => map_zsmul j _ _
  obtain ⟨a, -, s⟩ := mod.exists_hasSize (.of_forall fun i => by exact_mod_cast p_pos (w i))
  have L {y : I → Matrix ι ι O} (m : Whole j y) : B (fun i => .mulLeft _ (y i)) (a / 2) := fun _ k => m.mul k
  have R {y : I → Matrix ι ι O} (m : Whole j y) : B (fun i => .mulRight _ (y i)) (a / 2) := fun _ k => k.mul m
  have x := size_casimir c (wt_weil s) (L (.int mΨ)) (L (.int mΨ')) (R (.scalar mF)) (R (.scalar mV)) _
    (size_casimir c (wt_weil s) (R (.int mΨ)) (R (.int mΨ')) (L (.scalar mF)) (L (.scalar mV)) _ my)
  simpa only [Order.av, Module.End.mul_apply] using x

variable {x : Matrix ι ι (Matrix κ κ ℤ)}

def slice (x : Matrix ι ι (Matrix κ κ ℤ)) (k : ι × κ) : Matrix κ ι ℤ := .of fun c b => x k.1 b c k.2

theorem slice_linear {F : Matrix κ κ ℤ} {Ψ : Matrix ι ι ℤ} (lin : scalar ι F * x = x * intMat (Matrix κ κ ℤ) Ψ) (k) :
    F * slice x k = slice x k * Ψ := Matrix.ext fun c b => by
  have := congrFun₂ lin k.1 b
  rw [scalar_apply, diagonal_mul, Matrix.mul_apply] at this
  simp only [map_apply, ← zsmul_eq_mul'] at this
  refine (congrFun₂ this c k.2).trans ?_
  rw [Matrix.sum_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq ι] in
theorem slice_generates {u : Matrix ι ι ℤ} (tr : (intMat (Matrix κ κ ℤ) u * x).trace = 1) :
    ∃ s : ι × κ → Matrix ι κ ℤ, ∑ k, slice x k * s k = 1 := by
  refine ⟨fun k => .of fun b d => if k.2 = d then u b k.1 else 0, ?_⟩
  rw [← tr, trace]
  simp only [diag_apply, Matrix.mul_apply, map_apply, ← zsmul_eq_mul]
  ext c d
  simp only [Matrix.sum_apply, Matrix.mul_apply]
  rw [sum_comm]
  simp only [Fintype.sum_prod_type, of_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

variable (κ) in
theorem exists_overring : ∃ (O : Type) (_ : Ring O) (_ : Algebra ℤ_[2] O) (j : Matrix κ κ ℤ →+* O), Function.Injective j ∧
    ∀ (w : Weil h c₀) (F V : Matrix κ κ ℤ), aeval F w.P = 0 → F * V = w.p → IsRoot w (j F) (j V) := by
  obtain ⟨j, inj⟩ : ∃ j : Matrix κ κ ℤ →+* Matrix κ κ ℚ_[2], Function.Injective j :=
    ⟨(Int.castRingHom _).mapMatrix, Matrix.map_injective Int.cast_injective⟩
  refine ⟨_, _, inferInstance, j, inj, fun w F V root e => ?_⟩
  have u : IsUnit (w.p : Matrix κ κ ℚ_[2]) := by
    simpa using (IsUnit.mk0 (w.p : ℚ_[2]) (by exact_mod_cast w.prime.ne_zero)).map (algebraMap ℚ_[2] (Matrix κ κ ℚ_[2]))
  have FV : j F * j V = w.p := by rw [← map_mul, e, map_natCast]
  exact ⟨by rw [← WeilPolynomialFrames.map_aeval, aeval_irrel _ root, map_zero], FV,
    (isUnit_of_mul_isUnit_left (FV ▸ u)).mul_left_cancel (by rw [← mul_assoc, FV, Nat.cast_comm]), u⟩

end Ops

open Ops in
theorem generates (H : Frames h c₀) : Generates H := by
  intro I g w F V mod mF mV rel
  obtain ⟨O, _, _, j, inj, root⟩ := exists_overring (h := h) (c₀ := c₀) (HomologyBasisIndex g)
  obtain ⟨mΨ, mΨ', -, -, mu⟩ := H.moderate mod
  obtain ⟨x, mx, e⟩ := Whole.av (j := j) mod mΨ mΨ' mF mV (.int (mu 3))
  refine ⟨_, inferInstance, fun k i => slice (x i) k, fun k c b => mx k.1 b c k.2, rel.mono fun i r => ?_⟩
  have root := root _ _ _ r.1 r.2
  refine ⟨slice_linear (Matrix.map_injective inj ?_), slice_generates (u := H.u (w i) 2) (inj ?_)⟩
  · simp only [Matrix.map_mul, map_intMat, Ops.map_scalar, e, av]
    exact ((good_casimir_mul_casimir ℤ_[2] (pair H root)).1 _).2
  · rw [AddMonoidHom.map_trace j, Matrix.map_mul, map_intMat, e, map_one]
    simpa only [map_one, mul_one] using H.averageEntry (ℓ := 2) 1 root

end ShtukaTheory.Abelian.Order
