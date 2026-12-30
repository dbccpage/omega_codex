import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.Defs
import Mathlib.RingTheory.AdjoinRoot

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Coef

open Infinity.Capelli (Weights HasGLCommutators capAt HasParameters less less_apply rooted)
open Polynomial

variable {n k J : ℕ} {σ : ℝ} {μ : Bool → Fin (k + 2) → ℂ}

def top : Fin 2 → Fin (k + 2) := ![0, 1]

section
variable {R : Type*} [Ring R] [Algebra ℂ R]

theorem spread_reverse (L : Matrix (Fin n) (Fin n) R) (m : ℕ) (c w) :
    spread (-L.transpose) (.iterate (· + 1) c m) w = (-1 : ℂ) ^ m • spread L (.iterate (· + 1) (1 - m - c) m) (w ·.transpose) := by
  have slide (m : ℕ) (c : ℂ) w : spread L ((c + m) :: .iterate (· + 1) c m) w = spread L (.iterate (· + 1) c (m + 1)) w := by
    induction m generalizing c w with
    | zero => simp
    | succ m i => exact (spread_swap ..).trans (Finset.sum_congr rfl fun _ _ => congrArg _ (.trans (by push_cast; rw [add_right_comm, add_assoc]) (i ..)))
  induction m generalizing c w with
  | zero => simp [spread]
  | succ m i =>
    rw [← slide m (1 - _ - c), List.iterate, spread, spread, Finset.smul_sum]
    refine Fintype.sum_equiv (.prodComm ..) _ _ fun ⟨a, b⟩ => ?_
    rw [i, show 1 - (m + 1 : ℕ) - c + m = -c by simp; ring, show 1 - (m + 1 : ℕ) - c = 1 - m - (c + 1) by simp; ring,
      show less (-L.transpose) (algebraMap ℂ R c) a b = -less L (algebraMap ℂ R (-c)) b a by by_cases h : a = b <;> simp [less_apply, h, eq_comm (a := b)]; abel]
    simp [pow_succ]

omit [Algebra ℂ R] in
theorem isGL_neg_transpose {L : Matrix (Fin n) (Fin n) R} (h : HasGLCommutators L) : HasGLCommutators (-L.transpose) := fun a b c d => by
  simp only [Matrix.neg_apply, Matrix.transpose_apply, neg_mul_neg, h b a d c, eq_comm (a := d), eq_comm (a := b)]; split_ifs <;> abel

theorem capAt_dual {L : Matrix (Fin n) (Fin n) R} (h : HasGLCommutators L) (c) : capAt (-L.transpose) c = (-1 : ℂ) ^ n • capAt L (1 - n - c) := by
  simpa [spread_det _ h, spread_det _ (isGL_neg_transpose h), smul_comm _ (n.factorial : ℂ), Nat.factorial_ne_zero] using spread_reverse L n c Matrix.det

variable {L : Matrix (Fin (k + 2)) (Fin (k + 2)) R}

def disc (L : Matrix (Fin (k + 2)) (Fin (k + 2)) R) : R := (L 0 0 + L 1 1 - 1) * (L 0 0 + L 1 1 - 1) - (4 : ℂ) • block L 0

def Quadratic (z y : R) : Prop := ∃ α β : ℂ, ∀ w, z * (z * (y * w)) + y * (z * (z * w)) = 2 • (z * (y * (z * w))) + α • (z * (y * w) + y * (z * w)) + β • (y * w)

theorem quadratic_of_commute {z y : R} (h : Commute z y) : Quadratic z y := ⟨0, 0, fun w => by simp only [h.left_comm]; module⟩

set_option maxHeartbeats 800000 in
theorem block_rules (h : HasGLCommutators L) : ∀ a, (∀ b, Commute (L 0 0 + L 1 1) (L (top a) (top b)) ∧ Commute (block L 0) (L (top a) (top b))) ∧
    (∀ w : Fin 2 → R, ∑ b, L (top b) (top a) * ∑ c, L (top c) (top b) * w c + (block L 0 + (L 0 0 + L 1 1)) * w a = (L 0 0 + L 1 1 + 1) * ∑ b, L (top b) (top a) * w b) ∧
    ∀ i : Fin k, Quadratic (L 0 0 + L 1 1) (L i.succ.succ (top a)) ∧ Quadratic (disc L) (L i.succ.succ (top a)) := by
  have r a b c d w : L a b * (L c d * w) = L c d * (L a b * w) + ((if a = d then L c b else 0) - if c = b then L a d else 0) * w := by rw [← h]; noncomm_ring
  have comm {x y : R} : Commute x y ↔ ∀ w, x * (y * w) = y * (x * w) := ⟨Commute.left_comm, fun h => by simpa using! h 1⟩
  simp only [Fin.forall_fin_two, comm, Fin.sum_univ_two, top, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, fun i => ⟨⟨0, 1, ?_⟩, 2, -1, ?_⟩⟩ <;> intro w <;>
    simp only [disc, block, r 1 1 0 0, r 0 1 0 0, r 0 1 1 1, r 1 0 0 0, r 1 0 1 1, r 1 0 0 1, fun a b (i : Fin k) => r a b i.succ.succ, mul_add, add_mul, mul_sub, sub_mul, mul_assoc,
      smul_mul_assoc, mul_smul_comm, one_mul, zero_mul, mul_zero, sub_zero, add_zero, ite_true, ite_false, zero_ne_one, one_ne_zero, Fin.succ_ne_zero, Fin.succ_succ_ne_one] <;> module

end

variable (σ μ) in
inductive Null : ℕ → Module.End ℂ (Weights (k + 2)) → Prop
  | base {D} : D ∈ finiteOrder σ μ → Null 0 D
  | kills {J : ℕ} {D : Module.End ℂ (Weights (k + 2))} (N : ℕ) : (∀ {κ : Type} {u : κ → _}, IsCoef σ μ N u → ∀ i, D (u i) = 0) → Null J D
  | step {J D} (e) (i : Fin k) (a) : Null J D → Null (J + 1) (rightF e i.succ.succ (top a) * D)
  | add {J D E} : Null J D → Null J E → Null J (D + E)

variable (k) in
def levi : Subalgebra ℂ (Module.End ℂ (Weights (k + 2))) := Algebra.adjoin ℂ {D | ∃ e a b, rightF e (top a) (top b) = D}

theorem levi_mem (e) : tr e ∈ levi k ∧ block (rightF e) 0 ∈ levi k :=
  have h a b : rightF e (top a) (top b) ∈ levi k := Algebra.subset_adjoin ⟨e, a, b, rfl⟩
  ⟨add_mem (h 0 0) (h 1 1), sub_mem (mul_mem (sub_mem (h 0 0) (zero_mem _)) (sub_mem (sub_mem (h 1 1) (one_mem _)) (zero_mem _))) (mul_mem (h 0 1) (h 1 0))⟩

theorem levi_le : levi k ≤ rightAlg _ := Algebra.adjoin_le (by rintro _ ⟨e, a, b, rfl⟩; exact rightF_mem _ _ _)

theorem commute_block {R : Type*} [Ring R] {L : Matrix (Fin (k + 2)) (Fin (k + 2)) R} {y} (h : ∀ a b, Commute (L a b) y) : Commute (L 0 0 + L 1 1) y ∧ Commute (block L 0) y :=
  ⟨(h ..).add_left (h ..), by simpa [block] using (((h 0 0).mul_left ((h 1 1).sub_left (.one_left _))).sub_left ((h 0 1).mul_left (h 1 0)))⟩

namespace Null
variable {D E z : Module.End ℂ (Weights (k + 2))}

theorem zero : Null σ μ J 0 := kills 0 fun _ _ => rfl

theorem mul (h : Null σ μ J D) (m : E ∈ finiteOrder σ μ) : Null σ μ J (D * E) := by
  induction h with
  | base h => exact base (mul_mem h m)
  | kills N h => obtain ⟨M, m⟩ := m N; exact kills M (h <| m ·)
  | step e i a _ h => exact h.step e i a
  | add _ _ a b => exact a.add b

theorem smul (h : Null σ μ J D) (c : ℂ) : Null σ μ J (c • D) := by simpa using h.mul (Subalgebra.smul_mem _ (one_mem _) c)

theorem sub (h : Null σ μ J D) (k : Null σ μ J E) : Null σ μ J (D - E) := by convert h.add (k.smul (-1)) using 1; module

theorem left (h : Null σ μ J D) (m : E ∈ levi k) : Null σ μ J (E * D) := by
  induction m using Algebra.adjoin_induction generalizing D with
  | algebraMap c => rw [← Algebra.smul_def]; exact h.smul c
  | add _ _ _ _ a b => rw [add_mul]; exact (a h).add (b h)
  | mul _ _ _ _ a b => rw [mul_assoc]; exact a (b h)
  | mem _ m =>
    obtain ⟨e, a, b, rfl⟩ := m
    induction h with
    | base h => exact base (mul_mem (rightAlg_le (rightF_mem _ _ _)) h)
    | kills N h => exact kills N fun u i => by simp [h u]
    | add _ _ x y => rw [mul_add]; exact x.add y
    | step e' i c h x =>
      rw [← mul_assoc]
      obtain rfl | ne := eq_or_ne e e'
      · rw [eq_add_of_sub_eq (isGL_rightF e ..), add_mul, ite_eq_right (c := i.succ.succ = _) (by fin_cases b <;> simp [top, Fin.succ_succ_ne_one]), sub_zero]
        rw [mul_assoc]; exact add (by split_ifs; exacts [h.step e i b, by rw [zero_mul]; exact zero]) (x.step e i c)
      · rw [(rightF_mixed ne ..).eq, mul_assoc]; exact x.step e' i c

theorem exists_monic (m : z ∈ levi k) (quad : ∀ e (i : Fin k) a, Quadratic z (rightF e i.succ.succ (top a))) {p : ℂ[X]} (monic : p.Monic) (one : Null σ μ 1 (aeval z p)) (J) :
    ∃ q : ℂ[X], q.Monic ∧ Null σ μ J (aeval z q) := by
  have mem (q : ℂ[X]) : aeval z q ∈ levi k := Algebra.adjoin_singleton_le m (aeval_mem_adjoin_singleton ℂ z)
  induction J with
  | zero => exact ⟨1, monic_one, base (rightAlg_le (levi_le (mem _)))⟩
  | succ J ih =>
  let F (B) := ∃ q : ℂ[X], q.Monic ∧ Null σ μ (J + 1) (aeval z q * B)
  have trans {p : ℂ[X]} {B} (m : p.Monic) : F (aeval z p * B) → F B | ⟨q, n, h⟩ => ⟨q * p, n.mul m, by simpa [mul_assoc]⟩
  suffices ∀ {I B}, Null σ μ I B → (I = 0 → ∀ Y, Null σ μ (J + 1) Y → Null σ μ (J + 1) (Y * B)) ∧ (I = 1 → F B) by
    simpa [F] using trans (B := 1) monic ((this one).2 rfl)
  intro I B h
  induction h with
  | base h => exact ⟨fun _ _ => (·.mul h), nofun⟩
  | kills N h => exact ⟨fun _ _ _ => kills N fun u i => by simp [h u], fun _ => ⟨1, monic_one, kills N fun u i => by simp [h u]⟩⟩
  | add _ _ x y =>
    refine ⟨fun e Y h => mul_add Y _ _ ▸ (x.1 e Y h).add (y.1 e Y h), fun e => ?_⟩
    obtain ⟨⟨p, a, x⟩, q, b, y⟩ := And.intro (x.2 e) (y.2 e)
    exact ⟨p * q, a.mul b, by simpa only [← mul_assoc, ← map_mul, mul_comm q, mul_add] using (x.left (mem q)).add (y.left (mem p))⟩
  | step e i a _ x =>
    refine ⟨nofun, fun eq => Exists.imp (fun _ => And.imp_right (x.1 (by omega) _)) (?_ : F (rightF e i.succ.succ (top a)))⟩
    obtain ⟨⟨q, monic, h⟩, α, β, rel⟩ := And.intro ih (quad e i a)
    replace h : F (rightF e i.succ.succ (top a) * aeval z q) := ⟨1, monic_one, by simpa using h.step e i a⟩
    rw [(IsAlgClosed.splits q).eq_prod_roots_of_monic monic] at h
    generalize rightF e i.succ.succ (top a) = Y, q.roots = s at h rel
    induction s using Multiset.induction with
    | empty => simpa using h
    | cons c s ih =>
      obtain ⟨r, monic, h⟩ := h
      refine ih (trans (p := X * X - C (2 * c + α) * X + C (c ^ 2 - α * c - β)) (by monicity!) ⟨r, monic, ?_⟩)
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul] at h
      have comm (q : ℂ[X]) : aeval z q * z = z * aeval z q := by simpa using congrArg (aeval z) (mul_comm q X)
      convert (((h.left m).smul 2).add (h.smul (α - c))).sub (h.mul (rightAlg_le (levi_le m))) using 1
      rw [← mul_assoc z, ← comm]
      replace rel := congrArg (aeval z r * ·) (rel (aeval z (s.map (X - C ·)).prod))
      simp only [map_add, map_sub, map_mul (aeval z), aeval_X, map_pow, aeval_C, Algebra.algebraMap_eq_smul_one, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc,
        mul_smul_comm, one_mul, comm (Multiset.prod _), sq] at rel ⊢
      linear_combination (norm := module) rel

end Null

variable {A : Type*} [CommRing A] [Algebra ℂ A] {ρ : A →ₐ[ℂ] Module.End ℂ (Weights (k + 2))} {t d : Bool → A} {z : A}

def null (fin : ∀ a, ρ a ∈ finiteOrder σ μ) (J : ℕ) : Ideal A where
  carrier := {a | Null σ μ J (ρ a)}
  zero_mem' := by simpa using .zero
  add_mem' x y := by simpa using Null.add x y
  smul_mem' a _ x := by simpa [mul_comm a] using Null.mul x (fin a)

theorem integral_iff {I : Ideal A} {a} : IsIntegral ℂ (Ideal.Quotient.mk I a) ↔ ∃ p : ℂ[X], p.Monic ∧ aeval a p ∈ I :=
  exists_congr fun p => and_congr_right' (by rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℂ, ← aeval_algHom_apply]; rfl)

end FormsAsCovers.Summit.Tempered.Coef
