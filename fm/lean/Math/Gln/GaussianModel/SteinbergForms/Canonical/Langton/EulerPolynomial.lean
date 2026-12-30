import Gln.GaussianModel.SteinbergForms.Canonical.Langton.FunctionalProductsLimits
import Mathlib.Algebra.Group.ForwardDiff

noncomputable section
namespace SteinbergForms.Canonical.Langton
open CategoryTheory Round Cx Theory Filter Matrix Topology
open Fintype (card)
open scoped NNReal

variable {σ I : Type} {l : Filter I} {w : ℝ} {W : Window σ}

section
variable {𝔅 : Bundles σ}

theorem Positive.line {E : Cx 𝔅} (h : Positive E) (p : 0 ≤ w) : Positive (E ⊠ free (𝔅.O fun _ => w) Unit 0) := fun i s => by simpa using add_le_add (h i.1 s) p

def euler (Z : Cx 𝔅) (g : ℤ → ℝ) : ℝ := ∑ c, (Z.deg c).negOnePow • g (Z.deg c)

def Linear (Z : Cx 𝔅) (w : ℝ) (b : ℤ) : Prop := ∀ c, 0 ≤ b + Z.deg c ∧ Z.deg c ≤ 0 ∧ 𝔅.width (Z.line c) = fun _ => (b + Z.deg c : ℤ) * w

theorem Linear.split {Z : Cx 𝔅} {b} (h : Linear Z w b) : ∃ (A B : Cx 𝔅) (f : A ⟶ B), Nonempty (Like (cone f) Z) ∧ Linear A w (b - 1) ∧ B.Pure (fun _ => b * w) 0 := by
  let A := Z.sorted.part (-b) 0
  let B := Z.sorted.part 0 1
  let e : B.ι ⊕ A.ι ≃ Z.ι := .ofBijective (Sum.elim (↑) (↑)) ⟨Subtype.val_injective.sumElim Subtype.val_injective (by grind), fun c =>
    have := h c; if _ : Z.deg c < 0 then ⟨.inr ⟨c, by omega⟩, rfl⟩ else ⟨.inl ⟨c, by omega⟩, rfl⟩⟩
  have p (i) : e (.inl i) = i := rfl
  have q (i) : e (.inr i) = i := rfl
  refine ⟨A.shift (-1), B, hom (Z.d.submatrix (↑) (↑)) (fun i j => by simpa [A, B] using Z.d_mem i j) ?_,
    ⟨{ e, line := by rintro (i | i) <;> rfl, deg := by rintro (i | i) <;> simp [A, B] <;> rfl, d := ?_ }⟩, fun c => ?_, fun c => ?_, by grind⟩
  · ext i j
    have := congrFun₂ Z.square i j
    rw [mul_apply, ← e.sum_comp] at this
    simp only [Fintype.sum_sum_type, p, q] at this
    simpa [mul_apply, eq_neg_iff_add_eq_zero, A, B] using this
  · rintro (i | i) (j | j) <;> simp only [p, q] <;> simp [A, B]; have := Z.sorted i j; grind
  · have := h c; have := c.2; refine ⟨by dsimp [A]; omega, by dsimp [A]; omega, by simp [A, (h c).2.2]⟩
  · simp [B, (h c).2.2, show Z.deg c = 0 by grind]

theorem exists_koszul (s : Sec 𝔅 w 1) (t : ℕ) : ∀ n : ℕ, ∃ (Z : Cx 𝔅) (c : ℝ≥0), Linear Z w (t + n) ∧ (card Z.ι * c : ℝ) = 2 ^ n ∧
    (∀ K, Nil s n K → K.h Z ≤ 0) ∧ ∀ g : ℤ → ℝ, c * euler Z (fun j => g (t + n + j)) = (fwdDiff 1)^[n] g t
  | 0 => ⟨free (𝔅.O fun _ => t * w) Unit 0, 1, by simp [Linear], by simp, fun _ h => h _, by simp [euler]⟩
  | n + 1 => by
    obtain ⟨Z, c, a, b, z, e⟩ := exists_koszul s t n
    refine ⟨Z ⊠ cone s.x, c / card s.B.ι, ?_, ?_, fun K h => ?_, fun g => ?_⟩
    · rintro ⟨i, j | j⟩ <;> have := a i <;> simp [s.source.deg, s.target.deg, s.source.width, s.target.width, this.2.2] <;>
        exact ⟨by omega, by omega, by ext; simp only [Pi.add_apply, add_assoc]; ring⟩
    · simp [s.ratio', pow_succ, ← b]; field_simp; ring
    · simpa [cut, tensor_ρ, inv_mul_le_iff₀, Fintype.card_pos] using z _ h
    · rw [Function.iterate_succ_apply, ← e]
      rw [euler, euler, Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]; congr 1; ext i
      simp [s.source.deg, s.target.deg, s.ratio', fwdDiff, Int.negOnePow_add, Units.smul_def]; field_simp; ring_nf

end

variable {𝔅 : I → Bundles σ} {K : ∀ i, Theory (𝔅 i)} {E : ∀ i, Cx (𝔅 i)} {δ : ∀ i, Invariant (𝔅 i)} {n : ℕ}

variable (l K E) in
def Regular : Prop := ∀ j ≠ 0, ∀ u, Tiny l fun i => ((K i).twist j u).h (E i)

theorem Regular.defect (h : Regular l K E) (W) : Tiny l fun i => defect (K i) W (E i) := .sum fun _ m => h _ (Finset.mem_filter.1 m).2 _
theorem Regular.tw (h : Regular l K E) (t) : Regular l (fun i => (K i).tw 0 t) E := fun j n u => by simpa [Theory.tw] using h j n _

theorem Regular.line (h : Regular l K E) (t) : Regular l K fun i => E i ⊠ free ((𝔅 i).O fun _ => t) Unit 0 := fun j n u =>
  (h j n (u + fun _ => t)).mono fun i => by rw [h_tensor, tensor_pure _ (pure_free ..)]; simp

theorem tiny_euler (h : ∀ i, Adds (K i) W (δ i)) {M : I → ℝ≥0} (R : Regular l (fun i => M i • K i) fun i => (𝔅 i).unit)
    (b : ℕ) {Z : ∀ i, Cx (𝔅 i)} (a : ∀ i, Linear (Z i) w (b - 1)) (c : ∀ i, (card (Z i).ι : ℝ) ≤ M i)
    (z : ∀ j < 0, ∀ u, Tiny l fun i => ((K i).twist j u).h (Z i)) :
    Regular l K Z ∧ Tiny l fun i => |δ i (Z i) - euler (Z i) fun j => (δ i).line ((b - 1 + j : ℤ) * w)| := by
  induction b generalizing Z with
  | zero =>
    have e i : IsEmpty (Z i).ι := ⟨fun c => by have := a i c; omega⟩
    have o i : (Z i).Pure (fun _ => 0) 0 := ⟨(e i).elim, (e i).elim⟩
    exact ⟨fun j _ u => .zero fun i => by rw [Theory.h, ← Theory.unit, Theory.comm, ← tensor_ρ, tensor_empty _ (e i)],
      .zero fun i => by simp [(δ i).pure (o i), euler]⟩
  | succ b r =>
    simp only [Nat.cast_succ, add_sub_cancel_right] at a ⊢
    choose A B f e x y using fun i => (a i).split
    replace e i := (e i).some
    replace c i : (card (B i).ι + card (A i).ι : ℝ) ≤ M i := by simpa [← Fintype.card_congr (e i).e] using c i
    have C i j u := ((K i).twist j u).h_like (e i)
    have RB : Regular l K B := fun j n u => (R j n (u + fun _ => b * w)).mono fun i => by
      rw [Theory.h, ← Theory.unit, Theory.comm, ← tensor_ρ, tensor_pure _ (y i)]; simp
      exact mul_le_mul_of_nonneg_right (le_trans (by simp) (c i)) (nonneg ..)
    obtain ⟨RA, d⟩ := r x (fun i => le_trans (by simp) (c i)) fun j n u => ((RB j n.ne u).add (z (j + -1) (by omega) u)).mono fun i => by
      grw [h_le_fibre _ (f i), le_target]; simp [← C, Theory.tw, ← Pi.zero_def]
    have RZ : Regular l K (fun i => cone (f i)) := fun j n u => n.lt_or_gt.elim (fun n => by simpa only [C] using z j n u) fun _ =>
      ((RB j n u).add (RA (j + 1) (by omega) u)).mono fun i => by grw [h_cone_le, le_source]; simp [Theory.tw, ← Pi.zero_def]
    refine ⟨by simpa only [Regular, C] using RZ, ((((RA.defect W).add (RB.defect W)).add (RZ.defect W)).add d).mono fun i => ?_⟩
    grw [← (h i).cone, ← abs_add_le, abs_sub_comm]
    apply le_of_eq; congr 1
    simp [euler, ← (e i).e.sum_comp, (e i).deg, (δ i).like (e i), (δ i).pure (y i), (y i).deg, Int.negOnePow_sub]; ring_nf

theorem tiny_iff {f : I → ℝ} : Tiny l (fun i => |f i|) ↔ Tendsto f l (𝓝 0) := by simp [Metric.nhds_basis_closedBall.tendsto_right_iff, Tiny]

theorem polynomial {N : ℝ} (o : N ≠ 1) (n) {g : I → ℤ → ℝ} (a : ∀ t : ℕ, Tendsto (fun i => (fwdDiff 1)^[n] (g i) t) l (𝓝 0))
    (b : ∀ t : ℕ, Tendsto (fun i => N * g i t - g i (t + 1)) l (𝓝 0)) (t : ℕ) : Tendsto (g · t) l (𝓝 0) := by
  induction n generalizing g t with
  | zero => exact a t
  | succ n r =>
    have d := @r (fun i => fwdDiff 1 (g i)) a fun t => by convert (b (t + 1)).sub (b t) using 2 <;> simp [fwdDiff]; ring
    have := sub_ne_zero.2 o
    convert ((b t).add (d t)).div_const (N - 1) using 2 <;> simp [fwdDiff]; field_simp

theorem Regular.tiny (R : Regular l K E) (h : ∀ i, Adds (K i) W (δ i)) (d : ∀ i, (K i).Dim n) (q : 0 < w) {N : ℝ} (o : N ≠ 1)
    (pos : ∀ i, Positive (E i)) (b : ∀ E, (∀ i, Positive (E i)) → Regular l K E → Tiny l fun i => |N * δ i (E i) - ((δ i).tensor (E i)).line w|) : Tiny l fun i => |δ i (E i)| := by
  refine tiny_iff.2 ((polynomial o n (g := fun i k => ((δ i).tensor (E i)).line (k * w)) (fun t => ?_) (fun t => ?_) 0).congr (by simp))
  · choose s z using fun i => (d i).exists q.le
    choose Z c a m x e using fun i => exists_koszul (s i) t n
    have v i j u : ((c i • (K i).tensor (E i)).twist j u).h (Z i) ≤ 0 := x i _ ((((z i).tensor _).smul _).tensor _)
    have A i := ((h i).tensor (E i)).smul (c i)
    have u i := abs_nonpos_iff.1 (((A i).abs_le (Z i)).trans (Finset.sum_nonpos fun _ _ => v ..))
    refine tiny_iff.1 ((tiny_euler (w := w) A (M := fun i => card (Z i).ι) (fun j x u => ((R j x u).mul (c := 2 ^ n) (by positivity)).mono fun i => ?_)
      (t + n + 1) (Z := Z) (by simpa) (by simp) fun _ _ _ => .zero fun _ => v ..).2.mono fun i => ?_)
    · simp only [smul_twist, Theory.h, smul_ρ, ← twist_tensor, tensor_ρ, Theory.comm _ _ (𝟙 (E i)), Theory.unit, ← m i]; simp [mul_assoc]
    · rw [u, ← e i]; simp [euler, Invariant.line, Finset.mul_sum, mul_smul_comm]
  · refine (tiny_iff.1 (b _ (fun i => (pos i).line (by positivity)) (R.line (t * w)))).congr fun i => ?_
    · have := ((δ i).tensor (E i)).pure (t := (t + 1) * w) ((pure_free (fun _ => w) Unit 0).tensor (pure_free (fun _ => t * w) Unit 0) (by ext; simp; ring))
      simp [Invariant.line] at this ⊢
      rw [← this, (δ i).comm (F := E i), (δ i).comm (A := _ ⊠ _), (δ i).assoc, (δ i).comm (F := E i)]
      exact congrArg _ ((δ i).tensor (E i)).comm

end SteinbergForms.Canonical.Langton
