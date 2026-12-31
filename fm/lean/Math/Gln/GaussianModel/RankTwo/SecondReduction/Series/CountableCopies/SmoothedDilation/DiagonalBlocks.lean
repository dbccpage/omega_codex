import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.SmoothedDilation.PowerMultiplication

noncomputable section
namespace RankTwoForms.Integers.Series.Smooth
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Polynomial Gauss Finset
open GaussianFoundations.Motives (Qbar)

section
variable {A : Type*} [Ring A] {c : ℕ → A} {k : ℕ} {w w' : A}

def part (c : ℕ → A) (k : ℕ) (w : A) : A := ∑ j ∈ range k, (c (j + 1) - c j) * w * (c (j + 1) - c j)

theorem part_mul (m : ∀ i j, c i * c j = c (min i j)) (h : ∀ j, c j * w * c j = c j * w) (h' : ∀ j, c j * w' * c j = c j * w') (e : w * w' = 1) :
    part c k w * part c k w' = c k - c 0 := by
  have o (i j) : (c (i + 1) - c i) * (c (j + 1) - c j) = if i = j then c (i + 1) - c i else 0 := by
    simp only [mul_sub, sub_mul, m]
    obtain l | rfl | l := lt_trichotomy i j
    · simp [l.ne, l.le, Nat.add_one_le_of_lt l, Nat.le_add_right_of_le (k := 1) l.le]
    · simp
    · simp [l.ne', l.le, Nat.add_one_le_of_lt l, Nat.le_add_right_of_le (k := 1) l.le]
  rw [part, part, sum_mul_sum, ← sum_range_sub c]
  refine sum_congr rfl fun i l => (sum_eq_single_of_mem i l fun j _ n => ?_).trans ?_
  · simp only [mul_assoc]; rw [← mul_assoc _ (c (j + 1) - _), o]; simp [n.symm]
  have a : (c (i + 1) - c i) * w * c (i + 1) = (c (i + 1) - c i) * w := by
    simp only [sub_mul, h]; rw [← h i, mul_assoc _ (c i), m]; simp
  have b : c i * w' * (c (i + 1) - c i) = 0 := by rw [← h', mul_assoc, mul_sub (c i), m, m]; simp
  calc _ = (c (i + 1) - c i) * w * ((c (i + 1) - c i) * (c (i + 1) - c i)) * w' * (c (i + 1) - c i) := by simp only [mul_assoc]
    _ = (c (i + 1) - c i) * w * c (i + 1) * w' * (c (i + 1) - c i) - (c (i + 1) - c i) * w * (c i * w' * (c (i + 1) - c i)) := by
      rw [o, ite_eq_left rfl]; noncomm_ring
    _ = _ := by rw [a, b, mul_assoc _ w, e]; simp [o]

theorem part_mem {S : Subring A} (u v : Aˣ) (e : ∀ j, u⁻¹.1 * c j * u ∈ S ∧ v⁻¹.1 * c j * v ∈ S) (h : u⁻¹.1 * w * v ∈ S) : u⁻¹.1 * part c k w * v ∈ S := by
  rw [part, mul_sum, sum_mul]
  exact sum_mem fun j _ => by
    simpa [mul_sub, sub_mul, mul_assoc] using mul_mem (mul_mem (sub_mem (e (j + 1)).1 (e j).1) h) (sub_mem (e (j + 1)).2 (e j).2)

end

variable {τ : Scale} {Q Q' : Width τ} {R : (τ → Qbar) → Prop} {L : Lin} {κ : Type} [Finite κ] {𝒜 : Acts Q R L} {ℬ : Acts Q' R L} {𝒥 : Acts (Q.mul Q') R L}
  {e : τ → ℕ → ℕ} {k : ℕ}

variable (Q) in
def Block (k : ℕ) (i : τ) (u v : ℕ) : Prop := v ≤ u ∧ ∃ j < k, Q.len (j / k) i ≤ v ∧ u < Q.len ((j + 1 : ℕ) / k) i

variable (Q Q') in
open Classical in
def thinMatrix (e : τ → ℕ → ℕ) (k : ℕ) (i : τ) : Matrix (Fin (Q i) × Fin (Q' i)) (Fin (Q i) × Fin (Q' i)) Qbar :=
  .of fun p p' => if p.2 = p'.2 ∧ Block Q k i p.1 p'.1 then (e i p.2).choose (p.1.1 - p'.1.1) else 0

variable (𝒥) in
def thin (e : τ → ℕ → ℕ) (k : ℕ) : L.Map Unit Unit := 𝒥.act fun i => (thinMatrix Q Q' e k i).submatrix (Q.split Q' i) (Q.split Q' i)

variable [PolyClosed R] [Q'.Linear]

theorem Fits.entries_thin (h : Fits Q Q' κ e) : Entries R (thinMatrix Q Q' e k) := fun x m => by
  classical
  obtain ⟨p, m⟩ := (m.mono fun i ⟨u, v, m⟩ => ⟨(u.2, u.1.1 - v.1.1, u.2 = v.2 ∧ Block Q k i u.1 v.1), u.2.2.le, by simp [← m, thinMatrix]⟩ :
    ∀ᶠ i in τ.𝒰, ∃ p : ℕ × ℕ × Prop, p.1 ≤ Q' i ∧ (if p.2.2 then ((e i p.1).choose p.2.1 : Qbar) else 0) = x i).choice
  exact SumClosed.congr (SumClosed.ite (fun _ => PolyClosed.choose (h.short _ ((Width.Linear.short (Q := Q')).mono (m.mono fun _ m => m.1))) _)
    fun _ => SumClosed.zero) (m.mono fun _ m => m.2)

theorem Fits.commute_thin (j : Kron 𝒜 ℬ 𝒥) (h : Fits Q Q' κ e) {d : ∀ i, Fin (Q' i) → Qbar} (m : Entries R fun i => Matrix.diagonal (d i)) :
    Commute (thin 𝒥 e k) (ℬ.act fun i => .diagonal (d i)) := by
  have a := (h.entries_thin (R := R) (k := k)).submatrix (Q.split Q' ·) (Q.split Q' ·)
  have b := ((Entries.one (P := R) (ι := fun i => Fin (Q i))).kronecker m fun _ _ => RingClosed.mul).submatrix (Q.split Q' ·) (Q.split Q' ·)
  rw [← one_mul (ℬ.act _), ← 𝒜.act_one, ← j.kronecker .one m, commute_iff_eq, thin, ← 𝒥.act_mul a b, ← 𝒥.act_mul b a]
  simp only [Matrix.submatrix_mul_equiv, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  refine congrArg 𝒥.act (funext fun i => congrArg (Matrix.submatrix · _ _) ?_)
  ext p p'; simp [thinMatrix]; grind

variable [Q.Linear]

theorem Fits.part_times (j : Kron 𝒜 ℬ 𝒥) (h : Fits Q Q' κ e) :
    part (fun j => 𝒜.cut Unit (j / k)) k (times 𝒥 fun i l => (X + 1) ^ e i l) = thin 𝒥 e k := by
  have w (n : ℕ) : 𝒜.cut Unit ((n + 1 : ℕ) / k) - 𝒜.cut Unit (n / k) =
      Gauss.diag Unit 𝒥 fun i u _ => if Q.len (n / k) i ≤ u ∧ u < Q.len ((n + 1 : ℕ) / k) i then 1 else 0 := by
    simp only [𝒜.cut_eq, rem_eq_diag j, Gauss.diag]
    rw [← 𝒥.op_sub _ _ (entries_indicator _) (entries_indicator _)]
    refine congrArg (𝒥.op (plane Q Q' Unit) (plane Q Q' Unit)) (funext fun i => (Matrix.diagonal_sub ..).trans (congrArg _ (funext fun _ => ?_)))
    have := Q.len_mono (s := n / k) (t := (n + 1 : ℕ) / k) (by gcongr; omega) i
    grind
  have a := (h.stretch (R := R)).graded.entries (Q := Q) (Q' := Q') (k := (Nat.card Unit * Q ·)) (c := Nat.card Unit)
  have p := (plane Q Q' Unit).poly
  have b (n : ℕ) := entries_indicator (R := R) fun i (p : Fin (Nat.card Unit * Q i) × Fin (Q' i)) => Q.len (n / k) i ≤ p.1 ∧ p.1 < Q.len ((n + 1 : ℕ) / k) i
  have c (n) (_ : n ∈ range k) := ((b n).mul a p).mul (b n) p
  simp only [part, w, times, graded, Gauss.diag]
  refine (sum_congr rfl fun n _ => (congrArg (· * _) (𝒥.op_comp _ _ _ (b n) a)).trans (𝒥.op_comp _ _ _ ((b n).mul a p) (b n))).trans ?_
  rw [← 𝒥.op_sum _ _ c, 𝒥.op_eq_act _ (fun i p => ((Q.split Q' i p).1.cast (by simp), (Q.split Q' i p).2))
    (fun i p => by rw [product_emb, Acts.monomials_emb]; simp) (.sum c)]
  refine congrArg 𝒥.act ?_
  ext i p p'
  simp only [Matrix.submatrix_apply]
  generalize Q.split Q' i p = p, Q.split Q' i p' = p'
  simp only [Matrix.sum_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.blockDiagonal_apply, operMatrix, thinMatrix, Matrix.of_apply,
    Fin.val_cast, coeff_mul_X_pow', coeff_X_add_one_pow]
  by_cases m : p.2 = p'.2 ∧ Block Q k i p.1 p'.1
  · rw [ite_eq_left m]
    obtain ⟨m, l, n, lt, lo, hi⟩ := m
    rw [sum_eq_single_of_mem n (mem_range.2 lt) fun n' _ ne => ?_]
    · grind
    have mono {a b : ℕ} (l : a ≤ b) := Q.len_mono (s := a / k) (t := b / k) (by gcongr) i
    obtain l | l := ne.lt_or_gt <;> have := mono (Nat.add_one_le_of_lt l) <;> rw [ite_eq_right (by omega)] <;> simp
  · rw [ite_eq_right m]
    refine sum_eq_zero fun n l => by_contra fun z => m ?_
    simp only [mul_eq_zero, not_or, ite_eq_right_iff, not_forall, exists_prop] at z
    exact ⟨z.1.2.1, z.1.2.2.1, n, mem_range.1 l, z.2.1.1, z.1.1.1.2⟩

end RankTwoForms.Integers.Series.Smooth
