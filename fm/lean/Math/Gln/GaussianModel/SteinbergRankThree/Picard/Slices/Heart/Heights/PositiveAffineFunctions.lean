import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cuts.GeneratedSubspaces

namespace SteinbergRankThree.Picard.Slices
open Filter

variable {ι : Type} [DecidableEq ι] {D a b c : ι → ℕ} {ρ : (ι → ℕ) → ℝ} {k : ι} {t : ℝ}

structure IsNonnegMultiaffineOn (D : ι → ℕ) (ρ : (ι → ℕ) → ℝ) : Prop where
  nonneg {a : _} : a ≤ D → 0 ≤ ρ a
  affine {a : _} {k : _} : a + Pi.single k 1 + Pi.single k 1 ≤ D → ρ a + ρ (a + Pi.single k 1 + Pi.single k 1) = 2 * ρ (a + Pi.single k 1)

theorem IsNonnegMultiaffineOn.line (h : IsNonnegMultiaffineOn D ρ) : ∀ n, a + Pi.single k n ≤ D → ρ (a + Pi.single k n) = ρ a + n * (ρ (a + Pi.single k 1) - ρ a)
  | 0, _ | 1, _ => by simp
  | n + 1 + 1, l => by
    have p := h.line (n + 1)
    simp only [Pi.single_add, ← add_assoc, Nat.cast_succ] at l p ⊢
    linarith [h.affine l, p (le_self_add.trans l), h.line n (le_self_add.trans (le_self_add.trans l))]

def IsNonnegMultiaffineOn.AsymptoticallyLE (a b : ι → ℕ) : Prop := ∀ t > 1, ∀ᶠ p : (ι → ℕ) × (ι → ℕ) in atTop, ∀ ρ, IsNonnegMultiaffineOn (p.1 + p.2) ρ → ρ (p.1 + a) ≤ t * ρ (p.1 + b)

theorem IsNonnegMultiaffineOn.AsymptoticallyLE.trans (h : AsymptoticallyLE a b) (k : AsymptoticallyLE b c) : AsymptoticallyLE a c := fun t p => by
  have q : 1 < √t := Real.lt_sqrt_of_sq_lt (by simpa)
  filter_upwards [h _ q, k _ q] with _ h k ρ r
  grw [h ρ r, k ρ r, ← mul_assoc, Real.mul_self_sqrt (by linarith)]

theorem IsNonnegMultiaffineOn.le_step (a : ι → ℕ) (k) {i j : ℕ} (hi : i ≤ 1) (hj : j ≤ 1) : AsymptoticallyLE (a + Pi.single k i) (a + Pi.single k j) := fun t p => by
  obtain ⟨n, big⟩ := exists_lt_nsmul (sub_pos.2 p) (1 : ℝ)
  filter_upwards [eventually_ge_atTop (Pi.single k n, a + Pi.single k (n + 1))]
  rintro ⟨m, D⟩ ⟨(u : _ ≤ m), (v : _ ≤ D)⟩ ρ r
  obtain ⟨m, rfl⟩ := exists_add_of_le u
  have e i : Pi.single k n + m + (a + Pi.single k i) = m + a + Pi.single k (n + i) := by rw [Pi.single_add]; abel
  have l i (h : i ≤ n + (n + 1)) : m + a + Pi.single k i ≤ Pi.single k n + m + D := by grw [← v, e]; simpa [Pi.single_le_single]
  have x := r.nonneg (le_self_add.trans (l _ le_rfl))
  have y := r.nonneg (l _ le_rfl)
  rw [r.line _ (l _ le_rfl)] at y
  dsimp only; rw [e, e, r.line (n + i) (l _ (by omega)), r.line (n + j) (l _ (by omega))]
  generalize ρ (m + a + Pi.single k 1) - ρ (m + a) = s at *
  rw [nsmul_eq_mul] at big; push_cast at y ⊢
  have hi : (i : ℝ) ≤ 1 := mod_cast hi
  have hj : (j : ℝ) ≤ 1 := mod_cast hj
  have := i.cast_nonneg (α := ℝ)
  have := j.cast_nonneg (α := ℝ)
  have z : n * |s| ≤ ρ (m + a) + (n + j) * s ∧ (i - j) * s ≤ |s| := by obtain ⟨e, _⟩ | ⟨e, _⟩ := abs_cases s <;> rw [e] <;> constructor <;> nlinarith
  linear_combination z.2 + mul_le_mul_of_nonneg_left z.1 (sub_pos.2 p).le + |s| * big.le

variable [Fintype ι]

theorem IsNonnegMultiaffineOn.le_all (a b : ι → ℕ) : AsymptoticallyLE a b := by
  suffices ∀ a : ι → ℕ, AsymptoticallyLE a 0 ∧ AsymptoticallyLE 0 a from (this a).1.trans (this b).2
  refine fun a => degree_induction (P := fun a => AsymptoticallyLE a 0 ∧ AsymptoticallyLE 0 a) zero_le (and_self_iff.2 fun t p => .of_forall fun _ ρ r => ?_) fun c k _ _ h => ?_
  · exact le_mul_of_one_le_left (r.nonneg (by simp)) p.le
  · exact ⟨.trans (by simpa using le_step c k le_rfl zero_le) h.1, h.2.trans (by simpa using le_step c k zero_le le_rfl)⟩

theorem IsNonnegMultiaffineOn.exists_margin (d : ι → ℕ) (p : 1 < t) : ∃ D₀, ∀ m ≥ D₀, ∀ D ≥ D₀, ∀ a ≤ d, ∀ b ≤ d, ∀ ρ, IsNonnegMultiaffineOn (m + D) ρ → ρ (m + a) ≤ t * ρ (m + b) := by
  obtain ⟨q, h⟩ := eventually_atTop.1 <| (Set.finite_Iic d).eventually_all.2 fun a _ => (Set.finite_Iic d).eventually_all.2 fun b _ => le_all a b t p
  exact ⟨q.1 ⊔ q.2, fun m u D v => h (m, D) ⟨le_sup_left.trans u, le_sup_right.trans v⟩⟩

end SteinbergRankThree.Picard.Slices
