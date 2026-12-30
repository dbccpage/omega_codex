import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Defs

namespace SteinbergRankThree.Hodge.Minkowski
open GaussianFoundations GaussianFoundations.Galois Maass Hulls

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {L L₁ L₂ : Sys Ω → ℝ → Prop} {X Y Z : Sys Ω} {N A K M B W C : Ω.Sub Unit} {x y t : ℝ} {S : Set Site}

def Chain (k : SubField Ω) (L : Sys Ω → ℝ → Prop) (X : Sys Ω) (x : ℝ) : Prop := ∀ (M : Sys Ω) (Λ α β : ℝ), k M.source → 0 ≤ Λ → 0 ≤ α → 0 ≤ β →
  (∀ Z t, 0 < t → L Z t → Z.rank * (β * t - α) ≤ (Z * M).raw k Λ) → β * x - α * X.rank ≤ (X * M).raw k Λ

namespace Chain

theorem piece (p : 0 < t) (h : L X t) : Chain k L X (X.rank * t) := fun _ _ _ _ _ _ _ _ H => by linarith [H X t p h]

theorem nonpos (h : x ≤ 0) : Chain k L X x := fun _ _ _ _ _ l a b _ =>
  le_trans (by linarith [mul_nonneg a X.rank_nonneg, mul_nonpos_of_nonneg_of_nonpos b h]) (Sys.unnormalised_nonneg l)

theorem mono (h : Chain k L X x) (le : y ≤ x) : Chain k L X y := fun M Λ α β m l a b H => le_trans (by gcongr) (h M Λ α β m l a b H)

theorem add (h : Chain k L X x) (h' : Chain k L Y y) (z : k Z.source) (le : ∀ M, ∀ Λ ≥ 0, (X * M).raw k Λ + (Y * M).raw k Λ ≤ (Z * M).raw k Λ) :
    Chain k L Z (x + y) := fun M Λ α β m l a b H => by
  have low (X : Sys Ω) : X.rank ≤ X.raw k 1 := by simpa [Sys.raw, Sys.rank] using min_mul_le_unnormalisedHull (k := k) (N := X.source) (A := X.kernel) zero_le_one
  have one := le 1 1 zero_le_one
  simp only [mul_one] at one
  have r : X.rank + Y.rank ≤ Z.rank := by linarith [low X, low Y, Sys.raw_le_mul_rank z zero_le_one]
  linarith [h M Λ α β m l a b H, h' M Λ α β m l a b H, le M Λ l, mul_le_mul_of_nonneg_left r a]

theorem of_le (h : Chain k L (Y * sys K A) x) (le : K ≤ N) : Chain k L (Y * sys N A) x := fun M Λ α β m l a b H => by
  refine le_trans ?_ ((h M Λ α β m l a b H).trans ?_)
  · have := Y.rank_nonneg
    simp only [Sys.rank_mul, Sys.rank_sys]; gcongr
  · simp only [mul_comm Y, mul_assoc]; exact Sys.unnormalizedHull_mul_mono l le le_rfl _

theorem mul (h : Chain k L₁ X x) (h' : Chain k L₂ Y y) (s : k Y.source) (p : 0 ≤ y) (source : ∀ Z t, L₁ Z t → k Z.source)
    (mul : ∀ Z t Z' t', 0 < t → 0 < t' → L₁ Z t → L₂ Z' t' → L (Z * Z') (t * t')) : Chain k L (X * Y) (x * y) := by
  intro M Λ α β m l a b H
  rw [mul_assoc X, Sys.rank_mul]
  refine le_trans (by linarith) (h (Y * M) Λ _ _ (Sys.source_mem_mul s m) l (mul_nonneg a Y.rank_nonneg) (mul_nonneg b p) fun Z t t0 z => ?_)
  rw [mul_left_comm Z]
  refine le_trans (by linarith) (h' (Z * M) Λ _ _ (Sys.source_mem_mul (source Z t z) m) l (mul_nonneg a Z.rank_nonneg)
    (mul_nonneg (mul_nonneg b t0.le) Z.rank_nonneg) fun Z' t' p z' => ?_)
  have := H _ _ (mul_pos t0 p) (mul _ _ _ _ t0 p z z')
  rw [Sys.rank_mul, mul_comm Z, mul_assoc Z'] at this
  linarith

theorem blend (h : Chain k L (sys K A * sys M B) x) (h' : Chain k L (sys N (A ⊔ K) * sys W B) y) (oN : On S N) (oK : On S K) (oA : On S A)
    (oM : On Sᶜ M) (oW : On Sᶜ W) (oB : On Sᶜ B) (c : k C) (m : k (K ⊓ M)) (i : K ⊓ M ≤ C) (j : N ⊓ W ≤ C) : Chain k L (sys C (A ⊔ B)) (x + y) := by
  rw [sys_mul oK oA oM oB] at h
  rw [sys_mul oN (Class.sup _ oA oK) oW oB] at h'
  exact h.add h' (by simpa) fun T Λ l => (add_le_add_right (Sys.unnormalizedHull_mul_mono l j (by order) T) _).trans (Sys.mul_add_quot m l i _ T)

theorem layers [Complete Ω] {κ u d a b e : ℝ} (J : ℕ) (p : 0 < κ) (d0 : 0 < d) (b0 : 0 ≤ b) (m : IsMinimiser k (κ * (u - J * d)) N A K)
    (h : ∀ j ≤ J, ∀ K C, IsMinimiser k (κ * (u - j * d)) N A K → k C → Chain k L (sys K (A ⊔ C) * Y) ((a + b * (u - j * d)) * exc K (A ⊔ C) - e)) :
    Chain k L (sys K A * Y) ((a - b * d) * exc K A + b * (rawHull k (κ * u) K A / κ) - (J + 1) * e) := by
  have u0 : 0 ≤ κ * u := m.nonneg.trans (by gcongr; exact sub_le_self _ (by positivity))
  induction J generalizing K with
  | zero =>
    have := h 0 le_rfl K ⊥ m (Class.bot _)
    rw [sup_bot_eq] at this
    have le : rawHull k (κ * u) K A / κ ≤ u * exc K A := (div_le_iff₀' p).2 (by linarith [unnormalisedHull_le_mul (A := A) m.mem u0])
    exact this.mono (by push_cast; linarith [mul_le_mul_of_nonneg_left le b0, mul_nonneg (mul_nonneg b0 d0.le) (exc_nonneg K A)])
  | succ J ih =>
    have lt : κ * (u - (J + 1 : ℕ) * d) < κ * (u - J * d) := by gcongr; simp
    obtain ⟨C, c⟩ : ∃ C, IsMinimiser k (κ * (u - J * d)) N A C := ⟨_, isMinimiser m.source (m.nonneg.trans lt.le) A⟩
    have sub := m.le_of_lt c lt le_rfl le_rfl
    have le : rawHull k (κ * u) K A / κ ≤ rawHull k (κ * u) C A / κ + (u - J * d) * exc K (A ⊔ C) := by
      grw [rawHull_le_add_excess u0 K C A, c.exc_le_mul_exc_sup m.mem m.le]; exact le_of_eq (by field)
    intro M Λ α β s l α0 β0 H
    have h₁ := ih c (fun j l => h j (l.trans J.le_succ)) M Λ α β s l α0 β0 H
    have h₂ := h _ le_rfl K C m c.mem M Λ α β s l α0 β0 H
    simp only [Sys.rank_mul, Sys.rank_sys, exc_sup_eq_sub_of_le sub, mul_assoc _ Y, Nat.cast_succ] at h₁ h₂ le ⊢
    linarith [Sys.mul_add_quot c.mem l sub A (Y * M), mul_le_mul_of_nonneg_left le (mul_nonneg β0 b0)]

end Chain
end SteinbergRankThree.Hodge.Minkowski
