import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Basic

namespace RamanujanBound.Pigeon
open GaussianFoundations GaussianFoundations.Flag Finset

variable {α σ J : Type} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α] {p : GaussianFoundations.Flag α → Prop}

noncomputable def moves (g : Map α α) (y : GaussianFoundations.Flag α) : ℝ := d2 y (y.map g)

theorem share_one {g : σ → Map α α} (e : ∀ i, (g i).IsEmb) (inv : ∀ i X, g i (g i X) = X) (c : ∀ i j X, g i (g j X) = g j (g i X))
    (keep : ∀ i y, p y → p (mid y (y.map (g i)))) {x y : GaussianFoundations.Flag α} (f : ∀ i, x.map (g i) = x) (py : p y) (s : Finset σ) :
    ∃ (z : GaussianFoundations.Flag α) (l : σ → ℝ), p z ∧ (∀ i, 0 ≤ l i) ∧ d2 x z ^ 2 + ∑ i ∈ s, l i ^ 2 ≤ d2 x y ^ 2 ∧ (∀ i ∈ s, moves (g i) z ≤ 0) ∧
      ∀ i (h : Map α α), h.IsEmb → (∀ j ≠ i, ∀ X, h (g j X) = g j (h X)) → moves h z ≤ moves h y + 2 * l i := by
  classical
  suffices ∃ (z : GaussianFoundations.Flag α) (l : σ → ℝ), (∀ i ∉ s, l i = 0) ∧ p z ∧ (∀ i, 0 ≤ l i) ∧ d2 x z ^ 2 + ∑ i ∈ s, l i ^ 2 ≤ d2 x y ^ 2 ∧
      (∀ i ∈ s, moves (g i) z ≤ 0) ∧ ∀ i (h : Map α α), h.IsEmb → (∀ j ≠ i, ∀ X, h (g j X) = g j (h X)) → moves h z ≤ moves h y + 2 * l i from
    this.imp fun _ => .imp fun _ => And.right
  induction s using Finset.induction with
  | empty => exact ⟨y, 0, by simpa⟩
  | insert a s n ih =>
    obtain ⟨z, l, zero, pz, pos, sq, fix, mv⟩ := ih
    have less (h : Map α α) (k : h.IsEmb) (c : ∀ X, h (g a X) = g a (h X)) : moves h (mid z (z.map (g a))) ≤ moves h z := by
      rw [moves, k.map_mid, show (z.map (g a)).map h = (z.map h).map (g a) by ext; simp [c]]
      simpa [(e a).d2, moves] using d2_mid_mid_le z (z.map (g a)) (z.map h) ((z.map h).map (g a))
    refine ⟨mid z (z.map (g a)), Function.update l a (d2 z (z.map (g a)) / 2), by grind, keep a z pz, fun i => ?_, ?_, ?_, fun i h k c => ?_⟩
    · have := d2_nonneg z (z.map (g a)); grind
    · have := (e a).d2 x z
      rw [f] at this
      rw [sum_insert n, Function.update_self, sum_congr (g := (l · ^ 2)) rfl (by grind)]
      linarith [this ▸ d2_mid_sq_le x z (z.map (g a))]
    · refine (forall_mem_insert ..).2 ⟨?_, fun i m => (less _ (e i) (c i a)).trans (fix i m)⟩
      rw [moves, (e a).map_mid, show (z.map (g a)).map (g a) = z by ext; simp [inv], mid_comm, d2_self]
    · by_cases q : i = a
      · subst q
        have u := mv i h k c
        have t := d2_triangle (mid z (z.map (g i))) z ((mid z (z.map (g i))).map h)
        have t' := d2_triangle z (z.map h) ((mid z (z.map (g i))).map h)
        rw [k.d2, d2_comm z (mid ..)] at t'
        simp only [moves, zero i n, d2_mid_left, Function.update_self] at u t t' ⊢
        linarith
      · simpa [q] using (less h k (c a (.symm q))).trans (mv i h k c)

theorem share [Fintype σ] {g : J → σ → Map α α} (e : ∀ l i, (g l i).IsEmb) (inv : ∀ l i X, g l i (g l i X) = X)
    (c : ∀ l l' i j, j ≠ i → ∀ X, g l i (g l' j X) = g l' j (g l i X)) (keep : ∀ l i y, p y → p (mid y (y.map (g l i))))
    {y : GaussianFoundations.Flag α} {δ : ℝ} (f : ∀ l, ∃ x, d2 y x ≤ δ ∧ ∀ i, x.map (g l i) = x) (py : p y) (s : Finset J) :
    ∃ (z : GaussianFoundations.Flag α) (m : σ → ℝ), p z ∧ (∀ i, 0 ≤ m i) ∧ d2 y z ≤ 2 * #s * δ ∧ ∑ i, m i ≤ 2 * #s ^ 2 * δ * √(Fintype.card σ) ∧
      ∀ l ∈ s, ∀ i, moves (g l i) z ≤ m i := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨y, 0, by simpa⟩
  | insert a s n ih =>
    obtain ⟨z, m, pz, pos, near, sum, mv⟩ := ih
    obtain ⟨x, d, fix⟩ := f a
    obtain ⟨z', l, pz', pos', sq, fix', mv'⟩ := share_one (e a) (inv a) (fun i j => by by_cases h : j = i; exacts [by simp [h], c a a i j h])
      (keep a) fix pz univ
    have xz : d2 x z ≤ (2 * #s + 1) * δ := by linarith [d2_triangle x y z, d2_comm x y]
    have xz' : d2 x z' ≤ d2 x z := le_of_sq_le_sq (le_of_add_le_of_nonneg_left sq (by positivity)) (by simp)
    have sl : ∑ i, l i ≤ √(Fintype.card σ) * d2 x z := le_of_sq_le_sq (sq_sum_le_card_mul_sum_sq.trans (by
      rw [mul_pow, Real.sq_sqrt (by simp), card_univ]; gcongr; exact le_of_add_le_of_nonneg_right sq (sq_nonneg _)))
      (mul_nonneg (by positivity) (by simp))
    rw [card_insert_of_notMem n]; push_cast
    refine ⟨z', fun i => m i + 2 * l i, pz', fun i => by linarith [pos i, pos' i], by linarith [d2_triangle y x z'], ?_,
      (forall_mem_insert ..).2 ⟨fun i => by linarith [pos i, pos' i, fix' i (mem_univ _)], fun b k i => ?_⟩⟩
    · rw [sum_add_distrib, ← mul_sum]; linarith [mul_le_mul_of_nonneg_left xz (Real.sqrt_nonneg (Fintype.card σ))]
    · linarith [mv b k i, mv' i _ (e b i) (c b a i)]

end RamanujanBound.Pigeon
