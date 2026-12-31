import Gln.GaussianModel.Ramanujan.FormalSchemes.Periodic.Density

namespace RamanujanBound.Formal.Periodic
open AddMonoidAlgebra ENNReal Filter Pointwise
open LinearMap (mulRight)

variable {R : Type*} [Ring R] {d p q : ℕ} {N : Ideal (Laurent R d)} {g w a b f v : Laurent R d} {α : Grid d}

structure IsScalar (p : ℕ) (g : Laurent R d) : Prop where
  comm (f : Laurent R d) : Commute g f
  regular (f : Laurent R d) : f * g = 0 → f = 0
  up_eq : up p g = g ^ p

theorem IsScalar.pow (h : IsScalar p g) (n : ℕ) : IsScalar p (g ^ n) :=
  ⟨fun f => (h.comm f).pow_left n, (nonZeroDivisorsRight _).pow_mem h.regular n, by rw [map_pow, h.up_eq, pow_right_comm]⟩

theorem IsScalar.up_pow (h : IsScalar p g) (n : ℕ) : up (p ^ n) g = g ^ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, up_mul, h.up_eq, map_pow, ih, pow_mul]

theorem IsScalar.iterate (hg : IsScalar p g) (hp : 2 ≤ p) (h : g * w = b * up p w * a) : ∃ C, ∀ n,
    ∃ a ∈ LaurentSupportedIn R (ball d (C * p ^ n) : Set (Grid d)), ∃ b ∈ LaurentSupportedIn R (ball d (C * p ^ n) : Set (Grid d)), g ^ p ^ n * w = b * up (p ^ n) w * a := by
  obtain ⟨C, mg, ma, mb⟩ := ((eventually_mem_on g).and ((eventually_mem_on a).and (eventually_mem_on (g ^ (p - 2) * b)))).exists
  have e : g ^ (p - 1) * w = g ^ (p - 2) * b * up p w * a := by
    rw [show p - 1 = p - 2 + 1 by omega, pow_succ, mul_assoc, h]; simp only [mul_assoc]
  generalize g ^ (p - 2) * b = b at e mb
  refine ⟨C, fun n => ?_⟩
  induction n with
  | zero => exact ⟨1, single_mem_on (by simp) 1, g, by simpa, by simp⟩
  | succ n ih =>
    obtain ⟨a', ma', b', mb', e'⟩ := ih
    have u : ∀ α ∈ ball d C, p ^ n • α ∈ ball d (C * p ^ n) := fun α m => mem_ball.2 fun i => by
      obtain ⟨_, _⟩ := mem_ball.1 m i
      generalize p ^ n = q
      simp only [Pi.smul_apply, Int.nsmul_eq_mul, Nat.cast_mul]; constructor <;> nlinarith
    have s : ∀ α ∈ ball d (C * p ^ n), ∀ β ∈ ball d (C * p ^ n), α + β ∈ ball d (C * p ^ (n + 1)) := fun α m β m' => mem_ball.2 fun i => by
      have := mem_ball.1 m i
      have := mem_ball.1 m' i
      have : C * p ^ n * 2 ≤ C * p ^ (n + 1) := by grw [hp, pow_succ, mul_assoc]
      rw [Pi.add_apply]; omega
    refine ⟨_, mul_mem_on (up_mem_on ma u) ma' s, _, mul_mem_on mb' (up_mem_on mb u) s, ?_⟩
    calc _ = (g ^ p ^ n) ^ (p - 1) * (g ^ p ^ n * w) := by rw [← mul_assoc, pow_sub_one_mul (by omega), ← pow_mul, pow_succ]
      _ = b' * up (p ^ n) (g ^ (p - 1) * w) * a' := by
        simp only [e', map_mul, map_pow, hg.up_pow, mul_assoc, (((hg.pow _).pow _).comm b').left_comm]
      _ = _ := by rw [e]; simp only [map_mul, pow_succ, up_mul, mul_assoc]

def cells (q : ℕ) (S B : Finset (Grid d)) : Finset (Grid d) := .image₂ (q • · + ·) S B

theorem mem_cells {S B : Finset (Grid d)} : α ∈ cells q S B ↔ ∃ s ∈ S, ∃ β ∈ B, q • s + β = α := Finset.mem_image₂

theorem eq_of_cell {s t β : Grid d} (a : α ∈ box d 0 q) (b : β ∈ box d 0 q) (e : q • s + α = q • t + β) : s = t := funext fun i => by
  obtain ⟨_, _⟩ := mem_box.1 a i
  obtain ⟨_, _⟩ := mem_box.1 b i
  have : q * s i + α i = q * t i + β i := congrFun e i
  apply le_antisymm <;> nlinarith

theorem card_cells (S : Finset (Grid d)) : (cells q S (box d 0 q)).card = q ^ d * S.card := by
  rw [cells, Finset.card_image₂_iff.2, card_box q (by simp), mul_comm]
  rintro ⟨s, α⟩ a ⟨t, β⟩ b e
  obtain rfl : s = t := eq_of_cell a.2 b.2 e
  simpa using e

theorem add_mem_cells [NeZero q] {C r : ℕ} {S : Finset (Grid d)} {s β : Grid d} (mα : α ∈ box d 0 q) (ms : s ∈ S) (mβ : β ∈ ball d (C * q)) :
    α + (q • s + β) ∈ cells q (S + ball d C) (box d (-r) (q + r)) := by
  have q0 : (0 : ℤ) < q := by simpa using NeZero.pos q
  refine Finset.mem_image₂.2 ⟨s + fun i => (α i + β i) / q, Finset.add_mem_add ms (mem_ball.2 fun i => ?_),
    fun i => (α i + β i) % q, mem_box.2 fun i => ?_, funext fun i => ?_⟩
  · obtain ⟨_, _⟩ := mem_box.1 mα i
    obtain ⟨_, _⟩ := mem_ball.1 mβ i
    rw [Int.le_ediv_iff_mul_le q0, Int.ediv_le_iff_le_mul q0]; push_cast at *; constructor <;> linarith
  · have := Int.emod_nonneg (α i + β i) q0.ne'
    have := Int.emod_lt_of_pos (α i + β i) q0
    omega
  · simp only [Pi.add_apply, Pi.smul_apply, Int.nsmul_eq_mul, Int.emod_def]; ring

theorem down_mem_on [NeZero q] {C r : ℕ} {S : Finset (Grid d)} (mα : α ∈ box d 0 q) (hr : r ≤ q)
    (s : f ∈ LaurentSupportedIn R (cells q (S + ball d C) (box d 0 q) : Set (Grid d))) (sv : v ∈ LaurentSupportedIn R (ball d r : Set (Grid d)))
    (sb : b ∈ LaurentSupportedIn R (ball d (C * q) : Set (Grid d))) :
    down q (single (-α) 1 * (f * v * b)) ∈ LaurentSupportedIn R (↑(S + ball d (2 * C + 2)) : Set (Grid d)) := mem_on.2 fun β n => by
  rw [coeff_down, coeff_single_mul_apply, one_mul, neg_neg] at n
  obtain ⟨_, ⟨_, m, δ, mδ, rfl⟩, ε, mε, e⟩ := mem_on.1 (mul_mem_add (mul_mem_add s sv) sb) _ n
  obtain ⟨_, m', γ, mγ, rfl⟩ := mem_cells.1 (Finset.mem_coe.1 m)
  obtain ⟨s, ms, t, mt, rfl⟩ := Finset.mem_add.1 m'
  refine Finset.mem_add.2 ⟨s, ms, β - s, mem_ball.2 fun i => ?_, by simp⟩
  have e : q * (s i + t i) + γ i + δ i + ε i = α i + q * β i := congrFun e i
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨x, y⟩, l, l'⟩ := And.intro (mem_box.1 mα i) <| And.intro (mem_box.1 mγ i) <|
    And.intro (mem_ball.1 mδ i) <| And.intro (mem_ball.1 mε i) (mem_ball.1 mt i)
  have q0 : (0 : ℤ) < q := by omega
  zify at hr; push_cast [Pi.sub_apply] at x y ⊢
  constructor <;> apply le_of_mul_le_mul_left _ q0 <;> linarith [mul_le_mul_of_nonneg_left l q0.le, mul_le_mul_of_nonneg_left l' q0.le]

theorem down_shift [NeZero q] (m : f ∈ LaurentSupportedIn R (box d 0 q : Set (Grid d))) (a : α ∈ box d 0 q) :
    down q (single (-α) 1 * f) = f.coeff α • 1 := by
  ext β
  obtain rfl | n := eq_or_ne β 0
  · simp [coeff_down]
  rw [coeff_down, coeff_single_mul_apply, mem_supported'.1 m _ fun b => n (eq_of_cell a b (by simp [add_comm]))]
  simp [one_def, n]

theorem mem_moved (hg : IsScalar p g) (h : g * w = b * up q w * a) (m : w ∈ N) : w ∈ moved (N.map (up q)) a g :=
  ⟨_, Ideal.mul_mem_left _ b (Ideal.mem_map_of_mem _ m), h.symm.trans (hg.comm w)⟩

theorem up_mem_moved (hg : IsScalar p g) (m : v ∈ N) : up q v * a ∈ moved (N.map (up q)) a g :=
  ⟨_, Ideal.mul_mem_left _ g (Ideal.mem_map_of_mem _ m), (mul_assoc ..).trans (hg.comm _)⟩

variable [RankRing R]

theorem cancel_right [NeZero q] (hg : IsScalar p g) (h : g * w = b * up q w * a) (m : w ∈ N) (l : density N ≤ density (.span {w}))
    (mv : v ∈ N) {f' : Laurent R d} (e : f * up q w * a = f' * up q v * a) : f * up q w = f' * up q v :=
  sub_eq_zero.1 <| eq_zero_of_density_le hg.regular
    ((density_map_up q).trans (l.trans (density_mono ((Ideal.span_singleton_le_iff_mem _).2 (mem_moved hg h m)))))
    (sub_mem (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ m)) (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ mv)))
    (by rw [_root_.sub_mul, e, sub_self])

theorem amplify [NeZero q] {C r : ℕ} {S : Finset (Grid d)} {u : Laurent R d} (hg : IsScalar p (up q g)) (h : up q g * w = b * up q w * a)
    (m : w ∈ N) (l : density N ≤ density (.span {w})) (mv : v ∈ N) (hr : r ≤ q) (sv : v ∈ LaurentSupportedIn R (S : Set (Grid d)))
    (sa : a ∈ LaurentSupportedIn R (ball d (C * q) : Set (Grid d))) (sb : b ∈ LaurentSupportedIn R (ball d (C * q) : Set (Grid d)))
    (su : u ∈ LaurentSupportedIn R (ball d r : Set (Grid d))) (sw : u * w ∈ LaurentSupportedIn R (ball d r : Set (Grid d))) (low : u * w ∈ Low R d)
    (φ : Laurent R d →ₗ[R] R) (hφ : ∀ f ∈ LaurentSupportedIn R (↑(S + ball d (2 * C + 2)) : Set (Grid d)), φ (f * w) = 0) :
    (q ^ d : ℕ) * (dim R (R ∙ φ (g * v)) + (S + ball d C).card * dim R (R ∙ (u * w).coeff 0)) ≤
      ((q + 2 * r) ^ d : ℕ) * ((S + ball d C).card * density (.span {w})) := by
  have key := count (y := single 0 (φ (g * v))) (cells q (S + ball d C) (box d 0 q)) (box d 0 q) (cells q (S + ball d C) (box d (-r) (q + r)))
    (Ideal.mul_mem_left _ u (mem_moved hg h m)) (up_mem_moved hg mv) low (single_mem_on (by simp) _) ?_ ?_ ?_
  · rw [card_cells, card_box q (by simp), coeff_single, Finsupp.single_eq_same] at key
    have c : (cells q (S + ball d C) (box d (-r) (q + r))).card ≤ (q + 2 * r) ^ d * (S + ball d C).card :=
      (Finset.card_image₂_le ..).trans (by rw [card_box (q + 2 * r) (by omega), mul_comm])
    have := key.trans (mul_le_mul' (Nat.cast_le.2 c) ((density_moved hg.regular).trans ((density_map_up q).trans l)))
    rwa [Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc, ← mul_add] at this
  · refine fun f s => mul_mem_on s sw fun _ m β mβ => ?_
    obtain ⟨s, ms, α, mα, rfl⟩ := mem_cells.1 (Finset.mem_coe.1 m)
    refine Finset.mem_coe.2 <| mem_cells.2 ⟨s, ms, α + β, mem_box.2 fun i => ?_, (add_assoc ..).symm⟩
    have := mem_box.1 mα i
    have := mem_ball.1 mβ i
    rw [Pi.add_apply]; omega
  · refine fun f s => mul_mem_on s (mul_mem_add (up_mem_on (T := (q • ·) '' (S : Set (Grid d))) sv fun α m => ⟨α, m, rfl⟩) sa) ?_
    rintro α mα _ ⟨_, ⟨s, ms, rfl⟩, β, mβ, rfl⟩
    exact add_mem_cells mα ms mβ
  · intro f s f' s' e
    have e := cancel_right (f := f * u * b) (f' := f' * up q g) hg h m l mv <| calc
      _ = f * u * (up q g * w) := by simp only [h, mul_assoc]
      _ = _ := by rw [← (hg.comm _).left_comm, mul_assoc, e, (hg.comm _).left_comm]; simp only [mul_assoc]
    ext α
    suffices f'.coeff α * φ (g * v) = 0 by simpa
    by_cases mα : α ∈ box d 0 q
    swap; rw [mem_supported'.1 s' α mα, zero_mul]
    have e : down q (single (-α) 1 * (f * u * b)) * w = f'.coeff α • (g * v) := by
      rw [← down_mul_up, mul_assoc, e, mul_assoc f', ← map_mul, ← mul_assoc, down_mul_up, down_shift s' mα, smul_one_mul]
    rw [← smul_eq_mul, ← map_smul, ← e]
    exact hφ _ (down_mem_on mα hr s su sb)

theorem exists_near (hg : IsScalar p g) (hp : 2 ≤ p) (h : g * w = b * up p w * a) (m : w ∈ N) (l : density N ≤ density (.span {w})) :
    ∃ r, ∀ v ∈ N, ∃ u ∈ LaurentSupportedIn R (↑(v.coeff.support + ball d r) : Set (Grid d)), u * w = g * v := by
  obtain ⟨C, it⟩ := hg.iterate hp h
  have : NeZero p := ⟨by omega⟩
  refine ⟨2 * C + 2, fun v mv => ?_⟩
  obtain ⟨B, c⟩ := exists_isCompl ((fg_on (R := R) (v.coeff.support + ball d (2 * C + 2)).finite_toSet).map (mulRight R w))
  refine (Submodule.projection_apply_eq_zero_iff c.symm).1 ?_
  ext α
  let φ := co α ∘ₗ B.projection _ c.symm
  have key : dim R (R ∙ φ (g * v)) + (v.coeff.support + ball d C).card * density (.span {w}) ≤
      0 + (v.coeff.support + ball d C).card * density (.span {w}) := by
    refine density_le fun z mz low => ?_
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.1 mz
    obtain ⟨r, su, sw⟩ := ((eventually_mem_on u).and (eventually_mem_on (u * w))).exists
    have t := tendsto_pow_atTop_atTop_of_one_lt (show 1 < p from hp)
    refine le_of_frequently (d := d) (2 * r) (t.frequently ((t.eventually_ge_atTop r).mono fun n hr => ?_).frequently)
    obtain ⟨a, sa, b, sb, e⟩ := it n
    rw [zero_add]
    exact amplify (hg.up_pow n ▸ hg.pow _) (hg.up_pow n ▸ e) m l mv hr (fun _ => id) sa sb su sw low φ fun f s =>
      congrArg (co α) ((Submodule.projection_apply_eq_zero_iff c.symm).2 ⟨f, s, rfl⟩)
  rwa [ENNReal.add_le_add_iff_right (mul_ne_top (by simp) density_ne_top), nonpos_iff_eq_zero, dim_eq_zero_iff,
    Submodule.subsingleton_iff_eq_bot, Submodule.span_singleton_eq_bot] at key

end RamanujanBound.Formal.Periodic
