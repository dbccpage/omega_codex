import Gln.Reciprocity.FontaineMazur.Automorphy.Kirillov.InductiveStep

noncomputable section

open NumberField Filter Topology MeasureTheory Set
open scoped ENNReal

namespace FontaineMazurTheory.Automorphy.Kirillov

variable {K : Type} [Field K] [NumberField K] {n m N M : ℕ} {Γ : Subgroup (G K n)} {D : Set (G K n)} {w W : G K n → ℂ}

structure IsPair (N m : ℕ) (w W : G K n → ℂ) : Prop where
  left : IsWhittaker w
  right : ∀ x g, psi K (superSum x) * W (upper x * g) = W g
  oscillates_left : HasOscillation N m 1 w
  oscillates_right : HasOscillation N m 1 W
  support : ∀ y, w y ≠ 0 → y ∈ tube (ball K n N)

theorem IsPair.mono (h : IsPair N m w W) (dvd : N ∣ M) (pos : 0 < M) : IsPair M m w W :=
  ⟨h.1, h.2, h.3.of_dvd dvd pos, h.4.of_dvd dvd pos, fun y hy => tube_mono (ball_mono dvd pos) (h.5 y hy)⟩

theorem IsPair.invariant (h : IsPair N m w W) {p : G K n} (hp : p ∈ unip K n) (y z : G K n) :
    w (p * y) * W (p * z) = w y * W z := by
  obtain ⟨x, rfl⟩ := mem_unip.1 hp
  rw [h.left, ← h.right x z]; ring

theorem IsPair.isTest (h : IsPair N m w W) (hN : 3 ^ m ≤ N) {g g' : G K n} (hg : g ∈ ball K n N) (hg' : g' ∈ ball K n N) :
    IsTest (N ^ 4) m fun y => w (y * g) * W (y * g') := by
  have pos : 0 < N := lt_of_lt_of_le (by positivity) hN
  refine ⟨fun p hp y => by simp only [mul_assoc, h.invariant hp], ?_, fun y hy =>
    mem_tube_of_mul (h.support _ (left_ne_zero_of_mul hy)) fun z hz =>
      ball_mono ⟨N ^ 2, by ring⟩ (by positivity) (mul_mem_ball hz (inv_mem_ball hg))⟩
  exact (((h.3.right hg).mul_of_le (h.4.right hg') (by positivity) hN).of_dvd ⟨1, by ring⟩ (by positivity)).mono (by simp)

def Controls (D : Set (G K n)) (i : ℕ) (χ : Adele K → (Fin n → Adele K) → G K n → ℂ) : Prop :=
  ∃ c > 0, ∀ m > 0, ∀ᶠ N : ℕ in divisible, ∀ ε A l w W δ, IsPart N ε → IsChainMeasure D ε i (N ^ c) A l → IsPair N m w W →
    0 ≤ δ → (∀ g ∈ ball K n (N ^ c), ∀ g' ∈ ball K n (N ^ c), ∀ u : Fin n → Adele K, (∀ b, IsBounded (N ^ c) (u b)) →
      ‖∫ y in D, χ ε u y * (w (y * g) * W (y * g')) ∂l‖ ≤ δ) → ‖w 1 * W 1‖ ≤ N ^ c * A * (δ + A / N ^ m)

theorem controls_zero : Controls D 0 fun _ _ _ => 1 := by
  refine ⟨1, one_pos, fun m hm => (eventually_ge_nat 2).mono fun N hN ε A l w W δ hε hl h δ0 small => ?_⟩
  have pos : 0 < N := by omega
  simp only [pow_one] at hl small ⊢
  replace small := small 1 (one_mem_ball pos) 1 (one_mem_ball pos) 0 fun _ => .zero
  simp only [mul_one, one_mul] at small
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tube (ball K n N))
    fun y hy => mul_eq_zero_of_left (of_not_not (mt (h.support y) hy)) _,
    setIntegral_congr_ae (g := fun _ => w 1 * W 1) (measurableSet_tube (isCompact_ball pos))
      (ae_restrict_of_ae (hl.haar.ae_mem.mono fun y hy mem => by
        obtain ⟨p, hp, lev, disp⟩ := mem_tube.1 (hε.mem_tube_level hy mem)
        rw [← h.invariant hp, ← h.3.level hm lev disp 1, ← h.4.level hm lev disp 1, one_mul])),
    setIntegral_const, norm_smul, Real.norm_of_nonneg measureReal_nonneg] at small
  have vol : 1 ≤ A * (l.restrict D).real (tube (ball K n N)) := by
    simpa [Measure.real] using ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top (by simp) hl.upper))
      (hl.lower.trans (mul_le_mul' le_rfl (measure_mono (tube_mono (near_subset_ball hN hN)))))
  calc _ ≤ 1 * A * (δ + 0) := by nlinarith [norm_nonneg (w 1 * W 1), A.cast_nonneg (α := ℝ)]
    _ ≤ _ := by gcongr; exacts [mod_cast pos, by positivity]

theorem Controls.step (hD : IsDomain Γ D) (le : Γ ≤ unip K n) {a : Fin n} (h : Controls D a fun _ _ _ => 1) :
    Controls D (a + 1) fun ε u y => psi K (y.val a ⬝ᵥ front ε a u) := by
  obtain ⟨c, c0, h⟩ := h
  have lim := tendsto_pow_divisible c0.ne'
  refine ⟨c * 4 * 66, by positivity, fun m hm => ?_⟩
  filter_upwards [h m hm, lim.eventually ((tendsto_pow_divisible four_ne_zero).eventually (eventually_step hD le a hm)),
    lim.eventually (eventually_ge_nat (3 ^ m)), eventually_ge_nat 6] with N ih step big six ε A l w W δ hε hl pair δ0 small
  have pos : 0 < N := by omega
  simp only [pow_mul] at hl small ⊢
  simp only [← Nat.cast_pow N c] at ih ⊢
  have part := (hε.pow c0.ne').pow four_ne_zero
  have dvd := dvd_pow_self N c0.ne'
  have L0 := pow_pos pos c
  generalize N ^ c = L at ih step big hl small part dvd L0 ⊢
  obtain ⟨l', hl', next⟩ := step ε A l part hl
  have mem {x g} (hx : x ∈ ball K n (L ^ 4)) (hg : g ∈ ball K n L) : x * g ∈ ball K n ((L ^ 4) ^ 66) :=
    ball_mono ⟨L ^ 259, by ring⟩ (by positivity) (mul_mem_ball hx hg)
  refine (ih ε _ l' w W ((L ^ 4 : ℕ) * (δ + A / (L ^ 4 : ℕ) ^ m)) hε (hl'.mono (dvd_pow_self L four_ne_zero) (by positivity))
    pair (by positivity) fun g hg g' hg' _ _ => ?_).trans ?_
  · simpa only [one_mul] using next _ δ ((pair.mono dvd L0).isTest big hg hg') fun x hx u hu => by
      simpa only [mul_assoc] using small _ (mem hx hg) _ (mem hx hg') u fun b =>
        (hu b).mono (pow_dvd_pow _ (by norm_num)) (by positivity)
  have h1 := Nat.le_self_pow four_ne_zero L
  have h2 := (Nat.le_of_dvd L0 dvd).trans h1
  rw [← Nat.cast_pow L 4]
  generalize L ^ 4 = M at h1 h2
  have h6 : (6 : ℝ) ≤ M := mod_cast six.trans h2
  have t0 : 0 ≤ (A : ℝ) / N ^ m := by positivity
  push_cast
  calc _ ≤ M * (2 * A) * (M * (δ + A / N ^ m) + 2 * M * (δ + A / N ^ m)) := by
        gcongr ?_ * _ * (_ * (_ + ?_) + ?_)
        · exact mod_cast h1
        · gcongr
        · rw [mul_div_assoc]; nlinarith
    _ = M ^ 2 * 6 * A * (δ + A / N ^ m) := by ring
    _ ≤ M ^ 65 * M * A * (δ + A / N ^ m) := by gcongr <;> linarith

theorem Controls.column {a : Fin n} (lt : a.val + 1 < n)
    (h : Controls D (a + 1) fun ε u y => psi K (y.val a ⬝ᵥ front ε a u)) : Controls D (a + 1) fun _ _ _ => 1 := by
  obtain ⟨c, c0, h⟩ := h
  refine ⟨2 * c + 1, by positivity, fun m hm => ?_⟩
  filter_upwards [h m hm, eventually_dvd (Nat.mul_pos a.pos two_pos), eventually_ge_nat 1]
    with N ih dvd pos ε A l w W δ hε hl pair δ0 small
  have le : c ≤ 2 * c + 1 := by omega
  refine (ih ε A l w W δ hε (hl.mono (pow_dvd_pow N le) (by positivity)) pair δ0 fun g hg g' hg' u hu => ?_).trans
    (by gcongr; exact mod_cast pos)
  obtain ⟨z, hz, conj⟩ := hε.exists_column lt (by positivity) hu
  refine le_of_eq_of_le (congrArg _ (integral_congr_ae (ae_restrict_of_ae (hl.haar.ae_mem.mono fun y hy => ?_))))
    (small _ (ball_mono (dvd.imp fun k hk => by rw [pow_succ]; nth_rw 2 [hk]; ring) (by positivity) (mul_mem_ball hz hg))
      g' (ball_pow_mono pos le hg') 0 fun _ => .zero)
  obtain ⟨x, h1, h2⟩ := conj y hy
  dsimp only
  rw [← mul_assoc y, h1, mul_assoc _ y, pair.left, h2]; ring

theorem controls (hD : IsDomain Γ D) (le : Γ ≤ unip K n) (a : Fin n) :
    Controls D (a + 1) fun ε u y => psi K (y.val a ⬝ᵥ front ε a u) := by
  obtain ⟨i, hi⟩ := a
  induction i with
  | zero => exact .step hD le controls_zero
  | succ i ih => exact .step hD le ((ih (by omega)).column hi)

end FontaineMazurTheory.Automorphy.Kirillov
