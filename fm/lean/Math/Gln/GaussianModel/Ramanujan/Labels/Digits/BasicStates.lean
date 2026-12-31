import Gln.GaussianModel.Ramanujan.Labels.Digits.SeparatingPlaces
import Gln.GaussianModel.Ramanujan.Labels.Digits.Carries

noncomputable section

namespace RamanujanBound.Labels.Digits
open MeasureTheory Filter Topology Real Entropy Finset

variable {Γ Ω G F : Type} [Group Γ] [MulAction Γ Ω] [MeasurableSpace Ω] [Group G] [NormedField F] [CharZero F] {a : Γ → Ω → G}

structure Stage (a : Γ → Ω → G) (S : Finset G) (Ω₀ : Set Ω) (R : Bool → Ω → Ω → Prop) (p C η : ℝ) (N : ℕ) where
  X : Type
  U : Type
  [fintype : Fintype X]
  [nonempty : Nonempty X]
  [finiteU : Finite U]
  [nonemptyU : Nonempty U]
  u : SimpleFunc Ω U
  act : G → Equiv.Perm X
  act_mul : ∀ g ∈ S, ∀ h ∈ S, g * h ∈ S → act (g * h) = act g * act h
  P : U → ℕ → Var X
  mono (u) : Monotone (P u)
  card : log (Nat.card U) ≤ C * N ^ 4
  short (u) : extra (P u (2 * N ^ 2)) (P u 0) ≤ C * N ^ 3
  move (γ ω) : ω ∈ Ω₀ → γ • ω ∈ Ω₀ → a γ ω ∈ S → ∀ i < 2 * N ^ 2, extra ((P (u (γ • ω)) i).comap (act (a γ ω))) (P (u ω) (i + 1)) ≤ η ∧
    extra (P (u ω) i) ((P (u (γ • ω)) (i + 1)).comap (act (a γ ω))) ≤ η
  reads : ∀ ω₀ ∈ Ω₀, ∃ A B V, 23040 * (p * N ^ 4) ≤ V ∧ ∀ ω ∈ Ω₀, ∀ yes, R yes ω₀ ω →
    ∃ D, Reads A B (N ^ 4) V yes D ∧ extra D (P (u ω) 0) ≤ p * N ^ 4 ∧ extra (P (u ω) 0) D ≤ p * N ^ 4

attribute [instance] Stage.fintype Stage.nonempty Stage.finiteU Stage.nonemptyU

theorem eventually_clears {ι : Type} [Finite ι] (a : Matrix ι ι ℚ) : ∀ᶠ s : ℕ in atTop, Clears s.factorial a := by
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => eventually_ge_atTop (a i j).den] with s h
  choose k e using fun i j => Nat.dvd_factorial (a i j).pos (h i j)
  exact ⟨.of fun i j => k i j * (a i j).num, fun i j => by rw [e i j]; simp [mul_right_comm, mul_comm (k i j : ℚ)]⟩

theorem coords_inv (c : Coords a F) (γ ω i) : c.u ω i = ∑ j, (c.ρ (a γ ω)⁻¹ i j : F) * c.u (γ • ω) j := by
  simp only [c.smul, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, ← Rat.cast_mul, ← Rat.cast_sum, ← Matrix.mul_apply, ← map_mul]
  simp [Matrix.one_apply, apply_ite (Rat.cast (K := F))]

theorem Place.exists_stage (v : Place a) (S : Finset G) {Ω₀ : Set Ω} {K δ : ℝ} (one : 1 ≤ K) (bdd : ∀ ω ∈ Ω₀, ∀ i, ‖v.c.u ω i‖ ≤ K) (hδ : 0 < δ) :
    ∀ᶠ p in atTop, ∃ (κ : Type) (_ : Finite κ) (Q : SimpleFunc Ω κ), (∀ ω ∈ Ω₀, ∀ ω' ∈ Ω₀, Q ω = Q ω' → ∀ i, ‖v.c.u ω i - v.c.u ω' i‖ ≤ δ) ∧
      ∀ᶠ C in atTop, ∀ η > 0, ∀ᶠ N in atTop,
        Nonempty (Stage a S Ω₀ (fun yes ω₀ ω => bif yes then Q ω = Q ω₀ else ∃ i, δ ≤ ‖v.c.u ω i - v.c.u ω₀ i‖) p C η N) := by
  obtain ⟨F, c, base⟩ := v
  dsimp only at *
  obtain ⟨K', k₁, k₂⟩ := exists_ge_ge (K + 1) (δ / 2)⁻¹
  obtain ⟨p₀, reads⟩ := exists_reads_zeta F c.ι (K := K') (by linarith)
  filter_upwards [eventually_ge_atTop p₀] with p hp
  obtain ⟨b, hb, ⟨B⟩⟩ := base ⌈(2 : ℝ) ^ (23040 * p)⌉₊
  have b₀ := B.pos
  have large : 23040 * p ≤ logb 2 b := (le_logb_iff_rpow_le one_lt_two (by positivity)).2 (Nat.ceil_le.1 hb)
  have lim (x : ℝ) : Tendsto (fun j : ℕ => x / b ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 B.two_le))
  obtain ⟨j, j₁, j₂⟩ := (((lim 2).eventually_le_const hδ).and ((lim 2).eventually_lt_const (u := 1 / (b : ℝ)) (by positivity))).exists
  obtain ⟨_, Q, -, -, hQ⟩ := B.exists_round c one bdd j
  have fine {ω ω'} (h : ω ∈ Ω₀) (h' : ω' ∈ Ω₀) (e : Q ω = Q ω') (i) : ‖c.u ω i - c.u ω' i‖ ≤ 2 / b ^ j := B.norm_le (by rw [← hQ ω h, e, hQ ω' h'])
  refine ⟨_, inferInstance, Q, fun ω h ω' h' e i => (fine h h' e i).trans j₁, ?_⟩
  have tame (g) : ∀ᶠ k : ℕ in atTop, Clears k.factorial (c.ρ g) ∧ (∀ i j, |c.ρ g i j| ≤ k) ∧ ∀ i, 1 + ∑ j, ‖(c.ρ g i j : F)‖ ≤ k := by
    simp only [eventually_and, eventually_all]
    exact ⟨eventually_clears _, fun _ _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop _, fun _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop _⟩
  obtain ⟨k, kb, hk⟩ := ((eventually_ge_atTop b).and ((eventually_all_finset S).2 fun g _ => (tame g).and (tame g⁻¹))).exists
  have dvd := Nat.dvd_factorial b₀ kb
  have s₀ := k.factorial_pos
  clear tame
  generalize k.factorial = s at *
  set d := (Fintype.card c.ι : ℝ)
  filter_upwards [eventually_ge_atTop (d * (log (4 * K) + 2 * log b)), eventually_ge_atTop (2 * (2 * d * logb 2 s + logb 2 b) + logb 2 8)] with C c₁ c₂ η hη
  let ε (N : ℕ) := (2 * d + 1) * (2 * d * k + 5) / 2 ^ N
  have t : Tendsto (fun N => 3 * √(ε N) + ε N * ((N ^ 4 : ℕ) * (2 * (d + 1) * logb 2 s))) atTop (𝓝 0) := by
    have (m : ℕ) : Tendsto (fun N => ε N * N ^ m) atTop (𝓝 0) := by
      convert (tendsto_pow_const_div_const_pow_of_one_lt m one_lt_two).const_mul ((2 * d + 1) * (2 * d * k + 5)) using 2 <;> simp only [ε, mul_zero]; ring
    simpa [mul_assoc] using ((this 0).sqrt.const_mul 3).add ((this 4).mul_const (2 * (d + 1) * logb 2 s))
  have t' := (lim 1).comp ((tendsto_pow_atTop (α := ℕ) four_ne_zero).const_mul_atTop' two_pos)
  filter_upwards [eventually_ge_atTop 2, t.eventually_le_const hη, t'.eventually_le_const one_pos, t'.eventually_le_const (half_pos hδ),
    t'.eventually_le_const (sub_pos.2 j₂)] with N two small e₁ e₂ e₃
  simp only [Function.comp] at e₁ e₂ e₃
  have N₁ (m) : (1 : ℝ) ≤ N ^ (m : ℕ) := one_le_pow₀ (by norm_cast; omega)
  obtain ⟨U, u, ne, card, hu⟩ := B.exists_round c one bdd (2 * N ^ 4)
  have err {ω} (h : ω ∈ Ω₀) (i) : ‖c.u ω i - u ω i‖ ≤ 1 / b ^ (2 * N ^ 4) := hu ω h i ▸ B.norm_sub ..
  obtain ⟨act, mul, moves⟩ := exists_act c.ρ (M := s ^ (2 * N ^ 4)) (fun g h => ⟨(hk g h).1.1, (hk g h).2.1⟩) (dvd_pow_self s (by positivity))
    (Nat.one_lt_pow (by positivity) (B.two_le.trans (Nat.le_of_dvd s₀ dvd)))
  have : NeZero s := ⟨s₀.ne'⟩
  have := ne.to_subtype
  refine ⟨{
    X := Box c.ι (s ^ (2 * N ^ 4)), U := c.ι → U, u
    act g := .prodCongr (.refl _) (act g)
    act_mul g p h q r := by rw [mul g p h q r]; rfl
    P u i := B.chain s (N ^ 4) (u ·) (i * N)
    mono u _ _ l := B.chain_mono _ (Nat.mul_le_mul_right N l)
    card := ?_, short u := ?_, move γ ω h h' m i l := ?_, reads ω₀ h₀ := ?_ }⟩
  · have l := log_le_log (by exact_mod_cast ne.card_pos) card
    rw [← mul_assoc, log_mul (by positivity) (by positivity), log_pow] at l
    grw [← c₁]
    rw [Nat.card_fun, Nat.cast_pow, log_pow, Nat.card_eq_finsetCard, Nat.card_eq_fintype_card, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    push_cast at l; linarith [le_mul_of_one_le_right (log_nonneg (x := 4 * K) (by linarith)) (N₁ 4)]
  · grw [zero_mul, B.chain_short s₀, ← c₂]
    push_cast; linarith [le_mul_of_one_le_right (logb_nonneg (x := 8) one_lt_two (by simp)) (N₁ 3)]
  · have key {g σ ω ω'} (h : ω ∈ Ω₀) (h' : ω' ∈ Ω₀) (m : Moves s (c.ρ g) σ) (e : ∀ i, c.u ω i = ∑ j, (c.ρ g i j : F) * c.u ω' j)
        (hk : (∀ i j, |c.ρ g i j| ≤ k) ∧ ∀ i, 1 + ∑ j, ‖(c.ρ g i j : F)‖ ≤ k) :
        extra ((B.chain s (N ^ 4) (u ω' ·) (i * N)).comap (Prod.map id σ)) (B.chain s (N ^ 4) (u ω ·) ((i + 1) * N)) ≤ η := by
      rw [add_one_mul]
      refine (B.chain_move m s₀ dvd (by omega) ?_ hk.1 (fun i => ?_) le_rfl).trans small
      · calc _ = (i + 1) * N := by ring
          _ ≤ N * N ^ 2 * N := Nat.mul_le_mul_right _ (l.trans_le (by gcongr))
          _ = _ := by ring
      grw [← hk.2 i]
      convert norm_sub_le_of_le (err h i) (norm_sum_le_of_le univ fun j _ => norm_mul_le_of_le (le_refl ‖(c.ρ g i j : F)‖) (err h' j)) using 1
      · congr 1; simp only [e, mul_sub, sum_sub_distrib]; ring
      · rw [← sum_mul]; ring
    refine ⟨key h h' (moves _ m).1 (coords_inv c γ ω) (hk _ m).2.2, le_of_eq_of_le ?_ (key h' h (moves _ m).2 (c.smul γ ω) (hk _ m).1.2)⟩
    rw [← extra_comap (uniform_equiv (Equiv.prodCongr (.refl _) (act (a γ ω))).symm), Var.comap_comap]
    simp only [Equiv.apply_symm_apply, Var.comap_id]; rfl
  obtain ⟨q, hq⟩ : b ^ N ^ 4 ∣ s ^ (2 * N ^ 4) := pow_dvd_pow_of_dvd_of_le dvd (by omega)
  obtain ⟨A, A', r⟩ := reads B (hq.trans (mul_comm ..)) (Nat.pos_of_mul_pos_left (hq ▸ pow_pos s₀ _)) (by exact_mod_cast N₁ 4) (c.u ω₀)
    fun i => by linarith [bdd ω₀ h₀ i]
  refine ⟨A, A', (N ^ 4 : ℕ) * logb 2 b, by grw [← large]; push_cast; linarith, fun ω h yes k => ?_⟩
  obtain ⟨D, r, l, l'⟩ := r (u ω ·) yes (fun i => by linarith [norm_le_norm_add_norm_sub (c.u ω i) (u ω i), err h i, bdd ω h i]) (by
    cases yes
    · exact k.imp fun i l => (inv_le_of_inv_le₀ (half_pos hδ) k₂).trans (by
        linarith [norm_sub_le_norm_sub_add_norm_sub (c.u ω i) (u ω i) (c.u ω₀ i), err h i])
    · intro i; linarith [norm_sub_le_norm_sub_add_norm_sub (u ω i).1 (c.u ω i) (c.u ω₀ i), norm_sub_rev (u ω i).1 (c.u ω i), err h i, fine h h₀ k i])
  have : p₀ * (N ^ 4 : ℕ) ≤ p * N ^ 4 := by push_cast; gcongr
  exact ⟨D, r, by rw [zero_mul, B.chain_zero]; exact ⟨l.trans this, l'.trans this⟩⟩

end RamanujanBound.Labels.Digits
