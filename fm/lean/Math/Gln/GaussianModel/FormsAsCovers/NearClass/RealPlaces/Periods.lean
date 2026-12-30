import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.DeepTube.Main

namespace FormsAsCovers.Near.Copy
open Grand Grand.Limit Grand.Entry Tests.Flat FormsAsCovers.Tube Set Metric Filter Topology Real Infinity Infinity.Deep Infinity.Patch
open Matrix hiding vec

variable {n k : ℕ} {P : Type} [Divisors P] {c : P → Chain n}

theorem exists_timed (s : Finset (Fin n → ℤ)) (ne : ∀ t ∈ s, t ≠ 0) : ∃ C ≥ (0 : ℝ), ∀ᶠ ε in 𝓝[>] 0, ∀ {c : Chain n} {g A B E}, (∀ w, Continuous (T c w)) → Sits c ε g A B E →
    ∃ y b τ θ, Fits c g y b τ θ ∧ |θ| * E ≤ C * c.z ^ 2 ∧ Matches s (C * c.z) A B y b E τ ∧
      ∀ b, InPatch c ε b → τ = E / 2 + c.z * log √b.q.trace := by
  obtain ⟨C₁, p₁, fits⟩ := exists_fits n
  obtain ⟨C₂, p₂, stay⟩ := exists_stay n
  obtain ⟨C₃, p₃, short⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((eventually_all_finset s).2 fun t _ => (eventually_ge_atTop (n * ‖int t‖)).and (eventually_ge_atTop (n * (n * (‖int t‖ * 2)))))).exists
  have co l : ∀ᶠ g : Label n in 𝓝 std, ∃ w > 0, w ≤ 8⁻¹ ∧ 0 < coef w g l :=
    let ⟨w, a, b, _, _, m, _, e⟩ := exists_coef l; mem_of_superset m fun g k => ⟨w, a, b, (e g k).1⟩
  refine ⟨4 * C₁ + 12 * C₂ + C₃ + 32, by positivity, ?_⟩
  filter_upwards [eventually_fine (n := n), eventually_near ((eventually_all_finset s).2 fun l _ => co l), eventually_deep (n := n) (2 * C₃ + 2 * C₂),
    eventually_small n (r := 5⁻¹)] with ε d co deep small c g A B E cT h
  have d := d h.dist_le
  have co := co h.dist_le
  have deep := deep h
  obtain ⟨z, -, st⟩ | @⟨b, h⟩ := h
  · obtain ⟨a, -, e⟩ := exists_spans st d
    have pos := st.duration_pos
    have ey {t} (ne : t ≠ 0) : when c g t = a - age (seen c g) t := by simp [when, ne, e]
    refine ⟨when c g, fun l => a + (duration (seen c g) + age (seen c g).mirror l), a + duration (seen c g) / 2, 0,
      ⟨fun {t} ne => by linarith [ey ne, st.age_nonneg t], fun l => by linarith [st.mirror.age_nonneg l], by simp [Tests.Flat.age_neg], fun hw l => ⟨_, cT _, ?_, by simp; exact fun _ => sub_self _⟩⟩,
      by simp [z], ⟨fun {t} m => ⟨by simpa [z] using st.age_nonneg t, by rw [ey (ne t m), z, mul_zero, abs_nonpos_iff]; ring⟩,
      fun {t} m => ⟨by simpa [z] using st.mirror.age_nonneg t, by rw [z]; simp; rw [sub_eq_zero]; congr 1; ring⟩⟩,
      fun _ h => absurd z h.1.z_pos.ne'⟩
    obtain ⟨a', E, e'⟩ := exists_expands st hw l d
    have : NeZero n := ⟨c.dim_ne_zero⟩
    rwa [show a = a' by linarith [e 1 one_ne_zero, (e' 1 one_ne_zero).1]]
  have z := h.1.z_pos
  have ρ := rho_pos h.1
  have p := sqrt_pos.2 (trace_pos h.1)
  have p' := pos_of_mul_pos_right ρ p.le
  replace deep : 2 * C₃ + 2 * C₂ < -log (rho b) := lt_of_mul_lt_mul_left (by linarith) z.le
  have one : rho b ≤ 1 := (log_nonpos_iff ρ.le).1 (by linarith)
  have ent {x : ℝ} (p : 0 < x) : x * -log x ≤ 1 := by grw [← log_inv, log_le_self (by positivity), mul_inv_le_one]
  obtain ⟨τ, e, e'⟩ := exists_middle h.1
  have eb : Entry.blur c τ = exp (τ / c.z) ^ 2 • b.q' := by rw [blur_of_blurred h.1, ← exp_nat_mul]; rfl
  have sq (x y : ℝ) : √(exp x ^ 2 * y) = exp x * √y := by rw [sqrt_mul (sq_nonneg _), sqrt_sq (exp_pos _).le]
  have tr : √(formAt τ c b).trace = √(rho b) := by rw [formAt, trace_smul, smul_eq_mul, sq, e]; field_simp
  have tr' : √(Entry.blur c τ).trace = √(rho b) := by rw [eb, trace_smul, smul_eq_mul, sq, e']; field_simp
  have lg {x y : ℝ} (a : 0 < x) (b' : 0 < y) : -log (√(rho b) / y * √x) = -log (rho b) / 2 + -log (√x / y) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, log_mul (by positivity) (by positivity), log_sqrt ρ.le]; ring
  have low {x : ℝ} (l : x ≤ C₃) : -((4 * C₁ + 12 * C₂ + C₃ + 32) * c.z) ≤ c.z * -x := by nlinarith
  refine ⟨_, _, τ, _, fits (r := √√(rho b)) h.1 d cT (tr.trans_le (sqrt_le_sqrt (le_sqrt_of_sq_le (pow_le_of_le_one ρ.le one two_ne_zero)))) (congrArg _ tr').le, ?_,
    ⟨fun {t} m => ?_, fun {l} m => ?_⟩, fun b' h' => by
      have := congrArg log e
      rw [log_exp, log_div (by positivity) p.ne', log_sqrt ρ.le, neg_eq_iff_eq_neg, div_eq_iff z.ne'] at this
      simp only [h.unique h' small]; linarith⟩
  · have := ent (x := √√(rho b)) (by positivity)
    rw [log_sqrt (by positivity), log_sqrt ρ.le] at this
    rw [abs_of_nonneg (by positivity)]
    linarith [mul_le_mul_of_nonneg_left this (mul_nonneg p₁ (sq_nonneg c.z)), show 0 ≤ (12 * C₂ + C₃ + 32) * c.z ^ 2 by positivity]
  · have le : log (√(b.quad (int t)) / _) ≤ _ := (log_quad_le b.q_nonneg (int t)).trans (short t m).1
    have pos := quad_pos h.1 (ne t m)
    have := (ageOf_near (formAt_nonneg (τ := τ) (c := c) (b := b)) (t := t) (by rw [quad_formAt]; positivity)).2
    rw [quad_formAt, sq, e, lg pos p, max_eq_left (by linarith), abs_le] at this
    simp only [entryOf, ne t m, ite_false]
    exact ⟨low le, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩
  have le : log (√(dualQuad b (int l)) / √b.q'.trace) ≤ C₃ := (log_quad_le b.q'_nonneg _).trans (by grw [norm_vecMul_le d (comb_inv d), (short l m).2])
  obtain ⟨w, hw, narrow, co⟩ := co l m
  have pos := blur_pos h.1 ⟨hw, narrow, d⟩ (ne l m) co τ
  obtain ⟨k, k'⟩ := stay d (comb_inv d) (formAt_nonneg (τ := τ) (c := c) (b := b)) (blur_nonneg c τ)
  rw [tr, tr', mul_self_sqrt ρ.le] at k k'
  have k' := k' one l pos
  have eq : (int l ᵥ* b.g⁻¹) ⬝ᵥ Entry.blur c τ *ᵥ (int l ᵥ* b.g⁻¹) = exp (τ / c.z) ^ 2 * dualQuad b (int l) := by rw [eb, smul_mulVec, dotProduct_smul]; rfl
  rw [eq, sq, e', lg (pos_of_mul_pos_right (eq ▸ pos) (sq_nonneg _)) p', max_eq_left (by linarith)] at k'
  refine ⟨low le, ?_⟩
  rw [exitOf, add_sub_cancel_left, mul_left_comm, mul_div_assoc, ← mul_add, ← mul_min_of_nonneg _ _ z.le, ← mul_min_of_nonneg _ _ z.le, ← mul_sub, abs_mul,
    abs_of_pos z, mul_comm]
  gcongr
  have nn : 0 ≤ -log (rho b) / 2 + -log (√(dualQuad b (int l)) / √b.q'.trace) := by linarith
  generalize -log (rho b) / 2 + -log (√(dualQuad b (int l)) / √b.q'.trace) = x at k' nn ⊢
  generalize frequencyWeight₂ _ _ _ _ = Z at k k'
  generalize stayOf _ _ _ _ = y at k' ⊢
  have small : |Z - 1| * -log (rho b) ≤ C₂ := by nlinarith [ent ρ]
  generalize -log (rho b) = L at deep small ⊢
  have half : |Z - 1| ≤ 2⁻¹ := le_of_mul_le_mul_right (a := L) (by linarith) (by linarith)
  have : |min (Z * x) (4 * L) - min x (4 * L)| ≤ 8 * C₂ := by
    obtain l | l := le_total x (8 * L)
    · grw [abs_min_sub_min_le_max, sub_self, abs_zero, max_eq_left (abs_nonneg _), ← sub_one_mul, abs_mul, abs_of_nonneg nn, l]; linarith
    · rw [min_eq_right (by nlinarith [abs_le.1 half]), min_eq_right (by linarith)]; simpa
  grw [abs_sub_le _ (min (Z * x) (4 * L)), this, abs_min_sub_min_le_max, sub_self, abs_zero, max_eq_left (abs_nonneg _), abs_sub_comm, k']
  linarith

theorem exists_sized (U : IsUnits c) {t l : Fin k → Fin n → ℤ} (ht : ∀ i, t i ≠ 0) (hl : ∀ i, l i ≠ 0) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ (Z : Set P) (g : P → Label n) (A B : P → _) (E : P → ℝ), (∀ p ∈ Z, Sits (c p) ε (g p) (A p) (B p) (E p)) →
      ∃ θ Y X C, Coords Z (fun p => (c p).z) E θ g (fun i p => A p (t i)) (fun i p => B p (l i)) Y X C ∧
        ∀ p ∈ Z, ∀ b, InPatch (c p) ε b → ∀ i, |(c p).z * log √b.q.trace - Y i p - A p (t i)| ≤ C * (c p).z := by
  obtain ⟨s, ne, short, mt, ml⟩ : ∃ s : Finset (Fin n → ℤ), (∀ t ∈ s, t ≠ 0) ∧ (∀ t ∈ Finset.Icc (-1) 1, t ≠ 0 → t ∈ s) ∧ (∀ i, t i ∈ s) ∧ ∀ i, l i ∈ s :=
    ⟨(.Icc (-1) 1 ∪ .image t .univ ∪ .image l .univ : Finset _).erase 0, fun _ => Finset.ne_of_mem_erase, by simp +contextual, by simpa, by simpa⟩
  obtain ⟨C, c₀, H⟩ := exists_timed s ne
  filter_upwards [H, eventually_deep (n := n) (8 * C + 1), convex_weight U, eventually_all.2 fun i => flat_entry U (t i), eventually_all.2 fun i => between_exit U (hl i)]
    with ε H deep weight entry exit Z g A B E sits
  choose! y b τ θ fits small M mid using fun p m => H (fun w => (U.fam_T w Z).1.continuous m) (sits p m)
  let D : Tubes c ε := ⟨Z, g, y, b, τ, θ, fun m => (sits _ m).dist_le, fits _⟩
  have z₀ p := (c p).z_nonneg
  have deep p m : 8 * (C * (c p).z) + (c p).z < E p ∧ 0 ≤ C * (c p).z ∧ 0 ≤ (c p).z := ⟨by linarith [deep (sits p m)], mul_nonneg c₀ (z₀ p), z₀ p⟩
  have age p (m : p ∈ Z) t (k : t ∈ Finset.Icc (-1) 1) (z : t ≠ 0) : E p ≤ 4 * (τ p - y p t) := by
    obtain ⟨a, b⟩ := (M p m).left (short t k z)
    linarith [abs_le.1 b, deep p m]
  have tiny p (m : p ∈ Z) : |θ p| ≤ C * (c p).z := le_of_mul_le_mul_right (a := E p) (by nlinarith [small p m, deep p m]) (by linarith [deep p m])
  choose Y cY C₁ p₁ eY using fun i => (entry i D).1
  choose X cX C₂ eX using fun i => exit i D Z subset_rfl (-1) (.inr rfl) (fun p => τ p + min (b p (l i) - τ p) (4 * E p)) 16 (by simp) fun p m =>
    ⟨by dsimp only [D]; linarith [min_le_left (b p (l i) - τ p) (4 * E p)], fun t k z => by
      dsimp only [D]
      grw [add_sub_cancel_left, abs_of_nonneg (le_min (sub_nonneg.2 ((fits p m).late _)) (by linarith [deep p m])), min_le_right, age p m t k z]; linarith⟩
  dsimp only [D] at eY eX
  obtain ⟨K, k₀, big⟩ := ((eventually_ge_atTop (0 : ℝ)).and (eventually_all.2 fun i => (eventually_ge_atTop (C₁ i)).and (eventually_ge_atTop (C₂ i)))).exists
  refine ⟨θ, Y, X, (1 + K) * C, ⟨fun i => ⟨cY i, cX i⟩, ⟨_, isCompact_closedBall std ε, fun p m => (sits p m).dist_le⟩,
    fun i => (entry i D).2.near (C₁ i) fun p m => by rw [neg_sub_neg]; exact eY i p m, fun i => ?_,
    fun {p} m => ⟨by linarith [deep p m], (small p m).trans (by gcongr; nlinarith)⟩, fun {p} m => ⟨τ p, fun i => ?_⟩, fun {S H u w} sub a b le L one => ?_⟩, fun p m b h i => by
      have y := eY i p m
      grw [(big i).1, tiny p m] at y
      have := abs_le.1 ((M p m).left (mt i)).2
      exact abs_le.2 ⟨by linarith [abs_le.1 y, mid p m b h], by linarith [abs_le.1 y, mid p m b h]⟩⟩
  · have lt p (m : p ∈ {p ∈ Z | B p (l i) ≤ 2 * E p}) : b p (l i) - τ p ≤ 4 * E p := by
      by_contra! k
      have := (abs_le.1 ((M p m.1).right (ml i)).2).2
      rw [min_eq_right k.le] at this
      linarith [deep p m.1, m.2, min_le_left (E p / 2 + B p (l i)) (4 * E p)]
    refine (exit i D {p ∈ Z | B p (l i) ≤ 2 * E p} (fun _ m => m.1) 1 (.inl rfl) (b · (l i)) 16 (by simp) fun p m => ⟨le_rfl, fun t k z => ?_⟩).convexTo.near (C₂ i)
      fun p m => ?_ <;> dsimp only [D]
    · grw [abs_of_nonneg (sub_nonneg.2 ((fits p m.1).late _)), lt p m, age p m.1 t k z]; linarith
    · have := eX i p m.1
      rw [min_eq_left (lt p m)] at this
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨a, a'⟩ := (M p m).left (mt i)
    obtain ⟨e, e'⟩ := (M p m).right (ml i)
    have y := eY i p m
    obtain ⟨x, x'⟩ := eX i p m
    grw [(big i).1, tiny p m] at y
    grw [(big i).2, tiny p m] at x x'
    have nn := mul_nonneg k₀ (deep p m).2.1
    refine ⟨by linarith, by linarith, abs_le.2 ⟨by linarith [abs_le.1 a', abs_le.1 y], by linarith [abs_le.1 a', abs_le.1 y]⟩, ?_⟩
    have : |min (-X i p - τ p) (4 * E p) - min (b p (l i) - τ p) (4 * E p)| ≤ K * (C * (c p).z) := by
      generalize K * (C * (c p).z) = r at x x' nn
      clear * - x x' nn
      grind
    grw [abs_sub_le, this, e']; linarith
  obtain ⟨K, L⟩ := (L.locallyLipschitzOn (s := closedBall std ε)).exists_lipschitzOnWith_of_compact (isCompact_closedBall ..)
  simpa using weight D S sub H u w K (.of a) (.of b) L 1 one_pos (fun h _ => one h) 4 (by simp) fun p m i =>
    (le p m).trans (age p (sub m) _ (by simp [Pi.le_def, Pi.single_apply, apply_ite (-1 ≤ ·), apply_ite (· ≤ (1 : ℤ))]) (by simp))

variable (c) in
structure IsPeriods (Y : Tests.Space P) (t l : Fin k → Fin n → ℤ) (e : P → ℝ) (g : P → Label n) (ξ η : P → ℝ) : Prop where
  left (i) : Y.FlatOn {p | 0 < e p ∧ (c p).z = 0} fun p => ξ p - age (seen (c p) (g p)) (t i)
  right (i) : Y.FlatOn {p | (0 < e p ∧ (c p).z = 0) ∧ age (seen (c p) (g p)).mirror (l i) ≤ 2 * duration (seen (c p) (g p))}
    fun p => η p - age (seen (c p) (g p)).mirror (l i)

theorem eventually_periods [NeZero k] {K : Complexify n k} {t l} (U : IsUnits c) (pair : IsPair K t l) {S : Tests.Space P} (hS : ∀ u, u ∈ S.Convex ↔ IsConvex u) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ κ > 0, ∀ W, ∀ D ∈ S.Div, ∀ e ∈ S.Div, ∀ m ∈ S.Div,
      0 ≤ D → 0 ≤ e → 0 ≤ m → D ≤ W ⊔ 0 → Tests.Below (e ⊓ m) (W ⊔ 0) → (∀ q, 0 < e q → OnTube K t l (c q) ε κ (max (e q) (W q)) (W q) (0 < m q)) →
      ∃ (g : P → Label n) (ξ η : P → ℝ) (a b : Fin k → P → ℝ) (C : ℝ), IsTube S (fun q => (c q).z) W D e m g ξ η a b ∧ IsPeriods c S t l e g ξ η ∧
        (∀ q, 0 < e q → ∃ A B E, Sits (c q) ε (g q) A B E ∧ (C * (c q).z < W q → |ξ q + η q + E| ≤ 2 * C * (c q).z)) ∧
        ∀ q b x, InPatch (c q) ε b → Represents K b.toBallForms x → |ξ q - (c q).z * log √b.q.trace| ≤ C * (c q).z := by
  obtain ⟨C₀, least⟩ := pair.exists_least
  obtain ⟨M, m₁, m₂⟩ := exists_ge_ge C₀ (log (2 * k))
  filter_upwards [exists_sized U (fun i => (pair.ne_zero i).1) fun i => (pair.ne_zero i).2, pair.eventually_twice, eventually_fine (n := n)]
    with ε coords twice fine κ hκ W D dD e de m dm D₀ e₀ m₀ le below on
  have key : ∀ q ∈ {q | 0 < e q ∨ ∃ b x, InPatch (c q) ε b ∧ Represents K b.toBallForms x}, ∃ g A B E, Sits (c q) ε g A B E ∧
      ((∃ i, A (t i) ≤ M * (c q).z) ∧ ∃ i, B (l i) ≤ M * (c q).z) ∧ (0 < e q →
      max (e q) (W q) ≤ E ∧ ∀ L j, 0 < m q → max (L + log 2) 1 / κ * (c q).z < W q → A (t j) + B (l j) < W q + L * (c q).z →
        ∃ i ≠ j, A (t i) + B (l i) ≤ A (t j) + B (l j) + M * (c q).z) := by
    intro q mem
    by_cases pos : 0 < e q
    swap
    · obtain ⟨_, _, h, r⟩ := mem.resolve_left pos
      have z := h.1.z_pos
      obtain ⟨a, b⟩ := least h.1 r (fine (dist_labelOf h))
      exact ⟨_, _, _, _, .blurred h, ⟨a.imp fun _ e => by nlinarith, b.imp fun _ e => by nlinarith⟩, (absurd · pos)⟩
    obtain ⟨z, d, st, l, a, b, tw⟩ | ⟨h, r, l, y⟩ := on q pos
    · exact ⟨_, _, _, _, .sharp z d st, ⟨a.imp fun _ e => by simp [e, z], b.imp fun _ e => by simp [e, z]⟩, fun _ => ⟨l, fun L j p _ => by simpa [z] using tw p j⟩⟩
    have z := h.1.z_pos
    obtain ⟨a, b⟩ := least h.1 r (fine (dist_labelOf h))
    refine ⟨_, _, _, _, .blurred h, ⟨a.imp fun _ e => by nlinarith, b.imp fun _ e => by nlinarith⟩, fun _ => ⟨l, fun L j p deep lt => ?_⟩⟩
    refine (twice h r _ (fun _ => rfl) j ?_).imp fun i ⟨ne, e⟩ => ⟨ne, by nlinarith⟩
    have := Patch.rho_pos h.1
    grw [y p (lt_of_le_of_lt (by grw [← le_max_right, one_div]) deep), mul_left_comm, ← exp_log two_pos, ← exp_add]
    gcongr
    rw [← lt_div_iff₀ z, div_lt_iff₀ hκ, max_lt_iff] at deep
    rw [← mul_add, ← lt_div_iff₀' z, add_div, mul_div_cancel_right₀ _ z.ne'] at lt
    linarith
  choose! g A B E sits basis spec using key
  obtain ⟨θ, Y, X, C, h, size⟩ := coords _ g A B E sits
  have finite {p} (x : 0 < e p ∧ (c p).z = 0) : θ p = 0 ∧ A p = age (seen (c p) (g p)) ∧ B p = age (seen (c p) (g p)).mirror ∧ E p = duration (seen (c p) (g p)) := by
    obtain ⟨pos, le⟩ := h.small (.inl x.1)
    refine ⟨abs_nonpos_iff.1 (nonpos_of_mul_nonpos_left (by simpa [x.2] using le) pos), ?_⟩
    have s := sits p (.inl x.1)
    generalize g p = g, A p = A, B p = B, E p = E at s
    obtain _ | k := s
    exacts [⟨rfl, rfl, rfl⟩, absurd x.2 k.1.z_pos.ne']
  have same {p} (x : 0 < e p ∧ (c p).z = 0) i : Deep.top Y p - A p (t i) = Y i p ∧ (B p (l i) ≤ 2 * E p → Deep.top X p - B p (l i) = X i p) := by
    obtain ⟨a, -, b⟩ := (h.compare basis (p := p) (.inl x.1) (by simpa [x.2] using (h.small (.inl x.1)).1)).2 i
    simp only [x.2, mul_zero, abs_nonpos_iff] at a b
    exact ⟨by linarith, fun l => by linarith [b l]⟩
  have flat {Z T : Set P} {u v : P → ℝ} (cv : IsConvex v) (h : ConvexTo Z θ (-v ·)) (e : ∀ p ∈ T, p ∈ Z ∧ θ p = 0 ∧ u p = v p) : S.FlatOn T u :=
    let ⟨w, cw, _, _, l⟩ := h
    ⟨⟨v, (hS _).2 cv, fun p m => (e p m).2.2⟩, w, (hS _).2 cw, fun p m => (eq_neg_of_add_eq_zero_left (by simpa [e p m] using l p (e p m).1)).symm⟩
  refine ⟨g, Deep.top Y, Deep.top X, _, _, M + 3 * C, h.isTube (φ := id) basis (fun p => (c p).z_nonneg) (by simp [hS]) dD de dm D₀ e₀ m₀ le below
    (fun q p => ⟨.inl p, max_le_iff.1 (spec _ (.inl p) p).1⟩) _ fun q j p => (spec _ (.inl p) p).2 _ j,
    ⟨fun i => flat (h.convex i).1 (h.left i) fun p x => ⟨.inl x.1, (finite x).1, (finite x).2.1 ▸ (same x i).1⟩,
      fun i => flat (h.convex i).2 (h.right i) fun p ⟨x, l⟩ => ?_⟩,
    fun q p => ⟨_, _, _, sits _ (.inl p), fun deep => (h.compare basis (p := q) (.inl p) (deep.trans_le (max_le_iff.1 (spec _ (.inl p) p).1).2)).1.trans_eq (by ring)⟩,
    fun q b x patch r => ?_⟩
  · obtain ⟨z, -, a, b⟩ := finite x
    rw [← a, ← b] at l
    exact ⟨⟨.inl x.1, l⟩, z, a ▸ (same x i).2 l⟩
  obtain ⟨⟨i, low⟩, -⟩ := basis q (.inr ⟨b, x, patch, r⟩)
  obtain ⟨up, j, eq⟩ := top_spec Y q
  obtain ⟨_, near⟩ := h.near (p := q) (.inr ⟨b, x, patch, r⟩)
  replace size i := abs_le.1 (size q (.inr ⟨b, x, patch, r⟩) b patch i)
  exact abs_le.2 ⟨by linarith [size i, up i], by linarith [size j, (near j).1, (near i).1]⟩

omit [Divisors P] in
theorem isTube_congr {Y : Tests.Space P} {z W D e m ξ η ξ' η'} {g g' : P → Label n} {a b : Fin k → _} {C} (h : IsTube Y z W D e m g ξ η a b) (dξ : ξ' ∈ Y.Div)
    (dη : η' ∈ Y.Div) (x : Near.Within z W {p | 0 < e p} C (ξ - ξ')) (y : Near.Within z W {p | 0 < e p} C (η - η')) (eq : ∀ p, 0 < e p → g' p = g p) :
    IsTube Y z W D e m g' ξ' η' a b := by
  have frame {ξ ξ'} {a : Fin k → _} (h : IsNearFrame Y z W (e ⊓ m) ξ a) (d : ξ' ∈ Y.Div) (x : Near.Within z W {p | 0 < e p} C (ξ - ξ')) : IsNearFrame Y z W (e ⊓ m) ξ' a :=
    ⟨d, h.2, h.3, h.4, fun i => let ⟨v, c, y, f⟩ := h.flat i; ⟨v, C + c, (Eventually.and x y).mono fun _ ⟨x, y⟩ p m l => by
      grw [add_mul, ← x p (lt_min_iff.1 m.1).1 l, ← y p m l, ← abs_add_le]; apply le_of_eq; dsimp; congr 1; ring, f⟩⟩
  have weighs {u} (h : NearWeighs Y z W e g u) : NearWeighs Y z W e g' u := h.imp fun _ => .imp_right fun h w l => (h w l).imp fun _ => .imp_right fun h ε p =>
    Eventually.mono (h ε p) fun _ h p m l => by simpa [Tests.weigh, eq p m] using h p m l
  exact ⟨h.1, h.2, h.3, ⟨h.edge.1, h.edge.2, h.edge.3, frame h.edge.left dξ x, frame h.edge.right dη y, h.edge.twice⟩,
    h.compact.imp fun _ => .imp_right fun h p m => eq p m ▸ h p m, weighs h.weighs, weighs h.weighs_inf⟩

end FormsAsCovers.Near.Copy
