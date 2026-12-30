import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Ranks.SeedPolynomials
import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Ranks.SecondPrimeGrading

noncomputable section

open Filter Finset Real FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale
open scoped Polynomial BigOperators

namespace FontaineMazurTheory.DeRham.Algebraic

theorem eventually_forall_of_choices {X : ℕ → Type*} [∀ i, Nonempty (X i)] {P : ∀ i, X i → Prop}
    (h : ∀ x : ∀ i, X i, ∀ᶠ i in atTop, P i (x i)) : ∀ᶠ i in atTop, ∀ x, P i x :=
  (h fun i => Classical.epsilon (¬P i ·)).mono fun i hi x => by_contra fun hx => Classical.epsilon_spec (p := (¬P i ·)) ⟨x, hx⟩ hi

namespace Seeds

structure Link (D β : ℕ) where
  N : ℕ+
  y : ℤ
  g : ℤ[X]
  (I I' : Ideal ℤ[X])
  le : N.val ≤ 2 ^ β
  anti : I' ≤ I
  mem : g ∈ I
  box : g ∈ polyBox D (8 * β)
  dvd : ∀ f, g * f ∈ I' → (N.val : ℤ) ∣ f.eval y

variable {R : Rep} {k : ℕ} {s : Setting R} (c : ∀ i, Seeds R k (s.C i) (s.n i) (s.Λ i)) {D D' : ∀ i, Digits R.ℓ (s.n i)} {Y : ℕ → ℝ}

variable (D Y) in
def IsBig (i p l : ℕ) (y : ℤ) : Prop := ∀ [Fact l.Prime], ((c i).m * (c i).β / 8 : ℝ) ≤
  𝔼 v : (s.M i).Place p, rank c D Y i ((s.M i).atDepth v 1) (evalAt _ _ (l ^ Nat.log l (2 ^ (c i).β)) y)

theorem eventually_chain (h : s.AreDigits D fun i => (c i).Ψ) (ge : ∀ i, s.X₁ i ≤ Y i) (hY : ∀ i, Y i ≤ (c i).Q) {r : ℕ}
    (near : ∀ i, (c i).Q ≤ s.X₁ i ^ r * Y i) : ∀ᶠ i in atTop,
    ∀ p ∈ window 1 (c i).Q, ∀ (t : ℕ) (I : ℕ → Ideal ℤ[X]), t ≤ (c i).D → Antitone I → (c i).F p ≤ I t →
    (∀ a < t, ∃ g ∈ I a, g ∈ polyBox (c i).D (8 * (c i).β) ∧ ∃ l y, l.Prime ∧ l ≤ s.n i ^ k ∧ IsBig c D Y i p l y ∧
      ∀ f, g * f ∈ I (a + 1) → (l : ℤ) ^ Nat.log l (2 ^ (c i).β) ∣ f.eval y) → t ≤ s.C i * (c i).J / ((c i).m * (c i).β) := by
  obtain ⟨D', h'⟩ := s.exists_areFlat fun i => (c i).stable'
  have (i : ℕ) : Nonempty (window 1 (c i).Q) := by
    refine (nonempty_iff_ne_empty.2 fun e => ?_).to_subtype
    have := ((s.finest i).abs_weight_sub_le (c i).X₁_le).trans (inv_anti₀ four_pos (s.four_le_n i))
    norm_num [e, weight] at this
  have (i : ℕ) : Nonempty (Link (c i).D (c i).β) := ⟨1, 0, 1, ⊤, ⊤, Nat.one_le_two_pow, le_rfl, trivial, (c i).one_mem, by simp⟩
  simp only [Subtype.forall' (p := (· ∈ window _ _))]
  refine eventually_forall_of_choices fun p => ?_
  let T i := {I : Ideal ℤ[X] × Ideal ℤ[X] // I.2 ≤ I.1 ∧ (c i).F (p i) ≤ I.2}
  have (i : ℕ) : Nonempty (T i) := ⟨(⊤, ⊤), le_top, le_top⟩
  let H i (v : (s.M i).Place (p i)) := inside c D' Y i ((s.M i).atDepth v 1)
  have link : ∀ᶠ i in atTop, ∀ v (L : Link (c i).D (c i).β),
      rank c D Y i ((s.M i).atDepth v 1) (evalAt _ _ L.N L.y) - (H i v L.I - H i v L.I') ≤ s.n i / s.Λ i ^ 2 :=
    eventually_forall_of_choices fun v => eventually_forall_of_choices fun L =>
      small_link c (fun i => (s.M i).atDepth (v i) 1) h h'.toAreDigits ge (fun i => (L i).le) (fun i => (L i).anti)
        (fun i => (L i).mem) (fun i => (L i).box) (fun i => (L i).dvd) 2
  have whole : ∀ᶠ i in atTop, ∀ v (I : T i), H i v I.1.1 - H i v I.1.2 -
      ((r + 2 : ℕ) * (loss R * (c i).J) + (s.gap D' i 1 v + R.copies * (4 * (c i).J))) ≤ s.n i / s.Λ i :=
    eventually_forall_of_choices fun v => eventually_forall_of_choices fun I =>
      s.eventually_le (small_inside c h' ge hY near (fun i => (p i).2) v (fun i => (I i).2.1) fun i => (I i).2.2)
  filter_upwards [link, whole, s.eventually_le (s.small_gap D' (fun _ => 1) fun i => s.good_of_mem (c i).X₁_le (p i).2),
    s.eventually_le_C (8 * ((r + 2 : ℕ) * loss R + 4 * R.copies + 3))] with i link whole gap large t I ht anti le chain
  have step a (ha : a ∈ range t) : (c i).m * (c i).β / 8 - s.n i / s.Λ i ^ 2 ≤ 𝔼 v, H i v (I a) - 𝔼 v, H i v (I (a + 1)) := by
    obtain ⟨g, mem, box, l, y, prime, -, big, dvd⟩ := chain a (mem_range.1 ha)
    have := Fact.mk prime
    have link v : rank c D Y i ((s.M i).atDepth v 1) (evalAt _ _ (l ^ Nat.log l (2 ^ (c i).β)) y) -
        (H i v (I a) - H i v (I (a + 1))) ≤ _ :=
      link v ⟨⟨_, pow_pos prime.pos _⟩, y, g, _, _, Nat.pow_log_le_self _ (by simp), anti a.le_succ, mem, box, by simpa using dvd⟩
    have mean := expect_le univ_nonempty fun v _ => link v
    simp only [expect_sub_distrib] at mean
    linarith [@big this]
  have sum := sum_le_sum step
  rw [sum_range_sub', sum_const, card_range, nsmul_eq_mul] at sum
  have mean := expect_le univ_nonempty fun v _ => whole v ⟨(I 0, I t), anti t.zero_le, le⟩
  simp only [expect_sub_distrib, expect_add_distrib, Fintype.expect_const] at mean
  have := s.Λ_pos i
  have errors : t * (s.n i / s.Λ i ^ 2) ≤ s.n i / s.Λ i := by grw [ht, (c i).D_le]; field_simp; rfl
  rw [le_div_iff₀ (c i).unit_pos]
  linarith [mul_le_mul_of_nonneg_right large (c i).J_pos.le, (c i).stable.div_le]

theorem eventually_le_rank (h : s.AreFlat D (fun i => (c i).Ψ) fun i => loss R * (c i).J) (ge : ∀ i, s.X₁ i ≤ Y i)
    (hY : ∀ i, Y i ≤ (c i).Q) (l : ℕ → ℕ) [prime : ∀ i, Fact (l i).Prime] : ∀ᶠ i in atTop, l i ≤ s.n i ^ k →
      ((c i).m * (c i).β / 4 : ℝ) ≤ rank c D Y i (s.M i).innerPairing (N := l i ^ Nat.log (l i) (2 ^ (c i).β)) id / (c i).D := by
  filter_upwards [s.eventually_le (small_corank c (fun i => (s.M i).innerPairing) h ge hY fun i => Nat.pow_log_le_self (l i) (by simp)),
    s.eventually_le_C (12 * (3 * loss R + 1))] with i small large le
  have one := (prime i).1.one_lt
  have pos := Nat.log_pos one (le.trans (c i).pow_le)
  have size := log_natCast_mono ((Nat.lt_pow_succ_log_self one (2 ^ (c i).β)).le.trans
    (Nat.pow_le_pow_right one.le (show _ ≤ 2 * Nat.log (l i) (2 ^ (c i).β) by omega)))
  simp only [Nat.card_fun, Nat.card_zmod, Nat.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at small size
  have := (c i).J_pos
  have := loss_nonneg R
  have hQ := (c i).one_le_log
  grw [(Nat.ceil_lt_add_one (zero_le_one.trans hQ)).le] at small
  grw [← show 2 / 3 ≤ log 2 by linarith [log_two_gt_d9]] at size
  rw [le_div_iff₀ (mod_cast (c i).D_pos)]
  linear_combination small + (c i).stable.div_le + (2 * loss R + 1) * (c i).J * hQ + (c i).J * log (c i).Q / 12 * large +
    (c i).J_le / 12 + (c i).m * (c i).D / 2 * size

theorem eventually_residues (h : s.AreFlat D (fun i => (c i).Ψ) fun i => loss R * (c i).J) (ge : ∀ i, s.X₁ i ≤ Y i)
    (hY : ∀ i, Y i ≤ (c i).Q) (low : ∀ i, Y i * s.n i ^ (k + 7) ≤ (c i).Q) (l : ℕ → ℕ) [∀ i, Fact (l i).Prime] :
    ∀ᶠ i in atTop, l i ≤ s.n i ^ k → ∀ t : Finset (ZMod (l i)), (∀ r ∈ t, (c i).Q / s.n i ^ k ≤
      {p | p ∈ window 1 (c i).Q ∧ ∃ y : ℤ, (y : ZMod (l i)) = r ∧ ¬IsBig c D Y i p (l i) y}.ncard) → #t < (c i).D := by
  classical
  let B i r := {p ∈ window 1 (c i).Q | ∃ y : ℤ, (y : ZMod (l i)) = r ∧ ¬IsBig c D Y i p (l i) y}
  choose! y residue notBig using fun i r p (h : p ∈ B i r) => (mem_filter.1 h).2
  let J := {i // R.copies * R.dim * log R.ℓ ≤ s.n i ∧ ∃ t : Finset (ZMod (l i)), #t = (c i).D ∧ ∀ r ∈ t, (c i).Q / s.n i ^ k ≤ #(B i r)}
  choose t card many using fun j : J => j.2.2
  have le i := Nat.pow_log_le_self (l i) (x := 2 ^ (c i).β) (by simp)
  have one i := (s.one_le_X₁ i).trans (ge i)
  have := (moderate c le).comap fun j : J => j.1
  have := (inferInstance : s.scale.Moderate fun i => R.Sample (s.n i)).comap fun j : J => j.1
  obtain ⟨r, p, mem, g, small, large⟩ := exists_large_rank (s.scale.comap fun j : J => j.1) (fun j => (s.M j).toModel)
    (l := fun j => l j) (w := fun j => ⌈Y j * s.n j ^ 5⌉₊) (s := fun j => B j) (y := fun j => y j)
    ((h.isCrudeSubgroup_lower ge).pull (fun j : J => j.1) (·.comap _))
    (((isAlmostHom fun i => (c i).embed).comp (isAlmostHom_lift c le)).comap fun j : J => j.1)
    (fun j => by have := one j; have := s.one_le_n j; positivity)
    (fun j => by
      have := one j
      have four := s.four_le_n j
      refine (s.M j).height_mono ((s.M j).height_eta_le_four_mul _ (R.norm_noiseMark_le _ _) one_pos (by positivity)) ?_
      simp only [comap_size, Setting.scale_size]
      have : R.unit (s.n j) ^ 2 ≤ s.n j ^ 2 := by rw [R.unit_sq]; linear_combination (s.n j : ℝ) * j.2.1
      grw [le_div_iff₀ (by positivity), ← Nat.le_ceil, this, four, show (s.n j : ℝ) + 1 ≤ s.n j ^ 2 by nlinarith]
      linarith)
    (fun j => (c j).D_pos) card
    (fun j r hr => by
      have := one j
      have four := s.four_le_n j
      have big := one_le_mul_of_one_le_of_one_le this (one_le_pow₀ (n := 5) (s.one_le_n j))
      rw [← Nat.cast_le (α := ℝ), Nat.cast_mul]
      grw [← many j r hr, ← low, (c j).D_le, s.Λ_le, le_div_iff₀ (by positivity),
        show ⌈Y j * s.n j ^ 5⌉₊ ≤ s.n j * (Y j * s.n j ^ 5) by nlinarith [Nat.ceil_lt_add_one (zero_le_one.trans big)]]
      apply le_of_eq; ring)
    fun j r _ p hp => ⟨(mem_window.1 (mem_filter.1 hp).1).1, residue j r p hp⟩
  filter_upwards [s.eventually_le (small.const_mul 8), eventually_le_rank c h ge hY l, s.eventually_le_C (R.copies * R.dim * log R.ℓ)]
    with i small generic far hl t' heavy
  by_contra! many
  obtain ⟨t'', sub, eq⟩ := exists_subset_card_eq many
  let j : J := ⟨i, by linarith [s.large i, s.Λ_le i], t'', eq, fun r hr => by
    rw [← Set.ncard_coe_finset, coe_filter]; exact heavy r (sub hr)⟩
  refine notBig i _ _ (mem j).2 fun {_} => ?_
  have large : rank c D Y i (s.M i).innerPairing (N := l i ^ Nat.log (l i) (2 ^ (c i).β)) id / (c i).D - 𝔼 v : (s.M i).Place (p j),
    rank c D Y i ((s.M i).atDepth v 1) (evalAt _ _ (l i ^ Nat.log (l i) (2 ^ (c i).β)) (y i (r j) (p j))) ≤ g i := large j
  linarith [generic hl, (div_le_iff₀' (s.Λ_pos i)).2 (c i).n_le]

theorem exists_areRanks (R : Rep) (k : ℕ) : ∃ C, ∀ {n Λ} (c : Seeds R k C n Λ),
    ∃ Big, AreRanks Big (window 1 c.Q) c.F c.D c.β (n ^ k) (c.Q / n ^ k) (C * c.J / (c.m * c.β)) := by
  by_contra! false
  obtain ⟨s, large, false⟩ : ∃ s : Setting R, (∀ i, firstPower R * (k + 7 + 1) ≤ s.C i) ∧ ∀ i, ∃ c : Seeds R k (s.C i) (s.n i) (s.Λ i),
      ∀ Big, ¬AreRanks Big (window 1 c.Q) c.F c.D c.β (s.n i ^ k) (c.Q / s.n i ^ k) (s.C i * c.J / (c.m * c.β)) := by
    choose n Λ c false using fun i => false (i + firstConstant R + firstPower R * (k + 7 + 1))
    exact ⟨⟨n, Λ, _, fun _ => le_self_add, fun i => (c i).stable.large, fun i => (c i).stable.pow_le⟩,
      fun _ => le_add_self, fun i => ⟨c i, false i⟩⟩
  choose c false using false
  obtain ⟨D, flat⟩ := s.exists_areFlat fun i => (c i).stable
  let Y i := (c i).Q / s.X₁ i ^ (k + 7)
  have pos i := pow_pos (s.X₁_pos i) (k + 7)
  have ge i : s.X₁ i ≤ Y i := by
    rw [le_div_iff₀' (pos i), ← pow_succ, Setting.X₁, ← pow_mul]
    exact (pow_le_pow_right₀ (s.one_le_n i) (large i)).trans (c i).le_Q
  have hY i : Y i ≤ (c i).Q := div_le_self (c i).Q_pos.le (one_le_pow₀ (s.one_le_X₁ i))
  have low i : Y i * s.n i ^ (k + 7) ≤ (c i).Q := by
    have := (s.X₁_pos i).trans_le (ge i)
    grw [show s.n i ≤ s.X₁ i from le_self_pow₀ (s.one_le_n i) (by have := two_le_firstPower R; omega)]
    exact (div_mul_cancel₀ _ (pos i).ne').le
  have residues : ∀ᶠ i in atTop, ∀ l : Nat.Primes, l.1 ≤ s.n i ^ k → ∀ t : Finset (ZMod l.1), (∀ r ∈ t, (c i).Q / s.n i ^ k ≤
      {p | p ∈ window 1 (c i).Q ∧ ∃ y : ℤ, (y : ZMod l.1) = r ∧ ¬IsBig c D Y i p l.1 y}.ncard) → #t < (c i).D :=
    eventually_forall_of_choices fun l => have (i : ℕ) := Fact.mk (l i).2; eventually_residues c flat ge hY low fun i => (l i).1
  obtain ⟨i, chain, residues⟩ := ((eventually_chain c flat.toAreDigits ge hY fun i => (mul_div_cancel₀ _ (pos i).ne').ge).and residues).exists
  exact false i (IsBig c D Y i) ⟨chain, fun l prime => residues ⟨l, prime⟩⟩

end Seeds

end FontaineMazurTheory.DeRham.Algebraic
