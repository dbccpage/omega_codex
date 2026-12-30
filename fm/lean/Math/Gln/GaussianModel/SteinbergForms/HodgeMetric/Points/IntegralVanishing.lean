import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.PeriodPositions

noncomputable section

namespace SteinbergForms.Cover.Points

open SteinbergRankThree.Datum (ℓ)
open Leaf Leaf.Roots Filter Topology Set
open scoped MatrixGroups NNReal

variable [SteinbergRankThree.Datum] {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] {n : ℕ} {x y w : Roots ℂ_[ℓ]} {t T : ℝ}

theorem size_pow (i : ℕ) (w : Roots ℂ_[ℓ]) : ((ℓ : ℚ_[ℓ]) ^ i • w).size = ℓ ^ i * w.size := by simp [size_smul]

theorem sum_size {a ρ k : ℕ} (o : w ≠ 0) (h : ‖x - (a : ℚ_[ℓ]) • w‖ ≤ ‖(ℓ : ℚ_[ℓ]) ^ ρ • w‖) (z : ∀ b : ℕ, x - (b : ℚ_[ℓ]) • w ≠ 0) (l : ρ ≤ k) :
    ∑ b ∈ .range (ℓ ^ k), min (x - (b : ℚ_[ℓ]) • w).size (ℓ ^ ρ * w.size) = ℓ ^ k * w.size * (1 + ρ * (1 - (ℓ : ℝ)⁻¹)) := by
  have s (i) := size_pow i w
  have e (b i : ℕ) (h : ‖x - (a : ℚ_[ℓ]) • w‖ ≤ ‖(ℓ : ℚ_[ℓ]) ^ i • w‖) (m : b ≡ a [MOD ℓ ^ i]) : ℓ ^ i * w.size ≤ (x - (b : ℚ_[ℓ]) • w).size := by
    rw [← s, size_le_size (by simpa) (z b), ← sub_add_sub_cancel x ((a : ℚ_[ℓ]) • w), ← sub_smul]
    exact norm_add_le' h ((smul_le_smul o).2 (by simpa using (Padic.norm_int_le_pow_iff_dvd (p := ℓ) (a - b) i).2 (mod_cast m.dvd)))
  induction ρ with
  | zero => rw [Finset.sum_congr rfl fun b _ => min_eq_right (e b 0 h Nat.modEq_one)]; simp
  | succ ρ i =>
    have d : ‖(ℓ : ℚ_[ℓ]) ^ (ρ + 1) • w‖ < ‖(ℓ : ℚ_[ℓ]) ^ ρ • w‖ := by
      rw [← not_le, smul_le_smul o, not_le, norm_pow, norm_pow]; exact pow_lt_pow_right_of_lt_one₀ (by simp [ell_prime.pos]) Padic.norm_p_lt_one ρ.lt_succ_self
    have u : ℓ ^ ρ * w.size ≤ ℓ ^ (ρ + 1) * w.size := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ell_gt.le ρ.le_succ) (size_pos o).le
    have (b : ℕ) : min (x - (b : ℚ_[ℓ]) • w).size (ℓ ^ (ρ + 1) * w.size) =
        min (x - (b : ℚ_[ℓ]) • w).size (ℓ ^ ρ * w.size) + if b ≡ a [MOD ℓ ^ (ρ + 1)] then ℓ ^ (ρ + 1) * w.size - ℓ ^ ρ * w.size else 0 := by
      split_ifs with m
      · simp [e b _ h m, u.trans (e b _ h m)]
      have v : ‖(ℓ : ℚ_[ℓ]) ^ ρ • w‖ ≤ ‖((a : ℚ_[ℓ]) - b) • w‖ := (smul_le_smul o).2 <| not_lt.1 fun l => m <| Nat.modEq_iff_dvd.2 <| by
        rw [Nat.cast_pow, ← Padic.norm_int_le_pow_iff_dvd, Padic.norm_le_pow_iff_norm_lt_pow_add_one]; simpa using l
      have : (x - (b : ℚ_[ℓ]) • w).size ≤ ℓ ^ ρ * w.size := by
        rwa [← s, size_le_size (z b) (by simpa), norm_eq_of_lt (a := x - _) (b := ((a : ℚ_[ℓ]) - b) • w) (by simpa [sub_smul] using h.trans_lt (d.trans_le v))]
      simp [this, this.trans u]
    obtain ⟨j, rfl⟩ := exists_add_of_le l
    simp only [this, Finset.sum_add_distrib, i (h.trans d.le) (by omega), ← Finset.sum_filter, Finset.sum_const, ← Nat.count_eq_card_filter_range,
      Nat.count_modEq_card _ (pow_pos ell_prime.pos _)]
    simp [pow_add _ (ρ + 1) j]; have := ell_gt_zero; field_simp; ring

theorem exists_nat_multiple (o : ‖w - y‖ < ‖y‖) (b : ‖x‖ ≤ ‖y‖) (l : y.leg (fn w) < y.leg (fn x)) {ρ : ℕ} (this : y.leg (fn x) ≤ pw ((ρ : ℤ) * y.size) * ‖y‖₊) :
    ∃ a : ℕ, ‖x - (a : ℚ_[ℓ]) • w‖ ≤ ‖(ℓ : ℚ_[ℓ]) ^ ρ • w‖ := by
  have y0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt o)
  have q := norm_eq_of_lt o
  have w0 : w ≠ 0 := by rwa [← norm_ne_zero_iff, q, norm_ne_zero_iff]
  have same (c : ℚ_[ℓ]) : ‖c • w‖ = ‖c • y‖ := (smul_mono q.le c).antisymm (smul_mono q.ge c)
  obtain ⟨c, -, u⟩ := exists_nearest y0 x
  obtain ⟨d, m, u'⟩ := exists_nearest y0 w
  replace u := u _ this
  replace u' := u' _ (l.le.trans this)
  rw [zpow_natCast] at u u'
  have d1 : ‖d • y‖ = ‖y‖ := (norm_eq_of_lt (a := d • y) (by rw [norm_sub_rev, q]; exact (m 1).trans_lt (by simpa only [one_smul] using o))).trans q
  have d0 : d ≠ 0 := fun e => y0 (by simpa [e] using d1.symm)
  have i : ‖c / d‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.2 d0), ← smul_le_smul y0, d1, ← sub_sub_cancel x (c • y)]
    exact norm_sub_le' b (u.trans (by simpa using (smul_le_smul (a := ℓ ^ ρ) (b := 1) y0).2 (by grw [norm_pow, Padic.norm_p_lt_one]; simp)))
  obtain ⟨j, ej⟩ : ∃ j : ℤ_[ℓ], j = c / d := ⟨⟨_, i⟩, rfl⟩
  refine ⟨j.appr ρ, ?_⟩
  rw [show x - (j.appr ρ : ℚ_[ℓ]) • w = x - c • y - (c / d) • (w - d • y) + ((j - j.appr ρ : ℤ_[ℓ]) : ℚ_[ℓ]) • w by
    push_cast; rw [ej, smul_sub, smul_smul, div_mul_cancel₀ _ d0]; module]
  refine norm_add_le' ((norm_sub_le' u ((smul_mono u' _).trans ?_)).trans (same _).ge) ((smul_le_smul w0).2 ?_)
  · rw [smul_smul, smul_le_smul y0, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) i
  exact ((PadicInt.norm_le_pow_iff_mem_span_pow _ ρ).2 (j.appr_spec ρ)).trans (by simp)

theorem abs_sum_size (o : ‖w - y‖ < ‖y‖) (b : ‖x‖ ≤ ‖y‖) (l : y.leg (fn w) < y.leg (fn x)) {v : ℝ} {k : ℕ} (e : y.leg (fn x) = pw v * ‖y‖₊) (h : v ≤ k * y.size) :
    (∀ b : ℕ, ‖(ℓ : ℚ_[ℓ]) ^ (k + 1) • y‖ < ‖x - (b : ℚ_[ℓ]) • w‖) ∧
      |(∑ b ∈ .range (ℓ ^ k), (x - (b : ℚ_[ℓ]) • w).size) / ℓ ^ k - (1 - (ℓ : ℝ)⁻¹) * v| ≤ (ℓ + 1) * y.size := by
  have y0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt o)
  have q := norm_eq_of_lt o
  have w0 : w ≠ 0 := by rwa [← norm_ne_zero_iff, q, norm_ne_zero_iff]
  have p := size_pos y0
  have v0 : 0 ≤ v := negPower_le_one.1 ((mul_le_iff_le_one_left (nnnorm_pos.2 y0)).1 (e ▸ leg_le y0 b))
  obtain ⟨ρ, lo, hi⟩ : ∃ ρ : ℕ, ρ * y.size ≤ v ∧ v < (ρ + 1) * y.size :=
    ⟨_, (le_div_iff₀ p).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ p).1 (Nat.lt_floor_add_one _)⟩
  have ρk : ρ ≤ k := Nat.cast_le.1 (le_of_mul_le_mul_right (lo.trans h) p)
  have far (b : ℕ) : ‖(ℓ : ℚ_[ℓ]) ^ (ρ + 1) • y‖ < ‖x - (b : ℚ_[ℓ]) • w‖ := not_le.1 fun u => by
    have := leg_le_of_norm (x := x - (b : ℚ_[ℓ]) • w) y0 (k := (ρ + 1 : ℕ)) (by rwa [zpow_natCast])
    rw [map_sub, Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt ?_ l), e] at this
    · simp [y0, hi.not_ge] at this
    rw [map_smul, Algebra.smul_def, map_mul, leg_algebraMap y0]
    exact mul_le_of_le_one_left' (NNReal.rpow_le_one (IsUltrametricDist.nnnorm_natCast_le_one ..) p.le)
  have z (b : ℕ) := norm_pos_iff.1 ((norm_nonneg _).trans_lt (far b))
  have an {i j : ℕ} (h : i ≤ j) : ‖(ℓ : ℚ_[ℓ]) ^ j • y‖ ≤ ‖(ℓ : ℚ_[ℓ]) ^ i • y‖ :=
    (smul_le_smul y0).2 (by simp only [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) Padic.norm_p_lt_one.le h)
  refine ⟨fun b => (an (by omega)).trans_lt (far b), ?_⟩
  have same (c : ℚ_[ℓ]) : ‖c • w‖ = ‖c • y‖ := (smul_mono q.le c).antisymm (smul_mono q.ge c)
  obtain ⟨a, near⟩ : ∃ a : ℕ, ‖x - (a : ℚ_[ℓ]) • w‖ ≤ ‖(ℓ : ℚ_[ℓ]) ^ ρ • w‖ := by
    exact exists_nat_multiple o b l (by rw [e]; gcongr; exact lo)
  have s := sum_size w0 near z ρk
  rw [show w.size = y.size by simp [size, q]] at s
  have L := ell_gt_zero
  have up (b : ℕ) : (x - (b : ℚ_[ℓ]) • w).size ≤ min (x - (b : ℚ_[ℓ]) • w).size (ℓ ^ ρ * y.size) + if b ≡ a [MOD ℓ ^ ρ] then ℓ ^ (ρ + 1) * y.size else 0 := by
    split_ifs with m
    · exact le_add_of_nonneg_of_le (le_min (size_pos (z b)).le (by positivity)) (((size_le_size (z b) (by simpa)).2 (far b).le).trans_eq (size_pow ..))
    simpa [size_smul] using (size_le_size (y := (ℓ : ℚ_[ℓ]) ^ ρ • y) (z b) (by simpa)).2 <| le_of_not_ge fun l => m <| Nat.modEq_iff_dvd.2 <| by
      have := norm_sub_le' (l.trans (same _).ge) near
      rw [sub_sub_sub_cancel_left, ← sub_smul, smul_le_smul w0] at this
      rw [Nat.cast_pow, ← Padic.norm_int_le_pow_iff_dvd]; simpa using this
  have A := s.ge.trans (Finset.sum_le_sum fun b _ => min_le_left ..)
  have B := Finset.sum_le_sum (s := .range (ℓ ^ k)) fun b _ => up b
  obtain ⟨j, rfl⟩ := exists_add_of_le ρk
  simp only [Finset.sum_add_distrib, s, ← Finset.sum_filter, Finset.sum_const, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ (pow_pos ell_prime.pos _)] at B
  replace B := (div_le_iff₀' (pow_pos L (ρ + j))).2 (B.trans_eq (c := _ * (y.size * (1 + ρ * (1 - (ℓ : ℝ)⁻¹)) + ℓ * y.size)) (by simp [pow_add]; ring))
  rw [mul_assoc, ← le_div_iff₀' (by positivity)] at A
  rw [abs_le]; constructor <;> nlinarith [ell_inv_lt, inv_pos.2 L]

theorem eventually_leg (p : 0 < t) (T : ℝ) {ε : ℝ≥0} (e : 0 < ε) : ∀ᶠ x in 𝓝 (0 : Roots ℂ_[ℓ]), ∀ y : Roots ℂ_[ℓ], y.size ∈ Icc t T → y.leg (fn x) < ε := by
  obtain ⟨k, h⟩ := exists_pow_lt_of_lt_one e (powNeg_lt_one_iff.2 p)
  obtain ⟨c, q, _, -, b⟩ := exists_annulus p T
  filter_upwards [(tendsto_smul (K := ℂ_[ℓ]) ((ℓ : ℚ_[ℓ]) ^ k)⁻¹ tendsto_id).nnnorm.eventually_le_const (u := c) (by simpa)] with x l y m
  refine (leg_le_of_norm (k := k) (ne_of_size p m.1) (by simpa using smul_mono (x := _ • x) (y := y) (l.trans (b y m).1) ((ℓ : ℚ_[ℓ]) ^ k))).trans_lt (lt_of_le_of_lt ?_ h)
  grw [negPower_pow, show ‖y‖₊ ≤ 1 from y.norm_lt_one.le, ← m.1]; simp [mul_comm]

def Bases (t T : ℝ) (c : ℝ≥0) : Set (Roots ℂ_[ℓ]) := {y | y.size ∈ Icc t T ∧ c ≤ ‖log y‖₊}

theorem exists_le_leg (p : 0 < t) (T : ℝ) {c : ℝ≥0} (q : 0 < c) : ∃ d > 0, ∀ y ∈ Bases t T c, d ≤ y.leg (fn (unity : Roots ℂ_[ℓ])) := by
  by_contra! h
  let f (y : Bases t T c) := y.1.leg (fn (unity : Roots ℂ_[ℓ]))
  have : (comap f (𝓝 0)).NeBot := (NNReal.nhds_zero_basis.comap f).neBot_iff.2 fun {d} e => (h d e).elim fun y m => ⟨⟨y, m.1⟩, m.2⟩
  obtain ⟨a, k⟩ := exists_multiple (y := fun y : Bases t T c => y.1) p (·.2.1) (l := .of (comap f (𝓝 0))) (norm_lt_one unity) (.of_forall fun _ => le_rfl)
    (tendsto_comap.mono_left (Ultrafilter.of_le _))
  have z : a ≠ 0 := by rintro rfl; simp at k
  obtain ⟨y, l⟩ := ((tendsto_smul a⁻¹ k).eventually (eventually_leg one_pos 1 q)).exists
  exact y.2.2.not_gt (by simpa [smul_sub, z] using (leg_unity _).ge.trans_lt (l unity (by simp)))

theorem exists_pw_eq {c : ℝ≥0} (p : 0 < c) : ∃ v, pw v = c :=
  ⟨Real.logb (ℓ : ℝ)⁻¹ c, NNReal.eq (by simpa [pw] using Real.rpow_logb (inv_pos.2 ell_gt_zero) ell_inv_lt.ne (NNReal.coe_pos.2 p))⟩

variable [NeZero n]

theorem exists_legs (p : 0 < t) (T : ℝ) {c : ℝ≥0} (q : 0 < c) {j : Fin n} (j0 : j ≠ 0) (k : Fin 2) : ∃ A B : ℝ, ∃ U ∈ 𝓝 (0 : Roots ℂ_[ℓ]),
    ∀ z : Shtuka K n, z.base ∈ Bases t T c → (∀ a b, z.up.entry a b - (Shtuka.diag 0 z.base).entry a b ∈ U) → ∀ r > 1,
      (∀ i ≠ 0, coords z k i ∈ Icc (pw (r + 1)) (pw (r - 1))) → let v (i) := (![unity, z.base] k).leg (fn (z.entry i (![j, 0] k)))
      v (![j, 0] k) < v (![0, j] k) ∧ v (![0, j] k) ∈ Icc (pw (r + A)) (pw (r + B)) := by
  obtain ⟨_, -, d, d1, an⟩ := exists_annulus p T
  have o {y} (m : y ∈ Bases t T c) : log y ≠ 0 := nnnorm_pos.1 (q.trans_le m.2)
  have one {z : Shtuka K n} {k r} (m : z.base ∈ Bases t T c) (p : r > 1) (h : ∀ i ≠ 0, coords z k i ∈ Icc (pw (r + 1)) (pw (r - 1))) :=
    coords_zero (o m) fun i u => (h i u).2.trans_lt (by simpa)
  have N (x : K) : ‖toC x‖₊ = ‖x‖₊ := NNReal.eq (norm_toC x)
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · obtain ⟨_, B, b⟩ := exists_leg_le one_pos 1 (r := d) d1
    obtain ⟨u, rfl⟩ := exists_pw_eq q
    obtain ⟨w, e⟩ := exists_pw_eq (c := B + 1) (by positivity)
    refine ⟨u + 1, w - 1, _, eventually_leg one_pos 1 q, fun z m s r r1 h => ?_⟩
    replace s (a b) := (leg_unity _).ge.trans_lt (s a b unity (by simp))
    have A : ‖log (z.entry 0 0)‖₊ = ‖log z.base‖₊ := N _ ▸ NNReal.eq (norm_eq_of_lt (by simpa [Shtuka.diag] using NNReal.coe_lt_coe.2 ((s 0 0).trans_le m.2)))
    have E (i) := log_mul_coords z i j 0
    simp only [one m r1 h, mul_one] at E
    simp only [Matrix.cons_val_zero, leg_unity, E, A]
    refine ⟨mul_lt_mul_of_pos_right (by simpa [Shtuka.diag, j0, N] using (s j 0).trans_le m.2) ((negPower_pos _).trans_le (h j j0).1), ?_, ?_⟩
    · grw [← m.2, ← (h j j0).1, ← pw_add, negPower_le_negPower]; linarith
    grw [← leg_unity, (b z.base unity (by simp) (an _ m.1).2).2, show B ≤ pw w by simp [e], (h j j0).2, ← pw_add, negPower_le_negPower]; linarith
  obtain ⟨_, B, b⟩ := exists_leg_le p T (norm_lt_one (unity : Roots ℂ_[ℓ]))
  obtain ⟨_, q, a⟩ := exists_le_leg p T q
  obtain ⟨u, rfl⟩ := exists_pw_eq q
  obtain ⟨w, e⟩ := exists_pw_eq (c := B + pw (u + 3)) (by simp)
  refine ⟨u + 1, w - 1, _, eventually_leg p T (negPower_pos (u + 3)), fun z m s r r1 h => ?_⟩
  replace s (a b) := s a b _ m.1
  have y := ne_of_size p m.1.1
  have A : z.base.leg (fn (z.entry j j)) = z.base.leg (fn (unity : Roots ℂ_[ℓ])) :=
    Valuation.map_eq_of_sub_lt _ (by simpa [Shtuka.diag, j0] using (s j j).trans_le ((negPower_anti (by simp)).trans (a _ m)))
  have S {a b} (d : a ≠ b) : z.base.leg (fn (z.entry a b)) ≤ pw (u + 3) := by simpa [Shtuka.diag, d] using (s a b).le
  have S' {a b} (d : a ≠ b) (o : b ≠ 0) := (mul_le_mul' (S d) (h b o).2).trans (pw_add ..).ge
  have E {i c} := leg_mul_coords (o m) (i := i) (j := 0) (c := c)
  simp only [one m r1 h, mul_one] at E
  have lt : pw (u + 3 + (r - 1)) < pw (r + (u + 1)) := powNeg_lt_powNeg_iff.2 (by linarith)
  have L : pw (r + (u + 1)) ≤ z.base.leg (fn (z.entry j 0)) := by
    refine (le_max_iff.1 (le_trans ?_ (leg_mul_coords (o m) (i := j) (j := j) fun i d => ?_))).resolve_right lt.not_ge
    · grw [A, ← a _ m, ← (h j j0).1, ← pw_add, negPower_le_negPower]; linarith
    obtain rfl | o := eq_or_ne i 0; exacts [by simp [one m r1 h], le_max_of_le_right (S' d.symm o)]
  refine ⟨(E fun i o => S' o.symm o).trans_lt (lt.trans_le L), L, E (i := j) fun i o => ?_⟩
  rw [show r + (w - 1) = w + (r - 1) by ring, pw_add, e]
  refine mul_le_mul' ?_ (h i o).2
  obtain rfl | d := eq_or_ne j i; exacts [A ▸ le_add_right (b _ _ m.1 le_rfl).2, le_add_left (S d)]

theorem exists_level (S : ℝ) : ∃ a : ℚ_[ℓ], ∃ e > (0 : ℝ), ∀ x : Roots ℂ_[ℓ], x ≠ 0 → x.size ≤ S → ‖x a - 1‖₊ = pw (x.size / e) := by
  obtain ⟨M, h⟩ := (eventually_le_pow (S * ℓ / (ℓ - 1))).exists
  have := sub_pos.2 ell_gt
  have L := ell_gt_zero
  refine ⟨(ℓ ^ M)⁻¹, ℓ ^ M * (ℓ - 1) / ℓ, by positivity, fun x o l => ?_⟩
  have e : ‖((ℓ : ℚ_[ℓ]) ^ M)⁻¹ • x‖₊ = pw (x.size / (ℓ ^ M * (ℓ - 1) / ℓ)) := (nnnorm_eq (by simpa)).trans (congrArg _ (by simp [size_smul]; field_simp))
  refine Eq.trans (NNReal.eq ?_) e
  simpa using Roots.norm_eq (x := ((ℓ : ℚ_[ℓ]) ^ M)⁻¹ • x) (.inr (by
    simpa [negPower_one] using NNReal.coe_le_coe.2 ((negPower_anti (u := 1) (by grw [l]; field_simp at h ⊢; linarith)).trans e.ge)))

def xi {N : ℕ} (a : Fin N → Matrix (Fin n) (Fin n) ℚ_[ℓ]) (z : Shtuka K n) : K := ∏ i, (Shtuka.mono (a i) z - 1)

theorem exists_xi (p : 0 < t) (T : ℝ) {c : ℝ≥0} (q : 0 < c) {j : Fin n} (j0 : j ≠ 0) (k : Fin 2) :
    ∃ C : ℝ, ∀ J : ℕ, ∃ ε > 0, ∀ R, ∃ (N : ℕ) (a : Fin N → _), ∃ e > 0, ∀ z : Shtuka K n, z.base ∈ Bases t T c →
      ‖z.up.entry - (Shtuka.diag 0 z.base).entry‖ < ε → ∀ r ∈ Ioc 1 R, (∀ i ≠ 0, coords z k i ∈ Icc (pw (r + 1)) (pw (r - 1))) →
        ∀ d : Fin n → ℚ_[ℓ], (∀ i, ‖d i‖ = 1) → ∃ v, ‖xi a (Matrix.diagonal d • z)‖₊ = pw (v / e) ∧ |v - (r - J * ![1, z.base.size] k)| ≤ C := by
  obtain ⟨A, B, U, u, h⟩ := exists_legs (K := K) p T q j0 k
  have p' := lt_min p one_pos
  obtain ⟨d, d0, _, -, an⟩ := exists_annulus p' (max T 1)
  obtain ⟨D, rfl⟩ := exists_pw_eq d0
  have L := ell_gt_zero
  have Q := sub_pos.2 ell_inv_lt
  refine ⟨(ℓ + 1) * max T 1 / (1 - (ℓ : ℝ)⁻¹) + max A (D - B), fun J => ?_⟩
  have sm (a : ℚ_[ℓ]) := (tendsto_smul (K := ℂ_[ℓ]) a tendsto_id).nnnorm.eventually_lt_const (u := pw D) (by simp)
  obtain ⟨ε, e, s⟩ := Metric.eventually_nhds_iff.1 (((sm 1).and (sm (ℓ ^ J)⁻¹)).and u)
  refine ⟨ε, e, fun R => ?_⟩
  obtain ⟨N, big⟩ := exists_nat_ge ((R + A) / min t 1)
  obtain ⟨a, e, e0, lev⟩ := exists_level (ℓ ^ (N + 1) * max T 1)
  refine ⟨ℓ ^ N, fun b => .single (![j, 0] k) (![0, j] k) ((ℓ ^ J : ℚ_[ℓ])⁻¹ * a) + .single (![j, 0] k) (![j, 0] k) (-(b.1 * a)),
    e / ℓ ^ N / (1 - (ℓ : ℝ)⁻¹), by positivity, fun z m near r rr co d d1 => ?_⟩
  replace s (a b) := s (y := z.up.entry a b - (Shtuka.diag 0 z.base).entry a b) ((dist_zero_right _).trans_lt (((norm_le_pi_norm _ b).trans (norm_le_pi_norm (z.up.entry - (Shtuka.diag 0 z.base).entry) a)).trans_lt near :))
  obtain ⟨lt, lo, hi⟩ := h z m (fun a b => (s a b).2) r rr.1 co
  have w : (Shtuka.diag 0 z.base).entry (![j, 0] k) (![j, 0] k) = ![unity, z.base] k := by fin_cases k <;> simp [Shtuka.diag, j0]
  have x : (Shtuka.diag 0 z.base).entry (![0, j] k) (![j, 0] k) = 0 := by fin_cases k <;> simp [Shtuka.diag, j0, j0.symm]
  have ym : (![unity, z.base] k).size ∈ Icc (min t 1) (max T 1) := by fin_cases k <;> simp [m.1.1, m.1.2]
  rw [show ![1, z.base.size] k = (![unity, z.base] k).size by fin_cases k <;> simp]
  generalize ![unity, z.base] k = y, ![j, 0] k = b, ![0, j] k = i at w x ym lt lo hi ⊢
  have y0 := ne_of_size p' ym.1
  obtain ⟨v, ev⟩ := exists_pw_eq ((negPower_pos _).trans_le lo)
  obtain ⟨v', ey⟩ := exists_pw_eq (nnnorm_pos.2 y0)
  have v₁ := negPower_le_negPower.1 ((an y ym).1.trans ey.ge)
  have v₂ := powNeg_lt_one_iff.1 (ey.trans_lt y.norm_lt_one)
  have J0 := mul_nonneg J.cast_nonneg (size_pos y0).le
  beta_reduce at ev
  simp only [← ev, negPower_le_negPower] at lt lo hi
  obtain ⟨κ, κ1, κ2⟩ : ∃ κ : ℚ_[ℓ], ‖κ‖ = ‖((ℓ : ℚ_[ℓ]) ^ J)⁻¹‖ ∧ d i * ((ℓ : ℚ_[ℓ]) ^ J)⁻¹ = κ * d b :=
    ⟨d i * ((ℓ : ℚ_[ℓ]) ^ J)⁻¹ / d b, by simp [d1], (div_mul_cancel₀ _ (norm_ne_zero_iff.1 (by simp [d1]))).symm⟩
  have κ3 (x : Roots ℂ_[ℓ]) : ‖κ • x‖ = ‖((ℓ : ℚ_[ℓ]) ^ J)⁻¹ • x‖ := by rw [Roots.norm_smul (norm_ne_zero_iff.1 (by simp [κ1])), Roots.norm_smul (by simp), κ1]
  have ex : y.leg (fn (κ • z.up.entry i b)) = pw (v - J * y.size) := by
    rw [map_smul, Algebra.smul_def, map_mul, leg_algebraMap y0, Shtuka.entry_up, fn_up, ← ev, sub_eq_neg_add, pw_add, ← neg_mul, ← negPower_rpow]
    congr 2; ext; simp [pw, κ1]
  obtain ⟨far, sum⟩ := abs_sum_size (y := y) (w := z.up.entry b b) (x := κ • z.up.entry i b) (v := v - J * y.size - v') (k := N)
    (by simpa [w] using NNReal.coe_lt_coe.2 ((s b b).1.1.trans_le (an y ym).1)) (by simpa [x, κ3] using NNReal.coe_le_coe.2 ((s i b).1.2.le.trans (an y ym).1))
    (by rw [ex, Shtuka.entry_up, fn_up]; exact lt.trans_le (by simpa)) (by rw [ex, ← ey, ← pw_add, sub_add_cancel])
    (by linarith [rr.2, (div_le_iff₀ p').1 big, mul_le_mul_of_nonneg_left ym.1 N.cast_nonneg])
  have z0 (b) := norm_pos_iff.1 ((norm_nonneg _).trans_lt (far b))
  replace lev (b) := lev _ (z0 b) (((size_le_size (z0 b) (by simpa)).2 (far b).le).trans (by grw [size_pow, ym.2]))
  have P := Finset.prod_congr (s₁ := .range (ℓ ^ N)) rfl fun b _ => lev b
  have ps (s : Finset ℕ) (f : ℕ → ℝ) : ∏ i ∈ s, pw (f i) = pw (∑ i ∈ s, f i) := by induction s using Finset.induction <;> simp_all only [Finset.prod_empty,
    Finset.sum_empty, negPower_zero, Finset.prod_insert, Finset.sum_insert, pw_add, not_false_eq_true]
  rw [ps, ← Finset.sum_div, Finset.prod_range] at P
  generalize ∑ c ∈ Finset.range (ℓ ^ N), (κ • z.up.entry i b - (c : ℚ_[ℓ]) • z.up.entry b b).size = S at P sum
  refine ⟨S / ℓ ^ N / (1 - (ℓ : ℝ)⁻¹), ?_, (abs_sub_le _ (v - J * y.size - v') _).trans (add_le_add ?_ ?_)⟩
  · rw [div_div_div_cancel_right₀ Q.ne', div_div_div_cancel_right₀ (by positivity), ← P, xi, nnnorm_prod]
    have m (z : Shtuka K n) (i j c) : Shtuka.mono (.single j i c) z = z.entry i j c := by simp [Shtuka.mono, Matrix.single_apply, apply_ite, ite_and]
    exact Finset.prod_congr rfl fun _ _ => NNReal.eq ((norm_toC _).symm.trans (.trans (by
      simp [Shtuka.mono_add, m, Shtuka.entry_smul, Shtuka.site_apply, Matrix.diagonal_apply, apply_neg, div_eq_mul_inv, ← mul_assoc, κ2, mul_comm (d b), mul_right_comm κ (d b)])
        ((norm_mono _ (a := d b * a) (by simp [d1])).antisymm (norm_mono _ (by simp [d1])))))
  · rw [div_sub' Q.ne', abs_div, abs_of_pos Q]; grw [sum, ym.2]
  rw [abs_le]; constructor <;> linarith [le_max_left A (D - B), le_max_right A (D - B)]

end SteinbergForms.Cover.Points
