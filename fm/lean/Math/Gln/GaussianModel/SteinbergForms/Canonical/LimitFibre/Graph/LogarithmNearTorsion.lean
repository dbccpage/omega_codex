import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.TubePlaces

noncomputable section
namespace SteinbergForms.Canonical.Graph
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Leaf Leaf.Roots Leaf.Curve Finset
open scoped NNReal MatrixGroups

theorem of_max {a b c : ℝ≥0} (h : max a c = max b c) (l : c < b) : a = b := by obtain k | k := le_total a c <;> order

variable [SteinbergRankThree.Datum] {n : ℕ} {y y' : Roots ℂ_[ℓ]} {ρ : ℝ≥0}

def base : ℝ≥0 := (unity : Roots ℂ_[ℓ]).height

theorem base_pos : 0 < base := height_unity_pos
theorem ne_of_one (h : y.size = 1) : y ≠ 0 := ne_of_size (h ▸ one_pos)

theorem height_of_size (h : y.size = 1) : y.height = pw (1 * ℓ / (ℓ - 1)) :=
  (gauss_fn h.le (by simpa [h] using ell_gt.le)).trans (by rw [nnnorm_eq (ne_of_one h), h])

theorem height_eq (h : y.size = 1) : y.height = base := (height_of_size h).trans (height_of_size size_unity).symm
@[simp] theorem height_unity : (unity : Roots Cl).height = base := by rw [← height_up, up_unity, base]

theorem base_mem : base ∈ Set.Icc (pw 2) (pw 1) := by
  have : (2 : ℝ) ≤ ℓ := mod_cast ell_prime.two_le
  rw [base, height_of_size size_unity]; exact ⟨negPower_anti ((div_le_iff₀ (by linarith)).2 (by linarith)), negPower_anti ((le_div_iff₀ (by linarith)).2 (by linarith))⟩

theorem size_of_near (h : (y - unity).height < base) : y.size = 1 := by
  rw [size, norm_eq_of_lt (lt_of_not_ge (height_le_iff.not.1 h.not_ge))]; exact size_unity

theorem log_le_height (y : Roots ℂ_[ℓ]) : ‖log y‖₊ ≤ (y - unity).height := by
  have := nnnorm_log_le (y - unity); rwa [LinearMap.map_sub, log_unity, sub_zero] at this

theorem leg_le_one (h : y.size = 1) (f) : y.leg f ≤ gauss 1 f := h ▸ leg_le_gauss f (ne_of_one h)

theorem exists_dist (h : y.size = 1) (x : Roots ℂ_[ℓ]) : ∃ c : ℚ_[ℓ], (x - c • y).height = y.leg (fn x) ∧ ‖c‖₊ * base ≤ x.height := by
  obtain ⟨c, e⟩ := exists_leg_eq (ne_of_one h) x
  rw [h] at e
  exact ⟨c, e.symm, by simpa [height_smul, height_eq h] using height_sub_le le_rfl (e.ge.trans (leg_le_one h _))⟩

theorem leg_smul (h : y.size = 1) (c : ℚ_[ℓ]) (f) : y.leg (c • f) = ‖c‖₊ * y.leg f := by simp [leg_const_smul (ne_of_one h), h]

theorem leg_le_leg (h : y.size = 1) (k : y'.size = 1) (x : Roots ℂ_[ℓ]) : y'.leg (fn x) ≤ max (y.leg (fn x)) (x.height / base * y'.leg (fn y)) := by
  obtain ⟨c, e, l⟩ := exists_dist h x
  rw [show y'.leg (fn x) = y'.leg (fn (x - c • y) + c • fn y) by simp]
  exact (y'.leg.map_add ..).trans (max_le_max ((leg_le_one k _).trans e.le) (by grw [leg_smul k, (le_div_iff₀ base_pos).2 l]))

theorem leg_eq_nnnorm_log (h : y.size = 1) : y.leg elementT = ‖log y‖₊ := by
  have H {y y' : Roots ℂ_[ℓ]} (h : y.size = 1) (k : y'.size = 1) : y'.leg (fn y) ≤ y.leg (fn y') := le_of_not_gt fun lt => by
    obtain ⟨c, e, -⟩ := exists_dist h y'
    have tri := height_add_le (x := y' - c • y) (y := c • y) le_sup_left le_sup_right
    rw [sub_add_cancel, height_eq k] at tri
    have big := (le_max_iff.1 tri).resolve_left ((e.trans_lt lt).trans_le ((leg_le_one k _).trans (height_eq h).le)).not_ge
    have := (leg_le_one k _).trans e.le
    rw [map_sub, map_smul] at this; rw [height_smul, height_eq h, le_mul_iff_one_le_left base_pos] at big
    have := y'.leg.map_sub_le ((leg_self y').trans_le zero_le) this
    rw [sub_sub_cancel, leg_smul k] at this; exact lt.not_ge ((le_mul_of_one_le_left' big).trans this)
  exact ((H size_unity h).antisymm (H h size_unity)).trans (leg_unity y)

theorem legs (h : y.size = 1) {x : Roots Cl} (l : x.height / base * ‖log y‖₊ ≤ ρ) : max (y.leg (fn x)) ρ = max ‖log x‖₊ ρ := by
  have a := leg_le_leg size_unity h (up x); have b := leg_le_leg h size_unity (up x)
  simp only [fn_up, height_up, leg_unity] at a b; rw [← elementT, leg_eq_nnnorm_log h] at a
  grw [l] at a b; exact le_antisymm (max_le a le_sup_right) (max_le b le_sup_right)

variable [NeZero n] {z : Pt n}

def gap (z : Pt n) (i j : Fin n) : Roots Cl := z.entry i j - (1 : Matrix _ _ ℚ_[ℓ]) i j • unity

omit [NeZero n] in
@[simp] theorem log_gap (i j) : log (gap z i j) = z.log i j := by simp [gap]; rfl

theorem norm_log (i j) : ‖z.log i j‖₊ = ‖z.log i‖₊ * z.first (Pi.single j 1) := by
  obtain ⟨one, -, α, e⟩ := z.period_spec
  simp [show z.log i = α i • z.period from funext (e i), nnnorm_smul, show ‖z.period‖₊ = 1 from NNReal.eq one, Shtuka.first, Pi.single_apply]

theorem second_eq {Q} (h : z.IsDual Q) (j) : z.second (Pi.single j 1) = z.base.leg (Q j) := by simp [h.second, Pi.single_apply]

theorem estimate (one : z.base.size = 1) (near : ∀ i j, (gap z i j).height ≤ ρ) (hi : ‖log z.base‖₊ ≤ ρ) (lo : ρ / base * ρ < ‖log z.base‖₊) :
    ‖∑ i, z.log i i‖₊ = ‖log z.base‖₊ ∧ ∀ i k, ‖z.log i‖₊ * z.second (Pi.single k 1) ≤ max (‖z.log k‖₊ * z.second (Pi.single i 1)) (ρ / base * ρ) := by
  have o := nnnorm_pos.1 (pos_of_gt lo)
  obtain ⟨Q, h⟩ := Shtuka.exists_isDual o
  have same {x : Roots Cl} (l : x.height ≤ ρ) := legs one (x := x) (ρ := ρ / base * ρ) (by gcongr)
  have minor (i j k l) : z.base.leg ((fn (gap z i j) * fn (gap z k l) - fn (gap z i l) * fn (gap z k j)) * Q j) ≤ ‖log z.base‖₊ * (ρ / base * ρ) := by
    obtain ⟨-, -, α, e⟩ := z.period_spec
    obtain ⟨g, d⟩ := tElement_dvd_of_theta_eq_zero (k := 2) (f := fn (gap z i j) * fn (gap z k l) - fn (gap z i l) * fn (gap z k j))
      (mem_graded.2 (by simp only [map_sub, map_mul, mem_graded.1 (fn_mem_graded _)]; ring)) (by simp only [map_sub, map_mul, theta_fn, log_gap, e]; ring)
    have b : base * gauss 1 g ≤ ρ * ρ := (map_mul (gauss 1) elementT g).ge.trans (d ▸ Valuation.map_sub_le _
      ((map_mul ..).trans_le (mul_le_mul' (near ..) (near ..))) ((map_mul ..).trans_le (mul_le_mul' (near ..) (near ..))))
    grw [d, map_mul, map_mul, h.le, mul_one, leg_eq_nnnorm_log one, leg_le_one one, (le_div_iff₀' base_pos).2 b, mul_div_right_comm]
  have row (i f C) : z.base.leg (f * (∑ j, fn (gap z i j) * Q j + elementT * Q i)) ≤ C := by
    rw [map_mul, show _ + _ = ∑ j, z.mat i j * Q j by simp [gap, sub_mul, Matrix.one_apply, fn_unity, Shtuka.mat_apply, apply_ite fn], h.kills]; simp
  have cross (i k l) : z.base.leg (fn (gap z i l) * Q k - fn (gap z k l) * Q i) ≤ ρ / base * ρ := le_of_mul_le_mul_left (by
    nth_rw 1 [← leg_eq_nnnorm_log one, ← map_mul]
    convert z.base.leg.map_add_le (z.base.leg.map_sum_le (s := univ) fun j _ => minor i j k l) (z.base.leg.map_sub_le (row k (fn (gap z i l)) _) (row i (fn (gap z k l)) _)) using 2
    simp only [sub_mul, sum_sub_distrib, mul_right_comm _ (fn (gap z k l)), mul_assoc (fn (gap z i l)), ← sum_mul, ← mul_sum]; ring) (pos_of_gt lo)
  refine ⟨?_, fun i k => ?_⟩
  · obtain ⟨i, u⟩ := h.unit
    have : z.base.leg ((fn (∑ j, gap z j j) - -elementT) * Q i) ≤ ρ / base * ρ := by
      convert z.base.leg.map_add_le (z.base.leg.map_sum_le (s := univ) fun j _ => cross j i j) (row i 1 _) using 2
      simp only [map_sum, sum_sub_distrib, ← sum_mul]; ring
    rw [map_mul, u, mul_one] at this
    have e := same (height_sum_le (s := univ) fun j _ => near j j)
    rw [Valuation.map_eq_of_sub_lt _ (this.trans_lt (by rwa [Valuation.map_neg, leg_eq_nnnorm_log one])), Valuation.map_neg, leg_eq_nnnorm_log one] at e
    simp only [map_sum, log_gap] at e; exact of_max e.symm lo
  obtain ⟨-, ⟨l, e⟩, -⟩ := z.period_spec
  have N (i) : ‖z.log i‖₊ = ‖log (gap z i l)‖₊ := by simp [norm_log, Shtuka.first, Pi.single_apply, e]
  have small (j) : ρ / base * ρ * z.base.leg (Q j) ≤ ρ / base * ρ := mul_le_of_le_one_right' (h.le j)
  have := (z.base.leg.map_add (fn (gap z k l) * Q i) _).trans (max_le_max le_rfl (cross i k l))
  rw [add_sub_cancel, map_mul, map_mul] at this
  grw [N, N, second_eq h, second_eq h, le_sup_left.trans (same (near i l)).ge, max_mul, small, this, le_sup_left.trans (same (near k l)).le, max_mul, small]; simp

def Corner (k : Fin n) (z : Pt n) : Prop := ∀ j ≠ k, z.first (Pi.single j 1) < 1 ∧ z.second (Pi.single j 1) < 1

theorem Corner.eq_one {k} (h : Corner k z) (o : log z.base ≠ 0) : z.first (Pi.single k 1) = 1 ∧ z.second (Pi.single k 1) = 1 := by
  obtain ⟨Q, d⟩ := Shtuka.exists_isDual o
  obtain ⟨⟨i, a⟩, j, b⟩ := And.intro z.period_spec.2.1 d.unit
  replace a : z.first (Pi.single i 1) = 1 := by simp [Shtuka.first, Pi.single_apply, a]
  rw [← second_eq d] at b
  exact ⟨of_not_not (fun e => (h i e).1.ne a) ▸ a, of_not_not (fun e => (h j e).2.ne b) ▸ b⟩

theorem norm_sum_eq {f : Fin n → Cl} {k} (h : ∀ j ≠ k, ‖f j‖₊ < ‖f k‖₊) : ‖∑ j, f j‖₊ = ‖f k‖₊ :=
  (NormedField.valuation (K := Cl)).map_sum_eq_of_lt (mem_univ k) fun j m => h j (by simpa using m)

theorem Corner.tube {k} (h : Corner k z) (o : log z.base ≠ 0) (one : z.base.size = 1) : z ∈ Shtuka.tube Cl n 0 := by
  have b := blur_lt_one (ne_of_log o)
  have d (j) : max ‖z.dual j‖₊ z.base.blur = max (z.second (Pi.single j 1)) z.base.blur := by
    simpa [Pi.single_apply] using Shtuka.max_dual o (u := Pi.single j 1) (by simp [Pi.norm_single])
  have p (j) : ‖z.period j‖₊ = z.first (Pi.single j 1) := by simp [Shtuka.first, Pi.single_apply]
  have e : ‖z.period k * z.dual k‖₊ = 1 := by rw [nnnorm_mul, p, (h.eq_one o).1, one_mul]; have := d k; rw [(h.eq_one o).2] at this; exact of_max this b
  have : ‖z.incidence 0‖₊ = 1 := by
    simp only [Shtuka.incidence, pow_zero, pow_one]
    exact (norm_sum_eq (k := k) fun j ne => by
      rw [e, nnnorm_mul, p]; exact (mul_le_of_le_one_left' (h j ne).1.le).trans_lt (le_sup_left.trans_lt ((d j).trans_lt (max_lt (h j ne).2 b)))).trans e
  exact ⟨o, by norm_num [one], (Real.rpow_le_one (by positivity) ell_inv_lt.le (by positivity)).trans (NNReal.coe_le_coe.2 this.ge)⟩

omit [NeZero n] in
theorem entry_smul (a : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (i j) : (a • z).entry i j = ∑ k, a i k • z.entry k j :=
  (show _ = z.site (a i) j from rfl).trans (by simp [Shtuka.site, Fintype.linearCombination_apply])

omit [NeZero n] in
theorem gap_smul (a g : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (i j) : gap (a • z) i j = ∑ k, a i k • (z.entry k j - g k j • unity) + (a * g - 1) i j • unity := by
  rw [gap, entry_smul]; simp only [smul_sub, sum_sub_distrib, Matrix.sub_apply, Matrix.mul_apply, sub_smul, sum_smul, mul_smul]; abel

variable (n) in
theorem locate (big : (10 * n) ^ 6 ≤ ℓ) : ∃ C : ℝ≥0, ∀ {z : Pt n} {k ρ}, Corner k z → log z.base ≠ 0 → ρ < base → C * (z.base - unity).height ≤ ρ →
    ∃ γ : SL(n, ℚ_[ℓ]), ∀ i j, (gap (γ • z) i j).height ≤ ρ := by
  have pℓ : (1 : ℝ≥0) < ℓ := mod_cast ell_gt
  obtain ⟨D, -, H⟩ := Shtuka.height_base_sub_le Cl n (mul_pos (one_pos.trans pℓ) base_pos)
  refine ⟨max ℓ (D * ℓ), fun {w k ρ} h o small l => ?_⟩
  rw [max_mul, max_le_iff, mul_assoc] at l
  have near := (le_mul_of_one_le_left' pℓ.le).trans l.1
  have one := size_of_near (near.trans_lt small)
  obtain ⟨γ, placed⟩ := Cover.Points.exists_placed big (J := {0}) (z := w) (by simpa using h.tube o one)
  replace h : Corner k (γ • w) := by simpa only [Corner, Shtuka.second_sl_smul o, Shtuka.first, show (γ • w).period = _ from w.period_smul (a := γ.1) (by simp)] using h
  suffices ∃ δ : SL(n, ℚ_[ℓ]), ∀ i j, (gap (δ • γ • w) i j).height ≤ ρ from this.elim fun δ h => ⟨δ * γ, by rwa [mul_smul]⟩
  rw [← Shtuka.base_sl_smul γ] at o one l near
  generalize γ • w = z at *
  have bound (i j) : (z.entry i j).height < ℓ * base := by
    have := (placed 0 (by simp)).2 i j
    have e : ‖z.base‖₊ = ‖(unity : Roots ℂ_[ℓ])‖₊ := by rw [nnnorm_eq (ne_of_one one), nnnorm_eq unity_ne_zero, one, size_unity]
    rw [Cover.Points.step, Cover.Points.edge, pow_zero, ite_self, one_smul, one_smul, e, max_self, ← up_unity (K := Cl), nnnorm_up] at this
    refine lt_of_lt_of_eq (b := ((ℓ : ℚ_[ℓ])⁻¹ • (unity : Roots Cl)).height) (lt_of_not_ge fun le => ?_) (by
      rw [height_smul, height_unity]; exact congrArg (· * base) (NNReal.eq (by simp)))
    rw [height_le_iff, Roots.norm_smul (by simp)] at le
    replace le := (pow_le_pow_left₀ (by positivity) le 2).trans (NNReal.coe_le_coe.2 this)
    rw [← Real.rpow_mul_natCast (norm_nonneg _)] at le
    refine le.not_gt (Real.self_lt_rpow_of_lt_one (by simp) (norm_lt_one _) ?_)
    simpa [inv_mul_lt_one₀ ell_gt_zero] using (show 2 < (10 * 1) ^ 6 by simp).trans_le (big.trans' (by gcongr; exact NeZero.one_le))
  obtain ⟨Q, d⟩ := Shtuka.exists_isDual o
  have le (i) : ‖z.log i‖₊ ≤ ℓ * (z.base - unity).height := le_of_not_gt fun lt => by
    have e (j) : max (z.base.leg (z.mat i j)) _ = max ‖z.log i j‖₊ (ℓ * (z.base - unity).height) :=
      legs one (mul_le_mul' ((div_le_iff₀ base_pos).2 (bound i j).le) (log_le_height _))
    have top : z.base.leg (z.mat i k * Q k) = ‖z.log i‖₊ := by
      have := e k; rw [norm_log, (h.eq_one o).1, mul_one] at this; rw [map_mul, ← second_eq d, (h.eq_one o).2, mul_one]; exact of_max this lt
    refine (pos_of_gt lt).ne ((d.kills i).symm.trans ((Valuation.map_sum_eq_of_lt _ (mem_univ k) fun j m => ?_).trans top))
    rw [top, map_mul]
    exact (mul_le_of_le_one_right' (d.le j)).trans_lt (le_sup_left.trans_lt ((e j).trans_lt (max_lt
      ((norm_log i j).trans_lt (mul_lt_of_lt_one_right (pos_of_gt lt) (h j (by simpa using m)).1)) lt)))
  have G (i j) : ∃ c : ℤ_[ℓ], (z.entry i j - (c : ℚ_[ℓ]) • unity).height ≤ (ℓ : ℝ≥0) * (z.base - unity).height := by
    obtain ⟨c, e, b⟩ := exists_dist size_unity (up (z.entry i j))
    refine ⟨⟨c, by simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one c 0).2 (by
      rw [zero_add, zpow_one]; exact NNReal.coe_lt_coe.2 (lt_of_mul_lt_mul_right' (b.trans_lt (height_up.trans_lt (bound i j)))))⟩, ?_⟩
    change (z.entry i j - c • unity).height ≤ _
    rw [← height_up, map_sub, map_smul, up_unity, e, fn_up, leg_unity]; exact (nnnorm_le_pi_nnnorm (z.log i) j).trans (le i)
  obtain ⟨g, G⟩ : ∃ g : Matrix _ _ ℤ_[ℓ], ∀ i j, (z.entry i j - (g i j : ℚ_[ℓ]) • unity).height ≤ (ℓ : ℝ≥0) * (z.base - unity).height := by choose g G using G; exact ⟨g, G⟩
  let φ := (PadicInt.Coe.ringHom (p := ℓ)).mapMatrix (m := Fin n)
  have det : (((g.det : ℚ_[ℓ]) - 1) • (unity : Roots Cl)).height ≤ ρ := by
    have := height_sub_le near ((H z (Shtuka.torsion Cl (φ g)) (bound · · |>.le) (fun i j => (height_smul (g i j : ℚ_[ℓ])).trans_le
      (mul_le_mul' (pℓ.le.trans' (g i j).2) height_unity.le)) _ G).trans l.2)
    rw [← height_up, map_smul, up_unity, sub_smul, one_smul]; rwa [sub_sub_sub_cancel_left, Shtuka.base_torsion, ← RingHom.map_det] at this
  have unit : IsUnit g.det := PadicInt.isUnit_iff.2 <| (norm_eq_of_lt (a := (g.det : ℚ_[ℓ])) (b := 1) (by
    rw [height_smul, height_unity] at det; simpa using! (mul_lt_iff_lt_one_left base_pos).1 (det.trans_lt small))).trans norm_one
  let a := Matrix.diagonal (Pi.mulSingle k g.det)
  refine ⟨⟨φ (a * g⁻¹), by rw [← RingHom.map_det]; simp [a, Ring.mul_inverse_cancel _ unit]⟩, fun i j => ?_⟩
  change (gap (φ (a * g⁻¹) • z) i j).height ≤ ρ
  rw [gap_smul _ (φ g), ← map_mul, g.nonsing_inv_mul_cancel_right _ unit]
  refine height_add_le (height_sum_le fun x _ => (height_smul _).trans_le (mul_le_of_le_one_of_le ((a * g⁻¹) i x).2 ((G x j).trans l.1))) ?_
  obtain rfl | e := eq_or_ne i j; swap; · simp [φ, a, e]
  obtain rfl | e := eq_or_ne i k; exacts [by simpa [φ, a] using! det, by simp [φ, a, e]]

end SteinbergForms.Canonical.Graph
