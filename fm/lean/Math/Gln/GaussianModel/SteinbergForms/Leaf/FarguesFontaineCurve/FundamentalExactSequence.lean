import Gln.GaussianModel.SteinbergForms.Leaf.FarguesFontaineCurve.LegAbsoluteValue

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Filter
open scoped NNReal Topology
variable [SteinbergRankThree.Datum] {y : Roots ℂ_[ℓ]}
namespace Curve
open Roots (fn size_pos isLeg)
variable {f g : Curve}

theorem dvd_of_step {τ : ℝ} (p : 0 < τ) {P : Curve → Prop} (sub : ∀ f h, P f → P (f - g * h))
    (step : ∀ r r', 0 < r → τ ∈ Set.Icc r r' → ∃ κ < 1, ∀ f, P f → ∀ C > 0, (∀ ρ ∈ Set.Icc r r', gauss ρ f ≤ C) →
      ∃ h, ∀ ρ ∈ ({r, r'} : Finset ℝ), ρ ∈ Set.Icc r r' → gauss ρ (f - g * h) ≤ κ * C) (m : P f) : g ∣ f := by
  have (n : ℕ) : ∃ h, ∀ ρ ∈ Set.Icc (2⁻¹ ^ n * τ) (τ + n), gauss ρ (f - g * h) ≤ 2⁻¹ ^ n * 1 := by
    have q : 0 < 2⁻¹ ^ n * τ := by positivity
    have t : τ ∈ Set.Icc (2⁻¹ ^ n * τ) (τ + n) := ⟨mul_le_of_le_one_left p.le (pow_le_one₀ (by simp) (by norm_num)), by simp⟩
    generalize 2⁻¹ ^ n * τ = r, τ + n = r' at q t
    have o := t.1.trans t.2
    obtain ⟨κ, l, s⟩ := step r r' q t
    obtain ⟨c, a, b⟩ := exists_between l
    obtain ⟨C, u⟩ := exists_gt (max (gauss r f) (gauss r' f))
    obtain ⟨k, e⟩ := (eventually_geometric b C (ε := 2⁻¹ ^ n * 1) (by simp)).exists
    suffices ∃ h, ∀ ρ ∈ Set.Icc r r', gauss ρ (f - g * h) ≤ c ^ k * C from this.imp fun _ l ρ m => (l ρ m).trans e
    clear e
    induction k with
    | zero => exact ⟨0, fun ρ m => by simpa using (maximum q m.1 m.2 f).trans u.le⟩
    | succ k i =>
      obtain ⟨h, i⟩ := i
      obtain ⟨h', j⟩ := s _ (sub f h m) _ (mul_pos (pow_pos a.pos k) u.pos) i
      refine ⟨h + h', fun ρ m => ?_⟩
      grw [mul_add, ← sub_sub, maximum q m.1 m.2, j r (by simp) (by simpa), j r' (by simp) (by simpa), max_self, a.le, pow_succ', mul_assoc]
  choose h l using this
  refine dvd_of_tendsto (h := h) (tendsto_sub_nhds_zero_iff.1 (tendsto_zero.2 fun ρ q => tendsto_const_nhds.squeeze' (geometric two_inv_lt_one 1) (by simp) ?_))
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) two_inv_lt_one).mul_const τ).eventually_le_const (u := ρ) (by simpa),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ρ] with n a b
  rw [Valuation.map_sub_swap]; exact l n ρ ⟨a, by linarith⟩

theorem xi_dvd (o : y ≠ 0) : y.leg f = 0 → xi y ∣ f := by
  have k := isLeg o
  refine dvd_of_step k.pos (P := (y.leg · = 0)) (by simp [k.sub_xi]) fun r r' p m =>
    ⟨pw (r / ℓ ^ 2), powNeg_lt_one_iff.2 (by have := two_le; positivity), fun f z C c l => ?_⟩
  obtain ⟨h, -, b, -, s⟩ := (base_point m).step (p := p) (algebraMap_mem _ f) c
  have s (ρ n) : gauss ρ (f - xi y * h () - teich (b ())) ≤ _ := (s () C le_rfl (l _ m)).2 ρ n (l ρ n)
  refine ⟨h (), fun ρ _ n => val_le _ _ (s ρ n) ?_⟩
  simpa using y.leg.map_sub_le (x := f - xi y * h ()) (by simp [k.sub_xi, z]) ((k.le _).trans (s _ m))
theorem ex_dvd (o : y ≠ 0) (z : ∀ n : ℕ, ((ℓ : ℚ_[ℓ]) ^ n • y).leg f = 0) (n : ℕ) : ex y ^ ℓ ^ n - 1 ∣ f * (ex y - 1) := by
  rw [← ex_nsmul, Nat.cast_pow]
  induction n with
  | zero => simp
  | succ n i =>
    have z := z (n + 1)
    have o := smul_ne_zero (pow_ne_zero (n + 1) ell_ne) o
    rw [← inv_smul_smul₀ ell_ne (_ • y), smul_smul _ _ y, ← pow_succ'] at i
    generalize (ℓ : ℚ_[ℓ]) ^ (n + 1) • y = x at i o z
    obtain ⟨h, e⟩ := i
    rw [e, ← xi_mul x, mul_comm]
    refine mul_dvd_mul_left _ (xi_dvd o ((mul_eq_zero.1 (by rw [← map_mul, ← e, map_mul, z, zero_mul])).resolve_left
      (ne_zero_pow prime.ne_zero (((isLeg o).ex_root rfl).trans_ne (by simpa)))))

theorem fn_dvd_of (o : y ≠ 0) : (∀ i : ℤ, ((ℓ : ℚ_[ℓ]) ^ i • y).leg f = 0) → fn y ∣ f := by
  have o (i : ℤ) := smul_ne_zero (zpow_ne_zero i ell_ne) o
  refine dvd_of_step one_pos (P := fun f => ∀ i : ℤ, ((ℓ : ℚ_[ℓ]) ^ i • y).leg f = 0) (fun f h z i => le_zero_iff.1 (Valuation.map_sub_le _ (z i).le (by
    simp [(Roots.leg_eq_zero (o i)).2 ⟨_, (inv_smul_smul₀ (zpow_ne_zero i ell_ne) y).symm⟩]))) fun r r' p t => ?_
  obtain ⟨i, l⟩ : ∃ i : ℤ, ((ℓ : ℚ_[ℓ]) ^ i • y).size < r :=
    have ⟨n, l⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) (inv_lt_one_of_one_lt₀ (one_lt_two.trans_le two_le))).mul_const y.size).eventually_lt_const
      (u := r) (by simpa)).exists
    ⟨-n, by simpa [Roots.size_smul] using l⟩
  set x := (ℓ : ℚ_[ℓ]) ^ i • y
  obtain ⟨u, q, e, s⟩ := exists_size (x := x) (o i)
  have k := powNeg_lt_one_iff.2 (sub_pos.2 l)
  obtain ⟨n, Y⟩ := ((tendsto_slope_log x).eventually <| ({r, r'} : Finset ℝ).eventually_all.2 fun ρ m =>
    ContinuousAt.eventually_lt (f := fun g => gauss ρ (g - fn x)) (g := fun g => pw (r - x.size) * gauss ρ g) (by fun_prop) (by fun_prop) (by
      simpa [← fn_eq, pos_iff_ne_zero, gauss_eq_zero (show 0 < ρ by grind), map_eq_zero_iff _ Roots.fn_injective] using show x ≠ 0 from o i)).exists
  refine ⟨_, k, fun f z C _ b => ?_⟩
  obtain ⟨h, d⟩ : slope (ex x) n ∣ f * (ex x - 1) := by
    rw [slope, Algebra.smul_def, ((zpow_ne_zero _ ell_ne).isUnit.map _).mul_left_dvd]
    exact ex_dvd (o i) (fun n => by simpa [zpow_add₀ ell_ne, mul_smul] using z (n + i)) n
  refine ⟨(ℓ : ℚ_[ℓ]) ^ i • (h * teich (tilt x - 1)⁻¹), fun ρ m m' => ?_⟩
  have p := p.trans_le m'.1
  have I : teich (tilt x - 1) * teich (tilt x - 1)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ (by simp [← nnnorm_ne_zero_iff, e]), map_one]
  rw [mul_smul_comm, ← smul_mul_assoc, ← map_smul, show f - fn x * _ = ((slope (ex x) n - fn x) * h - f * (ex x - 1 - teich (tilt x - 1))) * teich (tilt x - 1)⁻¹ by
    linear_combination teich (tilt x - 1)⁻¹ * d - f * I, map_mul, gauss_teich, nnnorm_inv, nnnorm_tilt_sub, e, mul_inv_le_iff₀ (negPower_pos _), mul_assoc]
  refine Valuation.map_sub_le _ ?_ ?_
  · grw [map_mul, (Y ρ m).le, mul_assoc, ← map_mul, ← d, map_mul, b ρ m', ex_sub_le p e.le q.le (by linarith [m'.1])]
  · grw [map_mul, b ρ m', ex_sub_teich p e.le q.le (by linarith [m'.1]), mul_left_comm, ← pw_add]
    exact mul_le_mul' le_rfl (negPower_anti (by linarith [m'.1]))
end Curve

theorem Roots.fn_dvd (h : y ≠ 0) {f : Curve} {k : ℕ} (e : f.frob = ℓ ^ k * f) (o : y.leg f = 0) : fn y ∣ f := Curve.fn_dvd_of h fun i => by
  have s (i : ℤ) : ((ℓ : ℚ_[ℓ]) ^ (i + 1) • y).leg f = 0 ↔ ((ℓ : ℚ_[ℓ]) ^ i • y).leg f = 0 := by
    have h := smul_ne_zero (zpow_ne_zero i Curve.ell_ne) h
    rw [add_comm, zpow_one_add₀ Curve.ell_ne, mul_smul]
    simpa [e, (isLeg (smul_ne_zero Curve.ell_ne h)).ell, Curve.prime.ne_zero] using congr($(leg_frob f h) = 0)
  induction i with
  | zero => simpa
  | succ n i => exact (s _).2 i
  | pred n i => rwa [← s, sub_add_cancel]

end SteinbergForms.Leaf
