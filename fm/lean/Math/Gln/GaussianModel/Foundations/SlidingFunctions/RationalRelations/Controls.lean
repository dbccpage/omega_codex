import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Styles
import Gln.GaussianModel.Foundations.SlidingFunctions.Box.Defs

namespace GaussianFoundations.SlidingFunctions.Relations
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Set Real
variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem exists_coordinate {L : Lin} [World L] {R : Digits L ℓ} (c : Lead R) (N s) {n} (K : Register ℕ (Fin ℓ) (ZMod (ℓ ^ n))) :
    ∃ γ, ∀ (b : Fin s → ℤ_[ℓ]) (a : ℤ) (δ), K.Off δ →
      R.gate γ • c.mark N n b (fun u => a • (K.read u).toAddCircle + δ u) = c.mark N n (Fin.snoc b a) fun u => a • (K.read u).toAddCircle + δ u := by
  have o : K.lift.Off (register ℓ 0 (s + 1) n).read := Boxes.Register.off_read (by simp [Finset.disjoint_left])
  let e (x) := (register ℓ 0 (s + 1) n).read x (.last s)
  refine ⟨K.lift.move e, fun b a δ off => (c.gate ..).trans (congrArg _ (funext fun x => ?_))⟩
  change coefficient 0 n b (pull _ x) + (a • (K.read (pull _ x ∘ .inr)).toAddCircle + δ (pull _ x ∘ .inr)) = _
  have r : K.read (pull (K.lift.move e) x ∘ .inr) = K.read (x ∘ .inr) + e x := Boxes.Register.read_move (o.comp (· (.last s))) x
  rw [r, dependsOn_coefficient 0 n b (y := x) fun i m => Boxes.Register.move_apply e x (by cases i <;> simp_all),
    off.eq (x := pull (K.lift.move e) x ∘ .inr) (y := x ∘ .inr) fun i m => K.lift.move_apply e x (by simpa), coefficient_eq_read, coefficient_eq_read]
  simp [dotProduct, Fin.sum_univ_castSucc, residue_apply, register_read, e, ← map_zsmul]
  abel

theorem norm_exp_sub_le (α : ℂ) {s t r : ℝ} (h : |s| ≤ r) (k : |t| ≤ r) : ‖(α * s).exp - (α * t).exp‖ ≤ exp (‖α‖ * r) * ‖α‖ * |s - t| := by
  refine (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t : ℝ => (α * t).exp)
    (fun x _ => ((hasDerivAt_id x).ofReal_comp.const_mul α).cexp.hasDerivWithinAt) (fun x m => ?_) (abs_le.1 k) (abs_le.1 h)
  grw [norm_mul, Complex.norm_exp_le_exp_norm, ← abs_le.2 m]; simp

theorem exists_shift (Z : Flow) (α : ℂ) {B : ℝ} (one : 1 ≤ B) : ∀ᶠ n : ℕ in atTop, ∀ u : ZMod (ℓ ^ n) → ℂ, (∀ y, ‖u y‖ ≤ B ^ n) →
    ∃ U : Controls ℓ → ℂ, Finitary U ∧ (∀ β : ℂ, ‖β‖ ≤ 1 → IsPlain n fun (ζ : Z) x => (U x * (β * (α * Z.pos ζ).exp)).re) ∧
      ∀ t ∈ Ico (log n ^ 4) (log n ^ 4 + 1), ∃ (K : Register ℕ (Fin ℓ) (ZMod (ℓ ^ n))) (U' : _ → ℂ), K.Off U' ∧
        ∀ x, B ^ n * ‖U x / (α * t).exp - (u (K.read x) + U' x)‖ ≤ 1 := by
  obtain ⟨G, hG⟩ := exists_nat_ge (2 * B ^ 2)
  have G0 : (0 : ℝ) < G := by nlinarith
  have t := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [t.eventually (((isLittleO_pow_log_id_atTop (n := 4)).add (Asymptotics.isLittleO_const_id_atTop 1)).eventuallyLE),
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually ((eventually_ge_atTop (exp ‖α‖ * ‖α‖)).and (eventually_ge_atTop ‖α‖)),
    (tendsto_exp_atTop.comp t).eventually_ge_atTop (G * B * exp ‖α‖ ^ 2 * 2)] with n low ⟨big, big'⟩ huge u le
  obtain ⟨K, -, apart⟩ := exists_controls (ℓ := ℓ) (m := n) (ZMod (ℓ ^ n)) (by simp) ∅
  have ξ0 : 0 ≤ log n ^ 4 := by positivity
  generalize log n ^ 4 = ξ at *
  let f (i : ℕ) (x) := u ((K i).read x) * (α * ↑(ξ + i / G ^ n)).exp
  have dep (s : Finset ℕ) : DependsOn (fun x => ∑ i ∈ s, f i x) (s.biUnion fun i => (K i).digits) := fun x y e =>
    Finset.sum_congr rfl fun i m => by simp only [f, (K i).dependsOn fun a k => e a (Finset.mem_biUnion.2 ⟨i, m, k⟩)]
  refine ⟨_, ⟨_, dep (.range (G ^ n))⟩, fun β β1 ζ ζ' x h k => ?_, fun t ⟨l, r⟩ => ?_⟩
  · have s : √n ≤ n := sqrt_le_iff.2 ⟨by simp, mod_cast Nat.le_self_pow two_ne_zero n⟩
    have : ‖∑ i ∈ .range (G ^ n), f i x‖ ≤ ∑ _ ∈ .range (G ^ n), B ^ n * exp (‖α‖ * n) := norm_sum_le_of_le _ fun i m => by
      have : (i / G ^ n : ℝ) ≤ 1 := div_le_one_of_le₀ (mod_cast (Finset.mem_range.1 m).le) (by positivity)
      simp only [f]
      grw [norm_mul, le, Complex.norm_exp_le_exp_norm, norm_mul, Complex.norm_of_nonneg (by positivity), this, (le_norm_self _).trans low]; simp
    beta_reduce
    grw [← Complex.sub_re, Complex.abs_re_le_norm, ← mul_sub, ← mul_sub, norm_mul, norm_mul, β1, norm_exp_sub_le α (h.trans s) (k.trans s), this,
      sq, exp_nat_mul, ← show _ ≤ exp n from huge]
    simp only [mul_comm ‖α‖ n, exp_nat_mul]
    have := exp_pos ‖α‖
    generalize exp ‖α‖ = E at this
    grw [big']
    exact le_of_eq (by simp; ring)
  let i := ⌊G ^ n * (t - ξ)⌋₊
  have p : 0 ≤ G ^ n * (t - ξ) := mul_nonneg (by positivity) (sub_nonneg.2 l)
  have m : i ∈ Finset.range (G ^ n) := Finset.mem_range.2 ((Nat.floor_lt p).2 (by push_cast; exact mul_lt_of_lt_one_right (by positivity) (by linarith)))
  have near : G ^ n * |ξ + i / G ^ n - t| ≤ 1 := by
    refine le_of_eq_of_le ?_ (Nat.abs_floor_sub_le p)
    rw [← abs_of_pos (pow_pos G0 n), ← abs_mul, abs_of_pos (pow_pos G0 n)]; congr 1; change _ = (i : ℝ) - _; field_simp; ring
  refine ⟨K i, _, .comp ⟨_, fun a m => ?_, dep ((Finset.range (G ^ n)).erase i)⟩ (· / (α * t).exp), fun x => ?_⟩
  · obtain ⟨j, n, m⟩ := Finset.mem_biUnion.1 m
    exact Finset.disjoint_left.1 (apart (Finset.ne_of_mem_erase n)) m
  have e := norm_exp_sub_le α (t := 0) ((le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by nlinarith))).trans near) (by simp)
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero, mul_one, Complex.ofReal_sub, mul_sub α, Complex.exp_sub] at e
  simp only [← Finset.add_sum_erase _ _ m, add_div, add_sub_add_right_eq_sub, f, mul_div_assoc]
  refine le_trans ?_ near
  grw [← mul_sub_one, norm_mul, le, e, big]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hG n) (abs_nonneg _))

end GaussianFoundations.SlidingFunctions.Relations
