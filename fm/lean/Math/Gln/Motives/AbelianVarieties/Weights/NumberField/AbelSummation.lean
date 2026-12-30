import Gln.Motives.AbelianVarieties.Weights.NumberField.Places

noncomputable section
namespace Weights.Field
open Weights.Statement Filter Asymptotics Finset

def Root (f : ℕ → ℂ) : Prop := ∃ C : ℕ, f =O[atTop] fun N : ℕ => √N * Real.log N ^ C

theorem root_iff {f : ℕ → ℂ} : Root f ↔ ∀ᶠ C : ℕ in atTop, f =O[atTop] fun N : ℕ => √N * Real.log N ^ C := by
  refine ⟨fun ⟨C, h⟩ => (eventually_ge_atTop C).mono fun C' le => h.trans (.of_norm_eventuallyLE ?_), Eventually.exists⟩
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with N hN
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr

theorem Root.add {f g : ℕ → ℂ} (hf : Root f) (hg : Root g) : Root fun N => f N + g N :=
  root_iff.2 (((root_iff.1 hf).and (root_iff.1 hg)).mono fun _ h => h.1.add h.2)

theorem Root.const_mul {f : ℕ → ℂ} (hf : Root f) (c : ℂ) : Root fun N => c * f N := hf.imp fun _ h => h.const_mul_left c

theorem Root.congr {f g : ℕ → ℂ} (hf : Root f) (h : ∀ᶠ N in atTop, f N = g N) : Root g :=
  hf.imp fun _ hf => hf.congr' h .rfl

theorem root_const (c : ℂ) : Root fun _ => c :=
  ⟨0, by simpa [Function.comp_def] using ((isLittleO_const_id_atTop c).comp_tendsto
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).isBigO⟩

theorem root_sum {I : Type} (s : Finset I) {f : I → ℕ → ℂ} (h : ∀ i, Root (f i)) : Root fun N => ∑ i ∈ s, f i N := by
  induction s using Finset.cons_induction with
  | empty => exact root_const 0
  | cons i s hi ih => simpa only [sum_cons] using (h i).add ih

theorem abel_bound {c : ℕ → ℝ} {θ B : ℝ} (hθ : 0 ≤ θ) (hB : 0 ≤ B) (N : ℕ)
    (h : ∀ n ≤ N, |∑ m ∈ Ioc 0 n, c m| ≤ B * (n : ℝ) ^ θ * √n) :
    |∑ m ∈ Ioc 0 N, c m / (m : ℝ) ^ θ - (∑ m ∈ Ioc 0 N, c m) / (N : ℝ) ^ θ| ≤ 3 * B * θ * √N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Ioc_succ_top N.zero_le, sum_Ioc_succ_top N.zero_le]
    obtain rfl | pos := N.eq_zero_or_pos
    · simp; positivity
    replace ih := ih fun n hn => h n (by omega)
    replace h := h N N.le_succ
    generalize ∑ m ∈ Ioc 0 N, c m = S at *
    generalize ∑ m ∈ Ioc 0 N, c m / (m : ℝ) ^ θ = T at *
    push_cast
    have N1 : (1 : ℝ) ≤ N := mod_cast pos
    generalize (N : ℝ) = x at *
    have x0 : 0 < x := by linarith
    have le1 : (x / (x + 1)) ^ θ ≤ 1 := Real.rpow_le_one (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity)) hθ
    have le2 : 1 - (x / (x + 1)) ^ θ ≤ θ / x := by
      have q0 : 0 < x / (x + 1) := by positivity
      have h1 := mul_le_mul_of_nonneg_right (Real.one_sub_inv_le_log_of_pos q0) hθ
      rw [show (1 - (x / (x + 1))⁻¹) * θ = -(θ / x) by field_simp; ring] at h1
      rw [Real.rpow_def_of_pos q0]
      linarith [Real.add_one_le_exp (Real.log (x / (x + 1)) * θ)]
    have le3 : √x / x ≤ 3 * (√(x + 1) - √x) := by
      have a := Real.sq_sqrt x0.le
      have : √x + √x / x / 3 ≤ √(x + 1) := Real.le_sqrt_of_sq_le (by field_simp; rw [a]; nlinarith)
      linarith
    have hS : |S / x ^ θ| ≤ B * √x := by
      rw [abs_div, abs_of_pos (a := x ^ θ) (by positivity), div_le_iff₀ (by positivity)]
      linarith
    calc _ = |T - S / x ^ θ + S / x ^ θ * (1 - (x / (x + 1)) ^ θ)| := by
          rw [Real.div_rpow x0.le (by positivity)]
          congr 1
          field_simp
          ring
      _ ≤ 3 * B * θ * √x + B * √x * (θ / x) := by
          refine (abs_add_le _ _).trans (add_le_add ih ?_)
          rw [abs_mul, abs_of_nonneg (sub_nonneg.2 le1)]
          exact mul_le_mul hS le2 (sub_nonneg.2 le1) (by positivity)
      _ = 3 * B * θ * √x + B * θ * (√x / x) := by ring
      _ ≤ 3 * B * θ * √x + B * θ * (3 * (√(x + 1) - √x)) := by gcongr
      _ = _ := by ring

theorem root_div {c : ℕ → ℝ} {θ : ℝ} {C : ℕ} (hθ : 0 ≤ θ)
    (h : (fun N => ∑ m ∈ Ioc 0 N, c m) =O[atTop] fun N : ℕ => (N : ℝ) ^ (θ + 1 / 2) * Real.log N ^ C) :
    Root fun N => (∑ m ∈ Ioc 0 N, c m / (m : ℝ) ^ θ : ℝ) := by
  obtain ⟨B, B0, hB⟩ := bound_of_isBigO_nat_atTop (h.trans (k := fun N : ℕ =>
    (N : ℝ) ^ (θ + 1 / 2) * max 1 (Real.log N) ^ C) (.of_norm_le fun N => by
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      exact le_max_right _ _))
  refine ⟨C, .of_bound (3 * B * θ + B) ?_⟩
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    eventually_gt_atTop 0] with N (hN : 1 ≤ Real.log N) N0
  have all (n) (le : n ≤ N) : |∑ m ∈ Ioc 0 n, c m| ≤ B * Real.log N ^ C * (n : ℝ) ^ θ * √n := by
    obtain rfl | pos := n.eq_zero_or_pos
    · simp
    calc _ ≤ B * ‖(n : ℝ) ^ (θ + 1 / 2) * max 1 (Real.log n) ^ C‖ := hB (by positivity)
      _ ≤ B * ((n : ℝ) ^ (θ + 1 / 2) * Real.log N ^ C) := by
        rw [Real.norm_of_nonneg (by positivity)]
        gcongr
        exact max_le hN (by gcongr)
      _ = _ := by rw [Real.rpow_add (by positivity), Real.sqrt_eq_rpow]; ring
  have h1 := abel_bound hθ (by positivity) N all
  have h2 : |(∑ m ∈ Ioc 0 N, c m) / (N : ℝ) ^ θ| ≤ B * Real.log N ^ C * √N := by
    rw [abs_div, abs_of_pos (a := (N : ℝ) ^ θ) (by positivity), div_le_iff₀ (by positivity)]
    linarith [all N le_rfl]
  rw [Complex.norm_real, Real.norm_of_nonneg (r := _ * _) (by positivity), Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (∑ m ∈ Ioc 0 N, c m / (m : ℝ) ^ θ) ((∑ m ∈ Ioc 0 N, c m) / (N : ℝ) ^ θ)]

theorem power_sum (k N : ℕ) : |(N : ℝ) ^ (k + 1) / (k + 1) - ∑ m ∈ Ioc 0 N, (m : ℝ) ^ k| ≤ (N : ℝ) ^ k := by
  have mono : MonotoneOn (fun x : ℝ => x ^ k) (Set.Icc 0 (0 + N)) := fun x hx y _ le => pow_le_pow_left₀ hx.1 le k
  have h1 := mono.sum_le_integral
  have h2 := mono.integral_le_sum
  have h3 := (sum_range_succ (fun m : ℕ => (m : ℝ) ^ k) N).symm.trans (sum_range_succ' _ N)
  have h4 : ∑ m ∈ Ioc 0 N, (m : ℝ) ^ k = ∑ m ∈ range N, ((m + 1 : ℕ) : ℝ) ^ k := by
    clear * -
    induction N with
    | zero => rfl
    | succ N ih => rw [sum_Ioc_succ_top N.zero_le, sum_range_succ, ih]
  simp only [zero_add, integral_pow, zero_pow k.add_one_ne_zero, sub_zero] at h1 h2
  rw [h4, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h2)]
  linarith [show (0 : ℝ) ≤ ((0 : ℕ) : ℝ) ^ k by positivity]

theorem primesLE_eq (N : ℕ) : Nat.primesLE N = (Ioc 0 N).filter Nat.Prime := by
  ext p
  simp only [Nat.mem_primesLE, mem_filter, mem_Ioc]
  exact ⟨fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

theorem floor_half (w : ℕ) : ⌊(w / 2 : ℝ)⌋₊ = w / 2 := mod_cast Nat.floor_div_eq_div (K := ℝ) w 2

theorem root_of_cancels {a : ℕ → ℤ} {w : ℕ} {r : ℝ} (h : Cancels a (w / 2) r) : Root fun N =>
    ∑ p ∈ Nat.primesLE N, a p * (Real.log p / (p : ℝ) ^ (w / 2 : ℝ) : ℝ) - (if Even w then r else 0 : ℝ) * (N : ℂ) := by
  obtain ⟨C, h⟩ := h
  replace h := h.comp_tendsto tendsto_natCast_atTop_atTop
  simp only [Function.comp_def, Nat.floor_natCast, floor_half] at h
  set r' := if Even w then r else 0 with hr
  have small (k : ℕ) (hk : (k : ℝ) ≤ w / 2 + 1 / 2) :
      (fun N : ℕ => (N : ℝ) ^ k) =O[atTop] fun N : ℕ => (N : ℝ) ^ (w / 2 + 1 / 2 : ℝ) * Real.log N ^ C := by
    refine .of_norm_eventuallyLE ?_
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
      eventually_ge_atTop 1] with N (hN : 1 ≤ Real.log N) N1
    rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le (mod_cast N1) hk).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hN))
  have main : (fun N : ℕ => r * (N : ℝ) ^ (w / 2 + 1) / ((w / 2 : ℕ) + 1) - r' * ∑ m ∈ Ioc 0 N, (m : ℝ) ^ (w / 2 : ℝ))
      =O[atTop] fun N : ℕ => (N : ℝ) ^ (w / 2 + 1 / 2 : ℝ) * Real.log N ^ C := by
    obtain ⟨k, rfl | rfl⟩ := w.even_or_odd'
    · refine (((IsBigO.of_norm_le (power_sum k)).trans (small k (by push_cast; linarith))).const_mul_left r).congr_left fun N => ?_
      simp [hr]
      ring
    · refine ((small (k + 1) (by push_cast; linarith)).const_mul_left (r / (k + 1))).congr_left fun N => ?_
      simp [hr, show (2 * k + 1) / 2 = k by omega]
      ring
  refine (root_div (θ := w / 2) (C := C) (c := fun m => (if m.Prime then a m * Real.log m else 0) - r' * (m : ℝ) ^ (w / 2 : ℝ))
    (by positivity) ((h.add main).congr_left fun N => ?_)).congr (.of_forall fun N => ?_)
  · rw [sum_sub_distrib, ← mul_sum, primesLE_eq, sum_filter]
    ring
  · rw [sum_congr rfl (g := fun m : ℕ => (if m.Prime then a m * (Real.log m / (m : ℝ) ^ (w / 2 : ℝ)) else 0) - r') fun m hm => by
      have := (mem_Ioc.1 hm).1
      split_ifs <;> field_simp
      ring]
    rw [sum_sub_distrib, ← sum_filter, ← primesLE_eq]
    simp [mul_comm]

variable {K : Type} [Field K] [NumberField K]

theorem sum_places {g : Place K → ℂ} {h : ℕ → ℂ} {m : ℂ} (hg : g =O[cofinite] fun v => Real.log (ResidueFieldSize v))
    (eq : ∀ᶠ p in atTop, ∑ v ∈ ofNorm K p, g v = h p) (root : Root fun N => ∑ p ∈ Nat.primesLE N, h p - m * N) :
    ∃ C : ℕ, (fun x : ℝ => (∑ᶠ (v : Place K) (_ : ResidueFieldSize v ≤ x), g v) - m * x) =O[atTop] fun x : ℝ => √x * Real.log x ^ C := by
  let s (N : ℕ) := (finite_placeNorm_le₂ K N).toFinset
  have mem {N v} : v ∈ s N ↔ ResidueFieldSize v ≤ N := Set.Finite.mem_toFinset _
  obtain ⟨B, B0, hB⟩ := bound_of_isBigO_cofinite hg
  have high : Root fun N => ∑ v ∈ s N with ¬ (ResidueFieldSize v).Prime, g v := by
    refine ⟨1, isBigO_of_le' (c := Module.finrank ℚ K * B) _ fun N => ?_⟩
    have card : #{v ∈ s N | ¬ (ResidueFieldSize v).Prime} ≤ Module.finrank ℚ K * #(Ioc 0 N.sqrt) := by
      refine card_le_mul_card_image_of_maps_to (f := below) (fun v hv => ?_) _
        fun p _ => card_le_finrank fun v hv => (mem_filter.1 hv).2
      rw [mem_filter, mem, placeNorm_eq_below_pow] at hv
      refine mem_Ioc.2 ⟨(below_prime v).pos, Nat.le_sqrt'.2 ((Nat.pow_le_pow_right (below_prime v).pos ?_).trans hv.1)⟩
      have : resDegree v ≠ 1 := fun e => hv.2 (by simpa [e] using below_prime v)
      have := resDegree_pos v
      omega
    rw [Nat.card_Ioc, Nat.sub_zero] at card
    calc _ ≤ ∑ v ∈ s N with ¬ (ResidueFieldSize v).Prime, B * Real.log N := norm_sum_le_of_le _ fun v hv => by
          have h2 := two_le_norm_place v
          have pos : 0 < Real.log (ResidueFieldSize v) := Real.log_pos (mod_cast h2)
          refine (hB pos.ne').trans ?_
          rw [Real.norm_of_nonneg pos.le]
          gcongr
          exact mem.1 (mem_filter.1 hv).1
      _ ≤ Module.finrank ℚ K * N.sqrt * (B * Real.log N) := by
          rw [sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast card
      _ ≤ Module.finrank ℚ K * √N * (B * Real.log N) := by gcongr; exact Real.nat_sqrt_le_real_sqrt
      _ = _ := by rw [Real.norm_of_nonneg (by positivity)]; ring
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 eq
  have few : Root fun N => ∑ p ∈ Nat.primesLE N, (∑ v ∈ ofNorm K p, g v - h p) :=
    (root_const _).congr <| (eventually_ge_atTop N₀).mono fun N le => sum_subset (Nat.primesLE_mono le) fun p hp np =>
      sub_eq_zero.2 (hN₀ p (le_of_not_ge fun l => np (Nat.mem_primesLE.2 ⟨l, (Nat.mem_primesLE.1 hp).2⟩)))
  have all : Root fun N => ∑ v ∈ s N, g v - m * N := by
    refine ((high.add few).add root).congr (.of_forall fun N => ?_)
    have : ∑ p ∈ Nat.primesLE N, ∑ v ∈ ofNorm K p, g v = ∑ v ∈ s N with (ResidueFieldSize v).Prime, g v := by
      classical
      rw [← sum_biUnion fun p _ q _ ne => disjoint_left.2 fun v a b => ne ((mem_ofNorm.1 a).symm.trans (mem_ofNorm.1 b))]
      congr 1
      ext v
      simp [mem, Nat.mem_primesLE]
    rw [sum_sub_distrib, this, ← sum_filter_add_sum_filter_not (s N) fun v => (ResidueFieldSize v).Prime]
    ring
  obtain ⟨C, h1, h2⟩ := ((root_iff.1 all).and (root_iff.1 (root_const m))).exists
  have floor : (fun x : ℝ => √⌊x⌋₊ * Real.log ⌊x⌋₊ ^ C) =O[atTop] fun x : ℝ => √x * Real.log x ^ C := by
    refine .of_norm_eventuallyLE ((eventually_ge_atTop 1).mono fun x hx => ?_)
    have := Nat.floor_le (zero_le_one.trans hx)
    have := Nat.floor_pos.2 hx
    dsimp only
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
  have frac : (fun x : ℝ => m * (⌊x⌋₊ - x : ℝ)) =O[atTop] fun _ => m := by
    refine .of_bound' ((eventually_ge_atTop 0).mono fun x hx => ?_)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_of_le_one_right (norm_nonneg m) (Nat.abs_floor_sub_le hx)
  refine ⟨C, (((h1.comp_tendsto tendsto_nat_floor_atTop).add
    (frac.trans (h2.comp_tendsto tendsto_nat_floor_atTop))).trans floor).congr' ?_ .rfl⟩
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [finsum_cond_eq_sum_of_cond_iff g (t := s ⌊x⌋₊) fun _ => by rw [mem, Nat.le_floor_iff hx]]
  simp only [Function.comp_apply]
  push_cast
  ring

end Weights.Field
