import Gln.Reciprocity.FontaineMazur.Boxes.RandomWalk.Drift
import Gln.Reciprocity.FontaineMazur.Boxes.RandomWalk.Kernel
import Gln.Reciprocity.FontaineMazur.Boxes.RandomWalk.DisplacedReadings
import Gln.Reciprocity.FontaineMazur.Boxes.Excess.Main

open Real Filter NumberField FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Boxes.Walk

open Topology

theorem eventually_exists_level (c₁ c₂ : ℝ) {c₃ ρ : ℝ} (h₃ : 0 ≤ c₃) (pos : 0 < ρ) (C e t : ℕ) :
    ∀ᶠ x in atTop, ∃ N : ℕ, t ≤ N ∧ c₁ * exp (x + c₂) ^ C / 2 ^ N ≤ ρ ∧ (c₃ * (N + 2)) ^ e ≤ exp (x - c₂) := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (t : ℝ), eventually_ge_atTop c₂,
    eventually_ge_atTop (2 * c₃), eventually_ge_atTop (2 * (1 + 2 * C) : ℝ),
    tendsto_exp_atTop.eventually (eventually_div_le c₁ pos),
    (isLittleO_pow_exp_atTop (n := 3 * e)).def (exp_pos (-c₂))] with x two ht h₂ hc hC small power
  obtain ⟨N, lower, upper⟩ : ∃ N : ℕ, x ^ 2 ≤ N ∧ N < x ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  refine ⟨N, Nat.cast_le (α := ℝ).1 (by nlinarith), ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)] at small ⊢
    grw [small, h₂, mul_assoc]
    gcongr ρ * ?_
    rw [← exp_log two_pos, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_le_exp]
    have half : 1 / 2 ≤ log 2 := by linarith [log_two_gt_d9]
    grw [← half, ← lower]
    nlinarith
  · rw [norm_of_nonneg (by positivity), norm_of_nonneg (by positivity), ← exp_add, neg_add_eq_sub, pow_mul] at power
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ e) power
    grw [show (N : ℝ) + 2 ≤ 2 * x ^ 2 by nlinarith]
    nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg x)]

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} {L : AdicRep Γ B} {R : L.Reader}

theorem eventually_norm_box_sq_le {ι β a} (h : R.IsRealVector W ι β a) (t e : ℕ) (𝒮 : Type) [Finite 𝒮] [Nonempty 𝒮]
    {K : ℝ} (hK : 0 ≤ K) : ∀ᶠ x in atTop, ∃ N : ℕ, t ≤ N ∧ ((N : ℝ) + 2) ^ e ≤ exp x ∧
      ∀ S : W.Stage, S.level ≤ L.kernel N → S.HasVariation → ∀ κ : 𝒮 → ℝ → ℂ, (∀ z, IsKernel K (κ z)) →
      ∀ {b y : ℝ}, 0 < b → x ≤ y → ∀ γ, ‖R.box S t N b (exp y) γ‖ ^ 2 ≤
        ‖S.centre (fun u g => R.sloped ι S.toPoints t N g fun z => meanSlope β (κ z) (a g) x u) b (exp y) γ‖ ^ 2 + 1 := by
  have := Fintype.ofFinite ((Γ ⧸ L.coarse) × 𝒮)
  obtain ⟨w, hw⟩ := R.exists_weight_le
  have weight (g) : (R.weight g : ℝ) ≤ w := mod_cast hw g
  obtain ⟨A, bound⟩ := h.bounded
  have hA := (norm_nonneg _).trans (bound 1 0)
  have out (g : Γ) : a (g : Γ ⧸ L.coarse).out = a g := by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul L.coarse g
    rw [hk, ← h.coarse_mul _ (L.normal.conj_mem k k.2 g) g, inv_mul_cancel_right]
  have hω : Tendsto (fun s => w * B.modulus (‖B.radix ^ t‖ * s)) (𝓝 0) (𝓝 0) :=
    have := B.continuous_modulus
    Continuous.tendsto' (by fun_prop) 0 0 (by simp [B.modulus_zero])
  obtain ⟨m, _, θ, Λ₀, y₀, hθ, walk⟩ := exists_walk (W := W) (J := (Γ ⧸ L.coarse) × 𝒮) (A := w * √(t * B.unit))
    (r := exp (|β| * 1) * (|β| * (K * A) + K * A)) (n := 2 * K + 3) (by positivity) (by positivity) (by positivity)
    hω one_pos
  obtain ⟨ρ, hρ, near⟩ := exists_radius hω hθ
  obtain ⟨c₁, C, vector⟩ := exists_vector h
  obtain ⟨c₃, marking, one, large⟩ := ((eventually_isMarking (W := W) (R := R) (𝒮 := 𝒮) t m).and
    ((eventually_ge_atTop 1).and (eventually_ge_atTop Λ₀))).exists
  filter_upwards [eventually_exists_level c₁ (K + 3) (zero_le_one.trans one) hρ C (W.exponent + e) t,
    eventually_ge_atTop y₀, (eventually_all_finset W.bad).2 fun q _ => eventually_ge_atTop (log q + K + 3)]
    with x ⟨N, le, tiny, far⟩ hx good
  have hN : (1 : ℝ) ≤ N + 2 := by linarith [N.cast_nonneg (α := ℝ)]
  have power {k} (hk : k ≤ W.exponent + e) := (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le one hN) hk).trans far
  refine ⟨N, le, (pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) one) e).trans
    ((power le_add_self).trans (exp_le_exp.2 (by linarith))), fun S level variation κ kernel b y hb hy γ => ?_⟩
  have zero {p : ℕ} (hp : p.Prime) (not : p ∉ window (2 * K + 3) (exp (x - K - 1))) {u} (hu : u ∈ Set.Ico (0 : ℝ) 1) (z) :
      κ z (x + u - log p) = 0 := (kernel z).eq_zero _ (by
    contrapose! not
    rw [abs_lt] at not
    exact mem_window_exp.2 ⟨hp, by linarith [hu.1], by linarith [hu.2]⟩)
  have abs {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) : |u| ≤ 1 := abs_le.2 ⟨by linarith [hu.1], hu.2.le⟩
  have jump (p : ℕ) {u u'} (hu : u ∈ Set.Ico (0 : ℝ) 1) (hu' : u' ∈ Set.Ico (0 : ℝ) 1) (g z) :=
    norm_exp_smul_sub_le (β := β) (K := K * A) (c' := κ z (x + u' - log p) * a g p) (abs hu) (abs hu')
      (norm_mul_le_of_le ((kernel z).norm_le (x + u - log p)) (bound g p)) (by
        rw [← sub_mul, mul_right_comm]
        exact norm_mul_le_of_le (by simpa using (kernel z).norm_sub_le (x + u - log p) (x + u' - log p)) (bound g p))
  have key := walk variation (x := fun c g => R.sloped ι S.toPoints t N g fun z => c (g, z))
    (D := fun p u j => exp (β * u) • (κ j.2 (x + u - log p) * a j.1.out p)) (a := x - K - 1) ?walk
    (fun c => marking S le level fun i g z => B.toTorus (Pi.single ι (c i (g, z))))
    (large.trans (le_mul_of_one_le_right (by positivity) hN)) ((power le_self_add).trans (exp_le_exp.2 (by linarith)))
    hb (hx.trans hy) (by linarith) (F := fun u j => meanSlope β (κ j.2) (a j.1.out) x u) ?drift γ
  case drift =>
    intro u hu
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, meanSlope, smoothMean]
    rw [tsum_eq_sum (s := window (2 * K + 3) (exp (x - K - 1))) fun p not => ?_, Finset.smul_sum]
    · exact Finset.sum_congr rfl fun p hp => by rw [if_pos (mem_window.1 hp).1, smul_comm]
    · exact ite_eq_right_iff.2 fun hp => by rw [zero hp not hu, zero_mul, smul_zero]
  case walk =>
    refine ⟨fun c g => (R.norm_displaced_le _ le g _).trans (mul_le_mul_of_nonneg_right (weight g) (by positivity)),
      fun c c' g => dist_displaced_le R _ le (weight g) fun z => ⟨Pi.single ι ((c' - c) (g, z)), ?_, ?_⟩,
      fun p u hu => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (jump p hu hu _ _).1.trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)),
      fun p u hu u' hu' => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (jump p hu hu' _ _).2,
      fun p hp not u hu => funext fun j => by rw [zero hp not hu, zero_mul, smul_zero]; rfl, fun y hy γ j => ?_⟩
    · rw [← map_add, ← Pi.single_add, Pi.sub_apply, add_sub_cancel]
    · rw [Pi.norm_single, norm_sub_rev c]
      exact norm_le_pi_norm _ _
    choose f hf using fun z => vector N γ⁻¹ ((j * exp (-(β * y))) • κ z (x - y))
    obtain ⟨σ, hσ⟩ := exists_perm R S.toPoints le f
    refine ⟨σ, fun p hp v c => ?_⟩
    obtain ⟨prime, p₁, p₂⟩ := mem_window_exp.1 hp
    have p_pos : (0 : ℝ) < p := mod_cast prime.pos
    simp only [AdicRep.Reader.sloped, hσ]
    refine (dist_displaced_le R _ le (weight _) fun z => ?_).trans (near ρ hρ.le le_rfl)
    obtain ⟨error, eq, small⟩ := hf z (S.isFrob prime (fun bad => by linarith [good p bad, hy.1]) v)
    refine ⟨error, ?_, small.trans (le_trans ?_ tiny)⟩
    · rw [eq, ← add_assoc, ← map_add, ← Pi.single_add]
      congr 3
      simp only [Pi.add_apply, Pi.smul_apply, out]
      rw [show x + (log p - y) - log p = x - y by ring, smul_mul_smul_comm, smul_smul, rpow_def_of_pos p_pos,
        mul_assoc, ← exp_add]
      congr 4
      ring
    · gcongr
      exact (log_le_iff_le_exp p_pos).1 (by linarith [hy.2])
  rw [← norm_centre_undisplaced (𝒮 := 𝒮) R S le hb]
  simpa only [AdicRep.Reader.sloped, out, Pi.zero_apply, Pi.single_zero, map_zero] using key

end FontaineMazurTheory.Boxes.Walk

namespace FontaineMazurTheory.Boxes.AdicRep.Reader

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} {L : AdicRep Γ B} {R : L.Reader}

theorem IsIntegral.exists_le_norm_sloped (h : R.IsIntegral W) :
    ∃ C > (0 : ℝ), ∀ {ι β a}, R.IsRealVector W ι β a → ∀ (t : ℕ) (𝒮 : Type) [Finite 𝒮] [Nonempty 𝒮] (K : ℝ),
      ∀ᶠ x in atTop, ∀ᶠ N in atTop, ∀ S : W.Stage, S.level ≤ L.kernel N → S.HasVariation →
      ∀ κ : 𝒮 → ℝ → ℂ, (∀ z, IsKernel K (κ z)) → ∀ {b X : ℝ}, 0 < b → exp x ≤ X → ∀ γ,
        R.total ^ 2 * (t * B.unit) / L.rank - C * (t : ℝ) ^ (3 / 4 : ℝ) ≤
          ‖S.centre (fun u g => R.sloped ι S.toPoints t t g fun z => meanSlope β (κ z) (a g) x u) b X γ‖ ^ 2 := by
  obtain ⟨C, box⟩ := h.le_norm_box_sq
  obtain ⟨w, hw⟩ := R.exists_weight_le
  have weight (g) : (R.weight g : ℝ) ≤ w := mod_cast hw g
  have error := B.error_nonneg 0
  refine ⟨C + 1 + 32 * w ^ 2 * √B.unit * B.error 0, by positivity, fun {ι β a} real t 𝒮 _ _ K => ?_⟩
  filter_upwards [Walk.eventually_norm_box_sq_le real t C 𝒮 (abs_nonneg K)] with x ⟨N, le, far, walk⟩
  filter_upwards [eventually_ge_atTop N] with N' le' S level variation κ kernel b X hb hX γ
  obtain ⟨y, rfl⟩ : ∃ y, exp y = X := ⟨_, exp_log ((exp_pos x).trans_le hX)⟩
  replace level := level.trans (L.kernel_anti le')
  rcases t.eq_zero_or_pos with rfl | pos
  · exact le_trans (by simp) (sq_nonneg _)
  have one : (1 : ℝ) ≤ t := mod_cast pos
  have first := box S level pos le hb (far.trans hX) γ
  have second := walk S level variation κ (fun z => (kernel z).mono (le_abs_self K)) hb (exp_le_exp.1 hX) γ
  have root : √(t * B.unit) ≤ (t : ℝ) ^ (3 / 4 : ℝ) * √B.unit := by
    rw [sqrt_mul (by positivity), sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le one (by norm_num)) (by positivity)
  have third := Walk.norm_centre_level_le R S le weight
    (fun u g z => B.toTorus (Pi.single ι (meanSlope β (κ z) (a g) x u))) hb y γ
  replace third := sq_le_sq_add_of_le (A := w * ((t : ℝ) ^ (3 / 4 : ℝ) * √B.unit)) (le := third)
    (EuclideanCone.norm_nonneg _) (EuclideanCone.norm_nonneg _) (by positivity)
    (S.norm_centre_le_four_mul (fun u g => (R.norm_displaced_le _ le g _).trans
      (mul_le_mul (weight g) root (by positivity) (by positivity))) hb (exp_pos y) γ)
  simp only [sloped] at second ⊢
  rw [mul_div_right_comm]
  linarith [one_le_rpow one (z := 3 / 4) (by norm_num)]

end FontaineMazurTheory.Boxes.AdicRep.Reader
