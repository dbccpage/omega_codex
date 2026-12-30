import Gln.Reciprocity.FontaineMazur.Traces.Barycentre
import Gln.Reciprocity.FontaineMazur.Traces.PrimesInIntervals

noncomputable section

open Finset Filter Real CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Traces

variable {Ω : Type} [Finite Ω] [Nonempty Ω]

namespace Points.Pairing

variable {P : Points} (β : P.Pairing) [β.IsLocal]

theorem pair_add_mass_le (y x : P.Point Ω) : β.pair y x + P.mass x ≤ β.pair (y ∔ P.whole Ω) x := by
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨t, ne, small⟩ := exists_norm_sq_div_le x pos
  have far := dist_smul_mul_le (x := P.whole Ω) le_rfl x (pos_iff_ne_zero.2 ne)
  have four := β.four_points_dist y (y ∔ P.whole Ω) x (t • P.whole Ω)
  have (z : P.Point Ω) : β.pair z (t • P.whole Ω) = t * P.mass z := by
    simpa only [zero_coneAdd, β.pair_zero, zero_add] using β.pair_coneAdd_smul_whole z 0 t
  rw [this, this, dist_self_coneAdd, P.mass_coneAdd, P.mass_whole] at four
  rw [P.whole_inner, P.norm_whole_sq] at far
  linarith

theorem pairingDist_coneAdd_whole_le (x x' : P.Point Ω) :
    β.dis (x ∔ P.whole Ω) (x' ∔ P.whole Ω) ≤ β.dis x x' := by
  refine sqrt_le_sqrt ?_
  simp only [norm_coneAdd_sq, β.pair_coneAdd_whole, P.inner_whole, P.mass_coneAdd, P.mass_whole,
    P.norm_whole_sq]
  linarith [β.pair_add_mass_le x x']

end Points.Pairing

namespace Model

variable (M : Model) (σ : ∀ p, M.Place p → Equiv.Perm Ω) {x h h' : M.Point Ω} {first C : ℕ}
  {γ Λ P e e' b X ν ε T : ℝ}

theorem eta_smul (x : M.Point Ω) {a : ℝ≥0} (ha : 0 < a) (w : ℝ) (hb : 0 < b) (hX : 0 < X) :
    M.eta σ (a • x) w b X = a • M.eta σ x w (a * b) X := by
  refine (M.isBarycentre_eta σ _ w hb hX).unique ?_
  have := (M.isBarycentre_eta σ x w (b := a * b) (by positivity) hX).smul ha
  rw [mul_assoc, mul_div_cancel_left₀ _ (by positivity)] at this
  simpa only [M.relabel_smul] using this

theorem norm_eta_le_four_mul (x : M.Point Ω) (hb : 0 < b) (hX : 0 < X) :
    ‖M.eta σ x 1 b X‖ ≤ 4 * ‖x‖ :=
  ((M.isBarycentre_eta σ x 1 hb hX).norm_le fun _ _ _ => (M.norm_relabel _ x).le).trans
    (mul_le_mul_of_nonneg_right (Window.weight_le_four le_rfl hX) (EuclideanCone.norm_nonneg x))

theorem height_eta_le_four_mul (le : ‖x‖ ≤ T) (hb : 0 < b) (hX : 0 < X) :
    M.HeightLE (M.eta σ x 1 b X) (4 * b * X * T ^ 2) := by
  refine M.height_mono ((M.isBarycentre_eta σ x 1 hb hX).heightLE
    fun _ _ _ => (M.norm_relabel _ x).trans_le le) ?_
  have := Window.weight_nonneg (window 1 X)
  grw [mul_pow, Window.weight_le_four le_rfl hX]
  linarith

theorem mass_eta_eq_weight_mul (x : M.Point Ω) (hb : 0 < b) (hX : 0 < X) :
    M.mass (M.eta σ x 1 b X) = weight (window 1 X) * M.mass x := by
  simp [(M.isBarycentre_eta σ x 1 hb hX).mass_eq]

structure Fibres (first : ℕ) (P e : ℝ) (x : M.Point Ω) : Prop where
  one_le : 1 ≤ P
  exists_fibre : ∀ {b ν : ℝ}, 0 < b → 0 < ν → ∃ (h : M.Point Ω) (exceptions : Finset ℕ),
    M.HeightLE h (b * P * (1 + ν) * ‖x‖ ^ 2) ∧ ∑ p ∈ exceptions, log p ≤ P * (1 + ν⁻¹) ∧
    ∀ p : ℕ, p.Prime → first ≤ p → p ∉ exceptions →
      𝔼 v, (M.atDepth v (b * ν / P)).dis (M.eta σ x 1 b (p * ν)) (M.relabel (σ p v) h) ≤ e
  of_large : ∀ {b ν δ : ℝ} {p : ℕ} (j : ℕ), 0 < b → P ≤ ν → p.Prime → first ≤ p → 0 < δ →
    δ ≤ b * ν / P → 𝔼 v, (M.atDepth v δ).dis (M.eta σ x 1 b (p ^ j * ν))
      (M.relabel (σ p v ^ j) (M.eta σ x 1 b ν)) ≤ e

structure IsFibre (η : ℝ → M.Point Ω) (e ν : ℝ) (h : M.Point Ω) : Prop where
  pos : 0 < ν
  height : ∃ c, M.HeightLE h c
  near : ∃ δ > 0, ∀ᶠ p : ℕ in atTop, p.Prime →
    𝔼 v, (M.atDepth v δ).dis (η (p * ν)) (M.relabel (σ p v) h) ≤ e

variable {M σ}

theorem HasFibres.fibres_smul (hF : M.HasFibres C first γ σ x) (two : 2 ≤ γ) (le : γ ≤ Λ)
    (hP : Λ ^ (2 * C) ≤ P) {a : ℝ≥0} (ha : 0 < a) (he : ‖a • x‖ / Λ ≤ e) :
    M.Fibres σ first P e (a • x) := by
  have one : 1 ≤ Λ := by linarith
  have := log_nonneg one
  have power : Λ ^ C ≤ P := (pow_le_pow_right₀ one (by omega)).trans hP
  have oneP : 1 ≤ P := (one_le_pow₀ one).trans power
  have conductor : (γ + log Λ) ^ C ≤ P := by
    grw [← hP, pow_mul]
    gcongr
    nlinarith [log_le_self (zero_le_one.trans one)]
  have scale {b ν δ : ℝ} {p : ℕ} {y z : M.Point Ω} {τ : M.Place p → Equiv.Perm Ω} (hb : 0 < b)
      (hν : 0 < ν) (pos : 0 < δ) (hδ : δ ≤ b * ν / P)
      (h : 𝔼 v, (M.atDepth v (a * b * ν / (γ + log Λ) ^ C)).dis y (M.relabel (τ v) z) ≤ ‖x‖ / Λ) :
      𝔼 v, (M.atDepth v δ).dis (a • y) (M.relabel (τ v) (a • z)) ≤ e := by
    simp only [M.relabel_smul, M.atDepth_dis_smul, ← mul_expect]
    grw [← he, EuclideanCone.norm_smul, mul_div_assoc, ← h]
    gcongr with v
    refine M.atDepth_dis_mono v (by positivity) ?_ ..
    grw [hδ, ← conductor, mul_assoc, mul_div_assoc (a : ℝ)]
  refine ⟨oneP, fun {b ν} hb hν => ?_, fun {b ν δ p} j hb hν prime first pos hδ => ?_⟩
  · obtain ⟨h, E, height, few, near⟩ :=
      hF.exists_fibre (b := a * b) le (inv_le_one_of_one_le₀ one) le_rfl (by positivity) hν
    refine ⟨a • h, E, M.height_mono (M.height_smul height a) ?_, by grw [few, power],
      fun p prime first out => ?_⟩
    · grw [power, EuclideanCone.norm_smul]
      linarith
    · have := prime.pos
      rw [M.eta_smul σ x ha 1 hb (by positivity)]
      exact scale hb hν (by positivity) le_rfl (by simpa using near p prime first out 1 le_rfl)
  · have := prime.pos
    have posν : 0 < ν := by linarith
    rw [M.eta_smul σ x ha 1 hb (by positivity), M.eta_smul σ x ha 1 hb posν]
    refine scale hb posν pos hδ ?_
    obtain rfl | hj := j.eq_zero_or_pos
    · simpa using div_nonneg (EuclideanCone.norm_nonneg x) (zero_le_one.trans one)
    · exact hF.of_large le (inv_le_one_of_one_le₀ one) le_rfl (by positivity) (power.trans hν) p
        prime first j hj

theorem Fibres.isFibre_eta (hF : M.Fibres σ first P e x) (hb : 0 < b) (le : P ≤ ν) :
    M.IsFibre σ (M.eta σ x 1 b) e ν (M.eta σ x 1 b ν) := by
  have := hF.one_le
  have pos : 0 < ν := by linarith
  refine ⟨pos, ⟨_, M.height_eta_le_four_mul σ le_rfl hb pos⟩, b * ν / P, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop first] with p first prime
  simpa using hF.of_large 1 hb le prime first (by positivity) le_rfl

private theorem exists_prime {Q : ℕ → Prop} (h : ∀ᶠ p in atTop, Q p) : ∃ p : ℕ, p.Prime ∧ Q p :=
  ((frequently_atTop.2 Nat.exists_infinite_primes).and_eventually h).exists

namespace IsFibre

variable {η : ℝ → M.Point Ω}

theorem exists_far (hF : M.IsFibre σ η e ν h) (X₁ : ℝ) :
    ∃ X ≥ X₁, ‖h‖ ≤ ‖η X‖ + e ∧ M.mass (η X) ≤ M.mass h + ‖M.whole Ω‖ * e := by
  obtain ⟨δ, -, near⟩ := hF.near
  obtain ⟨p, prime, near, large⟩ := exists_prime
    (near.and ((tendsto_natCast_atTop_atTop.atTop_mul_const hF.pos).eventually_ge_atTop X₁))
  have norm := M.abs_norm_sub_le (near prime)
  have mass := M.abs_expect_pair_sub_le (near prime) (y := fun _ => M.whole Ω) fun _ => le_rfl
  simp only [Points.Pairing.whole_pair, M.mass_relabel, Fintype.expect_const] at mass
  exact ⟨_, large, by linarith [(abs_le.1 norm).1], by linarith [(abs_le.1 mass).2]⟩

theorem inner_le (hF : M.IsFibre σ η e ν h) (hF' : M.IsFibre σ η e' ν h') {u : M.Point Ω}
    (hu : M.HeightLE u 0) : ⟪u, h⟫ ≤ ⟪u, h'⟫ + ‖u‖ * (e + e') := by
  obtain ⟨δ, pos, near⟩ := hF.near
  obtain ⟨δ', pos', near'⟩ := hF'.near
  obtain ⟨c, height⟩ := hF'.height
  have posm := lt_min pos pos'
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨p, prime, near, near', liouville⟩ :=
    exists_prime (near.and (near'.and (M.eventually_pair_le posm hu height hε)))
  have one := M.abs_expect_pair_sub_le
    ((expect_le_expect fun v _ => M.atDepth_dis_mono v posm (min_le_left ..) ..).trans (near prime))
    fun v => (M.norm_relabel (σ p v) u).le
  have two := M.abs_expect_pair_sub_le
    ((expect_le_expect fun v _ => M.atDepth_dis_mono v posm (min_le_right ..) ..).trans (near' prime))
    fun v => (M.norm_relabel (σ p v) u).le
  simp only [Points.Pairing.pair_relabel] at one two
  have : ⟪u, h⟫ ≤ 𝔼 v : M.Place p, (M.atDepth v (min δ δ')).pair u h :=
    le_expect univ_nonempty fun v _ => Points.Pairing.inner_le_pair ..
  linarith [(abs_le.1 one).1, (abs_le.1 two).2]

end IsFibre

theorem Fibres.exists_reciprocal (hF : M.Fibres σ first P (ε * T) x) (hx : ‖x‖ ≤ T) (pos : 0 < ε)
    (le_one : ε ≤ 1) (hν : 0 < ν) : ∃ b > 0, ∃ h, M.IsFibre σ (M.eta σ x 1 b) (ε * T) ν h ∧
    ∀ {X : ℝ} {z : ∀ p, M.Place p → M.Point Ω} {η}, M.IsBarycentre (window 1 X) X z η → first ≤ X →
      2 * P ^ 2 ≤ ε ^ 2 * X → 2 * P ^ 2 ≤ ε ^ 2 * (X * ν) → (∀ p v, ‖z p v‖ ≤ T) →
      (∀ p ∈ window 1 X, ∀ v,
        -(2 * ε * T ^ 2) ≤ ⟪M.relabel (σ p v) (z p v), M.eta σ x 1 b (p * ν)⟫) →
      -(20 * ε * T ^ 2) ≤ ⟪h, η⟫ := by
  have oneP := hF.one_le
  have x0 := EuclideanCone.norm_nonneg x
  have T0 : 0 ≤ T := x0.trans hx
  have hb : 0 < P / (ε * ν) := by positivity
  obtain ⟨h, E, height, few, near⟩ := hF.exists_fibre hb hν
  rw [show P / (ε * ν) * ν / P = ε⁻¹ by field_simp] at near
  have fibre : M.IsFibre σ (M.eta σ x 1 (P / (ε * ν))) (ε * T) ν h := by
    refine ⟨hν, ⟨_, height⟩, ε⁻¹, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop first, Nat.cofinite_eq_atTop ▸ E.eventually_cofinite_notMem]
      with p first out prime using near p prime first out
  have norm : ‖h‖ ≤ 5 * T := by
    obtain ⟨X, hX, le, -⟩ := fibre.exists_far 1
    nlinarith [M.norm_eta_le_four_mul σ x hb (one_pos.trans_le hX)]
  refine ⟨_, hb, h, fibre, fun {X z η} bary first large large' hz acute => ?_⟩
  have hX := bary.pos
  have small : P ^ 2 * (1 + ν⁻¹) / X ≤ ε ^ 2 := by
    rw [div_le_iff₀ hX]
    field_simp
    nlinarith
  have main := M.integral_le_add (s := window 1 X) (f := fun _ _ => -(7 / 2 * ε * T ^ 2))
    (g := fun p v => (M.atDepth v (X / p)).pair h (z p v)) (c := 5 * T ^ 2) (E ∩ window 1 X)
    (by positivity) (fun p hp out => by
      obtain ⟨prime, ge, -⟩ := mem_window.1 hp
      have := prime.pos
      have change := M.abs_expect_pair_sub_le
        (near p prime (mod_cast first.trans ge) fun mem => out (mem_inter.2 ⟨mem, hp⟩))
        fun v => (M.norm_relabel (σ p v) _).trans_le (hz p v)
      simp only [Points.Pairing.pair_relabel] at change
      have low := le_expect (s := univ) univ_nonempty fun v _ =>
        (acute p hp v).trans ((M.atDepth v ε⁻¹).inner_le_pair ..)
      have swap : 𝔼 v, (M.atDepth v ε⁻¹).pair (z p v) h ≤
          𝔼 v, ((M.atDepth v (X / p)).pair h (z p v) + ε * T ^ 2 / 2) :=
        expect_le_expect fun v _ => by
          have := EuclideanCone.norm_nonneg (z p v)
          grw [← hz p v]
          exact M.swap v pos (by positivity)
            (by rwa [mul_inv_cancel₀ pos.ne', div_le_one (by positivity)]) ..
      simp only [expect_add_distrib, Fintype.expect_const] at swap ⊢
      linarith [(abs_le.1 change).2])
    (fun p _ _ => by
      have : -(5 * T * T) ≤ 𝔼 v, (M.atDepth v (X / p)).pair h (z p v) :=
        le_expect univ_nonempty fun v _ => (neg_le_neg (mul_le_mul norm (hz p v)
          (EuclideanCone.norm_nonneg _) (by positivity))).trans (Points.Pairing.neg_le_pair ..)
      rw [Fintype.expect_const]
      linarith [show 0 ≤ ε * T ^ 2 by positivity])
  have light : weight (E ∩ window 1 X) ≤ ε := calc
    _ ≤ (∑ p ∈ E ∩ window 1 X, log p) / X :=
      Primes.sum_weight_le_sum_log_div hX fun p hp => (mem_window.1 (mem_inter.1 hp).2).2.1
    _ ≤ P ^ 2 * (1 + ν⁻¹) / X := by
      grw [← le_self_pow₀ oneP two_ne_zero, ← few]
      gcongr
      exact inter_subset_left
    _ ≤ ε := by nlinarith
  have cheap : P / (ε * ν) * P * (1 + ν) * ‖x‖ ^ 2 / X ≤ ε * T ^ 2 := calc
    _ = P ^ 2 * (1 + ν⁻¹) / X / ε * ‖x‖ ^ 2 := by field_simp; ring
    _ ≤ ε ^ 2 / ε * T ^ 2 := by gcongr
    _ = _ := by field_simp
  grw [M.integral_const, mul_neg, Window.weight_le_four le_rfl hX, light] at main
  have := bary.gain_le height
  rw [gain] at this
  linarith

variable (M)

theorem expect_pair_le_of_congruent {p : ℕ} {τ : M.Place p → Equiv.Perm Ω} {x y x' y' : M.Point Ω}
    {δ δ' : ℝ} (pos : 0 < ε) (le_one : ε ≤ 1) (hδ : 0 < δ) (le : δ ≤ δ') (hx : ‖x'‖ ≤ T)
    (hy : ‖y‖ ≤ T) (nearx : 𝔼 v, (M.atDepth v δ).dis x' (M.relabel (τ v) x) ≤ e)
    (neary : 𝔼 v, (M.atDepth v δ).dis y' (M.relabel (τ v) y) ≤ e) :
    𝔼 v : M.Place p, (M.atDepth v δ').pair x' y' ≤
      𝔼 v : M.Place p, (M.atDepth v (ε * δ)).pair y x + 2 * T * e + ε * T ^ 2 / 2 := by
  have lower := expect_le_expect (s := univ) fun (v : M.Place p) _ => M.pair_anti v hδ le x' y'
  have one := M.abs_expect_pair_sub_le neary (y := fun _ => x') fun _ => hx
  have swap := expect_le_expect (s := univ) fun (v : M.Place p) _ =>
    M.swap v pos (mul_pos pos hδ) le_rfl x' (M.relabel (τ v) y)
  have two := M.abs_expect_pair_sub_le ((expect_le_expect fun v _ =>
    M.atDepth_dis_mono v (mul_pos pos hδ) (mul_le_of_le_one_left hδ.le le_one) ..).trans nearx)
    fun v => (M.norm_relabel (τ v) y).trans_le hy
  simp only [Points.Pairing.pair_relabel, expect_add_distrib, Fintype.expect_const] at two swap
  have := EuclideanCone.norm_nonneg x'
  grw [hx] at swap
  linarith [(abs_le.1 one).2, (abs_le.1 two).2]

theorem exists_card_le_of_height {δ c c' : ℝ} (pos : 0 < δ) {y x : M.Point Ω} (hy : M.HeightLE y c)
    (hx : M.HeightLE x c') (he : 0 < e) : ∃ exceptions : Finset ℕ,
    δ * #exceptions ≤ 4 * (c / e + c' * ‖y‖ ^ 2 / e ^ 2) ∧ ∀ p : ℕ, p.Prime → p ∉ exceptions →
      𝔼 v : M.Place p, (M.atDepth v δ).pair y x ≤ ⟪y, x⟫ + e := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (M.eventually_pair_le pos hy hx he)
  let E := {p ∈ range N | p.Prime ∧ ⟪y, x⟫ + e < 𝔼 v : M.Place p, (M.atDepth v δ).pair y x}
  have prime (p : ℕ) (hp : p ∈ E) : p.Prime := (mem_filter.1 hp).2.1
  refine ⟨E, ?_, fun p hp out => (le_or_gt N p).elim (hN p) fun lt =>
    not_lt.1 fun h => out (mem_filter.2 ⟨mem_range.2 lt, hp, h⟩)⟩
  grw [Primes.card_le_sum_log prime]
  linear_combination 2 * M.sum_log_le_of_le_pair prime pos hy hx he fun p hp => (mem_filter.1 hp).2.2.le

end Model

end FontaineMazurTheory.Traces
