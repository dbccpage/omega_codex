import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.NewtonSeries.LandauInequality
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Defs

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Series

open Infinity Newton Tail Asymptotics
open True.ResonantSeries (DecaysGeometrically ratio)

variable {k q d K : ℕ} {κ : Type} {X Y : ℝ → κ → Forms (k + 2)} {s δ ε u : ℝ} {c : ℤ}

def DecaysWithDerivatives (q : ℕ) (s δ : ℝ) (d : ℕ) (X : ℝ → κ → Forms (k + 2)) : Prop := ∀ D : List _, D.length ≤ q → ∀ L H,
  (fun a : κ × Datum k H => word a.2.l a.2.x L (naturalDerivativeProd a.2.l D (X a.2.R a.1) a.2.x)) =O[⊤] fun a => a.2.R ^ (-s) / a.2.l ^ (d + δ)

theorem DecaysWithDerivatives.add (a : DecaysWithDerivatives q s δ d X) (b : DecaysWithDerivatives q s δ d Y) : DecaysWithDerivatives q s δ d fun R i => X R i + Y R i :=
  fun D d L H => ((a D d L H).add (b D d L H)).congr_left (by simp)

theorem DecaysWithDerivatives.neg (a : DecaysWithDerivatives q s δ d X) : DecaysWithDerivatives q s δ d fun R i => -X R i := fun D d L H => (a D d L H).neg_left.congr_left (by simp)

theorem DecaysWithDerivatives.congr (a : DecaysWithDerivatives q s δ d X) (e : ∀ R > 0, ∀ i, X R i = Y R i) : DecaysWithDerivatives q s δ d Y := fun D d L H => (a D d L H).congr_left fun a => by rw [e _ a.2.R_pos]

theorem DecaysWithDerivatives.sub (a : DecaysWithDerivatives q s δ d X) (b : DecaysWithDerivatives q s δ d Y) : DecaysWithDerivatives q s δ d fun R i => X R i - Y R i := (a.add b.neg).congr fun _ _ _ => (sub_eq_add_neg ..).symm

theorem decaysWithDerivatives_of_falls (h : Falls ε X) (le : δ ≤ ε) : DecaysWithDerivatives 0 δ δ (2 * k + 3) X := fun D m L H => by
  obtain rfl : D = [] := by simpa using m
  obtain ⟨C, h⟩ := h L H
  refine isBigO_top.2 ⟨|C|, fun ⟨i, a⟩ => (h i _ _ _ a.radius a.one a.near a.nat).trans ?_⟩
  have r := a.R_pos; have l := one_pos.trans_le a.one
  nth_grw 1 [le_abs_self C]
  grw [Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le a.radius a.one) (neg_le_neg le), ← Real.le_norm_self]
  rw [Real.mul_rpow r.le l.le, Real.rpow_add l, Real.rpow_neg l.le, Real.rpow_natCast]; apply le_of_eq; field_simp

theorem sharp_max (h : Sharp u c X) : Sharp u c fun R => X (max R 1) := fun d B b H => (h d B b H).congr_left fun a => by simp only [max_eq_left a.2.radius]

theorem decaysWithDerivatives_of_sharp (h : Sharp (1 - 2 * δ) (-6) X) (p : 0 ≤ δ) (g : ∀ R > 0, ∀ i, IsDegree (2 * k + 6) (X R i)) : DecaysWithDerivatives 0 δ δ (2 * k + 4) X := fun D m L H => by
  obtain rfl : D = [] := by simpa using m
  refine (((sharp_max h).word (fun R => g _ (by positivity)) L H).congr_left fun a => by rw [max_eq_left a.2.radius]; rfl).trans
    (isBigO_top.2 ⟨|H| * |H| ^ δ, fun ⟨_, a⟩ => ?_⟩)
  have r := a.R_pos; have l := one_pos.trans_le a.one
  have near : a.l ^ 2 ≤ |H| * a.R := by grw [a.near, ← le_abs_self]
  have key : a.l ^ 2 * a.l ^ δ ≤ |H| * a.R * (|H| ^ δ * a.R ^ δ) := by
    rw [← Real.mul_rpow (abs_nonneg _) r.le]; gcongr; exact (le_self_pow₀ a.one two_ne_zero).trans near
  dsimp only
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), two_mul δ, Real.rpow_sub r, Real.rpow_add r, Real.rpow_add l, Real.rpow_neg r.le,
    Real.rpow_natCast, Real.rpow_one]
  convert div_le_div_of_nonneg_right key (show 0 ≤ a.R * (a.R ^ δ) ^ 2 * a.l ^ (2 * k + 4) * a.l ^ δ by positivity) using 1 <;> field_simp
  ring

def Smoothed (π : SmoothingParameters) (q : ℕ) (δ : ℝ) (d : ℕ) (X : ℝ → κ → Forms (k + 2)) : Prop := ∀ B : FormOperator (k + 2), B = 1 ∨ B = d₁ ∨ B = d₂ → ∀ r ≥ (1 : ℝ),
  (DecaysWithDerivatives q (δ / 2) δ d fun R i => B (π.Psi (r * R) (X R i))) ∧ DecaysWithDerivatives q (δ / 2) δ d fun R i => B (π.link R (r * R) (X R i))

set_option maxHeartbeats 400000 in
theorem exists_smoothed_of_decaysWithDerivatives (k q : ℕ) (o : 0 < δ) (one : δ ≤ 1) : ∃ π : SmoothingParameters, ∀ {κ : Type} {u c K d} {X : ℝ → κ → Forms (k + 2)}, Sharp u c X → (∀ R > 0, ∀ i, IsDegree K (X R i)) →
    u + c + K ≤ 2 * (k + 1) → d ≤ 2 * k + 4 → DecaysWithDerivatives 0 δ δ d X → Smoothed π q δ d X := by
  obtain ⟨N, big⟩ := exists_nat_ge (max 2 (3 * (q + 1) / (δ / 2)))
  obtain ⟨two, big⟩ := max_le_iff.1 big
  have p : (0 : ℝ) < N := by linarith
  have two : 2 ≤ N := by exact_mod_cast two
  obtain ⟨M, M', m⟩ := exists_lists (k + 2) (M := 5 * N) (by omega) (5 * N * (q + 1))
  refine ⟨⟨-(N : ℝ)⁻¹, M, M'⟩, fun {κ u c K d X} sh g hs hd low B hb r hr => ?_⟩
  simp only [DecaysWithDerivatives, ← forall_and]; intro D len L H
  let _ : Tail.Small (κ × Datum k H) := @Tail.Small.mk _ ⟨(·.2.l), (·.2.one)⟩ (·.2.R ^ (-(N : ℝ)⁻¹)) (fun a => Real.rpow_pos_of_pos a.2.R_pos _)
    fun a => Real.rpow_le_one_of_one_le_of_nonpos a.2.radius (by simp)
  have first := pw_smul_mem_cls ((sharp_max sh).cls (fun R => g _ (by positivity)) (ι := κ × Datum k H) (·.2.R) (·.1) N H (·.2.radius) (·.2.near) (fun a => by
    change (a.2.R ^ (-(N : ℝ)⁻¹)) ^ N * _ ≤ 1
    rw [← Real.rpow_mul_natCast a.2.R_pos.le, neg_mul, inv_mul_cancel₀ p.ne', Real.rpow_neg_one]; exact inv_mul_le_one) 0) (-(3 * N : ℕ))
  have cube (a : κ × Datum k H) : pw (-(3 * N : ℕ)) a = (a.2.R ^ 3 : ℝ) := congrArg Complex.ofReal <| by
    change (a.2.R ^ (-(N : ℝ)⁻¹)) ^ (_ : ℤ) = _
    rw [← Real.rpow_mul_intCast a.2.R_pos.le, ← Real.rpow_natCast]; congr 1; push_cast; field_simp
  let amp (a : κ × Datum k H) : ℝ := a.2.R ^ δ * a.2.l ^ (d + δ)
  let quot (a : κ × Datum k H) : ℂ := (amp a * (a.2.R ^ u * a.2.R ^ c * a.2.R ^ K) / ((a.2.R * a.2.l) ^ (2 * (k + 1)) * a.2.R ^ 3) : ℝ)
  have w : (fun a => (amp a : ℂ) • X a.2.R a.1) ∈ cls (N + N + (3 * N : ℕ)) 1 0 := by
    refine interpolate ?_ fun L G => (isBigO_top.1 (low [] le_rfl L (max G H))).imp fun C le ⟨⟨i, a⟩, x, v⟩ w => ?_
    · suffices le : ∀ a, ‖quot a‖ ≤ H ^ 2 by
        refine Set.mem_of_eq_of_mem (funext fun a => ?_) (cls_mono ((Gen.basic (.sym (fun a => algebraMap ℂ _ (quot a)) (Sym.index quot _ le))).cls first))
        have := a.2.R_pos; have := one_pos.trans_le a.2.one
        simp only [AlgHom.commutes, Module.algebraMap_end_apply, smul_smul, cube, quot, ← Complex.ofReal_mul, max_eq_left a.2.radius, show lam a = a.2.l from rfl]
        congr 2; field_simp
      rintro ⟨_, a⟩
      have r := a.R_pos; have l := one_pos.trans_le a.one
      simp only [quot, amp]
      rw [Complex.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      calc _ ≤ a.R * a.l ^ (2 * k + 6) * a.R ^ (2 * (k + 1)) := by
            simp only [← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_add r]
            gcongr
            exacts [Real.rpow_le_self_of_one_le a.radius one, a.one, by grw [hd]; push_cast; linarith, a.radius, by simpa]
        _ = (a.l ^ 2) ^ 2 * ((a.R * a.l) ^ (2 * (k + 1)) * a.R) := by ring
        _ ≤ _ := by grw [a.near]; apply le_of_eq; ring
    obtain ⟨b, adapted⟩ := exists_adapted w.1.mem
    have r := a.R_pos; have l := one_pos.trans_le a.one
    simp only [Pi.one_apply, Complex.ofReal_one, inv_one, one_mul, Forms.smul_apply, map_smul, smul_eq_mul]
    refine (norm_mul_le_of_le le_rfl (le (i, ⟨a.l, a.R, x, v, b, w.1.mono le_sup_left, adapted, le_sup_of_le_left w.2, a.one, a.radius,
      a.near.trans (by gcongr; exact le_sup_right)⟩))).trans_eq ?_
    dsimp only [amp]
    rw [Complex.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), Real.rpow_neg r.le]; field_simp
  rw [show (N + N + (3 * N : ℕ) : ℤ) = (5 * N : ℕ) by omega] at w
  have key (Y : κ × Datum k H → Forms (k + 2)) (y : (fun a => (amp a : ℂ) • Y a) ∈ cls 3 1 0 ⊔ cls (5 * N : ℕ) (5 * N : ℕ) (5 * N * (q + 1) : ℕ)) :
      (fun a : κ × Datum k H => word a.2.l a.2.x L (naturalDerivativeProd a.2.l D (B (Y a)) a.2.x)) =O[⊤] fun a => a.2.R ^ (-(δ / 2)) / a.2.l ^ (d + δ) := by
    obtain ⟨U, a, V, b, e⟩ := Submodule.mem_sup.1 y
    have gain {a t : ℤ} (o : 0 ≤ a) : (fun _ : κ × Datum k H => B) ∈ gains a t (-a) := by
      rcases hb with rfl | rfl | rfl; exacts [gains_mono gains_one, nat_d₁.gains, nat_d₂.gains]
    obtain ⟨C, h⟩ := ((cls_word (d := -(3 * (q + 1))) (gain (by omega) _ _ a) D L (by omega)).add
      (cls_word (d := -(3 * (q + 1))) (gain (by omega) _ _ b) D L (by clear * - len; push_cast; nlinarith))) H
    refine isBigO_top.2 ⟨C, fun a => ?_⟩
    have h := h (a, a.2.x, a.2.v) ⟨a.2.nat, a.2.le⟩
    have r := a.2.R_pos; have := one_pos.trans_le a.2.one
    simp only [← mul_add, ← map_add, ← Forms.add_apply] at h
    rw [← Pi.add_apply U, e] at h
    simp only [map_smul, Forms.smul_apply, smul_eq_mul, norm_mul, pw, Complex.norm_real] at h
    change ‖(a.2.R ^ (-(N : ℝ)⁻¹)) ^ (_ : ℤ)‖ * (‖a.2.R ^ δ * a.2.l ^ (d + δ)‖ * ‖word a.2.l a.2.x L (naturalDerivativeProd a.2.l D _ _)‖) ≤ C at h
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← Real.rpow_mul_intCast r.le] at h
    have h := le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (y := δ / 2 - δ) a.2.radius (by
      rw [div_le_iff₀ (half_pos o)] at big; rw [half_sub]; simpa [inv_mul_le_iff₀ p] using big)) (by positivity)) h
    rw [Real.norm_of_nonneg (by positivity), ← div_le_iff₀ (by positivity)]; convert h using 1
    rw [Real.rpow_sub r, Real.rpow_neg r.le (δ / 2)]; field_simp
  have pr := one_pos.trans_le hr
  have e (a : κ × Datum k H) : (r * a.2.R) ^ (-(N : ℝ)⁻¹) = r ^ (-(N : ℝ)⁻¹) * Small.eps a := Real.mul_rpow pr.le a.2.R_pos.le
  refine (m _ (r ^ (-(N : ℝ)⁻¹)) ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos hr (by simp)⟩ _ w).imp (fun y => key _ ?_) fun y => key _ ?_
  · simp only [map_smul] at y; simp only [SmoothingParameters.Psi, e]; exact y
  · simp only [smooth_apply, familyHomotopy, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_smul, ← smul_sub] at y
    simp only [SmoothingParameters.link, SmoothingParameters.Psi, e]; exact y

theorem DecaysWithDerivatives.wanes {T} {W : κ → Forms (k + 2)} (f : DecaysWithDerivatives q (δ / 2) δ d fun R i => T R (W i)) (m : T ∈ spreads _) {r} (w : ∀ i, W i ∈ within _ r) :
    DecaysGeometrically q (2⁻¹ - δ) d fun j i => T (2 ^ j) (W i) := fun D len L H => by
  obtain ⟨ρ, h⟩ := m |r|
  have one (j : ℕ) : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  have h (j i) := h _ (one j) _ (within_mono ((le_abs_self r).trans (le_mul_of_one_le_right (abs_nonneg r) (one j))) (w i))
  obtain ⟨C, c0, c⟩ := (f D len L (H * (1 + H * (|ρ| * (1 + H))))).exists_nonneg
  refine ⟨C, fun j i l x o nat => ?_⟩
  rw [ratio, sub_sub_cancel, sub_sub_cancel_left, neg_div, Real.rpow_pow_comm two_pos.le]
  by_cases z : naturalDerivativeProd l D (T (2 ^ j) (W i)) x = 0
  · rw [z, map_zero, norm_zero]; positivity
  obtain ⟨b, a⟩ := exists_adapted nat.mem
  have := (norm_nonneg _).trans (size_parts nat.size).1
  have e := nat.le_of_ne (diffOps_within (list_prod_mem (List.forall_mem_map.2 fun _ _ => wd_mem_diffOps _ _)) _ (h j i)) z
  rw [abs_mul, abs_of_pos (a := (2 : ℝ) ^ j) (by positivity)] at e
  exact (isBigOWith_top.1 c (i, ⟨l, 2 ^ j, x, 0, b, nat.mono (le_mul_of_one_le_right this (le_add_of_nonneg_right (by positivity))), a,
    by rw [norm_zero]; positivity, o, one j, by nlinarith [one j]⟩)).trans_eq (congrArg _ (Real.norm_of_nonneg (by dsimp only; positivity)))

end FormsAsCovers.Summit.Tempered.Series
