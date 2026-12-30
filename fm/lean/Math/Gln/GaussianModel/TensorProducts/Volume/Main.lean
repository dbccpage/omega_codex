import Gln.GaussianModel.TensorProducts.Volume.Translates

namespace GaussianTensorProducts
open Grand Grand.Limit Real Theory Finset MeasureTheory

variable {I P : Type} {n N : I → ℕ} [Fintype I] [Nonempty I] [Setting I n P] {A : ∀ j, GaussianFoundations.Ideles.Place ℚ → Fin (n j) → ℂ} {F : ∀ j, GL (Fin (n j)) 𝔸 → ℂ}

theorem Volume.zp_leg_pos_of_zp_pos {d q : ℕ} {c : Chain d} (h : 0 < c.zp q) : 0 < c.zp c.leg := by
  induction q using Nat.recOnMul with
  | zero => simp [Chain.zp, Chain.anomaly, Chain.shrink] at h
  | one => simp [c.fibreWeight_eq_zero c.leg_prime.not_dvd_one] at h
  | prime p pr => rwa [leg_eq_of_zp_pos pr h]
  | mul a b x y =>
    obtain e | ne := eq_or_ne (a * b) 0; · obtain rfl | rfl := mul_eq_zero.1 e; exacts [x (e ▸ h), y h]
    rw [FormsAsCovers.Tube.zParameter_mul (sharp_of_pos h) ne] at h
    exact (lt_or_ge 0 (c.zp a)).elim x fun _ => y (by linarith)

theorem Volume.Integrates.hasVolume {v} (int : Integrates P N F v) (vec : ∀ j, IsVector (N j) (A j) (F j)) : HasVolume P N F v := by
  intro ι R α 𝒯 B x E a C y prime level h ends height ev label
  have legs (i p) (m : p ∈ 𝒯.good i) : ∃ q, 0 < zp q p := by simpa using (ends (Classical.arbitrary I)).isCut.sharp.pos i p m
  have sub (i) : 𝒯.good i ⊆ sound N := fun p m => let ⟨_, pos⟩ := legs i p m
    ⟨_, fun j => (Ages.off pos (away_mul pos ⟨by simp, (chain_fibreAt j ..).symm.trans ((ends j).isCut.sharp.six i p m)⟩
      ⟨(vec j).level_ne, (chain_fibreAt j ..).symm.trans ((level j i).2 p m)⟩)).leg, Chain.leg_prime _, zp_leg_pos_of_zp_pos pos⟩
  have sq (i p) (m : p ∈ 𝒯.good i) : squares (fun j => trunc (F j) (R i)) (a i) p = _ := finsum_eq_single _ (spot (α i) p) fun σ ne => by_contra fun k => by
    obtain ⟨q, pos⟩ := legs i p m
    obtain ⟨g, s, rfl, -⟩ := exists_of_valueAt_ne_zero (norm_ne_zero_iff.1 (ne_zero_pow two_ne_zero
      (prod_ne_zero_iff.1 (Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul k)) (Classical.arbitrary I) (mem_univ _))))
    exact ne (spot_of_dwell pos (s.dwell_pos (q := q) (by simpa)).ne' (by linarith [h.short (left_ne_zero_of_mul k)])).symm
  choose X Y bX bY nX nY eX eY using fun j => exists_actual (ends j)
  obtain ⟨K, bK, lip⟩ := h.lipschitz
  have slim := label.slim
  have under {V} (b : Normed R V) : Under R V fun i p => |C i p| + majorant p := let ⟨_, b, l⟩ := b.size
    .of_le_mul b fun i p => (l i p).trans (mul_le_mul_of_nonneg_left (by simp) (l i).nonneg)
  have times {D W y} (h : Evals R 𝒯.good D (fun _ => 1) W y) : Evals R 𝒯.good D (fun i => volumeClass (x · i) (E · i)) W fun i => corners X Y univ i * y i := by
    unfold volumeClass corners
    induction (univ : Finset I) using cons_induction with
    | empty => simpa
    | cons j s _ ih =>
      simp only [prod_cons]
      induction n j - 1 with
      | zero => simpa using ih
      | succ k ih => exact ((ih.divisor_mul₃ (bY j) (nY j)).divisor_mul₃ (bX j).neg (nX j).neg).congr (fun _ => by rw [divisor_neg₂, divisor_sub₂]; ring) (by simp) fun _ => by rw [cl_neg]; ring
  have key (c : ℂ) (one : ‖c‖ = 1) : ∃ y, Evals R 𝒯.good (fun i p => |C i p| + majorant p)
      (fun i => lab (fun p => (c * squares (fun j => trunc (F j) (R i)) (a i) p).re) * volumeClass (x · i) (E · i)) (fun i => least (E · i)) y ∧
      Negligible R fun i => deg (cl z * y i) - (v * ∫ σ, (c * a i σ).re * exp (-(half n * σ)) : ℝ) := by
    have real : Profiles R (1 / 5) α fun i σ => (c * a i σ).re := ⟨h.position, fun ne => h.short fun e => by simp [e] at ne, K, bK, fun i σ τ => by
      rw [← Complex.sub_re, ← mul_sub]; exact (Complex.abs_re_le_norm _).trans (by simpa [one] using lip i σ τ)⟩
    have l := (Label.const slim (.const c)).mul label
    replace l := ((l.add l.conj).mul (.const slim (.const 2⁻¹))).congr fun _ _ _ _ => (Complex.re_eq_add_conj _).symm
    have low (j i) : HeightLE (B j i) fun g => (c * a i (position g)).re * trunc (F j) (R i) g := fun g ne =>
      height j i (mul_ne_zero (fun e => by simp [e] at ne) (right_ne_zero_of_mul ne))
    obtain ⟨V, bV, eV⟩ := good_mul l
    obtain ⟨U, bU, eU⟩ := slim.good
    have test : 𝒯.IsTest (fun i => least (E · i)) fun i => volumeClass (x · i) (E · i) := .prod slim fun j _ =>
      have a := IsTest.dv slim (ends j).isCut.good; (a.neg.mul (a.sub (.dv slim (ends j).slim.good))).pow _
    have fit := (fit_of_truncated_weights vec real legs low bV.normed (.trans (.of_eq fun i p m => by
      rw [← mul_least (b := fun σ => (c * a i σ).re) ends (low · i) m, sq i p m, ← mul_assoc c, Complex.re_mul_ofReal]) (show (whole R 𝒯.good).Near _ _ from eV)) bX bY eX eY).1
    exact ⟨_, (Evals.label_iff test .refl l slim.good (.const 1) (fun i p m => by simp [abs_of_nonneg (slim.nonneg i p m)]) bU.normed (.near .refl eU) (under bU.normed)).2
      (times (bV.normed.evals_one eV (under bV.normed))), (((int real).comp id .self .self sub).eq prime fit).congr fun i => by rw [mul_comm (cl (V i))]; rfl⟩
  obtain ⟨y₁, e₁, n₁⟩ := key 1 norm_one
  obtain ⟨y₂, e₂, n₂⟩ := key (-.I) (by simp)
  have same := prime.err ((ev.mono (.of_le fun _ p => le_add_of_nonneg_right (majorant_pos p).le)).unique ((e₁.add (e₂.smul (.const .I))).congr (fun _ => by
    rw [← smul_mul_assoc, ← add_mul, ← label_const_mul, ← label_add₂]; simp [mul_comm Complex.I]) (by simp) fun _ => rfl)) (.of_eq_zero (by simp))
  refine ((same.deg.add n₁).add ((Bounded.const Complex.I).mul_negligible n₂)).congr fun i => ?_
  have cont := (LipschitzWith.of_dist_le' (f := a i) (K := K i) fun σ τ => by simpa only [dist_eq_norm, norm_eq_abs] using lip i σ τ).continuous
  rw [← integral_re_add_im (f := fun σ => a i σ * exp (-(half n * σ))) (Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (HasCompactSupport.intro (isCompact_closedBall (α i) (1 / 5)) fun _ => not_imp_comm.1 h.short).mul_right)]
  simp [-Complex.ofReal_exp, mul_sub, mul_add]; ring

theorem exists_volume {I : Type} {n N : I → ℕ} [Fintype I] [Nonempty I] (P : Type) [Setting I n P] {α : ∀ j, GaussianFoundations.Ideles.Place ℚ → Fin (n j) → ℂ}
    {F : ∀ j, GL (Fin (n j)) 𝔸 → ℂ} (h : ∀ j, IsVector (N j) (α j) (F j)) :
    ∃ F : ∀ j, GL (Fin (n j)) 𝔸 → ℂ, (∀ j, IsVector (N j) (α j) (F j)) ∧ ∃ v > 0, HasVolume P N F v :=
  let ⟨t, v, pos, int⟩ := Volume.exists_translates P h
  have k (j) := (h j).translate (t j).1 (t j).2
  ⟨_, k, v, pos, int.hasVolume k⟩

end GaussianTensorProducts
