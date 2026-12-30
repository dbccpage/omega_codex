import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.Defs
import Gln.Reciprocity.FontaineMazur.Zeros.Spectrum.TestFunctions

noncomputable section

open MeasureTheory Complex Set Filter Topology
open scoped ComplexConjugate FourierTransform Real

namespace FontaineMazurTheory.Automorphy.Completion

open Zeros.Spectrum

def periodic (S : Set ℕ) : Submodule ℝ (ℝ → ℝ) := .span ℝ {θ | ∃ p ∈ S, p.Prime ∧ Function.Periodic θ (2 * π / Real.log p)}

def slow : Submodule ℝ (ℝ → ℝ) where
  carrier := {θ | ∀ h, Tendsto (fun t => θ (t + h) - θ t) (cocompact ℝ) (𝓝 0)}
  add_mem' ha hb h := by simpa [add_sub_add_comm] using (ha h).add (hb h)
  zero_mem' _ := by simp
  smul_mem' c _ ha h := by simpa [mul_sub] using (ha h).const_mul c

theorem const_mem_slow (c : ℝ) : (fun _ => c) ∈ slow := fun _ => by simp

theorem periodic_mono {S S' : Set ℕ} (h : S ⊆ S') : periodic S ≤ periodic S' :=
  Submodule.span_mono fun _ ⟨p, hp, k⟩ => ⟨p, h hp, k⟩

variable {B B' C : ℝ → ℂ} {θ θ' : ℝ → ℝ} {σ : ℝ} {S : Set ℕ}

private def turn (t u : ℝ) : ℂ := exp ((-(t * u) : ℝ) * I)

@[local simp] private theorem norm_turn (t u : ℝ) : ‖turn t u‖ = 1 := norm_exp_ofReal_mul_I _

private theorem turn_add (t h u : ℝ) : turn (t + h) u = turn t u * turn h u := by
  simp only [turn, ← exp_add]; push_cast; ring_nf

private theorem exists_int_of_turn {h u : ℝ} (e : turn h u = 1) : ∃ k : ℤ, h * u = k * (2 * π) := by
  obtain ⟨k, hk⟩ := exp_eq_one_iff.1 e
  exact ⟨-k, by simpa [neg_eq_iff_eq_neg] using congrArg im hk⟩

private structure Transforms (C : ℝ → ℂ) (θ : ℝ → ℝ) : Prop where
  integrable : Integrable C placeMeasure
  eq : ∀ᵐ t, (∫ u, turn t u * C u ∂placeMeasure).re = θ t

private theorem Transforms.int (h : Transforms C θ) (t : ℝ) : Integrable (fun u => turn t u * C u) placeMeasure :=
  h.1.bdd_mul (c := 1) (by unfold turn; fun_prop) (by simp)

private theorem Transforms.diff (h : Transforms C θ) (a : ℝ) : Transforms (fun u => (turn a u - 1) * C u) fun t => θ (t + a) - θ t := by
  refine ⟨((h.int a).sub h.1).congr (.of_forall fun u => (sub_one_mul ..).symm), ?_⟩
  filter_upwards [h.2, (measurePreserving_add_right volume a).quasiMeasurePreserving.ae h.2] with t h1 h2
  rw [← h1, ← h2, ← sub_re, ← integral_sub (h.int _) (h.int _)]
  congr 2; ext u; rw [turn_add]; ring

private theorem ae_mul {P : ℝ → Prop} (h : ∀ᵐ t, P t) {r : ℝ} (hr : r ≠ 0) : ∀ᵐ y, P (r * y) :=
  (Measure.quasiMeasurePreserving_smul volume hr).ae h

private theorem Transforms.test (h : Transforms C θ) {φ : ℝ → ℂ} (hφ : IsComplexTest φ) (r x : ℝ) :
    ∫ y, 𝓕 φ y * realLineCharacter y (-(r * x)) * (2 * (∫ u, turn (2 * π * r * y) u * C u ∂placeMeasure).re : ℝ) =
      ∫ u, φ (r * (-u - x)) * C u + φ (r * (u - x)) * conj (C u) ∂placeMeasure := by
  have int {C : ℝ → ℂ} (hC : Integrable C placeMeasure) {g : ℝ → ℝ} (hg : Continuous g) :
      Integrable (fun z : ℝ × ℝ => 𝓕 φ z.1 * realLineCharacter z.1 (g z.2) * C z.2) (volume.prod placeMeasure) :=
    ((hφ.integrable_fourier.mul_prod hC).mul_bdd (c := 1) (continuous_realLineCharacter continuous_fst hg.snd').aestronglyMeasurable
      (by simp)).congr (.of_forall fun _ => mul_right_comm ..)
  have cj {C : ℝ → ℂ} (hC : Integrable C placeMeasure) : Integrable (fun u => conj (C u)) placeMeasure :=
    conjCLE.toContinuousLinearMap.integrable_comp hC
  refine .trans ?_ ((integral_integral_swap
    (f := fun y u => 𝓕 φ y * realLineCharacter y (r * (-u - x)) * C u + 𝓕 φ y * realLineCharacter y (r * (u - x)) * conj (C u))
    ((int h.1 (g := fun u => r * (-u - x)) (by fun_prop)).add (int (cj h.1) (g := fun u => r * (u - x)) (by fun_prop)))).trans ?_)
  · congr 1; ext y
    rw [← add_conj, ← integral_conj, ← integral_add (h.int _) (cj (h.int _)), ← integral_const_mul]
    congr 1; ext u
    rw [show turn (2 * π * r * y) u = realLineCharacter y (-(r * u)) by unfold turn realLineCharacter; ring_nf, map_mul, conj_realLineCharacter,
      ← wave_mul_wave (t := y) (t' := y) (u := -(r * x)) (u' := -(r * u)) (t'' := y) (u'' := r * (-u - x)) (by ring),
      ← wave_mul_wave (t := y) (t' := y) (u := -(r * x)) (u' := - -(r * u)) (t'' := y) (u'' := r * (u - x)) (by ring)]
    ring
  · congr 1; ext u
    have i (v) : Integrable fun y => 𝓕 φ y * realLineCharacter y v := hφ.integrable_fourier.mul_bdd (c := 1) (by fun_prop) (by simp)
    rw [integral_add ((i _).mul_const _) ((i _).mul_const _), integral_mul_const, integral_mul_const, hφ.inversion, hφ.inversion]

private theorem Transforms.eq_zero (h : Transforms C 0) : ∀ᵐ u ∂placeMeasure, C u = 0 := by
  refine ae_pos.mp ((isOpen_Ioi (a := (0 : ℝ))).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (h.1.locallyIntegrable.locallyIntegrableOn _) fun g smooth supp pos => ?_)
  have key := h.test (IsComplexTest.comp_neg (g := fun u => g u) ⟨contDiff_ofReal'.comp smooth, supp.comp_left ofReal_zero⟩) 1 0
  refine .trans (integral_congr_ae (ae_pos.mono fun u hu => ?_)) (key.symm.trans (integral_eq_zero_of_ae ?_))
  · simp [image_eq_zero_of_notMem_tsupport (mt (@pos (-u)) (by simpa using hu.le))]
  · filter_upwards [ae_mul h.2 (r := 2 * π * 1) (by positivity)] with y hy
    rw [hy]; simp

private theorem Transforms.atom_eq_zero (h : Transforms C θ) (lim : Tendsto θ (cocompact ℝ) (𝓝 0)) {n : ℕ} (hn : IsPrimePow n) :
    C (Real.log n) = 0 := by
  obtain ⟨φ, hφ, one⟩ := exists_isConvSquare
  replace hφ := hφ.test
  obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφ.2
  have far {y : ℝ} (hy : y ≠ 0) : Tendsto (fun k : ℕ => (k + 1) * y) atTop (cocompact ℝ) :=
    (tendsto_cocompact_mul_right₀ hy).comp ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).mono_right atTop_le_cocompact)
  have cont : Continuous fun t => ∫ u, turn t u * C u ∂placeMeasure :=
    continuous_of_dominated (fun t => (h.int t).1) (by simp) h.1.norm (.of_forall fun u => by unfold turn; fun_prop)
  have c1 := hφ.continuous; have c2 := hφ.continuous_fourier
  have pos : 0 < Real.log n := Real.log_pos (mod_cast hn.one_lt)
  have key : ∫ _ : ℝ, (0 : ℂ) = ∫ u, indicator {Real.log n} (fun u => conj (C u)) u ∂placeMeasure := by
    refine tendsto_nhds_unique_of_eventuallyEq (l := atTop) ?_ ?_ (.of_forall fun k : ℕ => h.test hφ (k + 1) (Real.log n))
    · refine tendsto_integral_of_dominated_convergence _ (fun k => Continuous.aestronglyMeasurable (.mul (by fun_prop)
        (continuous_ofReal.comp (continuous_const.mul (continuous_re.comp (cont.comp (by fun_prop)))))))
        (hφ.integrable_fourier.norm.mul_const (2 * ∫ u, ‖C u‖ ∂placeMeasure)) (fun k => .of_forall fun y => ?_) ?_
      · grw [norm_mul, norm_real, Real.norm_eq_abs, abs_mul, abs_re_le_norm, norm_integral_le_integral_norm (μ := placeMeasure)]
        simp
      filter_upwards [ae_all_iff.2 fun k : ℕ => ae_mul h.2 (r := 2 * π * (k + 1)) (by positivity), volume.ae_ne 0] with y hy ne
      simp only [hy]
      simp only [mul_comm (2 * π), mul_assoc _ (2 * π)]
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa using ((lim.comp (far (y := y * (2 * π)) (by positivity))).norm.const_mul 2).const_mul ‖𝓕 φ y‖
    refine tendsto_integral_of_dominated_convergence _ (fun k => .add (.mul (by fun_prop) h.1.1) (.mul (by fun_prop) h.1.1.star))
      (h.1.norm.const_mul (M + M)) (fun k => .of_forall fun u => by grw [norm_add_le, norm_mul, norm_mul, hM, hM, norm_conj, add_mul])
      (ae_pos.mono fun u hu => ?_)
    have t := (hφ.2.is_zero_at_infty.comp (far (y := -u - Real.log n) (by linarith))).mul_const (C u)
    rcases eq_or_ne u (Real.log n) with rfl | ne
    · simpa [one] using t.add_const (conj (C (Real.log n)))
    · simpa [ne] using t.add ((hφ.2.is_zero_at_infty.comp (far (sub_ne_zero.2 ne))).mul_const (conj (C u)))
  rw [integral_indicator (by simp), integral_singleton, Measure.real, placeMeasure_log hn.pos] at key
  simpa [ArithmeticFunction.vonMangoldt_nonneg, ArithmeticFunction.vonMangoldt_ne_zero_iff.2 hn] using key

theorem ae_line {P : ℂ → Prop} (h : ∀ z : ℂ, z.re = 1 / 2 → ∀ᶠ s in 𝓝[≠] z, P s) : ∀ᵐ t : ℝ, P (1 / 2 + t * I) := by
  refine measure_null_of_locally_null _ fun t _ => ⟨{t}, ?_, measure_singleton t⟩
  have := (Continuous.tendsto (f := fun t : ℝ => 1 / 2 + t * I) (by fun_prop) t).eventually
    (eventually_nhdsWithin_iff.1 (h _ (by simp)))
  exact eventually_nhdsWithin_iff.2 (this.mono fun y hy no => show y = t by simpa using mt hy no)

namespace HasPhase

theorem sub (h : HasPhase B θ) (h' : HasPhase B' θ') : HasPhase (B - B') (θ - θ') := by
  obtain ⟨F, hF, eq, line⟩ := h.2
  obtain ⟨F', hF', eq', line'⟩ := h'.2
  refine ⟨h.1.sub h'.1, F - F', hF.sub hF', ?_, (line.and line').mono fun t k => congrArg₂ (· - ·) k.1 k.2⟩
  filter_upwards [eq, eq', tendsto_comap.eventually_ge_atTop 2] with s h1 h2 hs
  rw [h.1.laplace_sub h'.1 hs, Pi.sub_apply, h1, h2]

theorem re_laplace (h : HasPhase B θ) (conv : Converges B σ) (hσ : σ < 1 / 2) : ∀ᵐ t : ℝ, (laplace B (1 / 2 + t * I)).re = θ t := by
  obtain ⟨F, hF, eq, line⟩ := h.2
  obtain ⟨x, hx, far⟩ := ((atTop_basis' (1 : ℝ)).comap re).eventually_iff.1 eq
  have mero : MeromorphicOn (F - laplace B) {s | σ < s.re} :=
    MeromorphicOn.sub (fun s _ => hF s) (conv.differentiableOn.analyticOnNhd (isOpen_lt continuous_const continuous_re)).meromorphicOn
  have top : meromorphicOrderAt (F - laplace B) (x + 1) = ⊤ := meromorphicOrderAt_eq_top_iff.2 <| eventually_nhdsWithin_of_eventually_nhds <|
    ((continuous_re.tendsto _).eventually_const_le (u := x) (by simp)).mono fun s hs => sub_eq_zero.2 (far hs)
  filter_upwards [line, ae_line fun z hz => meromorphicOrderAt_eq_top_iff.1 (by_contra fun ne =>
    mero.meromorphicOrderAt_ne_top_of_isPreconnected (convex_halfSpace_re_gt σ).isPreconnected (hσ.trans_eq hz.symm)
      (by simp; linarith) ne top)] with t h1 h2
  rwa [← sub_eq_zero.1 h2]

private theorem vanishing {P : (ℝ → ℝ) → Prop} {μ : Measure ℝ} (pos : ∀ᵐ u ∂μ, 0 < u)
    (stable : ∀ θ a, P θ → P fun t => θ (t + a) - θ t) (base : ∀ C θ, P θ → Transforms C θ → ∀ᵐ u ∂μ, C u = 0)
    (h : HasPhase B θ) (conv : Converges B σ) (hσ : σ < 1 / 2) (hθ : ∀ a, P fun t => θ' (t + a) - θ' t) (per : θ - θ' ∈ periodic S) :
    ∀ᵐ u ∂μ, (∀ p ∈ S, p.Prime → ∀ k : ℤ, u ≠ k * Real.log p) → B u = 0 := by
  obtain ⟨n, r, g, sum⟩ := Submodule.mem_span_set'.1 per
  choose p mem prime period using fun i => (g i).2
  have step (T : Finset (Fin n)) : ∀ (f : Fin n → ℝ → ℝ) C θ, (∀ i, Function.Periodic (f i) (2 * π / Real.log (p i))) → P θ →
      Transforms C (fun t => θ t + ∑ i ∈ T, f i t) → ∀ᵐ u ∂μ, (∀ i, turn (2 * π / Real.log (p i)) u ≠ 1) → C u = 0 := by
    induction T using Finset.cons_induction with
    | empty => exact fun f C θ _ hθ h => (base C θ hθ (by simpa using h)).mono fun _ h _ => h
    | cons j T hj ih =>
      intro f C θ hf hθ h
      have d := h.diff (2 * π / Real.log (p j))
      simp only [Finset.sum_cons, hf j _, add_sub_add_comm, sub_self, zero_add, ← Finset.sum_sub_distrib] at d
      exact (ih _ _ _ (fun i => ((hf i).add_const _).sub (hf i)) (stable _ _ hθ) d).mono fun u hu ne =>
        (mul_eq_zero.1 (hu ne)).resolve_left (sub_ne_zero.2 (ne j))
  have line := h.re_laplace conv hσ
  have first (a : ℝ) : Transforms (fun u => (1 - turn a u) * exp (-u / 2) * B u)
      fun t => θ' (t + a) - θ' t + ∑ i, r i * ((g i).1 (t + a) - (g i).1 t) := by
    have le (t : ℝ) : σ ≤ (1 / 2 + t * I).re := by simpa using hσ.le
    have split (t u : ℝ) : exp (-(1 / 2 + t * I) * u) = turn t u * exp (-u / 2) := by rw [turn, ← exp_add]; push_cast; ring_nf
    refine ⟨(conv.integrable_sub (le 0) (le a)).congr (.of_forall fun u => by simp only [split]; simp [turn, sub_mul]), ?_⟩
    filter_upwards [line, (measurePreserving_add_right volume a).quasiMeasurePreserving.ae line] with t h1 h2
    have val (t) : ∑ i, r i * (g i).1 t = θ t - θ' t := by simpa using congrFun sum t
    trans θ (t + a) - θ t
    · rw [← h1, ← h2, ← sub_re, laplace, laplace, ← integral_sub (conv.integrable_sub (s := 2) conv.1 (le _))
        (conv.integrable_sub (s := 2) conv.1 (le _))]
      congr 2; ext u; rw [split, split, turn_add]; ring
    · simp only [mul_sub, Finset.sum_sub_distrib, val]; ring
  filter_upwards [pos, ae_all_iff.2 fun a : ℚ => step _ _ _ _
    (fun i => (((period i).add_const a).sub (period i)).comp (r i * ·)) (hθ a) (first a)] with u hu all off
  obtain ⟨a, a0, a1⟩ := exists_rat_btwn (div_pos Real.two_pi_pos hu)
  refine (mul_eq_zero.1 (all a fun i e => ?_)).resolve_left (mul_ne_zero (sub_ne_zero.2 fun e => ?_) (exp_ne_zero _))
  · obtain ⟨k, hk⟩ := exists_int_of_turn e
    have : 0 < Real.log (p i) := Real.log_pos (mod_cast (prime i).one_lt)
    exact off _ (mem i) (prime i) k (by field_simp at hk; linarith)
  · obtain ⟨k, hk⟩ := exists_int_of_turn e.symm
    have h1 : (0 : ℝ) < k := pos_of_mul_pos_left (hk ▸ mul_pos a0 hu) Real.two_pi_pos.le
    have h2 : (k : ℝ) < 1 := (mul_lt_iff_lt_one_left Real.two_pi_pos).1 (hk ▸ (lt_div_iff₀ hu).1 a1)
    norm_cast at h1 h2; omega

theorem arch_eq_zero (h : HasPhase B θ) (conv : Converges B σ) (hσ : σ < 1 / 2) {κ : ℝ} (per : (θ - fun _ => κ) ∈ periodic S) :
    ∀ᵐ u ∂archMeasure, B u = 0 := by
  have := vanishing (P := (· = 0)) ae_pos (by rintro _ a rfl; exact sub_self 0) (by rintro C _ rfl h; exact h.eq_zero) h conv hσ
    (fun _ => funext fun _ => sub_self κ) per
  rw [ae_archMeasure_iff]
  filter_upwards [(ae_placeMeasure_iff.1 this).2,
    ae_all_iff.2 fun p : ℕ => ae_all_iff.2 fun k : ℤ => volume.ae_ne (k * Real.log p)] with u h1 h2 pos
  exact h1 pos fun p _ _ => h2 p

theorem prime_eq_zero (h : HasPhase B θ) (conv : Converges B σ) (hσ : σ < 1 / 2) (mem : θ ∈ slow ⊔ periodic S) {p : ℕ}
    (hp : p.Prime) (off : p ∉ S) (j : ℕ) : B (Real.log (p ^ (j + 1) : ℕ)) = 0 := by
  obtain ⟨θ₁, h1, θ₂, h2, rfl⟩ := Submodule.mem_sup.1 mem
  have power : IsPrimePow (p ^ (j + 1)) := hp.isPrimePow.pow (by simp)
  have := vanishing (P := (Tendsto · (cocompact ℝ) (𝓝 0))) (S := S) (ae_add_measure_iff.1 ae_pos).1
    (fun θ a h => by simpa using (h.comp (Homeomorph.addRight a).map_cocompact.le).sub h)
    (fun C θ lim h => ae_primeMeasure_iff.2 fun n => h.atom_eq_zero lim) h conv hσ h1 (by simpa)
  refine ae_primeMeasure_iff.1 this _ power fun q hq prime k e => ?_
  have k0 : (0 : ℝ) < k := pos_of_mul_pos_left (e ▸ Real.log_pos (Nat.one_lt_cast.2 power.one_lt)) (Real.log_natCast_nonneg q)
  lift k to ℕ using mod_cast k0.le
  rw [Int.cast_natCast, ← Real.log_pow, ← Nat.cast_pow] at e
  have eq := Nat.cast_injective (Real.log_injOn_pos (mem_Ioi.2 (Nat.cast_pos.2 power.pos))
    (mem_Ioi.2 (Nat.cast_pos.2 (pow_pos prime.pos k))) e)
  exact off (Nat.prime_eq_prime_of_dvd_pow hp prime (eq ▸ dvd_pow_self p j.succ_ne_zero) ▸ hq)

end HasPhase

end FontaineMazurTheory.Automorphy.Completion
