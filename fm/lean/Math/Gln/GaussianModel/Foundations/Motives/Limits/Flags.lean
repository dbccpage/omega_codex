import Gln.GaussianModel.Foundations.Motives.Limits.Defs

noncomputable section
namespace GaussianFoundations.Motives.SubspaceLimitRule
open Filter Topology MeasureTheory Set GaussianFoundations.Flag
variable {𝒰 : Ultrafilter ℕ} {L L' : Lin} [World L] [World L'] {Λ : SubspaceLimitRule 𝒰 L L'} {ι : Type} [Finite ι]
  {y z : ℕ → Flag (L.Sub ι)} {v w : Flag (L'.Sub ι)} {t : ℝ}

structure Tends (Λ : SubspaceLimitRule 𝒰 L L') (y : ℕ → Flag (L.Sub ι)) (w : Flag (L'.Sub ι)) : Prop where
  unifSq : UnifSq 𝒰 y
  step : ∀ᵐ t, Λ.To (y · t) (w t)

theorem To.squeeze {X : ℕ → L.Sub ι} {Y} (h : ∀ ε > 0, ∃ A A' B B', Λ.To A A' ∧ Λ.To B B' ∧ (∀ n, A n ≤ X n ∧ X n ≤ B n) ∧ A' ≤ Y ∧ Y ≤ B' ∧
    rk B' - rk A' < ε) : Λ.To X Y := .of_near fun ε e => by
  obtain ⟨A, A', B, B', a, b, l, l', l'', r⟩ := h ε e
  refine ⟨A, A', a, ((b.tendsto_rk.sub a.tendsto_rk).eventually_le_const r).mono fun n r => ?_, ?_⟩
  · linarith [dist_of_le (l n).1, rk_mono (l n).2]
  · linarith [dist_of_le l', rk_mono l'']

theorem countable_jumps (w : Flag (L.Sub ι)) : {t | ¬ContinuousAt (fun t => rk (w t)) t}.Countable :=
  Antitone.countable_not_continuousAt fun _ _ l => rk_mono (w.antitone l)

theorem ae_continuousAt (w : Flag (L.Sub ι)) : ∀ᵐ t, ContinuousAt (fun t => rk (w t)) t := (countable_jumps w).measure_zero _

theorem exists_sub_lt {f : ℝ → ℝ} (c : ContinuousAt f t) {ε : ℝ} (e : 0 < ε) : ∃ δ > 0, f (t - δ) - f (t + δ) < ε := by
  have : Tendsto (fun δ => f (t - δ) - f (t + δ)) (𝓝 0) (𝓝 (f t - f t)) :=
    (c.tendsto.comp (Continuous.tendsto' (by fun_prop) _ _ (by simp))).sub (c.tendsto.comp (Continuous.tendsto' (by fun_prop) _ _ (by simp)))
  exact (this.eventually_lt_const (by simpa)).exists_gt

theorem to_step {Y : ℝ → L'.Sub ι} (n : Near w Y) (d : Dense {s | Λ.To (y · s) (Y s)}) (c : ContinuousAt (fun t => rk (w t)) t) :
    Λ.To (y · t) (w t) := .squeeze fun ε e => by
  obtain ⟨δ, p, r⟩ := exists_sub_lt c e
  obtain ⟨a, ha, a₁, a₂⟩ := d.exists_between (lt_add_of_pos_right t p)
  obtain ⟨b, hb, b₁, b₂⟩ := d.exists_between (sub_lt_self t p)
  exact ⟨_, _, _, _, ha, hb, fun n => ⟨(y n).antitone a₁.le, (y n).antitone b₂.le⟩, (n a₁).2, (n b₂).1, by linarith [rk_mono (n a₂).1, rk_mono (n b₁).2]⟩

theorem near_self (w : Flag (L.Sub ι)) : Near w w := fun _ _ l => ⟨w.antitone l.le, w.antitone l.le⟩

theorem exists_shift {P : ℝ → Prop} (h : ∀ᵐ t, P t) : ∃ θ : ℝ, ∀ q : ℚ, P (q - θ) :=
  (ae_all_iff.2 fun q : ℚ => (Measure.measurePreserving_sub_left volume (q : ℝ)).quasiMeasurePreserving.ae h).exists

theorem unifSq_comp (h : UnifSq 𝒰 y) {φ : ℝ → ℝ} (s : Score φ) : UnifSq 𝒰 fun n => (y n).comp φ s := fun ε e => by
  obtain ⟨C, D, g⟩ := s.growth
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt e (2 * C ^ 2)
  obtain ⟨R, r⟩ := h δ p
  refine ⟨2 * C ^ 2 * R + 2 * D ^ 2, r.mono fun n r => le_trans ?_ ((mul_le_mul_of_nonneg_left r (by positivity)).trans lt.le)⟩
  rw [sqTail, sqTail, integral_comp _ _ _, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..) ((integrable_sqTail ..).const_mul _) (.of_forall fun x => ?_)
  refine max_le ?_ (by positivity)
  have a := pow_le_pow_left₀ (abs_nonneg _) (g x) 2
  have b := mul_le_mul_of_nonneg_left (le_max_left (x ^ 2 - R) 0) (sq_nonneg C)
  nlinarith [sq_nonneg (C * |x| - D), sq_abs (φ x), congr(C ^ 2 * $(sq_abs x))]

namespace Tends

theorem of_dense {Y : ℝ → L'.Sub ι} (u : UnifSq 𝒰 y) (n : Near w Y) (d : Dense {s | Λ.To (y · s) (Y s)}) : Λ.Tends y w :=
  ⟨u, (ae_continuousAt w).mono fun _ => to_step n d⟩

theorem to_step (h : Λ.Tends y w) (c : ContinuousAt (fun t => rk (w t)) t) : Λ.To (y · t) (w t) :=
  SubspaceLimitRule.to_step (near_self w) (Measure.dense_of_ae h.step) c

theorem unique (h : Λ.Tends y v) (h' : Λ.Tends y w) : v = w := ext_ae ((h.step.and h'.step).mono fun _ h => h.1.unique h.2)

theorem congr (h : Λ.Tends y w) (e : ∀ᶠ n in 𝒰, y n = z n) : Λ.Tends z w :=
  ⟨fun ε p => (h.unifSq ε p).imp fun _ r => (r.and e).mono fun _ h => h.2 ▸ h.1, h.step.mono fun t h => h.congr (e.mono fun _ e => by rw [e])⟩

theorem integral_joint (h : Λ.Tends y v) (h' : Λ.Tends z w) {f : ℝ × ℝ → ℝ} (c : Continuous f) (C : ℝ)
    (g : ∀ p, |f p| ≤ C * (p.1 ^ 2 + p.2 ^ 2 + 1)) : Tendsto (fun n => ∫ p, f p ∂joint (y n) (z n)) 𝒰 (𝓝 (∫ p, f p ∂joint v w)) := by
  refine tendsto_integral_plane (Measure.dense_of_ae (h.step.and h'.step)) (by simp) (fun s a t b => ?_) c (fun _ => integrable_joint _ _ c g)
    (integrable_joint _ _ c g) fun ε pos => ?_
  · simpa only [joint_quadrant] using (a.1.inf b.2).tendsto_rk
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt pos (8 * C)
  have : 0 ≤ C := by simpa using (abs_nonneg _).trans (g 0)
  obtain ⟨R, r, ⟨a, b⟩, c, d⟩ := ((eventually_ge_atTop 1).and (((h.unifSq.eventually p).and (h'.unifSq.eventually p)).and
    ((v.tendsto_sqTail.eventually_le_const p).and (w.tendsto_sqTail.eventually_le_const p)))).exists
  exact ⟨_, isCompact_closedBall 0 (2 * R), (integral_outside v w R r g).trans (by nlinarith),
    (a.and b).mono fun i h => (integral_outside _ _ R r g).trans (by nlinarith)⟩

protected theorem pair (h : Λ.Tends y v) (h' : Λ.Tends z w) : Tendsto (fun n => pair (y n) (z n)) 𝒰 (𝓝 (pair v w)) :=
  h.integral_joint h' (by fun_prop) 1 fun p => abs_le.2 ⟨by nlinarith [sq_nonneg (p.1 + p.2)], by nlinarith [sq_nonneg (p.1 - p.2)]⟩

protected theorem dist (h : Λ.Tends y v) (h' : Λ.Tends z w) : Tendsto (fun n => dist (y n) (z n)) 𝒰 (𝓝 (dist v w)) :=
  h.integral_joint h' (by fun_prop) 1 fun p => by
    rw [abs_abs]; nlinarith [abs_sub p.1 p.2, sq_abs p.1, sq_abs p.2, sq_nonneg (|p.1| - 1), sq_nonneg (|p.2| - 1)]

protected theorem d2 (h : Λ.Tends y v) (h' : Λ.Tends z w) : Tendsto (fun n => d2 (y n) (z n)) 𝒰 (𝓝 (d2 v w)) :=
  (h.integral_joint h' (by fun_prop) 2 fun p => by rw [abs_sq]; nlinarith [sq_nonneg (p.1 + p.2)]).sqrt

protected theorem integral (h : Λ.Tends y v) {f : ℝ → ℝ} (c : Continuous f) (C : ℝ) (g : ∀ x, |f x| ≤ C * (x ^ 2 + 1)) :
    Tendsto (fun n => ∫ x, f x ∂(y n).law) 𝒰 (𝓝 (∫ x, f x ∂v.law)) := by
  have : 0 ≤ C := by simpa using (abs_nonneg _).trans (g 0)
  simpa only [integral_fst _ _ f] using h.integral_joint h (f := fun p => f p.1) (by fun_prop) C fun p => by nlinarith [g p.1, sq_nonneg p.2]

protected theorem mean (h : Λ.Tends y v) : Tendsto (fun n => (y n).mean) 𝒰 (𝓝 v.mean) :=
  h.integral (by fun_prop) 1 fun x => by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]

protected theorem norm (h : Λ.Tends y v) : Tendsto (fun n => ‖y n‖) 𝒰 (𝓝 ‖v‖) := by simpa using (h.pair h).sqrt

protected theorem comp (h : Λ.Tends y w) {φ : ℝ → ℝ} (s : Score φ) (c : Continuous φ) : Λ.Tends (fun n => (y n).comp φ s) (w.comp φ s) := by
  refine ⟨unifSq_comp h.unifSq s, (((countable_jumps w).image φ).ae_notMem volume).mono fun t m => ?_⟩
  obtain e | e | ⟨a, e⟩ := s.cases t
  · simpa only [comp_apply_bot _ s fun x => not_le.1 (e x)] using Λ.to_bot
  · simpa only [comp_apply_top _ s e] using Λ.to_top
  simp only [comp_apply _ s e]
  refine h.to_step (by_contra fun j => m ⟨a, j, le_antisymm ?_ ((e a).2 le_rfl)⟩)
  exact le_of_tendsto (c.continuousWithinAt (s := Iio a)) (eventually_nhdsWithin_of_forall fun x l => (not_le.1 (mt (e x).1 l.not_ge)).le)

protected theorem shift (h : Λ.Tends y w) (c : ℝ) : Λ.Tends (fun n => (y n).shift c) (w.shift c) := h.comp _ (by fun_prop)
protected theorem smul (h : Λ.Tends y w) (c : ℝ) : Λ.Tends (fun n => c • y n) (c • w) := h.comp _ (by fun_prop)

private theorem to_add (h : ∀ q : ℚ, Λ.To (y · q) (v q) ∧ Λ.To (z · (t - q)) (w (t - q))) (c : ContinuousAt (fun t => rk ((v + w) t)) t) :
    Λ.To (fun n => (y n + z n) t) ((v + w) t) := .squeeze fun ε e => by
  obtain ⟨δ, p, r⟩ := exists_sub_lt c e
  have low : Tendsto (fun A : Finset ℚ => rk (A.sup fun a => v a ⊓ w (t - a))) atTop (𝓝 ((joint v w).real {p | ∃ a : ℚ, a ≤ p.1 ∧ t - a ≤ p.2})) := by
    simp only [← joint_finsetSup]
    refine tendsto_real _ (fun A => by measurability) fun x => ?_
    by_cases k : ∃ a : ℚ, a ≤ x.1 ∧ t - a ≤ x.2
    · obtain ⟨a, k⟩ := k; exact (eventually_mem_finset a).mono fun A m => iff_of_true ⟨a, m, k⟩ ⟨a, k⟩
    · exact .of_forall fun A => iff_of_false (fun ⟨a, _, m⟩ => k ⟨a, m⟩) k
  have le : rk ((v + w) (t + δ)) ≤ (joint v w).real {p | ∃ a : ℚ, a ≤ p.1 ∧ t - a ≤ p.2} := by
    rw [rk_add]; refine measureReal_mono fun x (l : t + δ ≤ x.1 + x.2) => ?_
    obtain ⟨a, _, _⟩ := exists_rat_btwn (show t - x.2 < x.1 by linarith)
    exact ⟨a, by linarith, by linarith⟩
  have up := (continuous_rk.tendsto _).comp (tendsto_finset_inf_glb fun a : ℚ => v a ⊔ w (t - a))
  rw [← Flag.add_apply] at up
  obtain ⟨A, lt⟩ := ((up.sub low).eventually_lt_const (u := ε) (by linarith [rk_mono ((v + w).antitone (sub_le_self t p.le))])).exists
  refine ⟨_, _, _, _, .finsetSup (s := A) fun a _ => (h a).1.inf (h a).2, .finsetInf (s := A) fun a _ => (h a).1.sup (h a).2, fun n => ⟨?_, ?_⟩, ?_, ?_, lt⟩
  all_goals first | exact Finset.sup_le fun a _ => inf_le_add _ _ (by simp) | exact Finset.le_inf fun a _ => add_le_sup _ _ (by simp)

protected theorem add (h : Λ.Tends y v) (h' : Λ.Tends z w) : Λ.Tends (fun n => y n + z n) (v + w) := by
  refine ⟨h.unifSq.add h'.unifSq, (ae_continuousAt (v + w)).mono fun t c => ?_⟩
  obtain ⟨θ, k⟩ := exists_shift (h.step.and ((Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae h'.step))
  have e {L : Lin} [World L] (a b : Flag (L.Sub ι)) : a.shift θ + b.shift (-θ) = a + b := by simp [shift_add, add_shift]
  simpa only [e] using to_add (Λ := Λ) (t := t) (y := fun n => (y n).shift θ) (z := fun n => (z n).shift (-θ)) (v := v.shift θ) (w := w.shift (-θ))
    (fun q => by simpa only [shift_apply, sub_neg_eq_add, sub_add] using k q) (by rwa [e])

protected theorem map (h : Λ.Tends y w) {f : ℕ → Flag.Map (L.Sub ι) (L.Sub ι)} {f' : Flag.Map (L'.Sub ι) (L'.Sub ι)} (s : ∀ n, (f n).IsSpec)
    (k : ∀ X Y, Λ.To X Y → Λ.To (fun n => f n (X n)) (f' Y)) : Λ.Tends (fun n => (y n).map (f n)) (w.map f') :=
  ⟨by simpa only [UnifSq, sqTail, (s _).law] using h.unifSq, h.step.mono fun _ => k _ _⟩

protected theorem perm (h : Λ.Tends y w) (g) : Λ.Tends (fun n => (y n).map (.ofEmb (perm g))) (w.map (.ofEmb (perm g))) :=
  h.map (fun _ => Map.isSpec_ofSpec _) fun _ _ k => k.perm g

theorem aut {y : ℕ → L.SubspaceFlag} {w : L'.SubspaceFlag} (h : Λ.Tends y w) {τ : ℕ → Aut L} {τ' : Aut L'} (g : Λ.To (fun n => Aut.graph (τ n)) (Aut.graph τ')) :
    Λ.Tends (fun n => τ n • y n) (τ' • w) := h.map (fun n => ⟨Aut.rk_smul (τ n)⟩) fun _ _ k => k.aut g

theorem neutral (h : Λ.Tends y w) (e : ∀ᶠ n in 𝒰, (y n).In (Neutral ·)) : w.In (Neutral ·) :=
  in_of_ae _ (closed_neutral ι) (h.step.mono fun t k => k.neutral (e.mono fun _ e => e t))

theorem on {S : Set Site} (h : Λ.Tends y w) (e : ∀ᶠ n in 𝒰, (y n).In (On S ·)) : w.In (On S ·) :=
  in_of_ae _ (On.closed S ι) (h.step.mono fun t k => k.on (e.mono fun _ e => e t))

end Tends
end GaussianFoundations.Motives.SubspaceLimitRule
