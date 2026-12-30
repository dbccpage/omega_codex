import Gln.GaussianModel.SteinbergForms.Descent.Angles.Gaps

noncomputable section

namespace SteinbergForms.Descent.Angle
open SteinbergRankThree.Picard.Slices Angles Filter Topology Real Finset Weight MeasureTheory

variable {I : Type} [DecidableEq I] {C α : Type*} [Triangles C] {w w' : Weight I} {v : α → Weight I} {l : Filter α} {a b δ : ℝ}

def Same (w w' : Weight I) : Prop := ∀ S, (w S).1 = (w' S).1 ∧ ((w' S).1 ≠ 0 → (w S).2 = (w' S).2)

def tilt (w : Weight I) (D : Finset I → ℂ) : Weight I := fun S => ((w S).1 * exp (D S).re, (w S).2 + (D S).im)

omit [DecidableEq I] in
theorem Same.symm (H : Same w w') : Same w' w := by grind [Same]

theorem Same.stable (H : Same w w') (s : w.IsStable) : w'.IsStable := .limit (fun _ => s) (by simpa [Same] using H)

theorem stable_face (s : w.IsStable) (k b) : (w.face k b).IsStable :=
  Same.stable (fun S => by cases b <;> simp [face]) (s.scale k (r := fun c => if c = b then 1 else 0) fun _ => by dsimp; positivity)

theorem stable_limit [l.NeBot] [l.IsCountablyGenerated] (s : ∀ᶠ x in l, (v x).IsStable) (t : Tendsto v l (𝓝 w)) : w.IsStable := by
  obtain ⟨x, u, s⟩ := exists_seq_forall_of_frequently s.frequently
  exact .limit s fun S => ⟨((t.comp u).apply_nhds S).fst_nhds, fun _ => ((t.comp u).apply_nhds S).snd_nhds⟩

theorem stable_nonneg (s : w.IsStable) (S) : 0 ≤ (w S).1 := by
  induction s generalizing S with
  | limit _ t ih => exact ge_of_tendsto' (t S).1 (ih · S)
  | scale _ _ p ih => exact mul_nonneg (p _) (ih S)
  | turn _ _ p ih => exact mul_nonneg p (ih S)
  | mul _ _ _ p q => exact mul_nonneg (p _) (q _)
  | stretch _ _ ih => exact mul_nonneg (ih S) (norm_nonneg _)
  | _ => dsimp [Weight.single, block]; positivity

variable [Fintype I] (K : Conditions I C)

theorem Same.σ_eq (H : Same w w') (s : w.IsStable) : K.σ w = K.σ w' := by
  refine angles_ext (fun E => ?_) fun θ E => eq_of_abs_sub_nonpos (le_of_small (∑ S, (K.σ (.single S)).mass E) one_pos fun ε p _ => ?_)
  · rw [K.Z_eq E s, K.Z_eq E (H.stable s)]
    exact sum_congr rfl fun S _ => by by_cases z : (w' S).1 = 0 <;> simp [Weight.val, (H S).1, (H S).2, z]
  · obtain ⟨δ, q, h⟩ := K.continuous (H.stable s) ε p
    linarith [h w s (fun S => by simp +contextual [(H S).1, (H S).2, q.le]) θ E]

theorem σ_turn (s : w.IsStable) (c : ℂ) : K.σ (w.turn (exp c.re) c.im) = rot c (K.σ w) := by
  refine angles_ext (fun E => ?_) fun θ E => K.χ_turn _ θ E s (exp_pos _).le
  rw [rot_Z, K.Z_eq E s, K.Z_eq E (s.turn _ (exp_pos _).le), mul_sum, show c.exp = Complex.exp (c.re + c.im * Complex.I) by simp]
  exact sum_congr rfl fun S _ => by simp only [Weight.val, turn]; push_cast [add_mul, Complex.exp_add]; ring

theorem h_le_sum (s : w.IsStable) (θ E) : (K.σ w).h θ E ≤ ∑ S, (w S).1 * (K.σ (.single S)).h (θ - (w S).2) E := by
  obtain ⟨X, T, H⟩ : ∃ X T : Finset I, ∀ S, (w S).1 ≠ 0 → ∀ k ∉ X, k ∈ S ↔ k ∈ T := ⟨univ, ∅, by simp⟩
  induction X using Finset.induction generalizing w T with
  | empty =>
    have z (S) (n : S ≠ T) : (w S).1 = 0 := by contrapose! n; ext k; exact H S n k (by simp)
    have p := stable_nonneg s T
    have : Same ((Weight.single T).turn (w T).1 (w T).2) w := fun S => by by_cases e : S = T <;> simp [turn, Weight.single, e, z]
    rw [← this.σ_eq K (.turn _ (.single T) p), Fintype.sum_eq_single T (by simp +contextual [z])]
    simp [h, K.χ_turn _ _ _ (.single T) p, mul_add, add_sub_right_comm]
  | insert k X _ ih =>
    grw [h_le_h (K.le_faces k s), add_h, ih (stable_face s k false) (T.erase k) (by simp only [face]; grind),
      ih (stable_face s k true) (insert k T) (by simp only [face]; grind), ← sum_add_distrib]
    exact sum_le_sum fun S _ => by by_cases m : k ∈ S <;> simp [face, m]

def total (w : Weight I) (E : C) : ℝ := ∑ S, (w S).1 * (K.σ (.single S)).mass E

theorem mass_le_total (s : w.IsStable) (E) : (K.σ w).mass E ≤ total K w E := by
  have i (S) (_ : S ∈ univ) := (((K.σ (.single S)).integrable_h E).comp_sub_right (w S).2).const_mul (w S).1
  grw [mass, integral_mono ((K.σ w).integrable_h E) (integrable_finsetSum _ i) (h_le_sum K s · E), integral_finsetSum _ i, sum_div]
  exact sum_le_sum fun S _ => by rw [integral_const_mul, integral_sub_right_eq_self ((K.σ _).h · E), mass, mul_div_assoc]

section
variable [l.NeBot] [l.IsCountablyGenerated] (s : ∀ᶠ x in l, (v x).IsStable) (t : Tendsto v l (𝓝 w))
include s t

theorem uniform_χ (E) {ε : ℝ} (p : 0 < ε) : ∀ᶠ x in l, ∀ θ, |(K.σ (v x)).χ θ E - (K.σ w).χ θ E| < ε := by
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p (∑ S, (K.σ (.single S)).mass E)
  obtain ⟨δ, q, H⟩ := K.continuous (stable_limit s t) η q
  filter_upwards [s, Metric.tendsto_nhds.1 t δ q] with x s d θ
  have (S : Finset I) := max_le_iff.1 ((dist_le_pi_dist _ _ S).trans d.le)
  linarith [H _ s (fun S => ⟨(this S).1, fun _ => (this S).2⟩) θ E]

theorem tendsto_χ (θ E) : Tendsto (fun x => (K.σ (v x)).χ θ E) l (𝓝 ((K.σ w).χ θ E)) :=
  Metric.tendsto_nhds.2 fun _ p => (uniform_χ K s t E p).mono fun _ h => h θ

theorem tendsto_Z (E) : Tendsto (fun x => (K.σ (v x)).Z E) l (𝓝 ((K.σ w).Z E)) := by
  rw [K.Z_eq E (stable_limit s t)]
  exact ((Continuous.tendsto (f := fun w : Weight I => ∑ S, w.val S * (K.σ (.single S)).Z E) (by unfold Weight.val; fun_prop) w).comp t).congr'
    (s.mono fun x s => (K.Z_eq E s).symm)

theorem tendsto_mass (E) : Tendsto (fun x => (K.σ (v x)).mass E) l (𝓝 ((K.σ w).mass E)) := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 (eventually_all.2 fun S => (K.σ (.single S)).h_atBot E)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (eventually_all.2 fun S => (K.σ (.single S)).h_atTop E)
  obtain ⟨R, lt⟩ := exists_gt ‖w‖
  have key {w : Weight I} (s : w.IsStable) (lt : ‖w‖ < R) : (K.σ w).mass E = (∫ θ in Set.Icc (a - R) (b + R), (K.σ w).h θ E) / 2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun θ n => le_antisymm ((h_le_sum K s θ E).trans_eq (sum_eq_zero fun S _ => ?_)) (h_nonneg ..), mass]
    have : |(w S).2| ≤ R := (norm_snd_le _).trans ((norm_le_pi_norm w S).trans lt.le)
    obtain o | o : θ - (w S).2 ≤ a ∨ b ≤ θ - (w S).2 := by grind
    exacts [mul_eq_zero_of_right _ (ha _ o S), mul_eq_zero_of_right _ (hb _ o S)]
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p (volume.real (Set.Icc (a - R) (b + R)))
  filter_upwards [s, t.norm.eventually_lt_const lt, uniform_χ K s t E q] with x sx n u
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := .Icc (a - R) (b + R)) (f := fun θ => (K.σ (v x)).h θ E - (K.σ w).h θ E) (C := 2 * η)
    measure_Icc_lt_top fun θ _ => by grw [h, h, add_sub_add_comm, norm_eq_abs, abs_add_le, u, u, two_mul]
  rw [key sx n, key (stable_limit s t) lt, dist_eq_norm, ← sub_div, ← integral_sub (integrable_h ..).integrableOn (integrable_h ..).integrableOn, norm_div,
    norm_two]
  linarith

end

structure IsConservativeStable (w : Weight I) : Prop where
  stable : w.IsStable
  cuts : (K.σ w).HasCuts
  total_le : ∃ M > 0, ∀ E, total K w E ≤ M * (K.σ w).mass E
  near : ∀ η > 0, ∀ᶠ D in 𝓝 0, (tilt w D).IsStable → Moves (K.σ w) (K.σ (tilt w D)) (-η) η

theorem conservative_single (T : Finset I) : IsConservativeStable K (.single T) := by
  refine ⟨.single T, K.cuts_single T, ⟨1, one_pos, fun E => by simp [total, Weight.single.eq_1 T]⟩, fun η p => ?_⟩
  filter_upwards [(Continuous.tendsto' (f := fun D : Finset I → ℂ => |(D T).im|) (by fun_prop) 0 0 (by simp)).eventually_le_const p] with D l s
  have : Same (tilt (.single T) D) ((Weight.single T).turn (exp (D T).re) (D T).im) := fun S => by by_cases e : S = T <;> simp [tilt, turn, Weight.single, e]
  rw [this.σ_eq K s, σ_turn K (.single T)]
  exact (moves_rot _ _).mono (abs_le.1 l).1 (abs_le.1 l).2

namespace IsConservativeStable
variable {K}

theorem same (H : IsConservativeStable K w) (e : Same w w') : IsConservativeStable K w' := by
  have t (D) : Same (tilt w' D) (tilt w D) := fun S => by simp +contextual [tilt, (e S).1, (e S).2]
  refine ⟨e.stable H.stable, ?_, ?_, fun η p => (H.near η p).mono fun D h s => ?_⟩ <;> rw [← e.σ_eq K H.stable]
  · exact H.cuts
  · simpa only [total, (e _).1] using H.total_le
  · rw [(t D).σ_eq K s]; exact h ((t D).stable s)

theorem turn (H : IsConservativeStable K w) (c : ℂ) : IsConservativeStable K (w.turn (exp c.re) c.im) := by
  obtain ⟨M, pM, l⟩ := H.total_le
  refine ⟨H.stable.turn _ (exp_pos _).le, ?_, ⟨M, pM, fun E => ?_⟩, fun η p => (H.near η p).mono fun D h s => ?_⟩ <;> rw [σ_turn K H.stable]
  · exact cuts_rot H.cuts c
  · grw [rot_mass, mul_left_comm, ← l]; simp [total, Weight.turn, mul_sum, mul_assoc]
  · have t : (tilt w D).IsStable := Same.stable (fun S => ⟨by simp [tilt, Weight.turn, exp_neg]; field, fun _ => by simp [tilt, Weight.turn]; ring⟩)
      (s.turn (-c.im) (exp_pos (-c.re)).le)
    rw [show tilt (w.turn (exp c.re) c.im) D = (tilt w D).turn (exp c.re) c.im by funext S; simp [tilt, Weight.turn, mul_assoc, add_right_comm], σ_turn K t]
    exact (moves_rot_rot (h t) c c).mono

theorem bound (H : IsConservativeStable K w) : ∃ M > 0, ∀ (g : Finset I → ℂ) E, ‖∑ S, g S * (w.val S * (K.σ (.single S)).Z E)‖ ≤ ‖g‖ * M * (K.σ w).mass E := by
  refine H.total_le.imp fun M ⟨p, l⟩ => ⟨p, fun g E => ?_⟩
  grw [mul_assoc, ← l, total, mul_sum]
  refine norm_sum_le_of_le _ fun S _ => norm_mul_le_of_le (norm_le_pi_norm g S) (norm_mul_le_of_le ?_ (norm_Z_le_mass ..))
  simp [Weight.val, abs_of_nonneg (stable_nonneg H.stable S)]

end IsConservativeStable

variable {K}

theorem charge_near (s : w.IsStable) {M : ℝ} (l : ∀ E, total K w E ≤ M * (K.σ w).mass E) (p : 0 < δ) :
    ∀ᶠ D in 𝓝 0, (tilt w D).IsStable → ∀ E, ‖(K.σ w).Z E - (K.σ (tilt w D)).Z E‖ ≤ δ * (K.σ w).mass E := by
  filter_upwards [(Continuous.tendsto' (f := fun D : Finset I → ℂ => ‖fun S => 1 - (D S).exp‖ * M) (by fun_prop) 0 0 (by simp)).eventually_le_const p]
    with D u t E
  have := (K.σ w).mass_nonneg E
  grw [← u, mul_assoc, ← l, total, mul_sum, K.Z_eq E s, K.Z_eq E t, ← sum_sub_distrib]
  refine norm_sum_le_of_le _ fun S _ => le_of_eq_of_le (congrArg _ ?_)
    (norm_mul_le_of_le (norm_le_pi_norm (fun S => 1 - (D S).exp) S) (norm_mul_le_of_le (a₁ := w.val S) ?_ (norm_Z_le_mass ..)))
  · rw [show (D S).exp = Complex.exp ((D S).re + (D S).im * Complex.I) by simp]
    simp only [Weight.val, tilt]; push_cast [add_mul, Complex.exp_add]; ring
  · simp [Weight.val, abs_of_nonneg (stable_nonneg s S)]

theorem conservative_of_faces (s : w.IsStable) {k : I} (H : ∀ i, IsConservativeStable K (w.face k i)) {σ : Angles C} (c : σ.HasCuts) (m : ∀ i, Moves σ (K.σ (w.face k i)) a b)
    (o : a ≤ b) (u : b - a < π) {N : ℝ} (pN : 0 ≤ N) (l : ∀ E, σ.mass E ≤ N * total K w E) : IsConservativeStable K w ∧ Moves (K.σ w) σ (-b) (-a) := by
  obtain ⟨M, pM, hM⟩ : ∃ M > 0, ∀ E, total K w E ≤ M * (K.σ w).mass E := by
    obtain ⟨x, _, hx⟩ := (H false).total_le
    obtain ⟨y, _, hy⟩ := (H true).total_le
    have p : 0 < cos ((b - a) / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    refine ⟨(x + y) / (cos ((b - a) / 2) / 2), by positivity, fun E => ?_⟩
    have : total K w E = total K (w.face k false) E + total K (w.face k true) E := by
      simp only [total, ← sum_add_distrib]; exact sum_congr rfl fun S _ => by by_cases m : k ∈ S <;> simp [face, m]
    grw [← cos_mul_mass_le c ((m _).add (m _)) o u (K.le_faces k s), ← mul_assoc, div_mul_cancel₀ _ (by positivity), this, hx, hy, add_mass]
    linear_combination x * (K.σ (w.face k true)).mass_nonneg E + y * (K.σ (w.face k false)).mass_nonneg E
  have go := ((m _).add (m _)).le (K.le_faces k s)
  have back := go.symm c u (M := N * M) fun E => by grw [l, hM, mul_assoc]
  have cw := cuts_of_gaps c go o u (K.gaps · · s)
  refine ⟨⟨s, cw, ⟨M, pM, hM⟩, fun ε p => ?_⟩, back⟩
  obtain ⟨η, p, small⟩ := exists_between (lt_min p (show 0 < (π - (b - a)) / 2 by linarith))
  obtain ⟨_, _⟩ := lt_min_iff.1 small
  have sp := sin_pos_of_pos_of_lt_pi p (by linarith)
  filter_upwards [eventually_all.2 fun i => (H i).near η p, charge_near s hM (half_pos sp)] with D v z t
  have n (i) : Moves σ (K.σ ((tilt w D).face k i)) (a + -η) (b + η) := by
    have e : tilt (w.face k i) D = (tilt w D).face k i := by funext S; simp [tilt, face]
    exact (m i).trans ((e ▸ v i) (stable_face t k i))
  have go' := ((n _).add (n _)).le (K.le_faces k t)
  have x : Moves (K.σ w) (K.σ (tilt w D)) (-(b - a + η)) (b - a + η) := (back.trans go').mono
  have back' := go'.symm c (by linarith) (M := N * M * 2) fun E => by
    linear_combination l E + N * hM E + N * M * 2 * mul_mass_le cw x (by linarith) (by linarith [sin_le_one η]) (z t) E +
      N * M * mul_le_mul_of_nonneg_right (sin_le_one η) ((K.σ w).mass_nonneg E)
  have ct := cuts_of_gaps c go' (by linarith) (by linarith) (K.gaps · · t)
  exact (close_of_charge cw ct ⟨x, (back'.trans go).mono⟩ ⟨p, by linarith⟩ (by linarith) (half_lt_self sp) (z t)).1.mono

end SteinbergForms.Descent.Angle
