import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.AbstractChains.FiniteEnsembles
noncomputable section
namespace SteinbergRankThree.Isogeny
open Matrix Filter Topology Cls Chains
variable {κ : Type} [Fintype κ]

namespace State
variable [DecidableEq κ] {N : ℕ → Type} [∀ n, Fintype (N n)] {S : ∀ n, Chains (N n)} [L : ∀ n, Fact (S n).Lawful]

structure Close (ρ ν : ∀ n, State (S n) κ) : Prop where
  tendstoMeanInstabilitySub (f) (s : κ → ℤ) : Tendsto (fun n => (ρ n).meanInstability (line f fun i => s i) - (ν n).meanInstability (line f fun i => s i)) atTop (𝓝 0)
  fourth (f) (s : κ → ℤ) : Tendsto (fun n => (ρ n).along ((S n).fourth f) (s ·) - (ν n).along ((S n).fourth f) (s ·)) atTop (𝓝 0)
  normSq (s : κ → ℤ) : Tendsto (fun n => (ρ n).along (S n).normSq (s ·) - (ν n).along (S n).normSq (s ·)) atTop (𝓝 0)
  G (X Y) : Tendsto (fun n => (ρ n).G X Y - (ν n).G X Y) atTop (𝓝 0)
  Q (X Y) : Tendsto (fun n => (ρ n).Q X Y - (ν n).Q X Y) atTop (𝓝 0)

theorem exists_close (ν : ∀ n, State (S n) κ) (e : ∀ n, κ ↪ N n) : ∃ E : ∀ n, Ensemble (S n) κ, Close (fun n => (E n).state) ν := by
  obtain ⟨m, ⟨b⟩⟩ : ∃ m, Nonempty (Module.Basis (Fin m) ℝ (Cls κ)) := ⟨_, ⟨Module.finBasis ..⟩⟩
  let J := Fin 5 × Bool × (κ → ℤ) × Option (Fin m × Fin m)
  obtain ⟨T, t⟩ := exists_seq_tendsto (atTop : Filter (Finset J))
  let φ n : J → (S n).Chain × Matrix (N n) κ ℝ → ℝ := fun (k, f, s, p) => ![fun x => (S n).chainSigmaSq x.1 (push x.2 (line f (s ·))),
    fun x => (S n).fourth f x.1 (x.2 *ᵥ (s ·)), fun x => (S n).normSq x.1 (x.2 *ᵥ (s ·)),
    fun x => ((S n).g x.1).formBilinear (push x.2 (p.elim 0 (b ·.1))) (push x.2 (p.elim 0 (b ·.2))),
    fun x => (S n).M.formBilinear (push x.2 (p.elim 0 (b ·.1))) (push x.2 (p.elim 0 (b ·.2)))] k
  choose E h using fun n => (ν n).exists_ensemble (e n) (T n) (φ := φ n) (fun (k, f, s, p) =>
    have v : Continuous fun R : Matrix (N n) κ ℝ => R *ᵥ (s ·) := by fun_prop
    match k with
    | 0 => ⟨tame_chainSigmaSq_push (nonneg_line f _), fun c => ((L n).out.isHeat c).continuous (continuous_push _) (nonneg_line f _).push⟩
    | 1 => ⟨((S n).gauge_fourth f).tame _, fun c => ((S n).continuous_fourth f c).comp v⟩
    | 2 => ⟨(S n).gauge_normSq.tame _, fun _ => v.dotProduct v⟩
    | 3 => ⟨bounds_g.tame _ _, fun c => ((S n).g c).formBilinear.continuous (continuous_push _) (continuous_push _)⟩
    | 4 => ⟨bounds_M.tame _ _, fun _ => (S n).M.formBilinear.continuous (continuous_push _) (continuous_push _)⟩) (Nat.one_div_pos_of_nat (n := n))
  have H j : Tendsto (fun n => (E n).state.val (φ n j) - (ν n).val (φ n j)) atTop (𝓝 0) :=
    squeeze_zero_norm' ((t.eventually_ge_atTop {j}).mono fun n l => h n j (l (by simp))) tendsto_one_div_add_atTop_nhds_zero_nat
  have K (B : ℕ → Form κ) (h : ∀ i j, Tendsto (fun n => B n (b i) (b j)) atTop (𝓝 0)) X Y : Tendsto (fun n => B n X Y) atTop (𝓝 0) := by
    rw [← b.sum_repr X, ← b.sum_repr Y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    simpa using tendsto_finsetSum .univ fun j _ => (tendsto_finsetSum .univ fun i _ => (h i j).const_mul (b.repr X i)).const_mul (b.repr Y j)
  exact ⟨E, fun f s => H (0, f, s, none), fun f s => H (1, f, s, none), fun s => H (2, true, s, none),
    K (fun n => (E n).state.G - (ν n).G) fun i j => H (3, true, 0, (i, j)), K (fun n => (E n).state.Q - (ν n).Q) fun i j => H (4, true, 0, (i, j))⟩

theorem forget {m : ℕ → ℕ} {μ : ∀ n, State (S n) (Fin (m n))} {t β b C : ℝ} {e : ℕ → ℝ} (c : 1 ≤ C) (e0 : ∀ n, 0 < e n) (e1 : ∀ n, e n ≤ 1 / 8)
    (z : Tendsto e atTop (𝓝 0)) (h : ∀ n, (μ n).Good ((S n).unmix t) β C (e n ^ 2) .univ) (l : Tendsto (fun n => (μ n).coupling) atTop (𝓝 b))
    {E : ∀ n, Ensemble (S n) κ} (k : Close (fun n => (E n).state) fun n => (μ n).avg κ) : Forget E b := by
  have z2 : Tendsto (e · ^ 2) atTop (𝓝 0) := by simpa using z.pow 2
  have z' (a b : ℝ) : Tendsto (a * e · * b) atTop (𝓝 0) := by simpa using (z.const_mul a).mul_const b
  have G f (s : κ → ℤ) : Tendsto (fun n => (E n).state.meanInstability (line f (s ·)) - (E n).state.G (line f (s ·)) (line f (s ·))) atTop (𝓝 0) := by
    simpa using ((k.tendstoMeanInstabilitySub f s).add (squeeze_zero (fun n => sub_nonneg.2 (form_le _ bounds_g (nonneg_line _ _)))
      (fun n => ((h n).meanInstability_sub_le c (e0 n) (e1 n) f (s ·)).2) (z' _ _))).sub (k.G (line f (s ·)) (line f (s ·)))
  have Q f (s : κ → ℤ) : Tendsto (fun n => (E n).state.meanInstability (line f (s ·)) - (E n).state.Q (line f (s ·)) (line f (s ·))) atTop (𝓝 0) := by
    simpa using ((k.tendstoMeanInstabilitySub f s).add (squeeze_zero (fun n => sub_nonneg.2 (form_le _ bounds_M (nonneg_line _ _)))
      (fun n => ((h n).meanInstability_sub_le c (e0 n) (e1 n) f (s ·)).1) (z' _ _))).sub (k.Q (line f (s ·)) (line f (s ·)))
  have M f (s : κ → ℤ) : ∃ K, ∀ n, (E n).state.along ((S n).fourth f) (s ·) ≤ K :=
    let ⟨K, u⟩ := (k.fourth f s).bddAbove_range
    ⟨_, fun n => (sub_le_iff_le_add.1 (u ⟨n, rfl⟩)).trans (add_le_add le_rfl (((h n).fourth f).avg ((S n).gauge_fourth f) _))⟩
  refine ⟨fun s => ?_, fun f s => (G f s).congr fun n => ?_, fun f s => ?_, M, fun X Y _ y => ?_⟩
  · have := (k.normSq s).add (squeeze_zero (fun n => Mean.nonneg _ ((S n).gauge_normSq.tame _) fun _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      (fun n => (h n).normSq.avg (S n).gauge_normSq (s ·)) (by simpa only [zero_mul] using z2.mul_const _))
    rw [add_zero] at this
    exact this.congr fun n => sub_add_cancel ..
  · exact (((has_instability_push (E n).state (nonneg_line f (s ·))).sub (has_form _ bounds_g _ _)).congr
      (ψ := fun x => (S n).σ₀ x.1 (line f (x.2 *ᵥ (s ·))) ^ 2) fun x => by
        rw [push_line, (L n).out.chainSigmaSq_eq _ (nonneg_line _ _), add_sub_cancel_right]).2.symm
  · obtain ⟨K, u⟩ := M f s
    refine ⟨2 * K, fun T p ε q => ?_⟩
    obtain ⟨r, r0, r1⟩ := exists_pos_mul_lt q (2 * (1 + K))
    filter_upwards [(((Q f s).add ((G f s).const_mul r⁻¹)).const_mul 2).eventually_le_const (u := ε - 2 * (1 + K) * r) (by linarith)] with n v
    have F : (E n).state.Has _ ((E n).state.along ((S n).fourth f) (s ·)) := Mean.has _ (((S n).gauge_fourth f).tame (s ·))
    have B := (((has_excess (t := r) (E n).state f (s ·)).add (((Mean.const _ 1).add F).mul r)).mul 2).add (F.mul (2 / T ^ 2))
    refine le_trans (le_trans ?_ B.2.le) ?_
    · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (((L n).out.tail _ f _ p).trans ?_) ((E n).law.nonneg i)
      exact add_le_add (mul_le_mul_of_nonneg_left (gap_le r0 ..) zero_le_two) (div_mul_eq_mul_div ..).ge
    rw [excess, ← div_mul_eq_mul_div]
    linarith [mul_le_mul_of_nonneg_left (u n) r0.le, mul_le_mul_of_nonneg_left (u n) (by positivity : 0 ≤ 2 / T ^ 2)]
  have A {g : ∀ n, (S n).Chain → Law _} (b : ∀ n, (S n).Bounds (g n)) f f' := squeeze_zero_norm (fun n => (Real.norm_eq_abs _).trans_le ((h n).one_le (b n) f f')) z2
  have B f f' : Tendsto (fun n => 2 * ((μ n).G.total f f' - (μ n).Q.total f f')) atTop (𝓝 (if f = f' then 0 else b)) := by
    obtain rfl | ne := eq_or_ne f f'
    · simpa using (squeeze_zero_norm (fun n => (Real.norm_eq_abs _).trans_le ((h n).same f)) (by simpa using z2.const_mul 2)).const_mul 2
    have s n {g} (b : (S n).Bounds g) : ((μ n).form g).total false true = ((μ n).form g).total true false :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (isMoment _ b).comm ..
    cases f <;> cases f'
    exacts [(ne rfl).elim, l.congr fun n => by rw [s n bounds_g, s n bounds_M]; rfl, l, (ne rfl).elim]
  have T f f' : Tendsto (fun n => ((E n).state.G - (E n).state.Q) (Pi.single f (X f)) (Pi.single f' (Y f'))) atTop
      (𝓝 ((if f = f' then 0 else b) * (X f * Y f').trace)) := by
    convert (((k.G (Pi.single f (X f)) (Pi.single f' (Y f'))).sub (k.Q (Pi.single f (X f)) (Pi.single f' (Y f')))).add
      (((A (fun _ => bounds_g) f f').sub (A (fun _ => bounds_M) f f')).mul_const ((X f).trace * (Y f').trace))).add
      ((B f f').mul_const (X f * Y f').trace) using 2 with n
    · simp only [← weightedMatrixPair_single, form_avg _ bounds_g, form_avg _ bounds_M, (y f').eq, LinearMap.sub_apply]; ring
    · ring
  convert tendsto_finsetSum .univ fun f _ => tendsto_finsetSum .univ fun f' _ => T f f' using 2 with n
  · simp only [← map_sum, ← LinearMap.sum_apply, Finset.univ_sum_single]
    exact ((has_form (E n).state bounds_g X Y).sub (has_form _ bounds_M X Y)).2
  · simp [mul_add]

end State

theorem exists_forget {J : Type*} {N : J → Type} [∀ j, Fintype (N j)] [∀ j, DecidableEq (N j)] (S : ∀ j, Chains (N j)) (L : ∀ j, (S j).Lawful)
    {β C : ℝ} (b : 0 < β) (h : ∀ ε > 0, ∃ j c r, (S j).GaussianMixingBounds c r β C ε) (κ : Type) [Fintype κ] :
    ∃ (j : ℕ → J) (E : ∀ n, Ensemble (S (j n)) κ), ∃ β' > 0, Forget E β' := by
  classical
  have L j := Fact.mk (L j)
  let t := β ^ 2 / 12 / (1 + max C 1)
  have t0 : 0 < t := by positivity
  have c0 := le_max_right C 1
  have c1 : 1 ≤ max C 1 * State.loss := one_le_mul_of_one_le_of_one_le c0 (le_max_left ..)
  have c2 : 1 ≤ max C 1 * State.loss * State.loss := one_le_mul_of_one_le_of_one_le c1 (le_max_left ..)
  have small (K : ℝ) {ε : ℝ} (p : 0 < ε) : ∃ e > 0, e ≤ 1 ∧ K * e ≤ ε :=
    ((eventually_le_nhds one_pos).and (((continuous_const_mul K).tendsto' 0 0 (mul_zero K)).eventually_le_const p)).exists_gt
  have key {η : ℝ} (p : 0 < η) : ∃ (j : J) (m : ℕ) (μ : State (S j) (Fin m)) (_ : κ ↪ N j),
      μ.Good ((S j).unmix t) (β ^ 2 / 6) (max C 1 * State.loss * State.loss) η .univ := by
    obtain ⟨x, x0, x1, x2⟩ := small (400 * (max C 1 * State.loss)) p
    obtain ⟨y, y0, y1, y2⟩ := small (400 * max C 1 + Fintype.card κ) (pow_pos x0 4)
    obtain ⟨j, c, r, h⟩ := h _ (pow_pos y0 4)
    obtain ⟨μ, g⟩ := h.good (pow_le_one₀ y0.le y1) t0 b.le (div_mul_cancel₀ _ (by positivity)).le
    obtain ⟨m, μ, g⟩ := g.step (gauge_unmix t0) (by positivity) c0 y0 y1 true
    obtain ⟨m, μ, g⟩ := (g.mono (η' := x ^ 4) (le_trans (by gcongr; simp) y2) subset_rfl).step (gauge_unmix t0) (by positivity) c1 x0 x1 false
    refine ⟨j, m, μ, (Function.Embedding.nonempty_of_card_le ((Nat.cast_le (α := ℝ)).1 (le_of_mul_le_mul_left ?_ y0))).some,
      g.mono x2 fun f _ => by cases f <;> simp⟩
    linarith [h.large, pow_le_one₀ (n := 4) x0.le x1, (by positivity : 0 ≤ max C 1 * y),
      mul_le_mul_of_nonneg_right (pow_le_of_le_one y0.le y1 four_ne_zero) (Nat.cast_nonneg (Fintype.card (N j)))]
  obtain ⟨e, -, i, z⟩ := exists_seq_strictAnti_tendsto' (by norm_num : (0 : ℝ) < 1 / 8)
  choose j m μ v g using fun n => key (pow_pos (i n).1 2)
  obtain ⟨β', -, u, s, l⟩ := isCompact_Icc.tendsto_subseq (x := fun n => (μ n).coupling) fun n => abs_le.1 ((g n).coupling_le c2 (i n).1 (i n).2.le)
  obtain ⟨E, k⟩ := State.exists_close (fun n => (μ (u n)).avg κ) fun n => v (u n)
  have z := z.comp s.tendsto_atTop
  refine ⟨_, E, β', ?_, State.forget c2 (fun n => (i (u n)).1) (fun n => (i (u n)).2.le) z (fun n => g (u n)) l k⟩
  have := ge_of_tendsto' ((l.const_mul 2).add (z.const_mul _)) fun n => (g (u n)).le_coupling c2 (i _).1 (i _).2.le t0
  linarith [pow_pos b 2]

end SteinbergRankThree.Isogeny
