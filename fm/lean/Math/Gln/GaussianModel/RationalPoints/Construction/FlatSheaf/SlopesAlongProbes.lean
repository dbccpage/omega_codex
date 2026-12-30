import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.EnsembleRefinement
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.OneProbeSpace

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub MeasureTheory Finset Filter Topology
open scoped NNReal ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι κ : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [Finite ι] [Finite κ] [FiniteDimensional ℝ U] {V : Type} [AddCommGroup V] [Module ℝ V]
  [ShiftRightModule c.spectrum V] [FiniteDimensional ℝ V] {u : ShiftEquivariantMap V U} {Q : Mixture U} {R : Mixture V} {s b : ℝ}

theorem Piece.Fin.secondMoment_half_le {P : Piece c U} {X : L.Sub ι} {e e' : ℝ} (h : P.Fin X) (onto : Function.Surjective u) (agree : ∀ g : Form U, Q.eval g = R.eval fun x => g (u x))
    (hs : 0 ≤ s) (hb : 0 ≤ b) (n₀ : P.Nearly Q X 0 e) (n₁ : P.Nearly Q X s e') (n₂ : P.Nearly Q X b 0) (i : Bool) :
    shiftedSlopeSecondMoment P.vars (P.probe.comp u) R (P.lower X i) (P.upper X i) (Q.eval P.form) ≤
      .ofReal (4 * (s * e + b * e')) + shiftedSlopeSecondMoment P.vars (P.probe.comp u) R (P.bot : L.Sub ι) P.top (Q.eval P.form) := by
  have he : 0 ≤ e := by simpa using n₀ X h
  have he' : 0 ≤ e' := by simpa using n₁ X h
  let f (t : ℝ) : ℝ≥0∞ := (Metric.closedBall 0 s).indicator (fun _ => .ofReal e) t + (Metric.closedBall 0 b).indicator (fun _ => .ofReal e') t
  have int : ENNReal.ofReal (4 * (s * e + b * e')) = 2 * ∫⁻ t, f t := by
    rw [lintegral_add_left (measurable_const.indicator measurableSet_closedBall)]
    simp only [lintegral_indicator_const measurableSet_closedBall, Real.volume_closedBall, ← ENNReal.ofReal_mul he, ← ENNReal.ofReal_mul he']
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]; congr 1; ring
  rw [int, shiftedSlopeSecondMoment, shiftedSlopeSecondMoment, SlopeInstability.pieceMeanSquareSlope_eq, SlopeInstability.pieceMeanSquareSlope_eq, ← mul_add, ← lintegral_add_right _ SlopeInstability.measurable_tail]
  gcongr with t
  generalize hd : SlopeInstability.tilt (fun X : L.Sub ι => R.eval fun x => P.vars.deg (P.probe.comp u x) X) (Q.eval P.form) = d
  have mix {A} (a : P.Fin A) : P.mix Q A = d P.bot - d A := by
    have k := agree (P.htForm A)
    rw [funext a.htForm_apply] at k
    rw [Piece.mix, k, ← hd, agree]
    simp only [SlopeInstability.tilt, Piece.ht, Piece.rk, Mixture.eval_fun_add, Mixture.eval_fun_sub, Mixture.eval_mul_const, ShiftEquivariantMap.comp_apply]; ring
  refine SlopeInstability.gain_le fun A m l l' => ?_
  have a : P.Fin A := ⟨⟨(m 0).1, (h.lower i).bot_le.trans l, l'.trans (h.upper i).le_top⟩, onto.forall.2 m⟩
  have key : .ofReal (d A - d X - |t| * dist X A) ≤ f t := by
    have n₀ := n₀ A a; have n₁ := n₁ A a; have n₂ := n₂ A a
    rw [mix h, mix a] at n₀ n₁ n₂
    have p := dist_nonneg (x := X) (y := A)
    simp only [f, Set.indicator, mem_closedBall_zero_iff, Real.norm_eq_abs]
    rcases le_or_gt |t| s with k | k
    · exact le_add_right (by rw [ite_eq_left k]; gcongr; linarith [mul_nonneg (abs_nonneg t) p])
    refine le_add_left ?_
    split_ifs with k'
    · gcongr; linear_combination n₁ + dist X A * k.le
    · exact (ENNReal.ofReal_of_nonpos (by linear_combination n₂ + dist X A * (not_le.1 k').le)).le
  have whole : _ ≤ SlopeInstability.tail (fun X => ∀ x, P.vars.Fin (P.probe.comp u x) X) d P.bot P.top t := SlopeInstability.le_gain (x := A) m a.bot_le a.le_top le_rfl
  by_cases k : t ≤ 0 <;> cases i <;> simp only [k, ite_true, ite_false, lower, upper, Bool.cond_true, Bool.cond_false] at whole l l' ⊢
  · exact le_add_right (le_of_eq_of_le (by rw [abs_of_nonpos k, dist_comm, dist_of_le l']; unfold SlopeInstability.tilt; congr 1; ring) key)
  · exact le_add_left whole
  · exact le_add_left whole
  · exact le_add_right (le_of_eq_of_le (by rw [abs_of_pos (not_le.1 k), dist_of_le l]; unfold SlopeInstability.tilt; congr 1; ring) key)

variable (c ι) in
theorem Stage.Cover.exists_mul_price_stageDegreeExcess_le (sw : c.C.HasSwaps) {q : Form V} (pos : R.Positive (forms V)) (d : q.PosDef) : ∃ K ≥ 0,
    ∀ {W : Stage c U} {E : W.Cover} {S g} {u : ShiftEquivariantMap V U} {Q : Mixture U} {X : W.J → L.Sub ι} {s b : ℝ} {e e' : W.J → ℝ}, E.IsWeaklyRegularCover S g → Function.Surjective u →
      (∀ g : Form U, Q.eval g = R.eval fun x => g (u x)) → (∀ x, 0 ≤ g (u x) ∧ g (u x) ≤ q x) → 0 ≤ s → 0 ≤ b → (∀ j, (W j).Fin (X j)) →
      (∀ j, (W j).Nearly Q (X j) 0 (e j) ∧ (W j).Nearly Q (X j) s (e' j) ∧ (W j).Nearly Q (X j) b 0) →
        ∀ x, ∀ t ≥ 0, t * W.price (u x) X t ≤ K * (s * W.sum e + b * W.sum e' + 1) * q x ^ 2 := by
  classical
  obtain ⟨K, hK, split⟩ := Ensemble.split c U ι sw pos d
  obtain ⟨R', whole⟩ := exists_instability_le_variance c R
  set r := (Nat.card ι : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have one : 0 ≤ R.eval fun _ => 1 := R.eval_nonneg (by simp)
  have sq (R : Mixture V) : 0 ≤ R.eval (q · ^ 2) := R.eval_nonneg fun _ => sq_nonneg _
  obtain ⟨D, hD, eD⟩ : ∃ D ≥ 0, D = r * (R.eval (fun _ => 1) * R.eval (q · ^ 2)) + r * R'.eval (q · ^ 2) := ⟨_, by positivity [sq R, sq R'], rfl⟩
  refine ⟨K * (D + 4) + r, by positivity, fun {W E S g u Q X s b e e'} h onto agree le hs hb fin near x t ht => ?_⟩
  have le₂ x : g (u x) ^ 2 ≤ q x ^ 2 := pow_le_pow_left₀ (le x).1 (le x).2 2
  have he j : 0 ≤ s * e j + b * e' j := add_nonneg (mul_nonneg hs (by simpa using (near j).1 _ (fin j))) (mul_nonneg hb (by simpa using (near j).2.1 _ (fin j)))
  have hH : 0 ≤ s * W.sum e + b * W.sum e' := by gather_sums; exact W.sum_nonneg he
  let f j := 4 * (s * e j + b * e' j) + r * ((W j).size * (Q.eval (E.chern j) - Q.eval (W j).form) ^ 2)
  have hf j : 0 ≤ f j := by positivity [he j, (W j).size_nonneg]
  have total : W.sum f ≤ 4 * (s * W.sum e + b * W.sum e') + r * (R.eval (fun _ => 1) * R.eval (q · ^ 2)) := by
    simp only [f, Stage.sum_add, Stage.sum_const_mul]; gcongr
    grw [← R.eval_mono fun x => (h.centre (u x)).trans (le₂ x)]
    simp only [Stage.sum, Mixture.eval_fun_sum, Mixture.eval_const_mul, mul_sum, mul_left_comm (R.eval fun _ => 1), agree]
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (W j).size_nonneg) (W.nonneg j)
    rw [← R.eval_fun_sub]; simp only [Mixture.eval_eq]
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => by positivity) (fun _ _ => by positivity) fun _ _ => by apply le_of_eq; ring
  let H (i : Σ m, (E.member m).T) (A B : L.Sub ι) := shiftedSlopeSecondMoment (E.member i.1).vars ((E.member i.1).probe.comp u) R A B
  let P (i : Σ m, (E.member m).T) := (E.member i.1).own i.2
  have ext i : ∃ (Y : L.Sub ι) (a k : ℝ), (P i).Fin Y ∧ 0 ≤ a ∧
      (∀ o, H i ((P i).lower Y o) ((P i).upper Y o) k ≤ .ofReal a + H i (P i).bot (P i).top (R.eval (Form.comap u (P i).form))) ∧
      (∀ j, E.index j = i → W.weight j ≠ 0 → Y = X j) ∧ E.weight i.1 * a ≤ ∑ j with E.index j = i, W.weight j * f j := by
    by_cases m : ∃ j, E.index j = i ∧ W.weight j ≠ 0
    swap
    · refine ⟨_, 0, R.eval (Form.comap u (P i).form), (P i).fin_bot, le_rfl, fun o => le_add_left ?_, fun j a b => (m ⟨j, a, b⟩).elim,
        (mul_zero _).trans_le (Finset.sum_nonneg fun j _ => mul_nonneg (W.nonneg j) (hf j))⟩
      cases o; exacts [by simp [H, shiftedSlopeSecondMoment, Piece.lower, Piece.upper], le_rfl]
    obtain ⟨j, rfl, n⟩ := m
    have k := (fin j).secondMoment_half_le onto agree hs hb (near j).1 (near j).2.1 (near j).2.2
    have a := fin j
    rw [E.piece_eq j] at a k
    refine ⟨X j, f j, Q.eval (W j).form, ⟨⟨a.sh, a.bot_le, a.le_top⟩, a.fin⟩, hf j, fun o => (k o).trans_eq ?_, fun _ e _ => E.index.injective e ▸ rfl,
      by simp [sum_filter, (E.weight_eq j).resolve_left n]⟩
    have k := chainInstability_eq_add_sq (p := (E.member _).probe.comp u) (g := Form.comap u (E.chern j)) (fun y => ((E.member _).pow ι).subq (E.index j).2 (u y))
      (fun y => ((E.member _).pow ι).deg_eq (E.index j).2 (u y)) R (Q.eval (W j).form)
    have z := ((E.member _).size_pow ι (E.index j).2).trans (congrArg (r * Piece.size ·) (E.piece_eq j)).symm
    rw [ENNReal.ofReal_add (by positivity [he j]) (by positivity [(W j).size_nonneg]), add_right_comm, add_assoc, ← mul_assoc r, ← z, agree (E.chern j)]
    exact congrArg _ k
  choose Y a k yfin ha half same cost using ext
  have hv m t : 0 ≤ R'.eval fun y => (E.member m).var (u y) t := R'.eval_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have big : 1 ≤ (D + 4) * (s * W.sum e + b * W.sum e' + 1) := by nlinarith
  obtain ⟨mem, main⟩ := split u E.toEnsemble (fun m t => Y ⟨m, t⟩) (fun m t => a ⟨m, t⟩ + r * R'.eval fun y => (E.member m).var (u y) t)
    (ε := (D + 4) * (s * W.sum e + b * W.sum e' + 1)) h.fair h.low (fun m t => yfin ⟨m, t⟩) (fun m t => by positivity [ha ⟨m, t⟩, hv m t])
    (fun m t => ⟨k ⟨m, t⟩, fun o => (half ⟨m, t⟩ o).trans (by
      rw [ENNReal.ofReal_add (ha _) (mul_nonneg hr (hv m t)), ← R'.eval_const_mul]; simp only [r, ← Member.var_pow]
      exact add_le_add le_rfl (whole (p := (E.member m).probe.comp u) (fun y => ((E.member m).pow ι).subq t (u y)) (fun y => ((E.member m).pow ι).memLp t (u y)) _))⟩)
    (by
      have c := (sum_le_sum (s := univ) fun i _ => cost i).trans ((sum_fiberwise ..).trans_le total)
      have v := R'.eval_mono fun x => (h.var (u x)).trans (le₂ x)
      simp only [Ensemble.var, Mixture.eval_fun_sum, Mixture.eval_const_mul] at v
      simp only [Fintype.sum_sigma, sum_add_distrib, mul_add (E.weight _), ← mul_sum, mul_left_comm (E.weight _) r] at c ⊢
      linear_combination c + r * v - eD + D * hH + (zero_le_four : (0 : ℝ) ≤ 4))
    (fun y => ((h.var (u y)).trans (le₂ y)).trans (le_mul_of_one_le_left (sq_nonneg _) big))
    (fun y v => (h.disc _ _).trans (mul_le_mul ((le y).2.trans (le_mul_of_one_le_left (d.nonneg y) big)) (le v).2 (le v).1 (by positivity [d.nonneg y]))) x
  have main := (E.sum_index_le _ fun _ _ => Finset.sum_nonneg fun _ _ => Piece.sq_nonneg ..).trans main
  refine le_trans ?_ ((add_le_add main (mul_le_mul_of_nonneg_left ((h.centre (u x)).trans (le₂ x)) hr)).trans (by linear_combination r * q x ^ 2 * hH))
  gather_sums
  refine sum_le_sum fun j _ => ?_
  rcases eq_or_ne (W.weight j) 0 with z | z
  · simp [z]
  have law (A B : L.Sub ι) : (P (E.index j)).law (u x) A B = (W j).law (u x) A B := by rw [E.piece_eq j]; rfl
  have ends o : (P (E.index j)).lower (Y (E.index j)) o = (W j).lower (X j) o ∧ (P (E.index j)).upper (Y (E.index j)) o = (W j).upper (X j) o := by
    rw [same _ j rfl z, E.piece_eq j]; exact ⟨rfl, rfl⟩
  have mem := mem _ (E.index j).2
  simp only [P] at law ends
  simp only [Piece.sq, Sigma.eta, law, ends] at mem ⊢
  refine mul_le_mul_of_nonneg_left ?_ (W.nonneg j)
  have l o := ((fin j).lower o).sq_le ((fin j).upper o) ((fin j).lower_le o) (mem o) ((W j).form (u x)) (E.chern j (u x))
  have p := (fin j).mul_slopeTail_le_meanSquare_for_price (mem false) (mem true) ht
  simp only [Bool.forall_bool, Fintype.sum_bool, Piece.lower, Piece.upper, Bool.cond_true, Bool.cond_false, Piece.sq, Piece.size, rk_pow, Stage.Cover.chern] at l p ⊢
  linarith [l.1, l.2, mul_nonneg ht ((fin j).price_pieceDegreeExcess_nonneg (u x) t)]

theorem Stages.IsWeaklyFlat.restricts {W : Stages c U I} {𝒰} (h : W.IsWeaklyFlat 𝒰) (sw : c.C.HasSwaps) (u : ShiftEquivariantMap V U) {q : Form V} (pos : R.Positive (forms V))
    (pos₀ : Q.Positive (forms U)) (d : q.PosDef) : W.Restricts ι 𝒰 u R Q q := by
  obtain ⟨g, p⟩ := Form.exists_posDef U
  let q' := q + (2 : ℝ) • Form.comap u g
  obtain ⟨D, le⟩ := Cut.exists_form_le d q'
  have pos' : (.map (·, 0) R + .map (0, ·) Q : Mixture (V × U)).Positive (forms _) := .of_le fun x => by
    obtain ⟨A, a⟩ := pos.exists_le (.dirac x.1)
    obtain ⟨B, b⟩ := pos₀.exists_le (.dirac x.2)
    rw [← x.fst_add_snd]
    refine (Mixture.range _).add_mem ⟨A, ?_⟩ ⟨B, ?_⟩ <;> rw [smul_add]
    · exact .trans (by simpa using a.map (u := (·, (0 : U))) fun f m => (Form.comap .inl ⟨f, m⟩).mem) Mixture.le_add_right
    · exact .trans (by simpa using b.map (u := ((0 : V), ·)) fun f m => (Form.comap .inr ⟨f, m⟩).mem) Mixture.le_add_left
  obtain ⟨K, hK, bound⟩ := Stage.Cover.exists_mul_price_stageDegreeExcess_le (U := U) c ι sw pos' (Form.PosDef.prod (g := q') (k := (2 : ℝ) • g)
    (fun x n => add_pos_of_pos_of_nonneg (d x n) (mul_nonneg zero_le_two (p.nonneg _))) fun x n => mul_pos two_pos (p x n))
  refine ⟨K * D ^ 2, by positivity, (h.cover g p).mono fun n ⟨E, fair⟩ δ δ₀ δ₁ X s b e e' hs hb fin near x => ?_⟩
  have root : √δ ≠ 0 := Real.sqrt_ne_zero'.2 δ₀
  have k := bound (u := u.comp .fst + √δ • .snd) fair (fun y => ⟨(0, (√δ)⁻¹ • y), by simp [smul_inv_smul₀ root]⟩) (fun f => by simp [Mixture.eval_const_mul])
    (fun y => ⟨p.nonneg _, by
      have e := g.parallelogram (u y.1) (√δ • y.2)
      simp [q'] at e ⊢
      linarith [p.nonneg (u y.1 - √δ • y.2), d.nonneg y.1, mul_le_of_le_one_left (p.nonneg y.2) (NNReal.coe_le_one.2 δ₁)]⟩) hs hb.le fin near (x, 0)
  simp only [ShiftEquivariantMap.add_apply, ShiftEquivariantMap.comp_apply, ShiftEquivariantMap.fst_apply, ShiftEquivariantMap.smul_apply, ShiftEquivariantMap.snd_apply, smul_zero, add_zero, Form.prod_apply, Form.apply_zero] at k
  rcases eq_or_ne x 0 with rfl | z
  · have cont : Continuous ((W n).price (u 0) X) := continuous_finsetSum _ fun j _ => .const_mul
      (((continuous_h0 ((fin j).isSubbundlePair_ev_of_le (Piece.fin_top _) (fin j).le_top _)).comp (by fun_prop)).add
        ((continuous_h1 ((Piece.fin_bot _).isSubbundlePair_ev_of_le (fin j) (fin j).bot_le _)).comp (by fun_prop))) _
    simp only [Form.apply_zero, mul_zero, zero_pow two_ne_zero] at k ⊢
    exact mul_nonpos_of_nonneg_of_nonpos hb.le (le_of_tendsto (cont.continuousWithinAt (s := .Ioi 0))
      (eventually_nhdsWithin_of_forall fun t (l : 0 < t) => nonpos_of_mul_nonpos_right (k t l.le) l))
  have hq := d x z
  have hH : 0 ≤ s * (W n).sum e + b * (W n).sum e' := add_nonneg (mul_nonneg hs (Stage.sum_nonneg _ fun j => by simpa using (near j).1 _ (fin j)))
    (mul_nonneg hb.le (Stage.sum_nonneg _ fun j => by simpa using (near j).2.1 _ (fin j)))
  have k := k (b * q x) (by positivity)
  grw [← sq_abs (q' x), le x] at k
  exact le_of_mul_le_mul_left (by linarith) hq

end GaussianFoundations.Points.Construction.Flat
