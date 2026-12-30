import Gln.GaussianModel.Foundations.Nullstellensatz.MeanField.GibbsState

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Mean
open _root_.GaussianFoundations.Flag Galois MeasureTheory Set Filter Topology Equiv Real Shadow

variable {K L : Lin} [Tensor K] [Tensor L] {d e : ℕ} {a b c : ℝ} {S : Set Site} {C D D' : RankOneConstantFlag K} {ρ : RankOneConstantFlag L} {P : Spins}

abbrev energy (P : Spins) (d : ℕ) (C : RankOneConstantFlag K) (j : SitedFieldEmbedding K L) (ρ : RankOneConstantFlag L) : ℝ := pair (P.statePower ρ d) (img j.toEmb C)

theorem isTest_comp (h : P.IsTest d C) {φ} (s : Score φ) : P.IsTest d (C.comp φ s) :=
  ⟨In.comp h.on (isLat_class (On _)) s, let ⟨_, _, k⟩ := h.bounded; ⟨_, _, k.comp s measurableSet_Icc s.mono.mapsTo_Icc⟩⟩

theorem exists_lawSupportedIn_Icc (h : P.IsTest d C) (k : C.LawSupportedIn (Ici a)) : ∃ b, C.LawSupportedIn (Icc a b) :=
  let ⟨_, b, m⟩ := h.bounded; ⟨b, (Eventually.and k m).mono fun _ h => ⟨h.1, h.2.2⟩⟩

abbrev lg (D : RankOneConstantFlag K) : RankOneConstantFlag K := D.comp _ (score_log_max one_pos)

theorem logFlag_apply_of_lawSupportedIn (h : D.LawSupportedIn (Ici 1)) (t) : lg D t = D (exp t) := by
  obtain l | l := le_or_gt t 0
  · rw [comp_apply_top _ _ fun x => l.trans (log_nonneg (le_max_right ..))]
    exact (lawSupportedIn_Ici_iff.1 (h.mono (by simpa))).symm
  · exact comp_apply _ _ fun x => by rw [le_log_iff_exp_le (by positivity)]; simp [l.not_ge]

theorem continuous_log_max_one : Continuous fun x : ℝ => log (max x 1) := .log (by fun_prop) fun x => by positivity

variable [Complete K] [Complete L]

theorem energy_nonneg (j : SitedFieldEmbedding K L) (s : IsState (P.sites {0}) ρ) (d) (k : C.LawSupportedIn (Icc a b)) {φ ψ} (p : Score φ) (q : Score ψ) (cp : Continuous φ)
    (cq : Continuous ψ) (u v w c : ℝ) (h : ∀ x ∈ Icc a b, 0 ≤ u * φ x + v * ψ x + w * x + c) :
    0 ≤ u * energy P d (C.comp φ p) j ρ + v * energy P d (C.comp ψ q) j ρ + w * energy P d C j ρ + c := by
  replace s := P.isState_statePower s d; replace k := k.map (.ofEmb j.toEmb)
  simp only [energy, img, Flag.map_comp]
  generalize P.statePower ρ d = y at s; generalize C.map (.ofEmb j.toEmb) = z at k
  have e {φ} (p : Score φ) : pair y (z.comp φ p) = ∫ x, x.1 * φ x.2 ∂joint y z := by simpa [pair] using integral_joint_comp y z .id p fun x => x.1 * x.2
  rw [e, e, pair, ← mul_one c, ← s.mean, ← mean_fst y z]; simp only [← integral_const_mul]
  rw [← integral_add, ← integral_add, ← integral_add]
  · exact integral_nonneg_of_ae (((ae_fst y z (IsWeight.ae s.bounded)).and (ae_snd y z k)).mono fun x m => (mul_nonneg m.1 (h _ m.2)).trans_eq (by ring))
  all_goals exact integrable_bounded s.bounded.choose_spec k (by fun_prop)

theorem exists_product (h : P.IsTest d D) (h' : P.IsTest e D') (p : D.LawSupportedIn (Ici 1)) (p' : D'.LawSupportedIn (Ici 1)) :
    ∃ F, P.IsTest (d + e) F ∧ F.LawSupportedIn (Ici 1) ∧ ∀ (E : Extension K) ρ, IsState (P.sites {0}) ρ →
      energy P (d + e) F E.j ρ = energy P d D E.j ρ * energy P e D' E.j ρ ∧
        energy P d (lg D) E.j ρ + energy P e (lg D') E.j ρ ≤ energy P (d + e) (lg F) E.j ρ := by
  obtain ⟨τ, hτ, fix⟩ : ∃ τ : Perm ℕ, (∀ n < e, τ n = d + n) ∧ ∀ n, τ n < e + d ↔ n < e + d :=
    ⟨Spins.ofFin (finAddFlip.trans (finCongr (add_comm d e))), fun n l => by
      rw [Spins.ofFin_of_lt _ (by omega)]; simp [finAddFlip_apply_mk_left l], fun _ => Spins.ofFin_lt _⟩
  obtain ⟨T, l, c, o⟩ := exists_countable h.on
  obtain ⟨T', -, c', o'⟩ := exists_countable fun t => on_univ (img (perm (P.move τ)) D' t)
  have dj : Disjoint (P.sites (Ici d)) (T ∪ P.sites (Iio d)) := .union_right (disjoint_compl_right.mono_right l) (P.disjoint_sites (by grind))
  obtain ⟨g, f, off⟩ := Site.exists_move_off (P.countable_sites _) c' (c.union (P.countable_sites _)) dj
  let G := img (perm g) (img (perm (P.move τ)) D')
  obtain ⟨b, k⟩ := exists_lawSupportedIn_Icc h p; obtain ⟨b', k'⟩ := exists_lawSupportedIn_Icc h' p'
  replace k' : G.LawSupportedIn (Icc 1 b') := (k'.map _).map _
  have w : IsWeight D := ⟨b, k.mono (by grind)⟩; have w' : IsWeight G := ⟨b', k'.mono (by grind)⟩
  have kF := lawSupportedIn_times k k' zero_le_one zero_le_one
  refine ⟨times D G, ⟨on_times w w' (fun t => P.off_mono (h.on t)) fun t => ?_, _, _, kF⟩, kF.mono (by grind), fun E ρ s => ?_⟩
  · have := On.image (P.off_move («π» := τ) (B := Ici (d + e)) (h'.on t) (by grind)) g
    rwa [g.image_compl, Site.image_of_fix fun s m => f s (P.sites_mono (by grind) m)] at this
  have x := P.isState_statePower s
  have oy t := P.on_move («π» := τ) (B := Ici d) ((x e).on t) (by grind)
  have y : IsState (T ∪ P.sites (Iio d))ᶜ (img (perm (P.move τ)) (P.statePower ρ e)) :=
    ⟨fun t => On.compl (oy t) dj.symm, IsWeight.map (x e).bounded _, ((Map.isEmb_ofEmb _).mean _).trans (x e).mean⟩
  have q (C : RankOneConstantFlag K) : energy P e C E.j ρ = pair (img (perm (P.move τ)) (P.statePower ρ e)) (img E.j.toEmb (img (perm g) (img (perm (P.move τ)) C))) := by
    rw [energy, ← (Map.isEmb_ofEmb (perm (P.move τ))).pair, ← (Map.isEmb_ofEmb (perm g)).pair]
    congr 1 <;> ext1 t; exacts [On.fixed (oy t) f, by simp]
  have oD t : On (T ∪ P.sites (Iio d)) (img E.j.toEmb D t) := E.j.on (On.inl (o t))
  have oG t : On (T ∪ P.sites (Iio d))ᶜ (img E.j.toEmb G t) := E.j.on (On.compl (On.image (o' t) g) off)
  rw [q, q]; simp only [energy, P.statePower_add s hτ]
  refine ⟨by rw [img_times w w']; exact pair_times (x d).bounded (w.map _) y.bounded (w'.map _) (fun t => On.inr ((x d).on t)) oD y.on oG, ?_⟩
  have add : lg D + lg G = lg (times D G) := add_eq
    (fun a b => by
      rw [logFlag_apply_of_lawSupportedIn p, logFlag_apply_of_lawSupportedIn (k'.mono (by grind)), logFlag_apply_of_lawSupportedIn (kF.mono (by grind))]
      exact inf_le_times w w' (exp_pos a).le (exp_pos b).le (exp_add ..).le) <| le_of_eq <| by
      have := continuous_log_max_one
      rw [mean_comp, mean_comp, mean_comp, integral_times w w' _, ← integral_fst D G _, ← integral_snd D G _,
        ← integral_add (integrable_bounded k k' (this.comp' continuous_fst)) (integrable_bounded k k' (this.comp' continuous_snd))]
      refine integral_congr_ae (((ae_fst D G k).and (ae_snd D G k')).mono fun x m => ?_)
      simp only [max_eq_left, m.1.1, m.2.1, one_le_mul_of_one_le_of_one_le]; exact log_mul (by grind) (by grind)
  rw [← add, img.eq_1 _ (_ + _), (Map.isEmb_ofEmb _).map_add]
  refine le_trans (le_of_eq ?_) (le_pair_add_right ..)
  simp only [img, Flag.map_comp]; congr 1 <;> symm
  · exact pair_times_left (x d).bounded y (lawSupportedIn_comp_log one_pos (k.map _)) (fun t => On.inr ((x d).on t)) (In.comp oD (isLat_class (On _)) _)
  · rw [times_comm (x d).bounded y.bounded]
    exact pair_times_left y.bounded ⟨fun t => by rw [compl_compl]; exact On.inr ((x d).on t), (x d).bounded, (x d).mean⟩
      (lawSupportedIn_comp_log one_pos (k'.map _)) y.on (In.comp oG (isLat_class (On _)) _)

theorem exists_power (h : P.IsTest d D) (p : D.LawSupportedIn (Ici 1)) (n : ℕ) :
    ∃ e F, P.IsTest e F ∧ F.LawSupportedIn (Ici 1) ∧ ∀ (E : Extension K) ρ, IsState (P.sites {0}) ρ →
      energy P e F E.j ρ = energy P d D E.j ρ ^ (n + 1) ∧ (n + 1) * energy P d (lg D) E.j ρ ≤ energy P e (lg F) E.j ρ := by
  induction n with
  | zero => exact ⟨d, D, h, p, by simp⟩
  | succ n ih =>
    obtain ⟨e, F, h', p', k⟩ := ih
    obtain ⟨G, a, b, c⟩ := exists_product h' h p' p
    exact ⟨_, G, a, b, fun E ρ s => ⟨by rw [(c E ρ s).1, (k E ρ s).1]; ring, by push_cast; linarith [(c E ρ s).2, (k E ρ s).2]⟩⟩

theorem exists_min (h : P.IsTest d C) (k : C.LawSupportedIn (Icc 0 b)) (θ : ℝ) {ε : ℝ} (e0 : 0 < ε) : ∃ N > 0, ∃ e T, P.IsTest e T ∧
    ∀ (E : Extension K) ρ, IsState (P.sites {0}) ρ →
      energy P e T E.j ρ ≤ N * min θ (energy P d C E.j ρ) ∧ (energy P d C E.j ρ = θ → N * (θ - ε) ≤ energy P e T E.j ρ) := by
  obtain ⟨r, r0, small⟩ := exists_pos_mul_lt (half_pos e0) (b ^ 2)
  obtain ⟨n, large⟩ := exists_nat_gt (1 / (r * (ε / 2)))
  rw [div_lt_iff₀ (by positivity)] at large
  have p := (Score.add 1).comp (.mul r0.le)
  obtain ⟨e, F, f, one, pw⟩ := exists_power (isTest_comp h p) (k.comp p measurableSet_Ici fun x m => by simpa using mul_nonneg r0.le m.1) n
  obtain ⟨b', k'⟩ := exists_lawSupportedIn_Icc f one
  obtain ⟨N, hN⟩ : ∃ N, N = (n + 1) * r := ⟨_, rfl⟩
  have N0 : 0 < N := hN ▸ by positivity
  have q := (Score.min (N * θ)).comp (score_log_max one_pos)
  refine ⟨N, N0, e, _, isTest_comp f q, fun E ρ s => ?_⟩
  obtain ⟨pw, lw⟩ := pw E ρ s
  have A := energy_nonneg E.j s d k p ((score_log_max one_pos).comp p) (by fun_prop) (continuous_log_max_one.comp' (by fun_prop))
  have B := energy_nonneg E.j s e k' q (score_log_max one_pos) (continuous_log_max_one.min continuous_const) continuous_log_max_one
  rw [lg, comp_comp] at lw
  generalize energy P d C E.j ρ = η at A ⊢
  have u : exp (-(N * η)) * energy P e F E.j ρ ≤ 1 := by
    rw [exp_neg, inv_mul_le_one₀ (exp_pos _), pw, hN, mul_assoc, ← Nat.cast_succ, exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith [A 1 0 0 0 fun x m => by nlinarith [m.1]])
      (by linarith [A (-1) 0 r 1 fun x _ => by linarith, add_one_le_exp (r * η)]) _
  have v x (m : x ∈ Icc 1 b') : 0 < exp (-(N * η)) * x ∧ log (max x 1) ≤ N * η + exp (-(N * η)) * x - 1 := by
    have x0 := one_pos.trans_le m.1
    have := log_le_sub_one_of_pos (mul_pos (exp_pos (-(N * η))) x0)
    rw [log_mul (by simp) x0.ne', log_exp] at this; rw [max_eq_left m.1]; exact ⟨by positivity, by linarith⟩
  refine ⟨?_, fun t => ?_⟩
  · rw [mul_min_of_nonneg _ _ N0.le]
    exact le_min (by linarith [B (-1) 0 0 (N * θ) fun x _ => by grind])
      (by linarith [B (-1) 0 (exp (-(N * η))) (N * η - 1) fun x m => by have := v x m; grind])
  subst t
  have h₁ := B 1 (-1) (exp (-(N * η))) 0 fun x m => by have := v x m; grind
  have h₂ := A 0 1 (-r) (r * (ε / 2)) fun x m => by
    have x0 := mul_nonneg r0.le m.1
    have : (r * x + 1)⁻¹ ≤ 1 - r * x + (r * x) ^ 2 := by rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith [pow_nonneg x0 3]
    have : (r * x) ^ 2 ≤ (r * b) ^ 2 := by gcongr; exact m.2
    rw [max_eq_left (by linarith)]; nlinarith [one_sub_inv_le_log_of_pos (x := r * x + 1) (by positivity)]
  subst hN; nlinarith [mul_nonneg (Nat.cast_add_one_pos n).le h₂, mul_pos r0 e0]

theorem le_energy (M : Mixture P K) {E : Extension K} {ρ} (s : IsState (P.sites {0}) ρ)
    (mean : ∀ d C, P.IsTest d C → energy P d C E.j ρ ≤ ∫ t, energy P d C (M.E t).j (M.ρ t) ∂M.μ) (h : P.IsTest d C) (t) :
    energy P d C E.j ρ ≤ energy P d C (M.E t).j (M.ρ t) := by
  obtain ⟨a, b, k⟩ := h.bounded
  suffices energy P d (C.shift (-a)) E.j ρ ≤ energy P d (C.shift (-a)) (M.E t).j (M.ρ t) by
    simpa [energy, pair_shift_right, (P.isState_statePower s d).mean, (P.isState_statePower (M.state t) d).mean] using this
  replace k : (C.shift (-a)).LawSupportedIn (Icc 0 (b - a)) := k.comp _ measurableSet_Icc fun x => by grind
  replace h : P.IsTest d (C.shift (-a)) := isTest_comp h _
  have c := (continuous_const (y := energy P d (C.shift (-a)) E.j ρ)).min (M.continuous_pair h)
  refine min_eq_left_iff.1 (eq_of_le_integral M c (fun _ => min_le_left ..) (le_of_forall_sub_le fun ε e0 => ?_) t)
  obtain ⟨N, N0, e, T, x, l⟩ := exists_min h k (energy P d (C.shift (-a)) E.j ρ) e0
  refine le_of_mul_le_mul_left (((l E ρ s).2 rfl).trans ((mean e T x).trans ?_)) N0
  rw [← integral_const_mul]
  exact integral_mono ((M.continuous_pair x).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((c.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul N) fun t => (l _ _ (M.state t)).1

end GaussianFoundations.Nullstellensatz.Mean
