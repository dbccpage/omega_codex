import Gln.GaussianModel.RankTwo.Descent.Sides.Volumes.FullSystems.Fibre

namespace RankTwoForms.Descent.Full
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules Maass Maass.Varieties Yomdin Lin.Sub Filter Topology

private theorem exists_move {L : Lin} [World L] {N A : L.Sub Unit} {u v c : ℝ} (p : 0 ≤ u) (n : Neutral N) (l : A ≤ N) (h : skewHt u v A < c) :
    ∃ B, IsSubbundlePair B N ∧ ht B + u * exc B A + v * exc A B ≤ c := by
  have : Nonempty {B : L.Sub Unit // Bdl B} := ⟨⊤, by simp⟩
  obtain ⟨⟨Z, z⟩, h⟩ := exists_lt_of_ciInf_lt h
  refine ⟨Z ⊓ N, ⟨Bdl.inf z n.1, n.1, inf_le_right⟩, le_trans ?_ h.le⟩
  grw [ht_inf_neutral z n, inf_comm, Hulls.excess_inf_right_of_le₂ l, inf_le_right]

section
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {h : Height k F} {X Y V : Sys Ω} {d d' p t u v γ η μ ν D : ℝ} {m : ℕ}

private theorem bounds {N A B} (x : (sys N A).Over k F) (q : IsSubbundlePair B (h.emb N)) (u0 : 0 < u) (e : 0 < η) (v0 : 0 < v)
    (c : ht B + η⁻¹ * u * exc B (h.emb N ⊓ h.emb A) + v * u * exc (h.emb N ⊓ h.emb A) B ≤ d * u * exc N A) :
    ht B ≤ d * u * exc N A ∧ exc B (h.emb A) ≤ η * d * exc N A ∧ exc (h.emb N) B ≤ (1 + d / v) * exc N A := by
  obtain ⟨n, a, -⟩ := Sys.over_sys.1 x
  have p := ht_nonneg q.1
  have r := mul_nonneg (mul_pos (inv_pos.2 e) u0).le (exc_nonneg B (h.emb N ⊓ h.emb A))
  have s := mul_nonneg (mul_pos v0 u0).le (exc_nonneg (h.emb N ⊓ h.emb A) B)
  refine ⟨by linarith, (excess_mono₃ le_rfl (inf_le_right (a := h.emb N))).trans ?_, ?_⟩
  · exact ((le_div_iff₀' (mul_pos (inv_pos.2 e) u0)).2 (by linarith : _ ≤ d * u * exc N A)).trans_eq (by field_simp)
  grw [excess_triangle₄ _ (h.emb N ⊓ h.emb A) B, Hulls.excess_self_inf₃, h.emb.exc_apply_apply (h.le n) a,
    (le_div_iff₀' (mul_pos v0 u0)).2 (by linarith : _ * exc (h.emb N ⊓ h.emb A) B ≤ d * u * exc N A)]
  exact le_of_eq (by field_simp)

theorem moved_mul (x : X.Over k F) (y : Y.Over k F) (u0 : 0 < u) (e : 0 < η) (v0 : 0 < v) (D0 : 0 ≤ D) (d0 : 0 ≤ d) (d1 : 0 ≤ d')
    (hx : Norms.skew h X (η⁻¹ * u) (v * u) < d * u) (hy : h.tilt Y (η⁻¹ * u) ≤ d' * u) (hp : (d + η * (1 + d / v)) * (1 + d' * η) + (1 + d / v) * d' ≤ (1 - γ) * D * p)
    (he : η * (D * (d + d' + 1) + (1 + d / v) * (1 + d' * η)) ≤ γ * D * γ) :
    Moved h (D * u) (η * u) η (X * Y) ((1 - γ) * (D * u) * (p * (X * Y).rank)) (γ * (D * u) * (γ * (X * Y).rank)) := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨kn, fa, r⟩ := Sys.over_sys.1 x
  have fn := h.le kn
  rw [Norms.skew_sys h fn fa, div_lt_iff₀ r] at hx
  obtain ⟨B, q, c⟩ := exists_move (by positivity) (h.neutral kn) inf_le_left hx
  obtain ⟨b₁, b₂, b₃⟩ := bounds x q u0 e v0 c
  obtain ⟨S, s, n, a, b⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (eventually_on B)))
  obtain ⟨N', A', T, -, dis, n', a', rfl⟩ := Y.exists_off s
  replace n' := On.compl n' dis
  replace a' := On.compl a' dis
  obtain ⟨kn', fa', r'⟩ := Sys.over_sys.1 y
  have fn' := h.le kn'
  obtain ⟨B', bdl, le, b', c'⟩ := exists_tiltHt (Λ := η⁻¹ * u) (by positivity) (h.neutral kn') (inf_le_left (b := h.emb A'))
  have q' : IsSubbundlePair B' (h.emb N') := ⟨bdl, (h.neutral kn').1, le⟩
  replace b' := b' _ (h.on fn' n') (Class.inf _ (h.on fn' n') (h.on fa' a'))
  rw [h.tilt_sys fn' fa', div_le_iff₀ r', ← c', dist_eq_excess_add_excess, mul_add, ← add_assoc] at hy
  obtain ⟨c₁, c₂, c₃⟩ := bounds y q' u0 e (inv_pos.2 e) hy
  rw [div_inv_eq_mul] at c₃
  have P := adds_inf q q' (On.indep_compl (Class.prod _ b (h.on fn n)) (Class.prod _ b' (h.on fn' n')))
  have height := P.ht_eq
  have rank := P.rk_eq
  rw [(h.emb.map_inf fn fn' ▸ h.neutral (k.inf kn kn') : Neutral (h.emb N ⊓ h.emb N')).2, (h.neutral kn).2, (h.neutral kn').2, sub_zero, sub_zero, sub_zero] at height
  rw [← excess_of_ge₂ q.3, ← excess_of_ge₂ le] at height rank
  have := exc_nonneg (h.emb N') B'
  have := ht_nonneg q.1
  have := ht_nonneg bdl
  have w := (mul_pos u0 (mul_pos r r')).le
  refine ⟨_, _, _, (sys_mul n a n' a').symm, k.inf kn kn', Class.sup _ fa fa', P.isSubbundlePair_tensor.1, ?_⟩
  rw [h.emb.map_inf fn fn', h.emb.map_sup fa fa', excess_of_ge₂ P.isSubbundlePair_tensor.3, rank, height, excess_inf_sup_of_on_compl₂ n a n' a', Sys.rank_mul, Sys.rank_sys, Sys.rank_sys]
  refine ⟨P.isSubbundlePair_tensor.3, by grw [b₃, c₃, b₁, c₁]; linarith [mul_le_mul_of_nonneg_right hp w], ?_⟩
  grw [excess_sup_le₂, excess_inf_sup_of_on_compl₂ b (h.on fa a) (h.on fn' n') (h.on fa' a'), excess_inf_sup_of_on_compl₂ (h.on fn n) (h.on fa a) b' (h.on fa' a'), h.emb.exc_apply_apply fn fa, h.emb.exc_apply_apply fn' fa',
    b₂, c₂, b₃, c₃]
  linarith [mul_le_mul_of_nonneg_right he w]

theorem hull_le [Complete Ω] (c : Moved h D t η Y ((1 - γ) * D * (p * Y.rank)) (γ * D * (γ * Y.rank))) (r : k.Rich) (y : Y.Over k F) (v : V.Over k F) (e : h.Even V D t η)
    (D0 : 0 < D) (t0 : 0 ≤ t) (η0 : 0 ≤ η) (μ0 : 0 < μ) (ν0 : 0 ≤ ν) (γ0 : 0 < γ) (γ1 : γ < 1)
    (flat : (Y * V).hull k ((m + 1) * μ) - (Y * V).hull k μ ≤ γ * (μ / (m + 1))) : m * Y.hull k ν ≤ (m + 1) * μ * p + 2 * m * γ * ν := by
  have y0 := y.pos
  have v0 := v.pos
  have := c.cuts (Λ := (m + 1) * μ) r v e D0 t0 η0 (by positivity) ν0 γ0.le (sub_pos.2 γ1) m (by positivity)
  have few (l) (l' : l ∈ Finset.range m) : share k ((m + 1) * μ) (Y * V) l ≤ γ * Y.rank * V.rank := by
    have : (l + 1 : ℝ) ≤ m := mod_cast Finset.mem_range.1 l'
    rw [Yomdin.share, div_le_iff₀ (sub_pos.2 (div_add_two_lt_div_add_one_for_price (by positivity) l)), (y.mul v).raw_eq_rank_mul_hull, (y.mul v).raw_eq_rank_mul_hull, ← mul_sub, Sys.rank_mul]
    calc _ ≤ Y.rank * V.rank * ((Y * V).hull k ((m + 1) * μ) - (Y * V).hull k μ) := by
          gcongr
          exacts [div_le_self (by positivity) (by simp), (le_div_iff₀' (by positivity)).2 (by nlinarith)]
      _ ≤ γ * Y.rank * V.rank * ((m + 1) * μ / ((m + 1) * (m + 1))) := by grw [flat]; exact le_of_eq (by field_simp)
      _ ≤ γ * Y.rank * V.rank * ((m + 1) * μ / ((l + 1) * (l + 2))) := by gcongr _ * (_ / (?_ * ?_)) <;> linarith
      _ = _ := by field_simp; ring
  grw [Finset.sum_le_sum few, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc, mul_div_cancel_right₀ _ v0.ne', y.raw_eq_rank_mul_hull] at this
  exact le_of_mul_le_mul_left (by linarith) y0

end

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X : ∀ n, Sys (Ω n)} {i : Fin 2} {a b v : ℝ}

private theorem both (f g : ℝ → ℝ) {a b : ℝ} (p : f 0 < a) (q : g 0 < b) (c : Continuous f := by fun_prop) (d : Continuous g := by fun_prop) : ∃ t > 0, f t < a ∧ g t < b :=
  (((c.tendsto 0).eventually_lt_const p).and ((d.tendsto 0).eventually_lt_const q)).exists_gt

theorem lower_nonpos (x : 𝓕.UpperLe X b) (a0 : 0 < a) (deg : 𝓕.deg X i ≤ a) (full : a ≤ 𝓕.hullOver {i} X a) (v0 : 0 < v) : 𝓕.lower X i v ≤ 0 := by
  by_contra! pos
  obtain ⟨d, lt, da⟩ := exists_between (max_lt a0 (sub_lt_self a pos))
  obtain ⟨d0, lt⟩ := max_lt_iff.1 lt
  obtain ⟨p, dp, pa⟩ := exists_between da
  obtain ⟨m, big⟩ := ((tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 pa)).eventually_gt_atTop p).exists
  obtain ⟨γ, γ0, room, gain⟩ := both (fun γ => d + γ * p) (fun γ => (m + 1) * p + 2 * m * γ * a) (a := p) (b := m * a) (by simpa) (by linarith)
  obtain ⟨δ, δ0, room, fine⟩ := both (fun δ => d + (1 + d / v) * (2 * δ)) id (a := (1 - γ) * p) (b := γ / (m + 1)) (by linarith) (by rw [id]; positivity)
  obtain ⟨D, F, T, D0, f, thin, few⟩ := exists_axis_pad x i δ0
  obtain ⟨η, η0, hp, he⟩ := both (fun η => (d + η * (1 + d / v)) * (1 + 2 * δ * η) + (1 + d / v) * (2 * δ)) (fun η => η * (D * (d + 2 * δ + 1) + (1 + d / v) * (1 + 2 * δ * η)))
    (a := (1 - γ) * p) (b := γ * D * γ) (by linarith) (by rw [zero_mul]; positivity)
  have o := x.1.over
  have e := (inv_pos.2 η0).le
  have skew : 𝓕.skew X i η⁻¹ v < d := lt_of_le_of_lt (ge_of_tendsto (x.1.tendsto_sideTail false i v0.le)
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop η⁻¹).mono fun _ l => o.skew_mono i e v0.le l le_rfl)) (by rw [sideTail_false]; linarith)
  have lim {Λ} (l : 0 ≤ Λ) := tendsto_hullIn ((T.over.mul o).mul f.even.over) (T.unit_pos {i}) l
  have many := (hullOver_le_mul f.even.over o D0.le).trans (T.hullOver_le {i} (f.even.over.mul o) D0.le)
  rw [f.hullOver_eq D0.le, Finset.prod_singleton, Pi.single_eq_same, min_self, mul_comm F, ← mul_assoc] at many
  refine gain.not_ge ((mul_le_mul_of_nonneg_left (full.trans (T.hullOver_le _ o a0.le)) m.cast_nonneg).trans
    (le_of_tendsto ((tendsto_hullIn (T.over.mul o) (T.unit_pos _) a0.le).const_mul _) ?_))
  filter_upwards [o, T.over, f.even.over, f.even.even i η η0, (o.tendsto_skew i e v0.le).eventually_lt_const skew,
    T.over.eventually_tilt_le (c := 2 * δ) e ((T.over.tilt_le_of_nat (T.even.tilt_le i) e).trans_lt (by linarith)),
    ((lim (Λ := (m + 1) * D) (by positivity)).sub (lim D0.le)).eventually_le_const (u := γ / (m + 1) * D)
      (by linarith [few ((m + 1) * D) (by positivity), mul_lt_mul_of_pos_right (show δ < _ from fine) D0])] with n x t f even hx ht flat
  have u := 𝓕.unit_pos n
  have k := T.unit_pos {i} n
  have moved := moved_mul (p := p / D) x t u η0 v0 D0.le d0.le (by positivity) ((div_lt_iff₀ u).1 hx) ht (hp.le.trans_eq (by field_simp)) he.le
  rw [mul_comm (X n)] at moved
  rw [← sub_div, div_le_iff₀ k, mul_assoc _ D] at flat
  rw [← mul_div_assoc, div_le_iff₀ k]
  rw [Pi.single_eq_same] at even
  have γ1 : γ < 1 := sub_pos.1 (pos_of_mul_pos_left (room.trans' (by positivity)) (d0.trans dp).le)
  simp only [Pi.mul_apply] at flat ⊢
  exact (hull_le (m := m) (ν := a * T.unit {i} n) moved (𝓕.term n).rich (t.mul x) f even (by positivity) (by positivity) η0.le (mul_pos D0 k) (by positivity) γ0 γ1
    (flat.trans_eq (by ring))).trans_eq (by field_simp)

theorem isEven_of_tails {L : Lin} [World L] {N A B : L.Sub Unit} {D t η : ℝ} (q : IsSubbundlePair B N) (n : Neutral N) (t0 : 0 < t) (D0 : 0 ≤ D)
    (near : h1 ⊥ B (t / 2) / (t / 2) + dist B (N ⊓ A) ≤ η * exc N A)
    (mean : 2 * h0 B N (-D) + D * (rk N - rk B) - ht B + 3 * h1 ⊥ B (t / 2) + D * (h1 ⊥ B (t / 2) / (t / 2)) ≤ t * exc N A) : IsEven N A D t η := by
  have b := isSubbundlePair_bot q.1
  have s := subquotient_step_right b (-t)
  have few := mul_quot_step_le b (-t) (t / 2)
  have r : rk B - rk (step ⊥ B (-t)) ≤ h1 ⊥ B (t / 2) / (t / 2) := (le_div_iff₀ (half_pos t0)).2 (by linarith)
  refine ⟨_, s.1, s.3.trans q.3, by grw [dist_triangle _ B, dist_of_le s.3]; linarith, slopesGe_step b _, ?_⟩
  have e := h1_step b (-t)
  rw [neg_neg] at e
  linarith [h0_subadd s q (-D), (slopesLe_step b (-t)).h0_eq s (w := -D) (by linarith), h0_sub_h1 (step ⊥ B (-t)) N (-D), n.2, mul_le_mul_of_nonneg_left r D0,
    h1_anti b (half_le_self t0.le)]

end RankTwoForms.Descent.Full
