import Gln.Reciprocity.FontaineMazur.BaseCurve.Jets.LongFactorProportions

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

namespace Span

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {S : Stairs G.toBundle P} (T : Span S)
  {F : ℕ → Finset ℕ} {σ t r s a b : ℝ} {p : ℕ}

theorem share_le_one (h : IsShare T.F F σ) : σ ≤ 1 := le_of_tendsto' h.tendsto fun n =>
  (div_le_one (T.card_F_pos n)).2 (Nat.cast_le.2 (Finset.card_le_card (h.subset n)))

theorem cap_period_le (h : IsShare T.F F σ) (hσ : 0 < σ) (hp : p.Prime) (ht : 0 < t) (hs : 0 < s) (a : ℝ) :
    T.cap (s • P p) (T.step (T.basic F p a (a + log p)) t) ≤ max (σ - t * log p) 0 := by
  have lp : 0 < log p := by linarith [two_thirds_lt_log hp]
  by_contra! no
  obtain ⟨σ', h1, h2⟩ := exists_between (lt_min no (max_lt (sub_lt_self σ (mul_pos ht lp)) hσ))
  rw [max_lt_iff] at h1
  rw [lt_min_iff] at h2
  refine h2.1.not_ge ?_
  obtain ⟨t₁, h3, h4⟩ := exists_between (show (σ - σ') / log p < t by rw [div_lt_iff₀ lp]; linarith)
  obtain ⟨t₂, h5, h6⟩ := exists_between h3
  obtain ⟨F', sub, h'⟩ := T.exists_le_isShare h h1.2.le h2.2.le
  choose! v mem v' mem' opp height cong inner using fun n (pos : 0 < T.digits p n) =>
    S.exists_vertical hp pos (T.digits_lt p n)
  have norm : ∀ n, 0 < T.digits p n → ‖v n‖ ≤ 1 := fun n pos =>
    ((cong n pos a).norm_eq (prime_smul_pos P hp (exp_pos a))).ge.trans
      (S.norm_le_one (T.fits_digits hp le_rfl n) pos (by linarith))
  have thin := fun n pos u => inner n pos (T.ι n) u (u + T.ι n) (T.ι_pos n)
    (by unfold digits; linarith [T.ι_pos n]) (by linarith [T.ι_pos n]) (by linarith [T.ι_le n])
  have ev := T.digits_pos hp
  refine T.cap_step_le (y := fun n => G.copySum (F n) fun _ => v n) hp (exp_pos a) (ev.mono fun n pos =>
    G.congruentMod_copySum (prime_smul_pos P hp (exp_pos a)).le fun _ _ => cong n pos a) h4 (fun s hs => ?_) hs
  refine (T.cap_le_dim (prime_smul_pos P hp hs) (ev.mono fun n pos => ?_)).trans ?_
  · have := G.htLE_copySum (s := F n) fun _ _ => stepHtLE_zero_iff.1 (height n pos)
    rw [Finset.sum_const_zero, htLE_zero_iff_step] at this
    rw [step, G.left_eq]
    exact Embedding.degGE_sub _ (this _)
  have rest : T.AsymptoticallyLEInSpan ⊤ (T.step (fun n => G.copySum (F n \ F' n) fun _ => v' n) (-t₂)) := by
    refine T.top_le_step (T.isShare_sdiff h h' sub) (r := -(1 / log p)) (ev.mono fun n pos _ =>
      ⟨mem' n pos, (opp n pos).norm_eq.trans_le (norm n pos), fun u => ?_⟩) (by rwa [mul_neg, mul_one_div, neg_lt_neg_iff])
    rw [EuclideanCone.inner_comm]
    refine le_trans ?_ (thin n pos u).2
    linarith [mul_lt_mul_of_pos_right (T.digits_lt p n) (pow_pos (T.ι_pos n) 3)]
  refine (T.le_step_add (ev.mono fun n pos => ?_) rest le_rfl).dim_le.trans
    (T.dim_step_le (x := v) h' (h2.2.trans_le (T.share_le_one h)) (by linarith) (ev.mono fun n pos =>
      ⟨mem n pos, norm n pos, (EuclideanCone.inner_comm ..).trans_le (thin n pos 0).1⟩))
  rw [G.copySum_eq_ite (sub n), G.copySum_eq_ite (Finset.sdiff_subset (s := F n) (t := F' n)), G.copySum_coneAdd]
  refine G.copySum_congr fun i hi => ?_
  by_cases hi' : i ∈ F' n <;> simp [hi, hi']
  exact opp n pos

variable {T} in
theorem Has.le_dim {N : ℕ → G.Sub} {D : ℝ → ℝ} (h : T.Has N D) (hD : Integrable D) (nonneg : 0 ≤ D) :
    min 1 (deg D) ≤ T.dim N := by
  by_contra! no
  obtain ⟨e, h1, h2⟩ := exists_between no
  rw [lt_min_iff] at h2
  have pos := (T.dim_nonneg N).trans_lt h1
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p.Prime := ⟨2, Nat.prime_two⟩
  have lp : 0 < log p := by linarith [two_thirds_lt_log hp]
  obtain ⟨a, ha⟩ := (((aecover_Iic (μ := volume) tendsto_id).integral_tendsto_of_countably_generated
    hD).eventually_const_lt h2.2).exists
  have up := (T.dim_le_cap (prime_smul_pos P hp one_pos) _).trans
    (T.cap_period_le T.isShare_one one_pos hp (div_pos pos lp) one_pos a)
  rw [div_mul_cancel₀ _ lp.ne', max_eq_left (by linarith)] at up
  have far := T.has_basic (a := a) (t := e / log p) (s := (1 - e) / log p) T.isShare_one hp le_rfl
    (le_of_eq (by ring))
  have i1 := hD.indicator (measurableSet_Iic (a := a))
  have i2 := ((IsStep.block a (a + log p)).smul ((1 - e) / log p)).regular.integrable
  have both := ((h.anti (Set.indicator_le_self' (s := Set.Iic a) fun u _ => nonneg u)).of_le (T.le_span_inf _)).add
    (far.of_le (T.le_span_inf _)) fun u => by
      rw [smul_block_apply]
      rcases lt_or_ge a u with h | h
      · exact .inl (Set.indicator_of_notMem (Set.notMem_Iic.2 h) _)
      · exact .inr (if_neg fun h' => h.not_gt h'.1)
  have top := (both.top_le (i1.add i2) (add_nonneg (Set.indicator_nonneg fun u _ => nonneg u)
    (smul_block_nonneg (div_nonneg (by linarith) lp.le) _ _)) (by
      rw [deg, integral_add' i1 i2, integral_indicator measurableSet_Iic, ← deg, deg_smul, deg_block (by linarith),
        add_sub_cancel_left, div_mul_cancel₀ _ lp.ne']
      dsimp only [id] at ha
      linarith)).dim_le.trans (T.dim_sup_le inf_le_left inf_le_left)
  rw [T.dim_top, T.dim_span_inf, T.dim_span_inf] at top
  linarith

theorem le_dim_basic (h : IsShare T.F F σ) (hp : p.Prime) (lt : a < b) (le : b ≤ a + log p) (h0 : 0 ≤ t)
    (ht : t ≤ σ / log p) : (σ / log p - t) * (b - a) ≤ T.dim (T.step (T.basic F p a b) t) := by
  have lp : 0 < log p := by linarith
  have := (T.has_basic h hp le (add_sub_cancel t _).le).le_dim ((IsStep.block a b).smul _).regular.integrable
    (smul_block_nonneg (sub_nonneg.2 ht) _ _)
  rwa [deg_smul, deg_block lt.le, min_eq_right] at this
  nlinarith [T.share_le_one h, div_mul_cancel₀ σ lp.ne']

section

variable (hp : p.Prime) (ab : a < b) (bc : b < a + log p) (hs : 0 < s)
include hp ab bc hs

theorem contact_basic (F : ℕ → Finset ℕ) (r t : ℝ) : ∀ᶠ n in atTop,
    contact (T.κ n • s • P p) (T.step (T.basic F p a b) r n) (T.step (T.basic F p b (a + log p)) t n) = 0 := by
  refine (T.digits_pos hp).mono fun n pos => T.contact_step ?_ hs.le r t
  unfold basic
  rw [G.pairing_copySum (P.nonneg p) fun _ _ => (S.isGaussian _ (S.stairs_mem ..)).mean_eq,
    S.inner_copySum fun _ _ => S.stairs_mem ..,
    S.inner_of_subset (T.fits_digits hp le_rfl n) pos ab bc le_rfl bc.le ab.le le_rfl]
  exact (Finset.sum_nonpos fun _ _ => S.pairing_stairs hp pos (T.digits_lt p n) ab bc).trans (by simp [ab.le, bc.le])

theorem cap_two_parts (h : IsShare T.F F σ) (hr : 0 < r) (le : r ≤ σ / log p) :
    T.cap (s • P p) (T.step (T.basic F p a b) r ⊓ T.step (T.basic F p b (a + log p)) r) ≤ 0 ∧
      T.cap (s • P p) (T.step (T.basic F p a b) r) ≤ (σ / log p - r) * (b - a) := by
  have lp : 0 < log p := by linarith
  have hδ := prime_smul_pos P hp hs
  have hσ : 0 < σ := (div_pos_iff_of_pos_right lp).1 (hr.trans_le le)
  have eq := div_mul_cancel₀ σ lp.ne'
  have apart := T.contact_basic hp ab bc hs F
  have low := fun t => T.le_dim_basic (t := t) h hp ab bc.le
  have low' := fun t => T.le_dim_basic (t := t) h hp bc (by linarith)
  have up := fun t ht => T.cap_period_le (t := t) h hσ hp ht hs a
  have sum : ∀ r t c, c ≤ r + t → ∀ᶠ n in atTop, T.step (T.basic F p a b) r n ⊓
      T.step (T.basic F p b (a + log p)) t n ≤ T.step (T.basic F p a (a + log p)) c n := fun r t c le =>
    (T.digits_pos hp).mono fun n pos => T.step_inf_le (by
      simp only [basic, G.copySum_coneAdd, S.stairs_add (T.fits_digits hp le_rfl n) pos ab bc]) le
  set X := T.step (T.basic F p a b)
  set X' := T.step (T.basic F p b (a + log p))
  set Y := T.step (T.basic F p a (a + log p))
  set m := σ / log p
  have left : ∀ c, ∀ η > 0, T.cap (s • P p) (X c) ≤ T.cap (s • P p) (X c ⊓ X' (-η)) := fun c η pos => by
    have : T.dim ⊤ ≤ T.dim (X' (-η)) := (T.top_le_basic h hp bc (by linarith) (neg_neg_of_pos pos)).dim_le
    linarith [T.cap_add_cap_le hδ le_rfl le_rfl (apart c (-η)), T.cap_le_one hδ (X c ⊔ X' (-η)),
      T.dim_le_cap hδ (X' (-η)), T.dim_top]
  have right : ∀ c, ∀ η > 0, T.dim (X' c) ≤ T.cap (s • P p) (X (-η) ⊓ X' c) := fun c η pos =>
    (((T.top_le_basic h hp ab bc.le (neg_neg_of_pos pos)).of_top _).inf (T.le_of_le le_rfl)).dim_le.trans
      (T.dim_le_cap hδ _)
  have stair : ∀ r > 0, ∀ t > 0, r + t ≤ m → T.cap (s • P p) (X (r + t)) + T.cap (s • P p) (X r ⊓ X' t) ≤
      (m - (r + t)) * (b - a) + T.cap (s • P p) (X (r + t) ⊓ X' t) + T.cap (s • P p) (X r ⊓ X' (r + t)) := by
    intro r hr t ht le
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨η, pos, small⟩ := exists_between (lt_min hr (div_pos hε lp))
    rw [lt_min_iff, lt_div_iff₀ lp] at small
    have h1 := T.cap_add_cap_le hδ (inf_le_left (b := X' (-η))) (inf_le_right (a := X r)) (apart (r + t) t)
    have h2 := T.cap_add_cap_le hδ (N := X (r + t) ⊓ X' (-η) ⊔ X r ⊓ X' t) (A := X r)
      (sup_le (inf_le_of_left_le (T.step_anti _ (by linarith))) inf_le_left) (inf_le_right (a := X (-η)))
      (apart r (r + t))
    have h3 : T.cap (s • P p) (X (r + t) ⊓ X' (-η) ⊔ X r ⊓ X' t ⊔ X (-η) ⊓ X' (r + t)) ≤
        T.cap (s • P p) (Y (r + t - η)) := by
      refine T.cap_mono hδ ?_
      filter_upwards [sum (r + t) (-η) (r + t - η) (by linarith), sum r t (r + t - η) (by linarith),
        sum (-η) (r + t) (r + t - η) (by linarith)] with n h1 h2 h3 using sup_le (sup_le h1 h2) h3
    have h4 := up (r + t - η) (by linarith)
    rw [max_eq_left (by nlinarith)] at h4
    linarith [left (r + t) η pos, right (r + t) η pos, low' (r + t) (by linarith) le]
  have zero : ∀ k : ℕ, ∀ c ≥ r / 2, ∀ t ≥ r / 2, m ≤ c + t + k * (r / 2) → T.cap (s • P p) (X c ⊓ X' t) ≤ 0 := by
    have base : ∀ c t, m ≤ c + t → T.cap (s • P p) (X c ⊓ X' t) ≤ 0 := fun c t h =>
      (T.cap_mono hδ (sum c t m h)).trans ((up m (hr.trans_le le)).trans (by simp [eq]))
    intro k
    induction k with
    | zero => exact fun c _ t _ h => base c t (by simpa using h)
    | succ k ih =>
      intro c hc t ht hk
      push_cast at hk
      rcases le_total m (c + t) with h | h
      · exact base c t h
      linarith [stair c (by linarith) t (by linarith) h, ih (c + t) (by linarith) t ht (by linarith),
        ih c hc (c + t) (by linarith) (by linarith), low (c + t) (by linarith) h, T.dim_le_cap hδ (X (c + t))]
  obtain ⟨k, hk⟩ := exists_nat_ge (m / (r / 2))
  rw [div_le_iff₀ (half_pos hr)] at hk
  refine ⟨zero k r (by linarith) r (by linarith) (by linarith), ?_⟩
  have := stair _ (half_pos hr) _ (half_pos hr) (by linarith)
  rw [add_halves] at this
  linarith [zero k r (by linarith) _ le_rfl (by linarith), zero k _ le_rfl r (by linarith) (by linarith),
    (T.dim_nonneg _).trans (T.dim_le_cap hδ (X (r / 2) ⊓ X' (r / 2)))]

end

end Span

end FontaineMazurTheory.FirstCurve
