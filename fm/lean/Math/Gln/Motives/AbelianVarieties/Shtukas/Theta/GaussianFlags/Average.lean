import Gln.Motives.AbelianVarieties.Shtukas.Theta.GaussianFlags.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAll
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Places
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Theta.GaussianFlags
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology
open scoped ENNReal

theorem exists_two {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] (Q : L) {l r : ℝ} (h : l ≤ r) :
    ∃ z : GaussianFoundations.Flag L, (z ∈ Set.Icc (GaussianFoundations.Flag.const l) (GaussianFoundations.Flag.const r)) ∧ ∀ s, ct z s = if s ≤ l then ⊤ else if s ≤ r then Q else ⊥ := by
  have e (s) : ct (GaussianFoundations.Flag.shift ((r - l : ℝ) • GaussianFoundations.Flag.ind Q) l) s = if s ≤ l then ⊤ else if s ≤ r then Q else ⊥ := by
    rw [ct, GaussianFoundations.Flag.shift_apply, cut_dil_ind]
    simp only [sub_nonpos, sub_le_sub_iff_right]
    try rfl
  exact ⟨_, ⟨anchor_le_iff.2 ((e l).trans (ite_eq_left le_rfl)),
    le_anchor_iff.2 fun t k => (e t).trans ((ite_eq_right (h.trans_lt k).not_ge).trans (ite_eq_right k.not_ge))⟩, e⟩

variable {W : HeightedPlaceSystem}

theorem height_le {Ω : Type} [Finite Ω] [Nonempty Ω] {z : W.Flag Ω} {l r : ℝ} {h : ℝ≥0∞} (c : z ∈ Set.Icc (GaussianFoundations.Flag.const l) (GaussianFoundations.Flag.const r))
    (k : ∀ s, W.ht (ct z s) ≤ h) : W.height z ≤ h * .ofReal (r - l) := by
  rw [← Real.volume_Ioc, ← lintegral_indicator_const measurableSet_Ioc]
  refine lintegral_mono fun s => ?_
  rcases le_or_gt s l with a | a
  · exact ((congrArg W.ht (FiniteCoverTheory.Flags.InCap.cut_top c a)).trans (W.ht_top Ω)).trans_le bot_le
  rcases lt_or_ge r s with b | b
  · exact ((congrArg W.ht (FiniteCoverTheory.Flags.InCap.cut_bot c b)).trans (W.ht_bot Ω)).trans_le bot_le
  · rw [Set.indicator_of_mem (Set.mem_Ioc.2 ⟨a, b⟩)]; exact k s

variable {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {σ : ℝ} {s Δ H : I → ℝ} {w : I → Weight}
  {C : ∀ i, AlgebraicPrime → W.Flag (Ω i)} {Q Q' : ∀ i, W.L (Ω i)} {ε θ θ' : ℝ}

theorem uniform_tame (m : W.Marking w C) (hε : 0 < ε) : ∃ b > 0, ∀ᶠ i in I.𝒰, ∀ v, (w i).d v ≠ 0 →
    dist (C i v) (clip (C i v) (-(b * √(I.U i))) (b * √(I.U i))) ≤ ε * √(I.U i) := by
  by_contra no
  have (i : I) : Nonempty {v // (w i).d v ≠ 0} := nonempty_subtype.2 (w i).exists_ne_zero
  obtain ⟨n, t, k⟩ := I.diagonal (P := fun n i => ∃ v : {v // (w i).d v ≠ 0},
      ε * √(I.U i) < dist (C i v) (clip (C i v) (-((n + 1) * √(I.U i))) ((n + 1) * √(I.U i)))) fun n =>
    (Ultrafilter.eventually_not.2 fun h => no ⟨(n : ℝ) + 1, by positivity, h⟩).mono fun i h => by simpa using h
  obtain ⟨v, k⟩ := I.skolem (k.mono fun i k => k _ le_rfl)
  obtain ⟨b, p, h⟩ := m.tame (fun i => v i) (fun i => (v i).2) _ (half_pos hε)
  obtain ⟨i, k, h, l⟩ := (k.and (h.and (((tendsto_natCast_atTop_atTop (R := ℝ)).comp t).eventually_ge_atTop b))).exists
  have := Average.dist_clip_le_two_mul_dist (C i (v i))
    (Average.inCap_mono (b' := n i + 1) (Average.inCap_clip' (C i (v i)) p (I.U i)) (le_add_of_le_of_nonneg l zero_le_one))
  linarith

variable (W w C s Δ H σ) in
structure Setting : Prop where
  marks (i) : (w i).Marks (C i)
  law (v : I → AlgebraicPrime) : (∀ i, (w i).d (v i) ≠ 0) → HasLaw W (fun i => C i (v i)) σ
  scale : ∀ᶠ i in I.𝒰, 0 < H i ∧ H i * I.U i ≤ s i ∧ ∀ v, s i * (w i).d v * I.U i ≤ Δ i
  fits : ∀ θ, ∀ ε > 0, ∃ Q, Fits W w C Δ H σ θ ε Q

variable (W w C Δ) in
def Appr (θ ε : ℝ) (Q : ∀ i, W.L (Ω i)) : Prop := ∀ᶠ ω in I.nearly fun i => W.weighted (w i), ∀ᶠ i in I.𝒰,
  dist ((W.red (ω i) (Δ i)).sub (Q i)) ((W.red (ω i) (Δ i)).sub (ct (C i (W.pri (ω i))) (θ * √(I.U i)))) ≤ ε

theorem nearly_marked : ∀ᶠ ω in I.nearly fun i => W.weighted (w i), ∀ᶠ i in I.𝒰, (w i).d (W.pri (ω i)) ≠ 0 :=
  I.nearly_of_ae (p := fun i ω => (w i).d (W.pri ω) ≠ 0) (.of_forall fun i => W.ae_weighted (w i))

namespace Setting
variable (h : Setting W σ s Δ H w C)
include h

theorem marking : W.Marking w C := ⟨.of_forall h.marks, fun v k => (h.law v k).tame⟩

theorem nearly_law : ∀ᶠ ω in I.nearly fun i => W.weighted (w i), HasLaw W (fun i => C i (W.pri (ω i))) σ := by
  filter_upwards [nearly_marked] with ω k
  have (i : I) : Nonempty {v // (w i).d v ≠ 0} := nonempty_subtype.2 (w i).exists_ne_zero
  obtain ⟨v, e⟩ := I.skolem (P := fun i (v : {v // (w i).d v ≠ 0}) => v = W.pri (ω i)) (k.mono fun i k => ⟨⟨_, k⟩, rfl⟩)
  refine (same (h.law _ fun i => (v i).2) (same_iff.2 fun ε p => e.mono fun i e => ?_)).1
  simp only [e, dist_self]; positivity

theorem mul_le (K : ℕ) : ∀ᶠ i in I.𝒰, K * ENNReal.ofReal (H i) ≤ .ofReal (H i * I.U i) := by
  filter_upwards [h.scale, I.eventually_ge K] with i a b
  rw [ENNReal.ofReal_mul a.1.le, mul_comm, ← ENNReal.ofReal_natCast]
  gcongr

theorem liouville (a : ∀ᶠ i in I.𝒰, W.ht (Q i) ≤ .ofReal (H i * I.U i)) (b : ∀ᶠ i in I.𝒰, W.ht (Q' i) ≤ .ofReal (H i * I.U i))
    (hε : 0 < ε) : ∀ᶠ ω in I.nearly fun i => W.weighted (w i), ∀ᶠ i in I.𝒰,
      W.meet (ω i) (Δ i) (Q i) (Q' i) - GaussianFoundations.rk (Q i ⊓ Q' i) ≤ ε := by
  refine (I.nearly_le_of_lintegral (f := fun i ω => W.meet ω (Δ i) (Q i) (Q' i) - GaussianFoundations.rk (Q i ⊓ Q' i))
    (fun i => (((W.measurable_meet (Q i) (Q' i)).comp (measurable_prodMk_right (y := Δ i))).sub_const _).aemeasurable) ?_).mono
    fun ω k => k ε hε
  refine I.tendsto_ennreal_zero.2 fun δ p => ?_
  filter_upwards [a, b, h.scale, (I.tendsto_div 2).eventually_le_const p] with i a b ⟨p, q, r⟩ t
  have hu := I.U_pos i
  have n : 0 < H i * I.U i * I.U i := by positivity
  rw [W.lintegral_weighted]
  calc _ ≤ ∫⁻ ω, .ofReal (H i * I.U i * I.U i)⁻¹ * .ofReal (Δ i * (W.meet ω (Δ i) (Q i) (Q' i) - GaussianFoundations.rk (Q i ⊓ Q' i))) := by
        refine lintegral_mono fun ω => ?_
        have d := (w i).nonneg (W.pri ω)
        have : H i * I.U i * (w i).d (W.pri ω) * I.U i ≤ Δ i := le_trans (by gcongr) (r (W.pri ω))
        rw [ENNReal.ofReal_mul (le_trans (by positivity) this), ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 n).le]
        gcongr
        rw [le_inv_mul_iff₀ n]; linarith
    _ ≤ .ofReal (H i * I.U i * I.U i)⁻¹ * (.ofReal (H i * I.U i) + .ofReal (H i * I.U i)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl ((W.liouville _ _ measurable_const).trans (add_le_add a b))
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (inv_pos.2 n).le]
        exact ENNReal.ofReal_le_ofReal (le_of_eq_of_le (by field_simp; ring) t)

theorem ht_fits (f : Fits W w C Δ H σ θ ε Q) : ∀ᶠ i in I.𝒰, W.ht (Q i) ≤ .ofReal (H i * I.U i) := by
  filter_upwards [f.le, h.mul_le 1] with i a b
  exact a.2.trans (by simpa only [Nat.cast_one, one_mul] using b)

theorem appr (f : Fits W w C Δ H σ θ ε Q) (hε : 0 < ε) : Appr W Δ w C θ (4 * ε) Q := by
  filter_upwards [f.meet, h.nearly_law] with ω a b
  filter_upwards [a, f.le, (b.tendsto θ).eventually_le_const (lt_add_of_pos_right _ hε)] with i a b c
  rw [dist_sub]
  simp only [step_eq] at a c
  linarith [b.1]

theorem build {a b : ℝ} (ha : 0 < a) (m : ℕ) : ∀ t ε, t + m * a = b → 0 < ε → ∃ (z : ∀ i, W.Flag (Ω i)) (K : ℕ),
    (∀ i, (z i ∈ Set.Icc (GaussianFoundations.Flag.const (t * √(I.U i))) (GaussianFoundations.Flag.const (b * √(I.U i))))) ∧ (∀ᶠ i in I.𝒰, ∀ r, W.ht (ct (z i) r) ≤ K * ENNReal.ofReal (H i)) ∧
    ∀ j ∈ Finset.Ioc 0 m, Appr W Δ w C (t + j * a) ε fun i => ct (z i) ((t + j * a) * √(I.U i)) := by
  induction m with
  | zero =>
    intro t ε e _
    obtain rfl : t = b := by simpa using e
    choose z c k using fun i => exists_two (⊥ : W.L (Ω i)) (le_refl (t * √(I.U i)))
    refine ⟨z, 0, c, .of_forall fun i r => ?_, by simp⟩
    rw [k]; split_ifs <;> simp [W.ht_top, W.ht_bot]
  | succ m ih =>
    intro t ε e p
    push_cast at e
    have le : t + a ≤ b := by linarith [show 0 ≤ m * a by positivity]
    obtain ⟨z, K, cap, ht, ap⟩ := ih (t + a) (ε / 3) (by linarith) (by positivity)
    obtain ⟨Q, f⟩ := h.fits (t + a) (ε / 12) (by positivity)
    choose x c k using fun i => exists_two (Q i) (l := t * √(I.U i)) (r := b * √(I.U i)) (by gcongr; linarith)
    have inf (i r) : ct (z i ⊓ x i) r = ct (z i) r ⊓ ct (x i) r := GaussianFoundations.Flag.inf_apply (z i) (x i) r
    refine ⟨fun i => z i ⊓ x i, K + 1, fun i => FiniteCoverTheory.Flags.InCap.inf (FiniteCoverTheory.Flags.InCap.mono (cap i) (by gcongr; linarith) le_rfl) (c i), ?_, fun j hj => ?_⟩
    · filter_upwards [ht, f.le] with i ht f r
      rw [inf, Nat.cast_succ, add_one_mul]
      refine le_self_add.trans ((W.ht_submod _ _).trans (add_le_add (ht r) ?_))
      rw [k]; split_ifs <;> simp [W.ht_top, W.ht_bot, f.2]
    obtain ⟨j, rfl, l⟩ : ∃ k, j = k + 1 ∧ k ≤ m := ⟨j - 1, by grind, by grind⟩
    rw [show t + (j + 1 : ℕ) * a = t + a + j * a by push_cast; ring]
    have n : 0 ≤ j * a := by positivity
    have eq (i) : ct (z i ⊓ x i) ((t + a + j * a) * √(I.U i)) = ct (z i) ((t + a + j * a) * √(I.U i)) ⊓ Q i := by
      rw [inf, k, ite_eq_right (mul_lt_mul_of_pos_right (by linarith) (I.sqrt_pos i)).not_ge,
        ite_eq_left (mul_le_mul_of_nonneg_right (by linarith [show j * a ≤ m * a by gcongr]) (I.sqrt_pos i).le)]
    simp only [eq]
    rcases j.eq_zero_or_pos with rfl | pos
    · refine (h.appr f (by positivity)).mono fun ω d => d.mono fun i d => ?_
      simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [show ct (z i) ((t + a) * √(I.U i)) = ⊤ from FiniteCoverTheory.Flags.InCap.cut_top (cap i) le_rfl, top_inf_eq]
      linarith
    filter_upwards [h.appr f (by positivity), ap j (Finset.mem_Ioc.2 ⟨pos, l⟩),
      h.liouville (Q := fun i => ct (z i) ((t + a + j * a) * √(I.U i))) (ε := ε / 3)
        ((ht.and (h.mul_le K)).mono fun i k => (k.1 _).trans k.2) (h.ht_fits f) (by positivity)] with ω d d' l
    filter_upwards [d, d', l] with i d d' l
    have mono : Monotone ((W.red (ω i) (Δ i)).sub (Ω := Ω i)) := (W.red (ω i) (Δ i)).subFlagMap₂.monotone
    have d := (GaussianFoundations.dist_inf_inf _ _ _ _).trans (add_le_add d' d)
    rw [inf_of_le_left (mono (ct_le_ct_of_le (C i (W.pri (ω i))) (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right n) (I.sqrt_pos i).le)))] at d
    refine ((_root_.dist_triangle _ _ _).trans (add_le_add (le_of_eq_of_le ?_ l) d)).trans_eq (by ring)
    rw [GaussianFoundations.dist_of_le (mono.map_inf_le _ _), System.Hom.len_sub]; rfl

variable [HeightAverageLaws]

theorem approx (hε : 0 < ε) : ∃ z : ∀ i, W.Flag (Ω i),
    (∀ᶠ i in I.𝒰, dist (W.avg (w i) (s i) (C i)) (z i) ≤ 3 * ε * √(I.U i) ∧
      W.height (z i) ≤ .ofReal (3 * ε * (H i * I.U i) * √(I.U i))) ∧
    ∀ᶠ ω in I.nearly fun i => W.weighted (w i), ∀ᶠ i in I.𝒰,
      dist ((W.red (ω i) (Δ i)).flag (z i)) ((W.red (ω i) (Δ i)).flag (C i (W.pri (ω i)))) ≤ 2 * ε * √(I.U i) := by
  obtain ⟨b, hb, tame⟩ := uniform_tame h.marking hε
  set η := ε ^ 2 / (2 * b) with eη
  have hη : 0 < η := by positivity
  obtain ⟨κ, hκ, k₁, k₂⟩ : ∃ κ > 0, κ ≤ η ∧ κ ≤ (η / 100) ^ 2 / (2 * b) := ⟨min _ _, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨m, a, δ, ha, hδ, top, g⟩ := exists_grid hb hκ
  obtain ⟨z, K, cap, ht, ap⟩ := h.build ha m _ _ top hδ
  simp only [neg_mul] at cap
  let C' (i v) := clip (C i v) (-(b * √(I.U i))) (b * √(I.U i))
  have cap' (i v) : C' i v ∈ Set.Icc (GaussianFoundations.Flag.const (-(b * √(I.U i)))) (GaussianFoundations.Flag.const (b * √(I.U i))) := Average.inCap_clip' _ hb _
  have red {i} (ω) {l r} {y : W.Flag (Ω i)} (c : y ∈ Set.Icc (GaussianFoundations.Flag.const l) (GaussianFoundations.Flag.const r)) : ((W.red ω (Δ i)).flag y) ∈ Set.Icc (GaussianFoundations.Flag.const l) (GaussianFoundations.Flag.const r) :=
    by rw [System.Hom.flag_eq_map]; exact Average.inCap_push (System.Hom.grade _ _) c
  let f (i ω) := dist₁ ((W.red ω (Δ i)).flag (z i)) ((W.red ω (Δ i)).flag (C' i (W.pri ω)))
  have near : ∀ᶠ ω in I.nearly fun i => W.weighted (w i), ∀ᶠ i in I.𝒰, f i (ω i) ≤ κ * √(I.U i) := by
    filter_upwards [(eventually_all_finset _).2 ap] with ω k
    filter_upwards [(eventually_all_finset _).2 k] with i k
    simp only [f, C', System.Hom.flag_truncate]
    exact g _ (System.total_eq _ _) (I.sqrt_pos i) (red _ (cap i)) (by simpa only [sectionAt_flag] using k)
  refine ⟨z, ?_, ?_⟩
  swap
  · filter_upwards [near, nearly_marked] with ω k d
    filter_upwards [k, d, tame] with i k d t
    have p := dist_le_of_cap hb hε (I.sqrt_pos i) (red _ (cap i)) (red _ (cap' i _)) (k.trans (by gcongr))
    exact (dist_triangle_right _ _ _).trans ((add_le_add p ((System.Hom.dist_flag_le _ _ _).trans (t _ d))).trans_eq (by ring))
  have int : ∀ᶠ i in I.𝒰, ∫ ω, f i ω ∂W.weighted (w i) ≤ 2 * κ * √(I.U i) := by
    rcases I.𝒰.em fun i => Integrable (f i) (W.weighted (w i)) with k | k
    swap
    · exact k.mono fun i k => (integral_undef k).trans_le (by positivity)
    refine (I.integral_le_of_nearly (f := fun i ω => f i ω / √(I.U i)) (a := κ) (C := 2 * b) (k.mono fun i k => k.div_const _)
      (.of_forall fun i => .of_forall fun ω => ?_) (by simpa only [div_le_iff₀ (I.sqrt_pos _)] using near) hκ).mono fun i k => ?_
    · have p := red ω (cap i)
      have q := red ω (cap' i (W.pri ω))
      have := sub_le_sub (len_mono (sup_le p.2 q.2)) (len_mono (le_inf p.1 q.1))
      rw [← d1_eq_sub] at this
      exact (div_le_iff₀ (I.sqrt_pos i)).2 (this.trans_eq (by simp; ring))
    · rwa [integral_div, div_le_iff₀ (I.sqrt_pos i), probReal_univ, one_mul, ← two_mul] at k
  filter_upwards [int, tame, ht, h.scale, I.eventually_ge (2 * b * K / (3 * ε)), I.eventually_ge (4 * b * K / ε ^ 2),
    I.tendsto_sqrt.eventually_ge_atTop (2 * b)]
    with i int tame ht ⟨pH, sH, dΔ⟩ u₁ u₂ u₃
  have hU := I.U_pos i
  have hu := I.sqrt_pos i
  have hs : 0 < s i := lt_of_lt_of_le (by positivity) sH
  have hz : W.height (z i) ≤ .ofReal (2 * b * K * (H i * √(I.U i))) := (height_le (cap i) ht).trans_eq <| by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [div_le_iff₀ (by positivity)] at u₁ u₂
  refine ⟨?_, hz.trans (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right u₁ (by positivity)).trans_eq (by ring)))⟩
  have mC : (w i).Marks (C' i) := (h.marks i).comp fun y => clip y _ _
  have d₁ := W.dist_avg_le hs (h.marks i) mC tame
  have d₂ := dist_le_of_cap hb hε hu (W.inCap_avg (w := w i) hs (.const (z i)) fun _ _ => cap i) (W.inCap_avg hs mC fun v _ => cap' i v) <| by
    refine (W.d1_avg_local (Δ := Δ i) hs (mul_pos hb hu) (.const (z i)) mC fun v _ => ⟨cap i, cap' i v, le_trans ?_ (dΔ v)⟩).trans ?_
    · have : 2 * b * √(I.U i) ≤ I.U i := (mul_le_mul_of_nonneg_right u₃ hu.le).trans_eq (Real.mul_self_sqrt hU.le)
      linarith [mul_le_mul_of_nonneg_left this (mul_nonneg hs.le ((w i).nonneg v))]
    · rw [← le_div_iff₀' (by norm_num), Real.sqrt_le_left (by positivity), ← eη]
      refine (mul_le_mul_of_nonneg_left int (by positivity)).trans ?_
      linarith [mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).1 k₂) (sq_nonneg √(I.U i))]
  have d₃ : dist (W.avg (w i) (s i) fun _ => z i) (z i) ≤ ε * √(I.U i) := by
    refine le_of_sq_le_sq ((W.dist_avg_const hs (by positivity) hz).trans ((div_le_iff₀ hs).2 ?_)) (by positivity)
    calc _ = 4 * b * K * (H i * √(I.U i)) := by ring
      _ ≤ I.U i * ε ^ 2 * (H i * √(I.U i)) := by gcongr ?_ * _
      _ = ε ^ 2 * √(I.U i) * 1 * (H i * I.U i) := by ring
      _ ≤ ε ^ 2 * √(I.U i) * √(I.U i) * s i := by gcongr; exact I.one_le_sqrt i
      _ = _ := by ring
  rw [dist_comm] at d₂
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three d₁ d₂ d₃).trans_eq (by ring))

theorem light : W.Light (fun i => W.avg (w i) (s i) (C i)) fun i => H i * I.U i := fun ε p => by
  obtain ⟨z, k, -⟩ := h.approx (ε := ε / 3) (by positivity)
  rw [mul_div_cancel₀ _ three_ne_zero] at k
  exact k.mono fun i k => ⟨_, k⟩

theorem sameAt : ∀ᶠ ω in I.nearly fun i => W.weighted (w i),
    W.SameAt ω Δ (fun i => W.avg (w i) (s i) (C i)) fun i => C i (W.pri (ω i)) := by
  refine I.nearly_forall_gt (fun ε ε' ω _ le k => k.mono fun i k => k.trans (by gcongr)) fun ε p => ?_
  obtain ⟨z, k, l⟩ := h.approx (ε := ε / 5) (by positivity)
  filter_upwards [l] with ω l
  filter_upwards [k, l] with i k l
  exact (dist_triangle _ _ _).trans ((add_le_add ((System.Hom.dist_flag_le _ _ _).trans k.1) l).trans_eq (by ring))

theorem steps : ∀ᶠ ω in I.nearly fun i => W.weighted (w i), ∀ θ, ∀ ε > 0, ∀ᶠ i in I.𝒰,
    dist ((W.red (ω i) (Δ i)).sub (ct (W.avg (w i) (s i) (C i)) (θ * √(I.U i))))
      ((W.red (ω i) (Δ i)).sub (ct (C i (W.pri (ω i))) (θ * √(I.U i)))) ≤ ε := by
  filter_upwards [h.sameAt, h.nearly_law] with ω k l θ ε p
  simpa only [sectionAt_flag] using (gaussian_red l ω Δ).steps (fun ε p => (k ε p).mono fun i k => (dist_comm _ _).trans_le k) θ p

theorem hasLaw : HasLaw W (fun i => W.avg (w i) (s i) (C i)) σ := by
  obtain ⟨ω, k, l⟩ := (h.steps.and h.nearly_law).exists
  refine ⟨l.pos, h.marking.tame_avg, fun θ => (l.tendsto θ).congr_dist (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_)⟩
  filter_upwards [k θ ε p] with i k
  rw [dist_comm] at k
  simpa [Real.dist_eq, step_eq] using (abs_len_le _ _).trans k

theorem gap_le (p : 0 < ε) (f : Fits W w C Δ H σ θ ε Q) :
    ∀ᶠ i in I.𝒰, GaussianFoundations.exc (Q i) (step W (fun i => W.avg (w i) (s i) (C i)) θ i) ≤ 3 * ε := by
  have e : 0 < ε / 4 := by positivity
  obtain ⟨Q', k⟩ := I.skolem (GaussianFlags.light θ h.hasLaw h.light _ e)
  obtain ⟨ω, a, b, c⟩ := (h.steps.and (f.meet.and (h.liouville (h.ht_fits f) (k.mono fun _ k => k.2) e))).exists
  filter_upwards [a θ _ e, b, c, k, f.le] with i a b c k f
  simp only [step_eq, Preworld.meet] at b c k ⊢
  generalize ct (W.avg (w i) (s i) (C i)) (θ * √(I.U i)) = Z at *
  generalize ct (C i (W.pri (ω i))) (θ * √(I.U i)) = X at *
  generalize W.red (ω i) (Δ i) = r at *
  have d₀ : dist (r.sub (Q' i)) (r.sub Z) ≤ dist (Q' i) Z := by
    rw [GaussianFoundations.dist_eq_excess_add_excess, GaussianFoundations.dist_eq_excess_add_excess]
    exact add_le_add ((r.grade (Ω i)).exc_map_map_le _ _) ((r.grade (Ω i)).exc_map_map_le _ _)
  have d := d₀.trans k.1
  have t := (GaussianFoundations.excess_triangle₄ (r.sub (Q i)) (r.sub X) (r.sub (Q' i))).trans (add_le_add le_rfl
    ((gap_le_dist' _ _).trans ((dist_comm _ _).trans_le ((dist_triangle _ _ _).trans (add_le_add d a)))))
  have t' := (GaussianFoundations.excess_triangle₄ (Q i) (Q' i) Z).trans (add_le_add (GaussianFoundations.excess_eq_rank_sub_rank_inf₂ _ _).le ((gap_le_dist' _ _).trans k.1))
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, r.len_sub] at t
  linarith [f.1]

end Setting
end ShtukaTheory.Theta.GaussianFlags
