import Gln.GaussianModel.Foundations.LinearAlgebra.Lattice

noncomputable section
namespace GaussianFoundations
open Filter Topology Set
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α]

structure Super (α : Type*) [Lattice α] [BoundedOrder α] [RankLattice α] where
  P : α → Prop
  d : α → ℝ
  nonempty : ∃ x, P x
  sup {x y} : P x → P y → P (x ⊔ y)
  inf {x y} : P x → P y → P (x ⊓ y)
  super {x y} : P x → P y → d x + d y ≤ d (x ⊔ y) + d (x ⊓ y)
  bounded : ∃ C, ∀ x, P x → d x ≤ C
  closed (c) : IsClosed {x | P x ∧ c ≤ d x}

namespace Super
variable (S : Super α) {x y : α} {v w c C : ℝ}

def H (w : ℝ) : ℝ := sSup ((fun x => S.d x + w * rk x) '' {x | S.P x})

theorem mul_rk_le (w : ℝ) (x : α) : w * rk x ≤ |w| * rk (⊤ : α) :=
  mul_le_mul (le_abs_self w) (rk_mono le_top) (rk_nonneg x) (abs_nonneg w)

theorem le_H (h : S.P x) (w : ℝ) : S.d x + w * rk x ≤ S.H w := by
  obtain ⟨C, hC⟩ := S.bounded
  exact le_csSup ⟨_, forall_mem_image.2 fun x h => add_le_add (hC x h) (mul_rk_le w x)⟩ ⟨x, h, rfl⟩

theorem H_le (h : ∀ x, S.P x → S.d x + w * rk x ≤ C) : S.H w ≤ C := csSup_le (.image _ S.nonempty) (forall_mem_image.2 h)

theorem H_mono : Monotone S.H := fun v w l => S.H_le fun x h => le_trans (by gcongr; simp) (S.le_H h w)

theorem H_le_add (v w : ℝ) : S.H w ≤ S.H v + |w - v| * rk (⊤ : α) :=
  S.H_le fun x h => by linarith [S.le_H h v, mul_rk_le (w - v) x]

theorem continuous_H : Continuous S.H :=
  (LipschitzWith.of_le_add_mul' (rk (⊤ : α)) fun w v => by rw [mul_comm]; exact S.H_le_add v w).continuous

def gap (w : ℝ) (x : α) : ℝ := S.H w - (S.d x + w * rk x)

theorem gap_nonneg (h : S.P x) (w : ℝ) : 0 ≤ S.gap w x := sub_nonneg.2 (S.le_H h w)

theorem gap_inf_add_sup (hx : S.P x) (hy : S.P y) (v w : ℝ) :
    S.gap v (x ⊓ y) + S.gap w (x ⊔ y) + (w - v) * exc x y ≤ S.gap v x + S.gap w y := by
  have := congrArg (v * ·) (rk_sup_add_inf x y)
  simp only [gap, exc] at *; linarith [S.super hx hy]

theorem mul_excess_le_gap_add_gap (hx : S.P x) (hy : S.P y) (v w : ℝ) : (w - v) * exc x y ≤ S.gap v x + S.gap w y := by
  linarith [S.gap_inf_add_sup hx hy v w, S.gap_nonneg (S.inf hx hy) v, S.gap_nonneg (S.sup hx hy) w]

theorem gap_sup_le (hx : S.P x) (hy : S.P y) (w : ℝ) : S.gap w (x ⊔ y) ≤ S.gap w x + S.gap w y := by
  linarith [S.gap_inf_add_sup hx hy w w, S.gap_nonneg (S.inf hx hy) w]

theorem of_tendsto {β : Type*} {l : Filter β} {z : β → α} {a : β → ℝ} (hz : Tendsto z l (𝓝 x)) (ha : Tendsto a l (𝓝 c))
    (h : ∃ᶠ n in l, S.P (z n) ∧ a n ≤ S.d (z n)) : S.P x ∧ c ≤ S.d x := by
  have k e (l : e < c) : S.P x ∧ e ≤ S.d x := (S.closed e).mem_of_frequently_of_tendsto
    ((h.and_eventually (ha.eventually_const_le l)).mono fun n h => ⟨h.1.1, h.2.trans h.1.2⟩) hz
  exact ⟨(k _ (sub_one_lt c)).1, le_of_forall_lt_imp_le_of_dense fun e l => (k e l).2⟩

theorem gap_of_tendsto {β : Type*} {l : Filter β} {z : β → α} {a u : β → ℝ} (hz : Tendsto z l (𝓝 x)) (hu : Tendsto u l (𝓝 w))
    (ha : Tendsto a l (𝓝 c)) (h : ∃ᶠ n in l, S.P (z n) ∧ S.gap (u n) (z n) ≤ a n) : S.P x ∧ S.gap w x ≤ c :=
  (S.of_tendsto hz ((((S.continuous_H.tendsto _).comp hu).sub (hu.mul ((continuous_rk.tendsto _).comp hz))).sub ha)
    (h.mono fun n h => h.imp_right fun h => by simp only [gap, Function.comp] at *; linarith)).imp_right fun h => by unfold gap; linarith

theorem isClosed_gap (w c : ℝ) : IsClosed {x | S.P x ∧ S.gap w x ≤ c} :=
  isClosed_iff_frequently.2 fun _ h => S.gap_of_tendsto tendsto_id tendsto_const_nhds tendsto_const_nhds h

theorem dist_of_total (h : x ≤ y ∨ y ≤ x) : dist x y = dist (rk x) (rk y) := by
  refine le_antisymm ?_ (abs_rk_sub_le x y)
  obtain h | h := h
  · rw [dist_of_le h, dist_comm]; exact le_abs_self _
  · rw [dist_comm, dist_of_le h]; exact le_abs_self _

def subContinuous (p : α → ℝ) (hp : Continuous p) (h0 : ∀ x, 0 ≤ p x)
    (h : ∀ {x y}, S.P x → S.P y → S.d x - p x + (S.d y - p y) ≤ S.d (x ⊔ y) - p (x ⊔ y) + (S.d (x ⊓ y) - p (x ⊓ y))) : Super α :=
  { S with
    d x := S.d x - p x
    super := h
    bounded := S.bounded.imp fun _ h x hx => by linarith [h x hx, h0 x]
    closed c := isClosed_iff_frequently.2 fun x h => by
      simp only [mem_ofPred_eq, le_sub_iff_add_le] at h ⊢; exact S.of_tendsto tendsto_id ((hp.tendsto x).const_add c) h }

theorem excess_submodular₃ (x y a : α) : exc (x ⊔ y) a + exc (x ⊓ y) a ≤ exc x a + exc y a := by
  have h := rk_sup_add_inf (x ⊔ a) (y ⊔ a)
  rw [← sup_sup_distrib_right] at h
  unfold exc; linarith [rk_mono (show x ⊓ y ⊔ a ≤ (x ⊔ a) ⊓ (y ⊔ a) by order)]

def price (a : α) (b : ℝ) : Super α :=
  S.subContinuous (fun x => |b| * exc x a) (by fun_prop) (fun _ => mul_nonneg (abs_nonneg b) (exc_nonneg ..)) fun {x y} hx hy => by
    nlinarith [S.super hx hy, excess_submodular₃ x y a, abs_nonneg b]

variable [CompleteSpace α]

theorem exists_tendsto {f : ℕ → α} (h : Monotone f ∨ Antitone f) : ∃ x, Tendsto f atTop (𝓝 x) := by
  have e m n : dist (f m) (f n) = dist (rk (f m)) (rk (f n)) :=
    dist_of_total (h.elim (fun h => (le_total m n).imp (h ·) (h ·)) fun h => (le_total n m).imp (h ·) (h ·))
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 ?_)
  simp only [e]; refine Metric.cauchySeq_iff.1 ?_
  obtain h | h := h
  · exact (tendsto_atTop_ciSup (fun _ _ l => rk_mono (h l)) ⟨_, forall_mem_range.2 fun _ => rk_mono le_top⟩).cauchySeq
  · exact (tendsto_atTop_ciInf (fun _ _ l => rk_mono (h l)) ⟨_, forall_mem_range.2 fun _ => rk_nonneg _⟩).cauchySeq

theorem exists_limsup {z : ℕ → α} (h : ∀ n, S.P (z n) ∧ S.gap w (z n) ≤ 2⁻¹ ^ n) :
    ∃ x, (S.P x ∧ S.gap w x ≤ 0) ∧ Tendsto (fun n => exc (z n) x) atTop (𝓝 0) := by
  let y (n : ℕ) := partialSups fun m => z (n + m)
  have k n m : S.P (y n m) ∧ S.gap w (y n m) ≤ 2 * 2⁻¹ ^ n - 2⁻¹ ^ (n + m) := by
    induction m with
    | zero => simpa [y, two_mul] using h n
    | succ m i =>
      simp only [y, partialSups_add_one, ← add_assoc] at i ⊢
      exact ⟨S.sup i.1 (h _).1, by linarith [S.gap_sup_le i.1 (h (n + m + 1)).1 w, (h (n + m + 1)).2, i.2, pow_succ (2⁻¹ : ℝ) (n + m)]⟩
  choose u hu using fun n => exists_tendsto (.inl (y n).monotone)
  have le n m : z (n + m) ≤ u n := (le_partialSups (fun m => z (n + m)) m).trans ((y n).monotone.ge_of_tendsto (hu n) m)
  obtain ⟨x, hx⟩ := exists_tendsto (f := u) <| .inr <| antitone_nat_of_succ_le fun n =>
    le_of_tendsto' (hu _) fun m => partialSups_le _ _ _ fun j _ => by rw [add_assoc]; exact le ..
  refine ⟨x, S.gap_of_tendsto hx tendsto_const_nhds (a := fun n => 2 * 2⁻¹ ^ n) ?_ (.of_forall fun n => ?_),
    squeeze_zero (fun _ => exc_nonneg ..) (fun n => (excess_mono₃ (le n 0) le_rfl).trans (excess_le_dist₂ ..)) (tendsto_iff_dist_tendsto_zero.1 hx)⟩
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).const_mul 2
  · exact (S.isClosed_gap w _).mem_of_tendsto (hu n) (.of_forall fun m => ⟨(k n m).1, (k n m).2.trans (sub_le_self _ (by positivity))⟩)

theorem exists_best (w : ℝ) : ∃ x, IsGreatest {x | S.P x ∧ S.gap w x ≤ 0} x := by
  have ne : {x | S.P x ∧ S.gap w x ≤ 0}.Nonempty := by
    have (n : ℕ) : ∃ x, S.P x ∧ S.gap w x ≤ 2⁻¹ ^ n := by
      by_contra! h
      linarith [S.H_le (w := w) (C := S.H w - 2⁻¹ ^ n) fun x hx => by have := h x hx; unfold gap at this; linarith,
        show (0 : ℝ) < 2⁻¹ ^ n by positivity]
    choose z hz using this
    exact (S.exists_limsup hz).imp fun _ h => h.1
  have bd : BddAbove (rk '' {x | S.P x ∧ S.gap w x ≤ 0}) := ⟨_, forall_mem_image.2 fun _ _ => rk_mono le_top⟩
  obtain ⟨r, -, t, hr⟩ := exists_seq_tendsto_sSup (ne.image rk) bd
  choose z hz e using hr
  obtain ⟨x, hx, t'⟩ := S.exists_limsup fun n => ⟨(hz n).1, (hz n).2.trans (by positivity)⟩
  have l := le_of_tendsto_of_tendsto' t (t'.const_add (rk x)) fun n => e n ▸ rk_le_rk_add_excess ..
  refine ⟨x, hx, fun y hy => sup_eq_left.1 (eq_of_le_of_rk_le le_sup_left ?_).symm⟩
  linarith [le_csSup bd ⟨x ⊔ y, ⟨S.sup hx.1 hy.1, by linarith [S.gap_sup_le hx.1 hy.1 w, hx.2, hy.2]⟩, rfl⟩]

def best (w : ℝ) : α := (S.exists_best w).choose

theorem best_mem (w : ℝ) : S.P (S.best w) := (S.exists_best w).choose_spec.1.1
@[simp] theorem gap_best (w : ℝ) : S.gap w (S.best w) = 0 := (S.exists_best w).choose_spec.1.2.antisymm (S.gap_nonneg (S.best_mem w) w)
theorem H_eq (w : ℝ) : S.H w = S.d (S.best w) + w * rk (S.best w) := sub_eq_zero.1 (S.gap_best w)
theorem le_best (h : S.P x) (g : S.gap w x ≤ 0) : x ≤ S.best w := (S.exists_best w).choose_spec.2 ⟨h, g⟩

theorem best_mono : Monotone S.best := monotone_iff_forall_lt.2 fun v w l => by
  have := S.mul_excess_le_gap_add_gap (S.best_mem v) (S.best_mem w) v w
  simp only [gap_best] at this
  exact excess_eq_zero₂.1 (le_antisymm (by nlinarith) (exc_nonneg ..))

theorem tendsto_best (w : ℝ) : Tendsto S.best (𝓝[≥] w) (𝓝 (S.best w)) := by
  have t : Tendsto (fun n : ℕ => w + 1 / (n + 1)) atTop (𝓝 w) := by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add w
  have p (n : ℕ) : w < w + 1 / (n + 1) := lt_add_of_pos_right _ (by positivity)
  obtain ⟨x, hx⟩ := exists_tendsto (f := fun n => S.best (w + 1 / (n + 1))) (.inr fun m n l => S.best_mono (by gcongr))
  have g := S.gap_of_tendsto hx t (tendsto_const_nhds (x := 0)) (.of_forall fun n => ⟨S.best_mem _, by simp⟩)
  obtain rfl : x = S.best w := (S.le_best g.1 g.2).antisymm (ge_of_tendsto' hx fun n => S.best_mono (p n).le)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 hx ε hε).exists
  filter_upwards [Icc_mem_nhdsGE (p n)] with v hv
  rw [dist_comm, dist_of_le (S.best_mono (p n).le)] at hn
  rw [dist_comm, dist_of_le (S.best_mono hv.1)]; linarith [rk_mono (S.best_mono hv.2)]

theorem exists_dist_best (w : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ v > w, ∃ η > 0, ∀ x, S.P x → S.gap v x ≤ η → dist x (S.best w) < ε := by
  obtain ⟨u, hu, (l : w < u)⟩ := (((Metric.tendsto_nhds.1 (S.tendsto_best w) _ (half_pos hε)).filter_mono
    (nhdsWithin_mono w Ioi_subset_Ici_self)).and self_mem_nhdsWithin).exists
  refine ⟨(w + u) / 2, by linarith, (u - w) * ε / 8, by nlinarith, fun x hx g => ?_⟩
  have h1 := S.mul_excess_le_gap_add_gap (S.best_mem w) hx w ((w + u) / 2)
  have h2 := S.mul_excess_le_gap_add_gap hx (S.best_mem u) ((w + u) / 2) u
  rw [gap_best] at h1 h2
  have : exc (S.best w) x + exc x (S.best u) ≤ ε / 2 := by nlinarith
  linarith [dist_eq_excess_add_excess x (S.best w), excess_triangle₄ x (S.best u) (S.best w), excess_le_dist₂ (S.best u) (S.best w)]

theorem width_step_le_average {β : Type*} {l : Filter β} {g : β → α → ℝ} {η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (lip : ∀ i x y, g i x ≤ g i y + c * dist x y) (t : ∀ x, S.P x → Tendsto (g · x) l (𝓝 0)) :
    ∀ᶠ i in l, ∀ w x, S.P x → S.d x + g i x + w * rk x ≤ (S.H (w + 2 * c) + S.H (w - 2 * c)) / 2 + η := by
  have tb : TotallyBounded (range fun w => rk (S.best w)) :=
    (totallyBounded_Icc 0 (rk (⊤ : α))).subset (range_subset_iff.2 fun _ => mem_Icc.2 ⟨rk_nonneg _, rk_mono le_top⟩)
  obtain ⟨s, hs, fin, cov⟩ := Metric.finite_approx_of_totallyBounded tb (η / 2 / c) (by positivity)
  choose! u hu using fun r (h : r ∈ s) => mem_range.1 (hs h)
  filter_upwards [fin.eventually_all.2 fun r _ => (t _ (S.best_mem (u r))).eventually_le_const (half_pos hη)] with i hi w x hx
  obtain ⟨r, hr, d⟩ := mem_iUnion₂.1 (cov ⟨w, rfl⟩)
  rw [Metric.mem_ball, ← hu r hr, ← dist_of_total ((le_total ..).imp (S.best_mono ·) (S.best_mono ·)), lt_div_iff₀ hc] at d
  have hy := S.best_mem w
  have h := lip i x (S.best w)
  rw [dist_eq_rk] at h
  have := congrArg (w * ·) (rk_sup_add_inf x (S.best w))
  linarith [lip i (S.best w) (S.best (u r)), hi r hr, S.le_H (S.sup hx hy) (w + 2 * c), S.le_H (S.inf hx hy) (w - 2 * c), S.super hx hy,
    S.le_H hx w, S.H_eq w]

theorem width_steps_sum_le (a : α) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) : ∃ n : ℕ, 0 < n ∧ ∀ p : ℕ → α → ℝ,
    (∀ i x, 0 ≤ p i x) → (∀ i x y, p i x ≤ p i y + b / n * exc x y) →
    (∀ x, S.P x → Tendsto (p · x) atTop (𝓝 (b / n * exc x a))) →
    (∀ (s : Finset ℕ) x y, S.P x → S.P y →
      ∑ i ∈ s, (p i (x ⊔ y) + p i (x ⊓ y) - p i x - p i y) ≤ S.d (x ⊔ y) + S.d (x ⊓ y) - S.d x - S.d y) →
    ∃ s : Finset ℕ, s.card = n ∧ ∀ w x, S.P x → S.d x - ∑ i ∈ s, p i x + w * rk x ≤ (S.price a b).H w + ε := by
  set M := rk (⊤ : α) ^ 2 / ε with hM
  obtain ⟨n, big, hn⟩ := (((tendsto_const_div_atTop_nhds_zero_nat ((4 * M + 1) * b ^ 2)).eventually_le_const (half_pos hε)).and
    (eventually_gt_atTop 0)).exists
  refine ⟨n, hn, fun p p0 lip t sub => ?_⟩
  have hc : 0 < b / n := by positivity
  have nc : n * (b / n) = b := by field_simp
  replace big : n * ((4 * M + 1) * (b / n) ^ 2) ≤ ε / 2 := le_trans (le_of_eq (by field_simp)) big
  generalize b / n = c at *
  suffices ∀ k ≤ n, ∃ s : Finset ℕ, s.card = k ∧ ∀ v w x, S.P x → S.d x - (∑ i ∈ s, p i x + (b - k * c) * exc x a) + w * rk x ≤
      (S.price a b).H v + ε / 2 + M * (w - v) ^ 2 + k * ((4 * M + 1) * c ^ 2) from
    (this n le_rfl).imp fun s h => ⟨h.1, fun w x hx => by have := h.2 w w x hx; rw [nc] at this; linarith⟩
  intro k hk
  induction k with
  | zero =>
    refine ⟨∅, rfl, fun v w x hx => ?_⟩
    have h : S.d x - |b| * exc x a + _ ≤ _ := ((S.price a b).le_H hx w).trans ((S.price a b).H_le_add v w)
    have : |w - v| * rk (⊤ : α) ≤ ε / 2 + M * |w - v| ^ 2 := by
      rw [hM]; field_simp; nlinarith [sq_nonneg (|w - v| * rk (⊤ : α) - ε), sq_nonneg (|w - v| * rk (⊤ : α))]
    rw [abs_of_pos hb] at h; rw [sq_abs] at this
    simp only [Finset.sum_empty, Nat.cast_zero]; linarith
  | succ k ih =>
    obtain ⟨s, rfl, hs⟩ := ih (by omega)
    have left : 0 ≤ b - s.card * c := by rw [← nc, sub_nonneg]; gcongr; omega
    have cont i : Continuous (p i) := (LipschitzWith.of_le_add_mul' c fun x y => (lip i x y).trans (by grw [excess_le_dist₂])).continuous
    let T := S.subContinuous (fun x => ∑ i ∈ s, p i x + (b - s.card * c) * exc x a) (by fun_prop)
      (fun x => add_nonneg (Finset.sum_nonneg fun i _ => p0 i x) (mul_nonneg left (exc_nonneg ..))) fun {x y} hx hy => by
        have := sub s x y hx hy
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at this
        nlinarith [excess_submodular₃ x y a]
    obtain ⟨i, hi, new⟩ := ((T.width_step_le_average (g := fun i x => c * exc x a - p i x) (l := atTop) hc (pow_pos hc 2)
      (fun i x y => by nlinarith [lip i y x, excess_triangle₄ x y a, dist_eq_excess_add_excess x y])
      fun x hx => by simpa using (t x hx).const_sub (c * exc x a)).and (Nat.cofinite_eq_atTop ▸ s.eventually_cofinite_notMem)).exists
    refine ⟨insert i s, by simp [new], fun v w x hx => ?_⟩
    have h : S.d x - _ + _ + _ ≤ _ := hi w x hx
    have h1 := T.H_le (hs v (w + 2 * c))
    have h2 := T.H_le (hs v (w - 2 * c))
    rw [Finset.sum_insert new]; push_cast; linarith

end Super
end GaussianFoundations
