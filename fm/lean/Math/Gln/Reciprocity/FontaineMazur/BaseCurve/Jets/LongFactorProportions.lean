import Gln.Reciprocity.FontaineMazur.BaseCurve.Jets.Order
import Gln.Reciprocity.FontaineMazur.BaseCurve.Tail.Basic

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

theorem prime_smul_pos {Λ : DepthSpace} (P : PrimeDepths Λ) {p : ℕ} (hp : p.Prime) {s : ℝ} (h : 0 < s) :
    0 < s • P p := depth_smul_pos h (P.pos hp)

namespace Span

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {S : Stairs G.toBundle P} (T : Span S)
  {F F' : ℕ → Finset ℕ} {σ σ' t t' r s τ C a b u : ℝ} {p : ℕ}

theorem card_F_pos (n : ℕ) : (0 : ℝ) < (T.F n).card :=
  (Nat.cast_nonneg _).lt_of_ne' fun h => (T.κ_pos n).ne' (by rw [T.κ_eq, h, zero_mul])

theorem isShare_one : IsShare T.F T.F 1 :=
  ⟨fun _ => le_rfl, tendsto_const_nhds.congr fun n => (div_self (T.card_F_pos n).ne').symm⟩

theorem exists_le_isShare (h : IsShare T.F F σ) (pos : 0 ≤ σ') (le : σ' ≤ σ) : ∃ F' ≤ F, IsShare T.F F' σ' := by
  choose F' sub card using fun n => Finset.exists_subset_card_eq (min_le_left (F n).card ⌊σ' * (T.F n).card⌋₊)
  refine ⟨F', sub, fun n => (sub n).trans (h.subset n), ?_⟩
  have := h.tendsto.min ((tendsto_nat_floor_mul_div_atTop pos).comp (tendsto_natCast_atTop_atTop.comp T.tendsto_card))
  rw [min_eq_right le] at this
  exact this.congr fun n => by rw [card, Nat.cast_min, ← min_div_div_right (Nat.cast_nonneg _)]; rfl

theorem isShare_sdiff (h : IsShare T.F F σ) (h' : IsShare T.F F' σ') (le : F' ≤ F) :
    IsShare T.F (fun n => F n \ F' n) (σ - σ') :=
  ⟨fun n => Finset.sdiff_subset.trans (h.subset n), (h.tendsto.sub h'.tendsto).congr fun n => by
    rw [Finset.cast_card_sdiff (le n), sub_div]⟩

theorem isShare_union (h : IsShare T.F F σ) (h' : IsShare T.F F' σ') (d : ∀ n, Disjoint (F n) (F' n)) :
    IsShare T.F (fun n => F n ∪ F' n) (σ + σ') :=
  ⟨fun n => Finset.union_subset (h.subset n) (h'.subset n), (h.tendsto.add h'.tendsto).congr fun n => by
    rw [Finset.card_union_of_disjoint (d n), Nat.cast_add, add_div]⟩

theorem exists_labels {I : Finset ℤ} {w : ℤ → ℝ} {j₀ : ℤ} (low : ∀ j ∈ I, j₀ ≤ j) (pos : ∀ j ∈ I, 0 ≤ w j)
    (h : IsShare T.F F σ) (le : ∑ j ∈ I, w j ≤ σ) : ∃ c : ℕ → ℕ → ℤ, (∀ n i, j₀ ≤ c n i) ∧
      ∀ j ∈ I, ∃ F' ≤ F, IsShare T.F F' (w j) ∧ ∀ n, ∀ i ∈ F' n, c n i = j := by
  induction I using Finset.cons_induction generalizing F σ with
  | empty => exact ⟨fun _ _ => j₀, by simp⟩
  | cons k I _ ih =>
    simp only [Finset.forall_mem_cons, Finset.sum_cons] at low pos le ⊢
    obtain ⟨F₁, sub, h₁⟩ := T.exists_le_isShare h pos.1 (by linarith [Finset.sum_nonneg pos.2])
    obtain ⟨c, hc, rest⟩ := ih low.2 pos.2 (T.isShare_sdiff h h₁ sub) (by linarith)
    refine ⟨fun n i => if i ∈ F₁ n then k else c n i, fun n i => ?_, ⟨F₁, sub, h₁, fun n i h => if_pos h⟩, fun j hj => ?_⟩
    · dsimp only; split_ifs; exacts [low.1, hc n i]
    obtain ⟨F', sub, h', eq⟩ := rest j hj
    exact ⟨F', fun n => (sub n).trans Finset.sdiff_subset, h', fun n i hi =>
      (if_neg (Finset.mem_sdiff.1 (sub n hi)).2).trans (eq n i hi)⟩

def step (x : ℕ → RealFiltration G.Sub) (t : ℝ) (n : ℕ) : G.Sub := G.tensor.left ((x n).step (t * T.κ n))

variable {x y z : ℕ → RealFiltration G.Sub} {n : ℕ}

theorem step_anti (x : ℕ → RealFiltration G.Sub) (h : t ≤ t') : T.step x t' ≤ T.step x t := fun n =>
  OrderHomClass.mono _ ((x n).antitone_step (mul_le_mul_of_nonneg_right h (T.κ_pos n).le))

theorem step_inf_le (h : x n ∔ y n = z n) (le : t ≤ r + s) : T.step x r n ⊓ T.step y s n ≤ T.step z t n := by
  refine le_trans ?_ (T.step_anti z le n)
  simp only [step, ← InfHomClass.map_inf, ← h, add_mul]
  exact OrderHomClass.mono G.tensor.left ((x n).step_inf_step_le_step_coneAdd (y n) _ _)

theorem step_le_sup (h : x n ∔ y n = z n) (r s : ℝ) : T.step z (r + s) n ≤ T.step x r n ⊔ T.step y s n := by
  simp only [step, ← SupHomClass.map_sup, ← h, add_mul]
  exact OrderHomClass.mono G.tensor.left ((x n).step_coneAdd_le_sup (y n) _ _)

theorem le_step_add (h : ∀ᶠ n in atTop, x n ∔ y n = z n) (hy : T.AsymptoticallyLEInSpan ⊤ (T.step y s)) (le : t ≤ r + s) :
    T.AsymptoticallyLEInSpan (T.step x r) (T.step z t) :=
  ((T.le_of_le le_rfl).inf (hy.of_top _)).trans <| T.le_of_eventually <| h.mono fun _ h =>
    inf_le_right.trans (T.step_inf_le h le)

theorem contact_step (h : FontaineMazurTheory.pairing (P p) (x n) (y n) ≤ size (P p) * ⟪x n, y n⟫) (hs : 0 ≤ s) (r t : ℝ) :
    contact (T.κ n • s • P p) (T.step x r n) (T.step y t n) = 0 := by
  simp only [step, G.left_eq, Embedding.contact_sub, smul_smul]
  exact contact_step_eq_zero (P.nonneg p) h _ _ (mul_nonneg (T.κ_pos n).le hs)

theorem red_step_le (h : CongruentMod (τ • P p) (x n) (y n)) (hτ : 0 ≤ τ) (le : t' ≤ t) (hs : s ≤ (t - t') * τ) :
    (T.step x t n).red (T.κ n • s • P p) ≤ (T.step y t' n).red (T.κ n • s • P p) := by
  simp only [step, G.left_eq, Embedding.red_sub]
  have := h.red_le (smul_nonneg hτ (P.nonneg p)) (t * T.κ n) (mul_nonneg (sub_nonneg.2 le) (T.κ_pos n).le)
  rw [← sub_mul, sub_sub_cancel] at this
  refine OrderHomClass.mono _ (Bundle.Sub.red_le_of_depth_le this ?_)
  simp only [smul_smul]
  exact smul_le_smul_of_nonneg_right (by nlinarith [T.κ_pos n]) (P.nonneg p)

theorem cap_step_le (hp : p.Prime) (hτ : 0 < τ) (h : ∀ᶠ n in atTop, CongruentMod (τ • P p) (x n) (y n))
    (lt : t' < t) (hy : ∀ s > (0 : ℝ), T.cap (s • P p) (T.step y t') ≤ C) (hs : 0 < s) :
    T.cap (s • P p) (T.step x t) ≤ C := by
  have pos : 0 < min s ((t - t') * τ) := lt_min hs (mul_pos (sub_pos.2 lt) hτ)
  refine (T.cap_smul_le (P.pos hp) pos (min_le_left ..) _).trans (le_trans ?_ (hy _ pos))
  exact T.cap_le_cap (prime_smul_pos P hp pos) (h.mono fun n h => T.red_step_le h hτ.le lt.le (min_le_right ..))

theorem top_le_step (h : IsShare T.F F σ) {x : ℕ → ℕ → RealFiltration G.Sub} (hx : ∀ᶠ n in atTop, ∀ i,
    x n i ∈ S.cone ∧ ‖x n i‖ ≤ 1 ∧ ∀ u, r * (T.ι n ^ 3 / 2) ≤ ⟪x n i, S.thin (T.ι n) u⟫) (lt : t < σ * r) :
    T.AsymptoticallyLEInSpan ⊤ (T.step (fun n => G.copySum (F n) (x n)) t) := by
  refine T.top_le_of_tendsto (tendsto_order.2 ⟨fun a ha => .of_forall fun n =>
    ha.trans_le (div_nonneg (relVal_nonneg ..) (T.val_span_pos n).le), fun a ha => ?_⟩)
  obtain ⟨ε, pos, small⟩ := exists_between (lt_min ha (sub_pos.2 lt))
  rw [lt_min_iff, lt_sub_iff_add_lt'] at small
  filter_upwards [T.le_step ε pos, hx, (h.tendsto.mul_const r).eventually_const_lt small.2] with n le hx room
  refine lt_of_le_of_lt ((div_le_iff₀ (T.val_span_pos n)).2 ?_) small.1
  refine le _ (h.subset n) _ _ (fun i _ => ⟨(hx i).1, (hx i).2.1⟩) fun u => ?_
  have := T.card_F_pos n
  calc t * T.κ n + ε * T.κ n ≤ (F n).card / (T.F n).card * r * T.κ n := by nlinarith [T.κ_pos n]
    _ = ∑ _i ∈ F n, T.c n * (r * (T.ι n ^ 3 / 2)) := by rw [T.κ_eq, Finset.sum_const, nsmul_eq_mul]; field_simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rw [EuclideanCone.inner_smul_right]; exact mul_le_mul_of_nonneg_left ((hx i).2.2 u) (T.c n).2

theorem dim_step_le (h : IsShare T.F F σ) (lt : σ < 1) (pos : 0 < t)
    (hx : ∀ᶠ n in atTop, x n ∈ S.cone ∧ ‖x n‖ ≤ 1 ∧ ⟪x n, S.thin (T.ι n) 0⟫ ≤ 0) :
    T.dim (T.step (fun n => G.copySum (F n) fun _ => x n) t) ≤ σ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have big : Tendsto (fun n => T.κ n ^ 2 / (T.F n).card) atTop atTop := tendsto_atTop_mono (fun n =>
    mul_le_of_le_one_right (by positivity) (by nlinarith [T.ι_pos n, T.ι_le n])) T.growth
  have lim := (((tendsto_exp_neg_atTop_nhds_zero.comp (big.const_mul_atTop (r := t ^ 2 / 2) (by positivity))).const_mul
    (1 - σ)).const_add σ).add_const ε
  refine (limit_le_limit (T.tendsto_dim _) (lim.mono_left Nat.hyperfilter_le_atTop) ?_).trans (by simp)
  filter_upwards [hx, T.val_inf_le h lt ε hε] with n hx le
  obtain ⟨mem, norm, inner⟩ := hx
  refine ((div_le_iff₀ (T.val_span_pos n)).2 (le _ 0 (G.filtOn_copySum le_rfl _ _))).trans ?_
  have := sub_pos.2 lt
  gcongr
  refine (tailShare_step_le (V := (T.F n).card) (S.jointlyGaussian_copySum (fun _ _ => mem)
    fun _ _ => S.isSubcone.smul_mem _ _ (S.thin_mem ..)) ?_ (mul_pos pos (T.κ_pos n)).le ?_).trans_eq
    (congrArg exp (by ring))
  · rw [S.norm_copySum_sq fun _ _ => mem, Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (EuclideanCone.norm_nonneg _) norm)).trans
      (Nat.cast_le.2 (Finset.card_le_card (h.subset n)))
  · rw [S.inner_copySum fun _ _ => mem, EuclideanCone.inner_smul_right]
    exact add_le_of_nonpos_left (Finset.sum_nonpos fun _ _ => mul_nonpos_of_nonneg_of_nonpos (T.c n).2 inner)

def digits (p n : ℕ) : ℝ := 1 / log p - 2 * T.ι n

theorem tendsto_digits (p : ℕ) : Tendsto (T.digits p) atTop (𝓝 (1 / log p)) := by
  simpa only [mul_zero, sub_zero] using! (T.tendsto_ι.const_mul 2).const_sub (1 / log p)

theorem digits_pos (hp : p.Prime) : ∀ᶠ n in atTop, 0 < T.digits p n :=
  (T.tendsto_digits p).eventually_const_lt (one_div_pos.2 (by linarith [two_thirds_lt_log hp]))

theorem digits_lt (p n : ℕ) : T.digits p n < 1 / log p := by linarith [T.ι_pos n, show T.digits p n = _ - _ from rfl]

theorem fits_digits (hp : p.Prime) (h : b ≤ a + log p) (n : ℕ) : Fits (T.digits p n) (b - a) :=
  ⟨p, hp, by linarith, (T.digits_lt p n).le⟩

theorem fits_digits_add (hp : p.Prime) (h : b ≤ a + log p) (n : ℕ) : Fits (T.digits p n + T.ι n) (b - a) :=
  ⟨p, hp, by linarith, by unfold digits; linarith [T.ι_pos n]⟩

def basic (F : ℕ → Finset ℕ) (p : ℕ) (a b : ℝ) (n : ℕ) : RealFiltration G.Sub :=
  G.copySum (F n) fun _ => S.stairs (T.digits p n) a b

theorem top_le_stairs (h : IsShare T.F F σ) (hp : p.Prime) {a b : ℕ → ℕ → ℝ} (lt : ∀ n i, a n i < b n i)
    (le : ∀ n i, b n i ≤ a n i + log p) (neg : t < 0) :
    T.AsymptoticallyLEInSpan ⊤ (T.step (fun n => G.copySum (F n) fun i => S.stairs (T.digits p n) (a n i) (b n i)) t) :=
  T.top_le_step h (r := 0) ((T.digits_pos hp).mono fun n pos i =>
    ⟨S.stairs_mem .., S.norm_le_one (T.fits_digits hp (le n i) n) pos (lt n i), fun u => (zero_mul _).trans_le
      (S.inner_thin_nonneg (T.fits_digits_add hp (le n i) n) (T.ι_pos n) (T.ι_le n) pos (lt n i) u)⟩) (by simpa)

theorem top_le_basic (h : IsShare T.F F σ) (hp : p.Prime) (lt : a < b) (le : b ≤ a + log p) (neg : t < 0) :
    T.AsymptoticallyLEInSpan ⊤ (T.step (T.basic F p a b) t) := T.top_le_stairs h hp (fun _ _ => lt) (fun _ _ => le) neg

theorem ord_basic (h : IsShare T.F F σ) (hp : p.Prime) (le : b ≤ a + log p) (ha : a < u) (hb : u < b) (pos : 0 < s)
    (lt : t + s < σ / log p) : T.Ord (T.step (T.basic F p a b) t) u s := by
  obtain ⟨b', h1, h2⟩ := exists_between hb
  exact ord_of_holds (T.holds_step h (T.tendsto_digits p) (one_div_pos.2 (by linarith [two_thirds_lt_log hp]))
    (.of_forall (T.fits_digits_add hp le)) h2 pos (by rwa [mul_one_div])) pos.le ha h1

theorem has_basic (h : IsShare T.F F σ) (hp : p.Prime) (le : b ≤ a + log p) (hs : t + s ≤ σ / log p) :
    T.Has (T.step (T.basic F p a b) t) (s • block a b) :=
  has_block fun _ ha hb _ pos lt => T.ord_basic h hp le ha hb pos (by linarith)

end Span

end FontaineMazurTheory.FirstCurve
