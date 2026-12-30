import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.StableHull

noncomputable section

namespace SteinbergRankThree.Hodge.Family
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓢} {𝓕 : Family V 𝓢} {X Y K : ℕ → Sys Ω} {Λ σ u c ε η : ℝ} {w w' : ℕ → ℝ} {p : ℕ → Sys Ω × ℝ}

variable (𝓕) in
def pads (w : ℕ → ℝ) : Filter (ℕ → Sys Ω × ℝ) where
  sets := {T | ∃ S : ℕ → Set (Sys Ω × ℝ), (∀ n, S n ∈ V.pads (w n)) ∧ ∀ p : ℕ → Sys Ω × ℝ, (∀ᶠ n in 𝓕.𝒰, p n ∈ S n) → p ∈ T}
  univ_sets := ⟨fun _ => .univ, by simp⟩
  sets_of_superset h s := h.imp fun _ h => ⟨h.1, fun p m => s (h.2 p m)⟩
  inter_sets := fun ⟨_, s, h⟩ ⟨_, s', h'⟩ =>
    ⟨_, fun n => inter_mem (s n) (s' n), fun p m => ⟨h p (m.mono fun _ m => m.1), h' p (m.mono fun _ m => m.2)⟩⟩

theorem eventually_pads {P : (ℕ → Sys Ω × ℝ) → Prop} : (∀ᶠ p in 𝓕.pads w, P p) ↔
    ∃ S : ℕ → Set (Sys Ω × ℝ), (∀ n, S n ∈ V.pads (w n)) ∧ ∀ p : ℕ → Sys Ω × ℝ, (∀ᶠ n in 𝓕.𝒰, p n ∈ S n) → P p := .rfl

theorem pads_of_eventually {P : ℕ → Sys Ω × ℝ → Prop} (h : ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in V.pads (w n), P n p) : ∀ᶠ p in 𝓕.pads w, ∀ᶠ n in 𝓕.𝒰, P n (p n) :=
  ⟨fun n => {p | (∀ᶠ p in V.pads (w n), P n p) → P n p}, fun _ => eventually_imp_distrib_left.2 id, fun _ => h.mp⟩

theorem pads_of_frequently {P : ℕ → Sys Ω × ℝ → Prop} (h : ∀ᶠ n in 𝓕.𝒰, ∃ᶠ p in V.pads (w n), P n p) : ∃ᶠ p in 𝓕.pads w, ∀ᶠ n in 𝓕.𝒰, P n (p n) :=
  fun ⟨_, s, no⟩ => let ⟨p, h⟩ := Filter.skolem.1 (h.mono fun n h => (h.and_eventually (s n)).exists)
    no p (h.mono fun _ h => h.2) (h.mono fun _ h => h.1)

theorem eventually_of_pads {P : ℕ → Sys Ω × ℝ → Prop} (h : ∀ᶠ p in 𝓕.pads w, ∀ᶠ n in 𝓕.𝒰, P n (p n)) : ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in V.pads (w n), P n p := by
  by_contra no
  obtain ⟨p, a, b⟩ := ((pads_of_frequently ((Ultrafilter.eventually_not.2 no).mono fun _ => not_eventually.1)).and_eventually h).exists
  exact Ultrafilter.eventually_not.1 a b

variable (𝓕) in
theorem neBot_pads (z : ∀ n, 0 < w n) : (𝓕.pads w).NeBot := (frequently_true_iff_neBot _).1 <|
  (pads_of_frequently (.of_forall fun n => (frequently_true_iff_neBot _).2 (V.pads_neBot (z n)))).mono fun _ _ => trivial

instance : CountableInterFilter (𝓕.pads w) := ⟨fun T c h => by
  obtain rfl | ne := T.eq_empty_or_nonempty
  · simp
  obtain ⟨T, rfl⟩ := c.exists_eq_range ne
  choose S s m using fun j => h (T j) ⟨j, rfl⟩
  refine ⟨fun n => ⋂ j ∈ Finset.Iic n, S j n, fun n => (biInter_finset_mem _).2 fun j _ => s j n, ?_⟩
  rintro p e _ ⟨j, rfl⟩
  exact m j p (by filter_upwards [e, 𝓕.le_atTop (eventually_ge_atTop j)] with n e l using Set.mem_iInter₂.1 e j (Finset.mem_Iic.2 l))⟩

variable (𝓕) in
theorem pads_over (z : ∀ n, 0 < w n) : ∀ᶠ p in 𝓕.pads w, (𝓕.Over fun n => (p n).1) ∧ ∀ᶠ n in 𝓕.𝒰, 0 < (p n).2 :=
  (pads_of_eventually (.of_forall fun n => V.pad_over (z n))).mono fun _ => eventually_and.1

theorem IsPad.over (h : 𝓕.IsPad p) : 𝓕.Over fun n => (p n).1 := h.rational.over
theorem IsBase.rational (h : 𝓕.IsBase p) : 𝓕.Rational fun n => (p n).1 := h.null.rational
theorem IsBase.over (h : 𝓕.IsBase p) : 𝓕.Over fun n => (p n).1 := h.null.over

variable [Complete Ω]

theorem stabilises_of_controls (x : 𝓕.Over X) (o : ∀ᶠ n in 𝓕.𝒰, (p n).1.Over V.const V.field ∧ 0 < (p n).2)
    (h : ∀ K, 𝓕.Sourced K → ∀ Λ ≥ 0, ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∃ q, V.Controls ε (p n) q ∧
      𝓕.hull X Λ - ε < 𝓕.term X Λ (n, q) ∧ 𝓕.term K Λ (n, q) < 𝓕.hull K Λ + ε) : 𝓕.Stabilises p X := by
  intro K σ c Λ l k cost
  suffices ∀ ε > 0, 𝓕.hull X Λ ≤ σ * (𝓕.hull K Λ + ε) + (ε + ε * Λ + c) from le_of_forall_pos_le_add fun δ d => by
    obtain ⟨ε, e, lt⟩ := exists_pos_mul_lt d (σ + 1 + Λ)
    linarith [this ε e]
  refine fun ε e => ge_of_tendsto ((k.share.mul_const _).add_const _) ?_
  filter_upwards [h K k.sourced Λ l ε e, x, o, k.sub, cost] with n ⟨q, h, a, b⟩ x ⟨o, z⟩ k cost
  have := 𝓕.unit_pos n
  have := (o.mul x).pos
  have := (K n).rank_nonneg
  have h := h x.top k (Λ := 𝓕.unit n ^ 2 * Λ) (by positivity)
  simp only [term, mul_assoc q.2, ← div_div _ q.2] at a b
  generalize (q.1 * X n).hull _ _ / q.2 = A at a h
  generalize (q.1 * K n).hull _ _ / q.2 = B at b h
  linear_combination (norm := (apply le_of_eq; field))
    a.le + (K n).rank / ((p n).1 * X n).rank * b.le + (h + cost / (((p n).1 * X n).rank * (p n).2)) / 𝓕.unit n ^ 2

variable (𝓕) in
theorem eventually_pads_controls (w : 0 < η) (e : 0 < ε) :
    ∀ᶠ η' in 𝓝[>] 0, ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in V.pads (η * 𝓕.unit n), ∀ᶠ q in V.pads (η' * 𝓕.unit n), V.Controls ε p q := by
  obtain ⟨δ, d, h⟩ := 𝓕.eventually_controls e
  filter_upwards [Ioc_mem_nhdsGT (mul_pos d w)] with η' w'
  filter_upwards [h η w η' w'] with n h
  simpa using h 1 (V.width_mono V.width_one (by have := 𝓕.unit_pos n; positivity))

theorem tendsto_inv_nat : Tendsto (fun j : ℕ => (j : ℝ)⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop

omit [Complete Ω] in
theorem _root_.SteinbergRankThree.Hodge.Variety.Controls.mono {p q} {δ : ℝ} (h : V.Controls ε p q) (l : ε ≤ δ) : V.Controls δ p q :=
  fun _ _ _ n k z => (h n k z).trans (by gcongr)

theorem eventually_forall_pos {α : Type*} {f : Filter α} [CountableInterFilter f] {P : ℝ → α → Prop} (h : ∀ ε > 0, ∀ᶠ a in f, P ε a)
    (mono : ∀ ⦃ε δ a⦄, 0 < ε → ε ≤ δ → P ε a → P δ a) : ∀ᶠ a in f, ∀ ε > 0, P ε a :=
  (eventually_countable_forall.2 fun j : ℕ => h _ (j.one_div_pos_of_nat)).mono fun _ h _ e =>
    let ⟨j, lt⟩ := exists_nat_one_div_lt e; mono j.one_div_pos_of_nat lt.le (h j)

variable (𝓕) in
theorem eventually_isPad (w : 0 < η) : ∀ᶠ p in 𝓕.pads (η * 𝓕.unit ·), 𝓕.IsPad p := by
  have : ∀ᶠ p in 𝓕.pads (η * 𝓕.unit ·), ∀ ε > 0, ∀ᶠ j : ℕ in atTop, ∀ᶠ n in 𝓕.𝒰, ∀ᶠ q in V.pads ((j : ℝ)⁻¹ * 𝓕.unit n), V.Controls ε (p n) q := by
    refine eventually_forall_pos (fun ε e => ?_) fun _ _ _ _ l h => h.mono fun _ h => h.mono fun _ h => h.mono fun _ h => h.mono l
    exact (eventually_countable_forall.2 fun j => eventually_imp_distrib_left.2 pads_of_eventually).mono fun _ =>
      (tendsto_inv_nat.eventually (𝓕.eventually_pads_controls w e)).mono
  obtain ⟨C, c⟩ := V.pad_width
  filter_upwards [this, pads_of_eventually (.of_forall fun n => c _ (mul_pos w (𝓕.unit_pos n)))] with p h o
  refine ⟨.of_width (C := C * η) (o.mono fun _ o => mul_assoc C .. ▸ o.1), o.mono fun _ o => o.2, fun x =>
    stabilises_of_controls x (o.mono fun _ => .imp_left V.width_over) fun K k Λ l ε e => ?_⟩
  obtain ⟨j, h, a, z⟩ := ((h ε e).and (tendsto_inv_nat.eventually ((𝓕.eventually_iff_eventually_pads.1 (((tendsto_term x.sourced l).eventually_const_lt
    (sub_lt_self _ e)).and ((tendsto_term k l).eventually_lt_const (lt_add_of_pos_right _ e)))).and self_mem_nhdsWithin))).exists
  filter_upwards [h, a] with n h a using have := 𝓕.pads_neBot z n; (h.and a).exists

variable (𝓕) in
theorem exists_isPad (w : 0 < η) : ∃ S : ℕ → Set (Sys Ω × ℝ), (∀ n, S n ∈ V.pads (η * 𝓕.unit n)) ∧
    ∀ p : ℕ → Sys Ω × ℝ, (∀ᶠ n in 𝓕.𝒰, p n ∈ S n) → 𝓕.IsPad p := 𝓕.eventually_isPad w

variable (𝓕) in
def Fine (w : ℕ → ℝ) : Prop := ∀ ⦃X Λ c⦄, 𝓕.Sourced X → 0 ≤ Λ → 𝓕.hull X Λ < c → ∀ᶠ n in 𝓕.𝒰, ∀ᶠ q in V.pads (w n), 𝓕.term X Λ (n, q) < c

variable (𝓕) in
def Fills (w : ℕ → ℝ) (X : ℕ → Sys Ω) : Prop := ∀ ⦃Λ c⦄, 0 ≤ Λ → c < 𝓕.hull X Λ → ∀ᶠ n in 𝓕.𝒰, ∀ᶠ q in V.pads (w n), c < 𝓕.term X Λ (n, q)

omit [Complete Ω] in
theorem slow_of_narrow {P : ℝ → ℕ → Prop} (h : ∀ᶠ η in 𝓝[>] 0, ∀ᶠ n in 𝓕.𝒰, P (η * 𝓕.unit n) n) : ∀ᶠ k in 𝓕.slow, ∀ᶠ n in 𝓕.𝒰, P (𝓕.unit n / k n) n := by
  simpa only [inv_mul_eq_div] using slow_of_eventually (tendsto_inv_nat.eventually h)

omit [Complete Ω] in
variable (𝓕) in
theorem slow_width_pos : ∀ᶠ k in 𝓕.slow, ∀ n, 0 < 𝓕.unit n / k n := slow_pos.mono fun _ z n => div_pos (𝓕.unit_pos n) (Nat.cast_pos.2 (z n))

variable (𝓕) in
theorem slow_fine : ∀ᶠ k in 𝓕.slow, 𝓕.Fine fun n => 𝓕.unit n / k n := by
  have (j : ℕ) := eventually_imp_distrib_left.2 fun w : 0 < (j : ℝ)⁻¹ => eventually_forall_pos (fun ε e =>
    slow_of_narrow (P := fun w n => ∀ᶠ p in V.pads ((j : ℝ)⁻¹ * 𝓕.unit n), ∀ᶠ q in V.pads w, V.Controls ε p q) (𝓕.eventually_pads_controls w e))
    fun _ _ _ _ l h => h.mono fun _ h => h.mono fun _ h => h.mono fun _ h => h.mono l
  filter_upwards [eventually_countable_forall.2 this, 𝓕.slow_width_pos] with k h z X Λ c x l lt
  obtain ⟨ε, e, lt⟩ := exists_pos_mul_lt (sub_pos.2 lt) Λ
  obtain ⟨j, a, w⟩ := (tendsto_inv_nat.eventually ((𝓕.eventually_iff_eventually_pads.1 ((tendsto_term x l).eventually_lt_const (lt_sub_comm.1 lt))).and
    self_mem_nhdsWithin)).exists
  filter_upwards [h j w ε e, a, x] with n h a x
  have := 𝓕.pads_neBot w n
  obtain ⟨p, h, a, o⟩ := (h.and (a.and (𝓕.pad_over w n))).exists
  filter_upwards [h, V.pad_over (z n)] with q h o'
  have := 𝓕.unit_pos n
  simp only [term, mul_assoc, ← div_div] at a ⊢
  grw [h.hull_le o o' x (by positivity) e.le]
  linear_combination (norm := (apply le_of_eq; field)) a

theorem slow_fills (x : 𝓕.Sourced X) : ∀ᶠ k in 𝓕.slow, 𝓕.Fills (fun n => 𝓕.unit n / k n) X := by
  have (a : ℚ × ℚ) := eventually_imp_distrib_left.2 fun h : (0 : ℝ) ≤ a.1 ∧ a.2 < 𝓕.hull X a.1 =>
    slow_of_narrow (P := fun w n => ∀ᶠ q in V.pads w, a.2 < 𝓕.term X a.1 (n, q)) (𝓕.eventually_iff_eventually_pads.1 ((tendsto_term x h.1).eventually_const_lt h.2))
  filter_upwards [eventually_countable_forall.2 this, 𝓕.slow_width_pos] with k h z Λ c l lt
  obtain ⟨b, lo, hi⟩ := exists_rat_btwn lt
  obtain ⟨a, lo', hi'⟩ := exists_rat_btwn (sub_lt_self Λ (sub_pos.2 hi))
  have a0 : (0 : ℝ) ≤ (max a 0 : ℚ) := by simp
  have a1 : (max a 0 : ℚ) ≤ Λ := by simp [l, hi'.le]
  have a2 : (a : ℝ) ≤ (max a 0 : ℚ) := by simp
  filter_upwards [h (max a 0, b) ⟨a0, by linarith [(isHull_hull x).le_add a0 a1]⟩, x] with n h x
  filter_upwards [h, V.pad_over (z n)] with q h o using (lo.trans h).trans_le ((isHull_term (i := (n, q)) x o).mono a0 a1)

theorem _root_.SteinbergRankThree.Hodge.IsHull.le_of_rat {f g : ℝ → ℝ} (i : IsHull f) (j : IsHull g) (h : ∀ a : ℚ, (0 : ℝ) ≤ a → f a ≤ g a) (l : 0 ≤ Λ) : f Λ ≤ g Λ :=
  le_of_forall_pos_le_add fun _ e => by
    obtain ⟨a, lo, hi⟩ := exists_rat_btwn (lt_add_of_pos_right Λ e)
    linarith [i.mono l lo.le, h a (l.trans lo.le), j.le_add l lo.le]

theorem Fine.hullIn_le (f : 𝓕.Fine w) (z : ∀ n, 0 < w n) (x : 𝓕.Over X) :
    ∀ᶠ p in 𝓕.pads w, ∀ Λ ≥ 0, 𝓕.hullIn (fun n => (p n).1 * X n) (fun n => (p n).2) Λ ≤ 𝓕.hull X Λ := by
  have (a : ℚ × ℚ) := eventually_imp_distrib_left.2 fun h : (0 : ℝ) ≤ a.1 ∧ 𝓕.hull X a.1 < a.2 => pads_of_eventually (f x.sourced h.1 h.2)
  filter_upwards [eventually_countable_forall.2 this, 𝓕.pads_over z] with p h ⟨o, z⟩ Λ
  exact (isHull_hullIn (o.mul x).sourced z).le_of_rat x.isHull fun a l => le_of_forall_lt_rat_imp_le fun b lt =>
    le_of_tendsto (tendsto_hullIn (o.mul x) z l) ((h (a, b) ⟨l, lt⟩).mono fun _ h => h.le)

theorem Fills.le_hullIn (f : 𝓕.Fills w X) (z : ∀ n, 0 < w n) (x : 𝓕.Over X) :
    ∀ᶠ p in 𝓕.pads w, ∀ Λ ≥ 0, 𝓕.hull X Λ ≤ 𝓕.hullIn (fun n => (p n).1 * X n) (fun n => (p n).2) Λ := by
  have (a : ℚ × ℚ) := eventually_imp_distrib_left.2 fun h : (0 : ℝ) ≤ a.1 ∧ a.2 < 𝓕.hull X a.1 => pads_of_eventually (f h.1 h.2)
  filter_upwards [eventually_countable_forall.2 this, 𝓕.pads_over z] with p h ⟨o, z⟩ Λ
  exact x.isHull.le_of_rat (isHull_hullIn (o.mul x).sourced z) fun a l => le_of_forall_rat_lt_imp_le fun b lt =>
    ge_of_tendsto (tendsto_hullIn (o.mul x) z l) ((h (a, b) ⟨l, lt⟩).mono fun _ h => h.le)

theorem Fills.of_covers (f : 𝓕.Fills w X) (z : ∀ n, 0 < w n) (h : 𝓕.Covers Y X) (le : ∀ Λ ≥ 0, 𝓕.hull Y Λ ≤ 𝓕.hull X Λ) : 𝓕.Fills w Y := by
  intro Λ c l lt
  obtain ⟨ε, e, lt⟩ := exists_pos_mul_lt (sub_pos.2 (lt.trans_le (le Λ l))) Λ
  filter_upwards [f l (lt_sub_iff_add_lt.1 lt), h ε e] with n f h
  filter_upwards [f, V.pad_over (z n)] with q f ⟨o, z⟩
  have u := mul_pos z (𝓕.sq_unit_pos n)
  simp only [term] at f ⊢
  generalize q.2 * 𝓕.unit n ^ 2 = κ at u f ⊢
  linear_combination (norm := (apply le_of_eq; field)) f + (h.mul_left o).hull_le (mul_nonneg u.le l) / κ

variable (𝓕) in
omit [Complete Ω] in
theorem slow_fits : ∀ᶠ k in 𝓕.slow, Tendsto (fun n => 𝓕.unit n / k n) 𝓕.𝒰 𝓢 := by
  have f := 𝓕.large
  obtain rfl | ⟨-, rfl⟩ := 𝓕.scales.out
  · filter_upwards [slow_tendsto, slow_of_eventually (p := fun j n => j ≤ 𝓕.unit n / j)
      ((eventually_gt_atTop 0).mono fun j z => (f.atTop_div_const (Nat.cast_pos.2 z)).eventually_ge_atTop _)] with k t wide
    exact tendsto_atTop_mono' _ wide (tendsto_natCast_atTop_atTop.comp t)
  · exact 𝓕.slow_width_pos.mono fun _ z => tendsto_principal.2 (.of_forall z)

theorem slow_stabilises (x : 𝓕.Over X) : ∀ᶠ k in 𝓕.slow, ∀ᶠ p in 𝓕.pads fun n => 𝓕.unit n / k n,
    ∀ {Y}, 𝓕.Over Y → 𝓕.Covers Y X → (∀ Λ ≥ 0, 𝓕.hull Y Λ ≤ 𝓕.hull X Λ) → 𝓕.Stabilises p Y := by
  have (j : ℕ+) := (tendsto_comp_slow (φ := (· * j)) (fun _ z => Nat.mul_pos z j.pos) (tendsto_id.atTop_mul_const' j.pos)).eventually
    (𝓕.slow_width_pos.and (𝓕.slow_fine.and (slow_fills x.sourced)))
  filter_upwards [eventually_countable_forall.2 this, 𝓕.slow_width_pos, 𝓕.slow_fits] with k f z t
  have := 𝓕.scales
  have : ∀ᶠ p in 𝓕.pads fun n => 𝓕.unit n / k n, ∀ ε > 0, ∃ j : ℕ+, ∀ᶠ n in 𝓕.𝒰, ∀ᶠ q in V.pads (𝓕.unit n / (k n * j : ℕ)), V.Controls ε (p n) q := by
    refine eventually_forall_pos (fun ε e => ?_) fun _ _ _ _ l => .imp fun _ h => h.mono fun _ h => h.mono fun _ h => h.mono l
    obtain ⟨δ, d, h⟩ := V.stable e 𝓢
    obtain ⟨j, m, j0⟩ := ((tendsto_inv_nat.eventually (Ioc_mem_nhdsGT d)).and (eventually_gt_atTop 0)).exists
    filter_upwards [pads_of_eventually ((t.eventually (h _ m)).mono fun n h => h 1 (V.width_mono V.width_one (mul_pos d (z n)).le))] with p h
    exact ⟨⟨j, j0⟩, by simpa [inv_mul_eq_div, div_div] using h⟩
  filter_upwards [this, 𝓕.pads_over z] with p h o Y y cov le
  refine stabilises_of_controls y (o.1.and o.2) fun K s Λ l ε e => ?_
  obtain ⟨j, h⟩ := h ε e
  filter_upwards [h, (f j).2.2.of_covers (f j).1 cov le l (sub_lt_self _ e), (f j).2.1 s l (lt_add_of_pos_right _ e)] with n h a b
  exact have := V.pads_neBot ((f j).1 n); (h.and (a.and b)).exists

theorem eventually_slow_pads_stable (x : 𝓕.Over X) : ∀ᶠ k in 𝓕.slow, ∀ᶠ p in 𝓕.pads fun n => 𝓕.unit n / k n, 𝓕.Late p X := by
  filter_upwards [𝓕.slow_width_pos, 𝓕.slow_fine, slow_fills x.sourced, slow_stabilises x] with k z a b c
  filter_upwards [a.hullIn_le z x, b.le_hullIn z x, c] with p a b c using ⟨fun l => (a _ l).antisymm (b _ l), c x (.refl X) fun _ _ => le_rfl, c⟩

theorem Late.congr (h : 𝓕.Late p X) (b : 𝓕.IsBase p) (x : 𝓕.Over X) (y : 𝓕.Over Y) (c : 𝓕.Covers X Y) (c' : 𝓕.Covers Y X) : 𝓕.Late p Y where
  hull_eq l := (((c.mul_left b.over).hullIn_le (b.over.mul x) (b.over.mul y) b.pos l).antisymm
    ((c'.mul_left b.over).hullIn_le (b.over.mul y) (b.over.mul x) b.pos l)).trans ((h.hull_eq l).trans ((c'.hull_le y x l).antisymm (c.hull_le x y l)))
  hull_le_sub := h.of_covers y c' fun _ => c.hull_le x y
  of_covers z d le := h.of_covers z (d.trans c') fun Λ l => (le Λ l).trans (c.hull_le x y l)

theorem covers_mul_const (x : 𝓕.Over X) (y : ∀ᶠ n in 𝓕.𝒰, (Y n).Over V.const V.const) : 𝓕.Covers X (X * Y) := covers_of_zero <| by
  filter_upwards [x, y] with n x y M m Λ l
  simp [mul_right_comm _ (Y n), Sys.hull_mul_const V.polarised_const_rich (x.top.mul m).source y l]

theorem Late.mul_const (h : 𝓕.Late p X) (b : 𝓕.IsBase p) (x : 𝓕.Over X) (y : ∀ᶠ n in 𝓕.𝒰, (Y n).Over V.const V.const) : 𝓕.Late p (X * Y) :=
  have o : 𝓕.Over Y := y.mono fun _ y => y.mono le_rfl V.le
  h.congr b x (x.mul o) (covers_mul_const x y) (covers_mul x o)

omit [Complete Ω] in
theorem eventually_isBase (z : ∀ n, 0 < w n) (t : Tendsto (fun n => w n / 𝓕.unit n) 𝓕.𝒰 (𝓝 0)) : ∀ᶠ p in 𝓕.pads w, 𝓕.IsBase p := by
  obtain ⟨C, c⟩ := V.pad_width
  filter_upwards [pads_of_eventually (.of_forall fun n => c _ (z n))] with p o
  exact ⟨o.mono fun _ o => o.2, .of_width (o.mono fun _ o => o.1) (by simpa [mul_div_assoc] using t.const_mul C)⟩

theorem slow_pads {α : Type} [Countable α] {X : α → ℕ → Sys Ω} (x : ∀ a, 𝓕.Over (X a)) :
    ∀ᶠ k in 𝓕.slow, ∀ᶠ p in 𝓕.pads fun n => 𝓕.unit n / k n, 𝓕.IsBase p ∧ ∀ a, 𝓕.Late p (X a) := by
  filter_upwards [𝓕.slow_width_pos, slow_tendsto, eventually_countable_forall.2 fun a => eventually_slow_pads_stable (x a)] with k z t h
  refine (eventually_isBase z (((tendsto_nhdsWithin_iff.1 tendsto_inv_nat).1.comp t).congr fun n => ?_)).and (eventually_countable_forall.2 h)
  exact (div_div_cancel_left' (𝓕.unit_pos n).ne').symm

theorem slow_isBase {α : Type} [Countable α] {X : α → ℕ → Sys Ω} (x : ∀ a, 𝓕.Over (X a)) : ∀ᶠ k in 𝓕.slow,
    ∃ S : ℕ → Set (Sys Ω × ℝ), (∀ n, S n ∈ V.pads (𝓕.unit n / k n)) ∧
      ∀ p : ℕ → Sys Ω × ℝ, (∀ᶠ n in 𝓕.𝒰, p n ∈ S n) → 𝓕.IsBase p ∧ ∀ a, 𝓕.Late p (X a) := slow_pads x

theorem exists_base {α : Type} [Countable α] {X : α → ℕ → Sys Ω} (x : ∀ a, 𝓕.Over (X a)) : ∃ p, 𝓕.IsBase p ∧ ∀ a, 𝓕.Late p (X a) :=
  let ⟨_, z, h⟩ := (𝓕.slow_width_pos.and (slow_pads x)).exists; have := 𝓕.neBot_pads z; h.exists

variable (𝓕) in
structure IsSequenceMinimiser (p : ℕ → Sys Ω × ℝ) (X K : ℕ → Sys Ω) (Λ σ : ℝ) : Prop extends 𝓕.HasShare K (fun n => (p n).1 * X n) σ where
  le : ∀ᶠ n in 𝓕.𝒰, ((p n).1 * X n).size - (K n).size + (p n).2 * 𝓕.unit n ^ 2 * Λ * (K n).rank ≤
    ((p n).1 * X n).raw V.const ((p n).2 * 𝓕.unit n ^ 2 * Λ)

section
variable (o : 𝓕.Over fun n => (p n).1 * X n) (z : ∀ᶠ n in 𝓕.𝒰, 0 < (p n).2) (l : 0 ≤ Λ)
include o z l

theorem exists_minimises : ∃ K σ, 𝓕.IsSequenceMinimiser p X K Λ σ := by
  obtain ⟨K, k⟩ := Filter.skolem.1 ((o.and z).mono fun n h => Sys.exists_minimiser h.1.source (mul_nonneg (mul_pos h.2 (𝓕.sq_unit_pos n)).le l))
  obtain ⟨σ, s⟩ := exists_hasShare (k.mono fun _ h => h.1)
  exact ⟨K, σ, s, k.mono fun _ h => h.2.1.ge⟩

omit [Complete Ω] in
theorem IsSequenceMinimiser.hull_le (k : 𝓕.IsSequenceMinimiser p X K Λ σ) (s : 𝓕.Stabilises p X) (l' : 0 ≤ u) :
    𝓕.hull X u ≤ σ * 𝓕.hull K u + (𝓕.hullIn (fun n => (p n).1 * X n) (fun n => (p n).2) Λ - σ * Λ) := le_of_forall_pos_le_add fun ε e => by
  rw [add_assoc]
  refine s l' k.toHasShare ?_
  filter_upwards [k.le, o, z, ((tendsto_hullIn o z l).sub (k.share.mul_const Λ)).eventually_le_const (lt_add_of_pos_right _ e)] with n le o z h
  have := 𝓕.unit_pos n
  have := o.pos
  rw [o.raw_eq_rank_mul_hull] at le
  linear_combination (norm := (apply le_of_eq; field)) le + (p n).2 * 𝓕.unit n ^ 2 * ((p n).1 * X n).rank * h

theorem Stabilises.hull_le (s : 𝓕.Stabilises p X) : 𝓕.hull X Λ ≤ 𝓕.hullIn (fun n => (p n).1 * X n) (fun n => (p n).2) Λ := by
  obtain ⟨K, σ, k⟩ := exists_minimises o z l
  linarith [k.hull_le o z l s l, mul_le_mul_of_nonneg_left ((isHull_hull k.sourced).le l) k.nonneg]

end

theorem IsPad.hull_le (h : 𝓕.IsPad p) (x : 𝓕.Over X) (l : 0 ≤ Λ) : 𝓕.hull X Λ ≤ 𝓕.hullIn (fun n => (p n).1 * X n) (fun n => (p n).2) Λ :=
  (h.hull_le_sub x).hull_le (h.over.mul x) h.pos l

theorem IsSequenceMinimiser.hull_eq (k : 𝓕.IsSequenceMinimiser p X K Λ σ) (b : 𝓕.IsBase p) (h : 𝓕.Late p X) (x : 𝓕.Over X) (l : 0 ≤ Λ) (s : 0 < σ) : 𝓕.hull K Λ = Λ :=
  ((isHull_hull k.sourced).le l).antisymm (by nlinarith [k.hull_le (b.over.mul x) b.pos l h.hull_le_sub l, h.hull_eq l])

theorem slow_le_hull {X : ℕ → ℕ → Sys Ω} {c : ℝ} (x : ∀ᶠ j in atTop, 𝓕.Over (X j)) (l : 0 ≤ Λ)
    (h : ∀ ε > 0, ∀ᶠ j : ℕ in atTop, (c - ε) * j ^ 2 ≤ 𝓕.hull (X j) (Λ * j ^ 2)) : ∀ᶠ k in 𝓕.slow, c ≤ (𝓕.scale k).hull (fun n => X (k n) n) Λ := by
  have (i : ℕ) (w : 0 < (i : ℝ)⁻¹) : ∀ᶠ k in 𝓕.slow, c - 2 * (i : ℝ)⁻¹ ≤ (𝓕.scale k).hullAt (fun n => X (k n) n) (i : ℝ)⁻¹ Λ := by
    generalize (i : ℝ)⁻¹ = η at w
    have : ∀ᶠ j : ℕ in atTop, ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in V.pads (η * j * 𝓕.unit n), (c - 2 * η) * j ^ 2 < 𝓕.term (X j) (Λ * j ^ 2) (n, p) := by
      filter_upwards [x, h η w, eventually_gt_atTop 0] with j x h z
      exact eventually_lt_term x.sourced (by positivity) (by positivity) (lt_of_lt_of_le (by gcongr; linarith) h)
    filter_upwards [slow_of_eventually this, Over.diagonal x, slow_pos] with k h x z
    refine le_hullAt_of_eventually (𝓕 := 𝓕.scale k) x.sourced w l (h.mono fun n h => ?_)
    have := z n
    simp only [term, unit_scale _ z, show η * (𝓕.unit n * k n) = η * k n * 𝓕.unit n by ring] at h ⊢
    refine h.mono fun p h => ((le_div_iff₀ (by positivity)).2 h.le).trans_eq ?_
    rw [div_div]
    congr 1 <;> ring_nf
  filter_upwards [eventually_countable_forall.2 fun i => eventually_imp_distrib_left.2 (this i), Over.diagonal x] with k h x
  simpa using le_of_tendsto_of_tendsto (((tendsto_nhdsWithin_iff.1 tendsto_inv_nat).1.const_mul 2).const_sub c)
    ((tendsto_hullAt (𝓕 := 𝓕.scale k) x.sourced l).comp tendsto_inv_nat) ((tendsto_nhdsWithin_iff.1 tendsto_inv_nat).2.mono h)

end SteinbergRankThree.Hodge.Family
