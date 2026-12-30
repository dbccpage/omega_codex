import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Stability
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.HullLimitsPrice

noncomputable section

namespace SteinbergRankThree.Hodge.Power
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] (V : Variety Ω) {X Y : Sys Ω} {p : Sys Ω × ℝ} {s t η Λ c u u' δ δ' ε : ℝ}

def level (X : Sys Ω) (t Λ : ℝ) (p : Sys Ω × ℝ) : ℝ := (p.1 * X).hull V.const (p.2 * t ^ 2 * Λ) / (p.2 * t ^ 2)

def padHull (X : Sys Ω) (t η Λ : ℝ) : ℝ := limsup (level V X t Λ) (V.pads (η * t))

def Full (X : Sys Ω) (t η u δ : ℝ) : Prop := ∀ᶠ p in V.pads (η * t), u - δ ≤ level V X t u p

variable {V}

theorem isHull_level (x : X.Over V.const V.field) (t0 : 0 < t) (o : p.1.Over V.const V.field ∧ 0 < p.2) : IsHull (level V X t · p) :=
  isHull_sys (o.1.mul x).source (mul_pos o.2 (pow_pos t0 2))

theorem level_mul : level V X (t * s) Λ p = level V X t (Λ * s ^ 2) p / s ^ 2 := by
  unfold level
  rw [div_div]
  congr 1 <;> ring_nf

theorem level_le_of_covers (h : Sys.Covers V.const ε X Y) (t0 : 0 < t) (l : 0 ≤ Λ) (o : p.1.Over V.const V.field ∧ 0 < p.2) :
    level V Y t Λ p ≤ level V X t Λ p + ε * Λ := by
  have := o.2
  unfold level
  linear_combination (norm := (apply le_of_eq; field)) (h.mul_left o.1).hull_le (Λ := p.2 * t ^ 2 * Λ) (by positivity) / (p.2 * t ^ 2)

theorem full_mul (s0 : 0 < s) : Full V X (t * s) η u δ ↔ Full V X t (η * s) (u * s ^ 2) (δ * s ^ 2) := by
  simp only [Full, level_mul, le_div_iff₀ (pow_pos s0 2), sub_mul, show η * (t * s) = η * s * t by ring]

section
variable (x : X.Over V.const V.field) (t0 : 0 < t) (w : 0 < η) (l : 0 ≤ Λ)
include x t0 w l

theorem level_mem : ∀ᶠ p in V.pads (η * t), level V X t Λ p ∈ Set.Icc 0 Λ :=
  (V.pad_over (mul_pos w t0)).mono fun _ o => ⟨(isHull_level x t0 o).nonneg l, (isHull_level x t0 o).le l⟩

theorem padHull_le (h : ∀ᶠ p in V.pads (η * t), level V X t Λ p ≤ c) : padHull V X t η Λ ≤ c :=
  have := V.pads_neBot (mul_pos w t0)
  limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ ((level_mem x t0 w l).mono fun _ h => h.1)) h

theorem le_padHull (h : ∃ᶠ p in V.pads (η * t), c ≤ level V X t Λ p) : c ≤ padHull V X t η Λ :=
  le_limsup_of_frequently_le h (isBoundedUnder_of_eventually_le ((level_mem x t0 w l).mono fun _ h => h.2))

theorem frequently_level (h : c < padHull V X t η Λ) : ∃ᶠ p in V.pads (η * t), c < level V X t Λ p := by
  contrapose! h; exact padHull_le x t0 w l h

theorem eventually_level (h : padHull V X t η Λ < c) : ∀ᶠ p in V.pads (η * t), level V X t Λ p < c := by
  contrapose! h; exact le_padHull x t0 w l h

theorem padHull_mem : padHull V X t η Λ ∈ Set.Icc 0 Λ := have := V.pads_neBot (mul_pos w t0)
  ⟨le_padHull x t0 w l ((level_mem x t0 w l).frequently.mono fun _ h => h.1), padHull_le x t0 w l ((level_mem x t0 w l).mono fun _ h => h.2)⟩

theorem Full.le (h : Full V X t η Λ δ) : Λ - δ ≤ padHull V X t η Λ := have := V.pads_neBot (mul_pos w t0); le_padHull x t0 w l h.frequently

theorem Full.mono (h : Full V X t η Λ δ) (u0 : 0 ≤ u) (a : δ ≤ δ') (b : u - δ' ≤ Λ - δ) : Full V X t η u δ' := by
  filter_upwards [h, V.pad_over (mul_pos w t0)] with p h o
  obtain i | i := le_total u Λ
  · linarith [(isHull_level x t0 o).le_add u0 i]
  · linarith [(isHull_level x t0 o).mono l i]

theorem padHull_mul (s0 : 0 < s) : padHull V X (t * s) η Λ = padHull V X t (η * s) (Λ * s ^ 2) / s ^ 2 := by
  have := V.pads_neBot (η := η * s * t) (by positivity)
  have m := level_mem (η := η * s) (Λ := Λ * s ^ 2) x t0 (by positivity) (by positivity)
  rw [padHull, show η * (t * s) = η * s * t by ring, show level V X (t * s) Λ = _ from funext fun _ => level_mul]
  exact ((monotone_div_right_of_nonneg (sq_nonneg s)).map_limsup_of_continuousAt _ (by fun_prop)
    (isBoundedUnder_of_eventually_le (m.mono fun _ h => h.2)) (isCoboundedUnder_le_of_eventually_le _ (m.mono fun _ h => h.1))).symm

end

theorem padHull_le_of_narrow (x : V.Narrow X (c * t) (1 / 4)) (t0 : 0 < t) (w : 0 < η) (l : 0 < Λ) :
    padHull V X t η Λ ≤ (η + 4 * c) ^ 2 + Λ / 2 := by
  obtain ⟨x, G, g, h⟩ := x
  have := V.pads_neBot one_pos
  obtain ⟨q, b⟩ := (V.bound (σ := 1 / 4) (Λ := t ^ 2 * Λ) 0 g (mul_pos w t0) one_pos (by simp) (by norm_num) (by positivity)).exists
  refine padHull_le x t0 w l.le ?_
  filter_upwards [b, V.pad_over (mul_pos w t0)] with p b o
  have := o.2
  rw [pow_zero, mul_one, ← mul_assoc p.2, Nat.cast_zero] at b
  grw [level_le_of_covers h t0 l.le o, level, b]
  exact le_of_eq (by field)

variable [Complete Ω]

theorem level_pow_mono (x : X.Over V.const V.field) {i j : ℕ} (h : i ≤ j) (t0 : 0 < t) (l : 0 ≤ Λ) (o : p.1.Over V.const V.field ∧ 0 < p.2) :
    level V (X ^ i) t Λ p ≤ level V (X ^ j) t Λ p := by
  simpa [pow_mul_pow_sub X h] using level_le_of_covers (Sys.covers_mul V.polarised_const_rich (x.pow i) (x.pow (j - i))) t0 l o

variable (V)

theorem absorb (e : 0 < ε) (w : 0 < η) (l : 0 ≤ Λ) (f : Filter ℝ := atTop) [V.Scales f] :
    ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ t in f, ∀ Z, V.Narrow Z (δ * t) δ → ∀ᶠ p in V.pads (η * t),
    ∀ᶠ q in V.pads (δ * t), ∀ X Y : Sys Ω, X.Over V.const V.field → Sys.Covers V.const δ (X * Z) Y → level V Y t Λ q ≤ level V X t Λ p + ε := by
  obtain ⟨γ, g0, g⟩ := exists_pos_mul_lt e (3 * Λ)
  obtain ⟨θ, θ0, h⟩ := V.stable g0 f
  filter_upwards [Ioc_mem_nhdsGT g0, Ioc_mem_nhdsGT (mul_pos θ0 w)] with δ ⟨d0, d1⟩ ⟨_, d2⟩
  filter_upwards [V.mul_scale w (h (δ / η) ⟨by positivity, (div_le_iff₀ w).2 d2⟩), V.scale_pos f]
    with t h t0 Z ⟨z, G, wg, c⟩
  rw [show δ / η * (η * t) = δ * t by field] at h
  filter_upwards [h G (V.width_mono wg (by linear_combination t * d2)), V.pad_over (mul_pos w t0)] with p h op
  filter_upwards [h, V.pad_over (mul_pos d0 t0)] with q h oq X Y x y
  have a := level_le_of_covers ((c.mul_left x).trans y) t0 l oq
  have b := h.hull_le (Λ := t ^ 2 * Λ) op ⟨oq.1.mul (V.width_over wg), oq.2⟩ x.source (by positivity) g0.le
  simp only [mul_assoc q.1, mul_comm G, ← mul_assoc _ _ Λ] at b
  unfold level at a ⊢
  have := op.2
  have := oq.2
  linear_combination (norm := (apply le_of_eq; field)) a + b / t ^ 2 + g.le + 2 * Λ * d1

theorem padHull_absorb (e : 0 < ε) (w : 0 < η) (l : 0 ≤ Λ) (f : Filter ℝ := atTop) [V.Scales f] :
    ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ t in f, ∀ X Y Z : Sys Ω, X.Over V.const V.field →
    Y.Over V.const V.field → V.Narrow Z (δ * t) δ → Sys.Covers V.const δ (X * Z) Y → padHull V Y t δ Λ ≤ padHull V X t η Λ + ε := by
  filter_upwards [absorb V e w l f, eventually_mem_nhdsWithin] with δ h d
  filter_upwards [h, V.scale_pos f] with t h t0 X Y Z x y z c
  have := V.pads_neBot (mul_pos w t0)
  exact sub_le_iff_le_add.1 (le_padHull x t0 w l ((h Z z).frequently.mono fun p h =>
    sub_le_iff_le_add.2 (padHull_le y t0 d l (h.mono fun q h => h X Y x c))))

theorem padHull_compare (e : 0 < ε) (w : 0 < η) (l : 0 ≤ Λ) (f : Filter ℝ := atTop) [V.Scales f] :
    ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ t in f, ∀ X : Sys Ω, X.Over V.const V.field → padHull V X t δ Λ ≤ padHull V X t η Λ + ε := by
  filter_upwards [padHull_absorb V e w l f, eventually_mem_nhdsWithin] with δ h (d : 0 < δ)
  filter_upwards [h, V.scale_pos f] with t h t0 X x
  exact h X X 1 x x (.one (by positivity) d.le) (by simpa using (Sys.Covers.refl _ X).mono d.le)

theorem persist (e : 0 < ε) (u0 : 0 ≤ u) (w : 0 < η) (f : Filter ℝ := atTop) [V.Scales f] :
    ∀ᶠ δ in 𝓝[>] 0, ∀ R : ℝ, ∃ N : ℝ, ∀ᶠ t in f, ∀ (X : Sys Ω) (i : ℕ),
    X.Over V.const V.field → V.Narrow (X ^ i) (R * t) δ → u - δ < padHull V (X ^ i) t δ u →
      ∀ s ≥ N * t, ∀ m : ℕ, s * i ≤ m * t → Full V (X ^ m) s η u ε := by
  obtain rfl | u0 := u0.eq_or_lt
  · exact .of_forall fun _ _ => ⟨1, (V.scale_pos f).mono fun t t0 X i x _ _ s l m _ =>
      (level_mem (x.pow m) (by linarith) w le_rfl).mono fun p h => by linarith [h.1]⟩
  obtain ⟨θ, a, θ0 : 0 < θ⟩ := ((absorb V (half_pos e) w u0.le f).and eventually_mem_nhdsWithin).exists
  obtain ⟨γ, g0, h⟩ := V.transfer' (half_pos e) u0 θ0 f
  obtain ⟨C, c⟩ := V.pad_width
  filter_upwards [Ioc_mem_nhdsGT g0, nhdsWithin_le_nhds (((continuous_const_mul C).tendsto 0).eventually_le_const (u := θ) (by simpa))]
    with δ ⟨d0, d1⟩ (d2 : C * δ ≤ θ) R
  obtain ⟨N, h⟩ := h R δ d0
  refine ⟨N + 1, ?_⟩
  filter_upwards [h, V.scale_ge a, V.scale_pos f] with t h a t0 X i x narrow full s l m im
  have ts : t ≤ s := by nlinarith [N.cast_nonneg (α := ℝ)]
  have s0 := t0.trans_le ts
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, n * t ≤ s ∧ s ≤ (n + 1) * t :=
    ⟨⌊s / t⌋₊, (le_div_iff₀ t0).1 (Nat.floor_le (by positivity)), (div_le_iff₀ t0).1 (Nat.lt_floor_add_one _).le⟩
  obtain ⟨p, full, h, wp, p0⟩ := ((frequently_level (x.pow i) t0 d0 u0.le full).and_eventually
    ((h n (Nat.cast_le (α := ℝ).1 (by nlinarith)) _ (narrow.mono le_rfl d1) s ⟨lo, hi⟩).and (c _ (mul_pos d0 t0)))).exists
  rw [level, lt_div_iff₀ (by positivity)] at full
  replace h := h (by linear_combination full.le + p.2 * t ^ 2 * d1)
  filter_upwards [a s ts _ (((Polarised.Narrow.of_width wp le_rfl).pow n).mono (by linear_combination n * t * d2 + θ * lo) (by simpa using θ0.le)),
    V.pad_over (mul_pos w s0)] with r a o
  have := V.pads_neBot (mul_pos θ0 s0)
  obtain ⟨q, a, h, -, q0⟩ := (a.and (h.and (V.pad_over (mul_pos θ0 s0)))).exists
  replace a := a (X ^ (i * n)) ((p.1 * X ^ i) ^ n) (x.pow _) (by rw [mul_comm p.1, mul_pow, pow_mul]; exact (Sys.Covers.refl _ _).mono θ0.le)
  have b := level_pow_mono (i := i * n) (j := m) x
    (Nat.cast_le (α := ℝ).1 (le_of_mul_le_mul_right (by push_cast; linear_combination im + (i : ℝ) * lo) t0)) s0 u0.le o
  rw [← le_div_iff₀' (by positivity), ← level] at h
  linarith

theorem exists_subseq {f : ℝ → ℕ → ℝ} (a : ∀ η > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ j in atTop, f δ j ≤ f η j + η)
    (h : ∃ᶠ δ in 𝓝[>] 0, ∃ᶠ j in atTop, c < f δ j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ i, 0 < φ i) ∧ ∀ l : ℕ, ∀ᶠ i in atTop, c - 1 / (l + 1) < f (1 / (l + 1)) (φ i) := by
  obtain ⟨φ, m, h⟩ := extraction_forall_of_frequently (P := fun i j => 0 < j ∧ ∀ l ∈ Finset.Iic i, c - 1 / (l + 1) < f (1 / (l + 1)) j) fun i => by
    obtain ⟨δ, h, a⟩ := (h.and_eventually ((eventually_all_finset (.Iic i)).2 fun l _ => a (1 / (l + 1)) (by positivity))).exists
    exact (h.and_eventually (((eventually_all_finset _).2 a).and (eventually_gt_atTop 0))).mono fun j ⟨h, a, p⟩ => ⟨p, fun l m => by linarith [a l m]⟩
  exact ⟨φ, m, fun i => (h i).1, fun l => (eventually_ge_atTop l).mono fun i o => (h i).2 l (by simpa)⟩

end SteinbergRankThree.Hodge.Power
