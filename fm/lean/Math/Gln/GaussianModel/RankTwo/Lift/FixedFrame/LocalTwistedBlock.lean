import Gln.GaussianModel.RankTwo.Lift.FixedFrame.TwistedBlockEquations
import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.Parameters.Statement
import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.Parameters.ErrorMonotonicity
import Gln.GaussianModel.RankTwo.Heights.Frames.BalancedSystems

set_option maxHeartbeats 1000000
noncomputable section
namespace RankTwoForms.Lift.Fixed
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass Filter Topology ValuedField Heights MeasureTheory

variable {ℓ r δ Λ e : ℝ} {v : MainLog} {m n : ℕ}

def number (ℓ a : ℝ) : ℕ := ⌈(a + 20 * ℓ) / ℓ ^ 2⌉₊

theorem ceil_mem {a x : ℝ} (p : 0 ≤ a) (q : 0 < x) : ⌈a / x⌉₊ * x ∈ Set.Icc a (a + x) :=
  ⟨(div_le_iff₀ q).1 (Nat.le_ceil _), by grw [(Nat.ceil_lt_add_one (by positivity)).le]; exact le_of_eq (by field_simp)⟩

theorem number_mem {a} (p : 0 < ℓ) (l : 0 ≤ a) : a + 20 * ℓ ≤ number ℓ a * ℓ ^ 2 ∧ number ℓ a * ℓ ^ 2 ≤ a + 20 * ℓ + ℓ ^ 2 :=
  ceil_mem (by positivity) (by positivity)

def four (ℓ r : ℝ) (m n : ℕ) (a : Bool → ℝ) : Multiset Member :=
  Points.blocks (ℓ ^ 2 / m / n) r ((number ℓ (a false) * m + 4) * n) ((number ℓ (a true) * m + 4) * n)

theorem exists_split {a c : ℝ} (p : 0 < ℓ) (l : 99 * ℓ ≤ e) (o : e ≤ 1) (i) (x : stretch v i ∈ Set.Icc 1 2) (y : 2 * (stretch v i - 1) * a ≤ e)
    (h : c ∈ Set.Icc 0 a) : ∃ d, rodIndexOfDegree ℓ v i c + rodIndexOfDegree ℓ v i d = number ℓ a ∧ c + d ∈ Set.Icc (stretch v i * a) (a + e) := by
  obtain ⟨⟨x₁, _⟩, _, _⟩ := And.intro x h
  have _ := one_pos.trans_le x₁
  obtain ⟨c₁, c₂⟩ := ceil_mem (a := c + 4 * ℓ) (x := stretch v i * ℓ ^ 2) (by positivity) (by positivity)
  rw [← rodIndexOfDegree] at c₁ c₂
  obtain ⟨a₁, a₂⟩ := number_mem (a := a) p (by linarith)
  have _ : ℓ ^ 2 ≤ ℓ := by nlinarith
  have ⟨_, _, _⟩ : stretch v i * ℓ ^ 2 ≤ 2 * ℓ ∧ ℓ ≤ stretch v i * ℓ ∧ stretch v i * ℓ ≤ 2 * ℓ := ⟨by gcongr, by nlinarith, by gcongr⟩
  have ⟨_, _⟩ := And.intro (mul_le_mul_of_nonneg_left a₁ ‹0 < stretch v i›.le) (mul_le_mul_of_nonneg_left a₂ ‹0 < stretch v i›.le)
  obtain ⟨k, h⟩ := Nat.exists_eq_add_of_le <| (Nat.cast_le (α := ℝ) (m := rodIndexOfDegree ℓ v i c) (n := number ℓ a)).1 <|
    le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_right x₁ (show 0 ≤ a by linarith)]) (by positivity : 0 < stretch v i * ℓ ^ 2)
  refine ⟨k * (stretch v i * ℓ ^ 2) - 4 * ℓ, by rw [h, add_right_inj, rodIndexOfDegree, sub_add_cancel, mul_div_cancel_right₀ _ (by positivity), Nat.ceil_natCast], ?_⟩
  simp only [h, Nat.cast_add] at *
  constructor <;> linarith

theorem plain_thin {k : Bool → ℕ} {a : Bool → ℝ} (p : 0 < ℓ) (l : 99 * ℓ ≤ δ) (o : δ ≤ 1) (m₁ : 1 ≤ (m : ℝ)) (n₁ : 1 ≤ (n : ℝ)) (r₁ : 1 ≤ r)
    (r₂ : (1 + r.log) / r ≤ δ / (4 * (Λ + 1))) (h : ∀ i, a i ∈ Set.Icc 0 Λ ∧ k i * (ℓ ^ 2 / m) ∈ Set.Icc (a i) (a i + 25 * ℓ)) :
    letI s := Points.blocks (ℓ ^ 2 / m / n) r (k false * n) (k true * n)
    Plain δ δ (fun i => a (i = 1)) s ∧ Member.total s ≤ (2 * Λ + 2) * r := by
  obtain ⟨⟨⟨_, _⟩, _, _⟩, ⟨_, _⟩, _, _⟩ := And.intro (h true) (h false)
  have ⟨_, _, _⟩ : 0 ≤ r.log ∧ 0 ≤ Λ ∧ 0 < δ := ⟨Real.log_nonneg r₁, by linarith, by linarith⟩
  have d : 0 < ℓ ^ 2 / m / n := by positivity
  have e (i) : (k i * n : ℕ) * (ℓ ^ 2 / m / n) = k i * (ℓ ^ 2 / m) := by push_cast; field_simp
  have b := Heights.plain_blocks d r₁ (k false * n) (k true * n)
  rw [add_mul, e, e] at b
  replace b := (b.mono (ζ' := δ / 2) (δ' := δ) (by
    grw [r₂, show k false * (ℓ ^ 2 / m) + k true * (ℓ ^ 2 / m) ≤ 2 * (Λ + 1) by linarith]; field_simp; norm_num) (by grw [← m₁, ← n₁]; nlinarith)).near
    (ζ' := δ) (b := fun i => a (i = 1)) fun i => by fin_cases i <;> simp <;> grind
  refine ⟨b, (b.total_le ‹0 ≤ r.log› fun x i => (skew_blocks d r₁ x i).le).trans ?_⟩
  gcongr ?_ * ?_
  · simp; linarith
  · linarith [Real.log_le_sub_one_of_pos (one_pos.trans_le r₁)]

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝓛 : Legs S j)

theorem eventually_size : ∃ C ≥ 1, ∀ {ζ δ a s H}, Plain ζ δ a s → C * Member.total s ≤ H → ∀ i, 𝓛.HasSize i H (Heights.prod S j s) := by
  obtain ⟨C, c, h⟩ := 𝓛.exists_hasSize_prod {1}
  refine ⟨C, c, fun p l i => (h i _ (by simpa using p.main)).mono (le_trans ?_ l)⟩
  gcongr
  refine Multiset.sum_map_le_sum_map _ _ fun m _ => mul_le_mul_of_nonneg_right ?_ (by linarith [m.skew_nonneg])
  fin_cases i <;> simp [(m.pos _).le]

variable {𝓛}

structure Stage.Uses {Λ Θ θ₀ e L} (𝒲 : Stage 𝓛 Λ Θ θ₀ e L) (O : ℕ → Sys (Fun E) × ℝ) (b : Multiset Member) (ρ : (Bool → ℝ) → Multiset Member)
    (t : Finset (Sys (Fun E))) : Prop where
  eq : 𝒲.O = (O 0).1 ∧ 𝒲.pair = ρ ∧ ∀ g, 𝒲.base g = (O g).1 * Heights.prod S j b ∧ 𝒲.κ g = (O g).2
  degrees : Degrees S j (fun _ => 𝒲.H ^ 2) 𝒲.B.sys
  form : ∃ s : Multiset ℕ, (∀ k ∈ s, k < 3) ∧ s.card < 12 ∧ ∃ X ∈ t, 𝒲.B.sys = (s.map fun k => (O k).1).prod * X

open Classical in
theorem exists_stages {V θ₀ e₁} (twisted : HasTwisted 𝓛) (seeds : 𝓛.HasSeeds) (lo : 𝓛.lo ≤ 0) (hi : 0 < 𝓛.hi) (mV : MeasurableSet V)
    (vol : volume.real V ∈ Set.Ioo 0 1) (Λ' : ℝ) (num : 1 ≤ Λ ∧ 0 ≤ Λ' ∧ 0 < θ₀ ∧ θ₀ ≤ 1 ∧ 0 < e ∧ e ≤ 1 ∧ 0 < e₁) : ∃ C : ℕ, ∀ᶠ x in 𝓝[>] 0, ∀ δ ∈ Set.Ioc 0 1,
    ∀ᶠ Θ : ℝ in atTop, ∃ w ∈ Set.Ioc 0 Θ⁻¹, ∃ G, 1 ≤ w * Θ ^ (C + 1) ∧ 𝓛.Likely Θ⁻¹ G ∧ ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∃ b ρ t,
      (Plain δ δ 0 b ∧ ∀ i, 𝓛.HasSize i (Θ ^ (C + 1)) (Heights.prod S j b)) ∧
      (∀ a : Bool → ℝ, (∀ i, a i ∈ Set.Icc 0 Λ') → Plain δ δ (fun i => a (i = 1)) (ρ a) ∧ ∀ i, 𝓛.HasSize i (Θ ^ (C + 1)) (Heights.prod S j (ρ a))) ∧
      ∀ᶠ O in iteratedUpdateFilter (𝓛.late y z z) 10, ∀ v ∈ legBox w x, ∀ U : Set Site, U.Countable → ∀ good : MainLog → Prop, ∃ 𝒲 : Stage 𝓛 Λ Θ θ₀ e (Θ ^ (C + 1)),
        𝒲.Uses O b ρ t ∧ Θ / third w ≤ 𝒲.M ∧ Disjoint U (𝒲.B.sites ∪ 𝒲.P) ∧
        (∀ u 𝒦, 𝒲.At u 𝒦 → good u ∧ 𝒦.η ≤ Θ⁻¹ ∧ 𝓛.Q.w.prob {z | decide (𝓛.Q.plane z ∉ V) ≠ 𝒦.side z} ≤ e₁) ∧
        𝓛.Likely (third w / Θ) fun u => u ∈ legCube v w → G u → good u → ∃ 𝒦, 𝒲.At u 𝒦 := by
  obtain ⟨_, _, _, _, _, _, _⟩ := num
  obtain ⟨ε, ⟨ε₀, _⟩, ⟨-, _⟩, -, _⟩ := ((eventually_small (e₁ / 9)).and ((eventually_small (volume.real V / 10) (by linarith [vol.1])).and
    (eventually_small ((1 - volume.real V) / 10) (by linarith [vol.2])))).exists
  obtain ⟨G, nG, s⟩ := seeds.seeded mV.compl ε₀ 0
  obtain ⟨C₀, h⟩ := twisted
  obtain ⟨C, h⟩ := h (C₀ + 5 + 1) mV.compl ε₀ (by rw [probReal_compl_eq_one_sub mV]; constructor <;> linarith) s
  obtain ⟨x₀, _, near⟩ := Metric.eventually_nhds_iff.1 (Eventually.and nG
    ((continuous_fst.rexp.tendsto' (0 : MainLog) 1 (by simp)).eventually_le_const (lt_add_of_pos_right _ (by positivity : 0 < e / (2 * Λ)))))
  obtain ⟨C₁, _, size⟩ := eventually_size 𝓛
  refine ⟨C, ?_⟩
  filter_upwards [eventually_small (x₀ / 2), eventually_small 𝓛.hi] with x ⟨_, _⟩ ⟨_, _⟩ δ ⟨_, _⟩
  filter_upwards [h, eventually_ge_atTop (99 * Λ), eventually_ge_atTop (999 * Λ ^ 3 / (e * θ₀)), eventually_ge_atTop (C₁ * (2 * Λ' + 2)),
    eventually_ge_atTop ((δ / (4 * (Λ' + 1))) ^ 2 / 4)⁻¹, tendsto_inv_atTop_zero.eventually_le_const (by positivity : 0 < min (min δ e / 99) (e * θ₀))]
    with Θ ⟨ν, H, η, ℓ, r, w, m, G', ⟨eΘ, o, lH, lη, ⟨ℓ₀, lℓ⟩, lw, w₁, ⟨lm, _⟩, r₁, r₂⟩, likely, h⟩ _ large _ Θ₁ Θ₂
  simp only [le_min_iff, ← min_div_div_right (show (0 : ℝ) ≤ 99 by simp)] at Θ₂
  have ⟨_, _⟩ : 1 ≤ ν.n ∧ 99 * Θ ≤ H := by
    have := o.m_le
    rw [Numbers.m, Numbers.θ, eΘ] at this
    constructor <;> nlinarith [o.d_le, o.n_le]
  have ⟨_, _, H₁, _⟩ : 0 < Θ ∧ 0 < H ∧ 1 ≤ H ∧ 0 < η := ⟨by linarith, by linarith, by linarith, by linarith⟩
  have tiny {η} (p : 0 ≤ η) (l : η * H ^ (C₀ + 5 + 1) ≤ 1) (k) (i : k ≤ C₀ + 5) : H ^ k * η ≤ Θ⁻¹ := by
    grw [← one_div, le_div_iff₀ ‹_›, ← l, show Θ ≤ H by linarith, i]
    exact le_of_eq (by ring)
  replace lℓ : ℓ ≤ Θ⁻¹ := by linarith [tiny ‹0 < η›.le lη 0 (by simp)]
  have w₀ : 0 < w := pos_of_mul_pos_left (one_pos.trans_le w₁) (by positivity)
  replace lm := ((le_inv_comm₀ ℓ₀ ‹_›).1 lℓ).trans lm
  have m₁ : (1 : ℝ) ≤ m := by linarith
  replace r₁ := (le_self_pow₀ m₁ (by simp)).trans r₁
  have lC : Θ ^ C ≤ Θ ^ (C + 1) := pow_le_pow_right₀ (by linarith) C.le_succ
  refine ⟨w, ⟨w₀, by linarith [le_mul_of_one_le_right w₀.le (one_le_pow₀ (n := 2) H₁)]⟩, _, by grw [← lC, w₁], likely, ?_⟩
  filter_upwards [h, eventually_small (2 * Λ)⁻¹, eventually_small 1] with z h ⟨_, z₁⟩ ⟨_, z₂⟩ y y₀
  obtain ⟨n, h, n₁⟩ := ((h y y₀).and (eventually_ge_atTop 1)).exists
  have plain {k a} i := by
    have p := plain_thin (n := n) (Λ := Λ') (δ := δ) (k := k) (a := a) ℓ₀ (by linarith) ‹_› m₁ (mod_cast n₁) (m₁.trans r₁)
      (skew_small (Θ₁.trans (lm.trans r₁)) (by linarith) (div_le_one_of_le₀ (by linarith) (by positivity))).2.2 i
    exact And.intro p.1 (size (H := Θ ^ (C + 1)) p.1 (by grw [p.2, ← mul_assoc, pow_succ', r₂, ‹C₁ * _ ≤ Θ›]))
  have ⟨_, _⟩ : 0 ≤ ℓ ^ 2 / m ∧ ℓ ^ 2 / m ≤ ℓ ^ 2 := ⟨by positivity, div_le_self (by positivity) m₁⟩
  have _ : ℓ ^ 2 ≤ ℓ := pow_le_of_le_one ℓ₀.le (by linarith) (by simp)
  refine ⟨_, four ℓ r m n, (Finset.Iic ⌊H ^ 2 / (ℓ ^ 2 / m)⌋₊ ×ˢ Finset.Iic ⌊H ^ 2 / (ℓ ^ 2 / m)⌋₊).image fun k =>
    Heights.prod S j (Points.blocks (ℓ ^ 2 / m / n) r (k.1 * n) (k.2 * n)), plain (k := fun _ => 1) (a := fun _ => 0) (by grind),
    fun a l => plain (k := fun i => number ℓ (a i) * m + 4) fun i => ⟨l i, ?_⟩, ?_⟩
  · obtain ⟨_, _⟩ := number_mem ℓ₀ (l i).1
    rw [show (number ℓ (a i) * m + 4 : ℕ) * (ℓ ^ 2 / m) = number ℓ (a i) * ℓ ^ 2 + 4 * (ℓ ^ 2 / m) by push_cast; field_simp]
    constructor <;> linarith
  filter_upwards [h, (eventually_all_finite (Set.finite_le_nat 9)).2 fun g l => tendsto_apply_iteratedFilter (Nat.lt_succ_of_le l) (𝓛.eventually_isBaseAt ∅),
    tendsto_apply_iteratedFilter (g := 0) (n := 10) (by simp) 𝓛.eventually_hasSize] with O h base small v mv U cU good
  replace base {g} (l : g ≤ 9) : 2 * Λ ≤ (O g).2 := by
    have ⟨_, h⟩ := And.intro (base g l).pos (base g l).one_le
    grw [(pow_le_of_le_one ‹0 < z›.le z₂ two_ne_zero).trans z₁] at h
    exact (one_le_div₀ (by positivity)).1 h
  obtain ⟨𝒮, ⟨i, lη, M₁, M₂⟩, h⟩ := h v (legBox_mono (by linarith) ‹_› mv)
  obtain rfl := i.H_eq
  obtain ⟨B, c, P, d, valid, fits, misses, made, h⟩ := h U cU
  have ζ : 𝒮.ζ ≤ 𝒮.η := by linarith [𝒮.pow_le 0, 𝒮.ζ_pos]
  replace tiny := tiny (𝒮.ζ_pos.le.trans ζ) lη
  have exp {u : MainLog} (m : u ∈ legCube v w) : u ∈ G ∧ 1 ≤ u.1.exp ∧ 2 * (u.1.exp - 1) * Λ ≤ e ∧ 2 * (u.1.exp - 1) ≤ e := by
    replace m := legCube_subset mv m
    obtain ⟨g, l⟩ := @near u (by grw [dist_zero_right, norm_le_of_legBox m, abs_of_pos ‹0 < x›, abs_zero]; apply max_lt <;> linarith)
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)] at l
    have o := Real.one_le_exp (x := u.1) m.1.1
    exact ⟨g, o, by linarith, by nlinarith only [o, l, ‹1 ≤ Λ›]⟩
  let At (u) (𝒦 : Kit 𝓛.K 𝓛.Q.P) := u ∈ legCube v w ∧ good u ∧ 𝓛.Q.w.prob {z | decide (𝓛.Q.plane z ∉ V) ≠ 𝒦.side z} ≤ e₁ ∧
    (∃ 𝒦₀, 𝒮.Good u 𝒦₀ ∧ 𝒦.toData = 𝒦₀.toData.withError 𝒮.η) ∧ (𝒦.w = 𝓛.Q.w ∧ 𝒦.H = 𝒮.H ∧ 𝒦.η = 𝒮.η) ∧ (∀ {g}, g ≤ 9 → (O g).2 = u.1.exp * 𝒦.unit g) ∧
    𝒦.Late (B.amb u) ∧ B.gen = 2 ∧ (B.amb u).size ≤ 𝒮.H / 4 ∧ 𝒦.Twisted ν C₀ (B.amb u) (B.sites ∪ P) (c.at u)
  refine ⟨⟨⟨𝒮, At, (O 0).1, four ℓ r m n, (small 0).1, ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, fun l => by linarith [base l, i.κ_eq ‹_›],
    (·.2.2.2.1), ?_, ?_, ?_, fun {a c} l => ?_⟩, B, c, P, ν, ⟨eΘ, ‹_›, M₂.trans lC⟩, valid,
    { fits with scalar := { fits.scalar with costs := (fits.wide lC).4 } }, misses, made, fun k => ((i.size made (by simp)).1 k).mono (M₂.trans lC), ?_⟩,
    ⟨⟨rfl, rfl, fun g => ⟨i.base_eq g, i.κ_eq g⟩⟩, (i.size made (by simp)).2, ?_⟩, M₁, d, ?_, h.mono fun u h m g l => ?_⟩
  · rintro u 𝒦 ⟨-, -, -, -, ⟨a, b, c⟩, -⟩
    exact ⟨a, ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, by linarith⟩, (div_le_iff₀' (by positivity)).1 large, by grw [b, c, tiny 5 (by simp), Θ₂.2]⟩
  · rintro u 𝒦 g ⟨m, -, -, -, -, a, -⟩ l
    obtain ⟨-, b, -, c⟩ := exp m
    have := base l
    rw [i.κ_eq, a l] at *
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> nlinarith only [this, b, c, 𝒦.unit_pos g, ‹e ≤ 1›]
  · rintro u 𝒦 g ⟨m, -, -, -, -, a, -⟩ l
    rw [i.κ_eq, a l, ← mul_assoc]
    exact mul_le_of_le_one_left (𝒦.unit_pos g).le (by nlinarith only [(exp m).2, ‹0 < e›])
  · obtain ⟨-, _, x₁, _⟩ := exp (self_mem_legCube w₀.le)
    have p (i) : 0 ≤ a i := (l i).1.1.trans (l i).1.2
    have s (i) : stretch v i ∈ Set.Icc 1 v.1.exp := by cases i <;> simp only [stretch, cond] <;> grind
    choose d e₂ k using fun i => exists_split (e := e) ℓ₀ (by linarith) ‹_› i ⟨(s i).1, by linarith [(s i).2]⟩
      (by have := p i; grw [(s i).2, (l i).2, x₁]; linarith) (l i).1
    refine ⟨d, fun i => rod (ℓ ^ 2 / m) r n i (rodIndexOfDegree ℓ v i (c i) * m + 1), fun i => rod (ℓ ^ 2 / m) r n i (rodIndexOfDegree ℓ v i (d i) * m + 1), ?_,
      fun b => ⟨⟨(le_mul_of_one_le_left (p b) (s b).1).trans (k b).1, (k b).2⟩, i.oneDirectional_eq .., i.oneDirectional_eq ..⟩, ?_⟩
    · simp only [four, ← e₂, rod, Points.blocks, cond, add_mul, Multiset.replicate_add, show 4 * n = n + n + n + n by ring, one_mul]
      abel
    rintro u 𝒦 ⟨m, -, -, -, -, h, -⟩ g l
    replace m := (mem_legCube.1 m).1.2
    have ⟨_, _, _⟩ := And.intro (p true) (And.intro (p false) (𝒦.unit_pos g))
    grw [i.κ_eq, h l, m, ← mul_le_mul (k true).1 (k false).1 (by simp only [stretch, cond]; positivity) ((p true).trans (by simpa [stretch] using (k true).1))]
    simp [stretch, mul_assoc, mul_left_comm]
  · rintro u 𝒦 ⟨-, -, -, -, ⟨-, a, b⟩, -, c, d, f, g⟩
    exact ⟨c, d, f, C₀, by grw [a, b, tiny C₀ (by simp)], g⟩
  · obtain ⟨t, k, k', a, b, -, -, l, h⟩ := i.form made (by simp)
    have : k + k' ≤ ⌊𝒮.H ^ 2 / (ℓ ^ 2 / m)⌋₊ := Nat.le_floor ((le_div_iff₀ (by positivity)).2 (by rwa [Nat.cast_add]))
    exact ⟨2 ::ₘ t, Multiset.forall_mem_cons.2 ⟨by simp, fun k m => (a k m).step⟩, by simpa using Nat.succ_lt_succ b, _,
      Finset.mem_image_of_mem _ (a := (k, k')) (by simp only [Finset.mem_product, Finset.mem_Iic]; omega),
      by simpa [mul_assoc] using h⟩
  · rintro u 𝒦 ⟨-, a, b, -, ⟨-, -, c⟩, -⟩
    exact ⟨a, by simpa [c] using tiny 0, b⟩
  obtain ⟨W, 𝒦, mW, near, k, kit, -, a, b, s, t⟩ := h (by have := (mem_legCube.1 m).1; clear * - this; grind) (g (exp m).1)
  refine ⟨𝒦.withError ((𝒮.parametersEq k).2.2.2.trans_le ζ), m, l, ?_, ⟨𝒦, k, rfl⟩, ⟨kit.w, kit.H_eq, rfl⟩, fun {g} l => (mul_div_cancel₀ _ u.1.exp_ne_zero).symm.trans
    (congrArg _ (kit.unit l).symm), a, b, s, t.1, t.2, t.3⟩
  have := 𝓛.Q.law (measurable_one.indicator (mW.symmDiff mV.compl)) ((Bdd.const 1).indicator _)
  rw [integral_indicator_one (mW.symmDiff mV.compl)] at this
  refine le_trans (le_of_eq (.trans (congrArg 𝓛.Q.w (funext fun z => ?_)) this)) (by linarith)
  have : (𝒦.withError ((𝒮.parametersEq k).2.2.2.trans_le ζ)).side z ↔ _ := kit.side z
  simp only [Set.indicator_apply, Set.mem_symmDiff, Pi.one_apply]
  grind

end RankTwoForms.Lift.Fixed
