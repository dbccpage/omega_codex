import Gln.Reciprocity.FontaineMazur.Boxes.Mean.Graph
import Gln.Reciprocity.FontaineMazur.Boxes.Mean.Negligible
import Gln.Reciprocity.FontaineMazur.Boxes.RandomWalk.Main
import Gln.Reciprocity.FontaineMazur.Boxes.RandomWalk.Kernel
import Gln.Reciprocity.FontaineMazur.Boxes.Reading.HiddenSeedMultipleReading

noncomputable section

open Finset Real Filter NumberField CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Boxes.Mean

variable {Γ : Type} {β x K K' A : ℝ} {a : Γ → ℕ → ℂ} {c : ℝ → Γ → ℂ}

def IsSlope (β : ℝ) (a : Γ → ℕ → ℂ) (x K : ℝ) (c : ℝ → Γ → ℂ) : Prop :=
  ∃ κ, IsKernel K κ ∧ ∀ u g, c u g = meanSlope β κ (a g) x u

namespace IsSlope

theorem mono (h : IsSlope β a x K c) (le : K ≤ K') : IsSlope β a x K' c :=
  h.imp fun _ h => ⟨h.1.mono le, h.2⟩

theorem const_mul (h : IsSlope β a x K c) {m : ℂ} (le : ‖m‖ ≤ A) :
    IsSlope β a x (max A 1 * K) fun u g => m * c u g := by
  obtain ⟨κ, hκ, eq⟩ := h
  exact ⟨_, hκ.const_mul (le_max_of_le_left le) (le_max_right _ _), fun u g => by
    simp only [eq, meanSlope, smoothMean_const_mul, mul_smul_comm]⟩

theorem shift (h : IsSlope β a x K c) {y : ℝ} (le : |y| ≤ A) :
    IsSlope β a x (max (exp (|β| * A)) 1 * (K + A)) fun u => c (u + y) := by
  obtain ⟨κ, hκ, eq⟩ := h
  refine ⟨_, (hκ.comp_add le).const_mul (c := (exp (β * y) : ℝ)) (le_max_of_le_left ?_) (le_max_right _ _),
    fun u g => ?_⟩
  · grw [Complex.norm_real, norm_eq_abs, abs_exp, le_abs_self (β * y), abs_mul, le]
  · simp only [eq, meanSlope, smoothMean_const_mul, smoothMean_comp_add, mul_add, exp_add, mul_smul, add_assoc,
      Complex.real_smul]

theorem sum {n : ℕ} {K : Fin n → ℝ} {c : Fin n → ℝ → Γ → ℂ} (h : ∀ j, IsSlope β a x (K j) (c j)) :
    IsSlope β a x (∑ j, K j) fun u g => ∑ j, c j u g := by
  choose κ hκ eq using h
  exact ⟨_, .sum fun j _ => hκ j, fun u g => by
    simp only [eq, meanSlope, IsKernel.smoothMean_sum fun j _ => hκ j, smul_sum]⟩

theorem congr (h : IsSlope β a x K c) {g g' : Γ} (eq : a g = a g') (u) : c u g = c u g' := by
  obtain ⟨κ, -, h⟩ := h
  rw [h, h, eq]

theorem exists_bound (bounded : ∃ C, ∀ g p, ‖a g p‖ ≤ C) (β K : ℝ) : ∃ C > (0 : ℝ), ∀ {x c},
    IsSlope β a x K c → ∀ g {u v}, 0 ≤ u → u ≤ v → v ≤ 1 → ‖c v g‖ ≤ C ∧ ‖c v g - c u g‖ ≤ C * (v - u) := by
  obtain ⟨A, hA⟩ := bounded
  obtain ⟨C, pos, hC⟩ := exists_meanSlope_le β K A 1
  refine ⟨C, pos, ?_⟩
  rintro x c ⟨κ, hκ, eq⟩ g u v hu le hv
  have := hC hκ (hA g) x (u := v) (abs_le.2 ⟨by linarith, hv⟩)
  rw [eq, eq, ← abs_of_nonneg (sub_nonneg.2 le)]
  exact ⟨this.1, this.2 (abs_le.2 ⟨by linarith, by linarith⟩)⟩

end IsSlope

variable [Group Γ] {B : Base} {W : FrobeniusSetting Γ} {L : AdicRep Γ B} {R : L.Reader} {ι : InfinitePlace B.E}

variable (W L) in
structure Run where
  S : ℕ → W.Stage
  x : ℕ → ℝ
  level : ∀ t, (S t).level ≤ L.kernel t
  large : ∀ t : ℕ, (t : ℝ) * t ≤ x t

namespace Run

variable (r : Run W L)

theorem coarse (t) : (r.S t).level ≤ L.coarse := (r.level t).trans (L.kernel_le_coarse t)

theorem exp_pow_le (D : ℝ) (C : ℕ) : ∀ᶠ t : ℕ in atTop, exp (D * t) ^ C ≤ exp (r.x t) := by
  filter_upwards [eventually_le_mul (C * D) one_pos] with t le
  grw [← exp_nat_mul, ← r.large, ← mul_assoc, le, one_mul]

theorem pow_le (C : ℕ) : ∀ᶠ t : ℕ in atTop, (2 * t) ^ C ≤ exp (r.x t) := by
  filter_upwards [r.exp_pow_le 2 C] with t le
  exact le_trans (by gcongr; linarith [add_one_le_exp (2 * t)]) le

theorem weight (R : L.Reader) : ∀ᶠ t : ℕ in atTop,
    |(r.S t).integral (window 1 (exp (r.x t))) (fun _ v => R.weight ((r.S t).frob v)) * t - R.total * t| ≤ 1 := by
  obtain ⟨C, hC⟩ := R.abs_integral_weight_sub_le W
  filter_upwards [r.pow_le C, eventually_le_mul 2 two_pos] with t le two
  have := hC _ (r.coarse t) two le zero_le_one 1
  simp only [inv_one, one_mul] at this
  grw [← sub_mul, abs_mul, this, Nat.abs_cast, inv_mul_le_iff₀ (by linarith)]
  linarith

variable (R ι β a) in
def Walks (D : ℕ → Type) [∀ t, Finite (D t)] [∀ t, Nonempty (D t)] : Prop :=
  ∃ C, ∀ (t : ℕ) (c : ℝ → Γ → D t → ℂ), (∀ z, IsSlope β a (r.x t) t (c · · z)) → ∀ b > 0, ∀ y ≥ r.x t,
    R.total ^ 2 * (t * B.unit) / L.rank - C * (t : ℝ) ^ (3 / 4 : ℝ) ≤
      ‖(r.S t).barycentre (data R t (r.S t) (fun u g z => along ι (c u g z)) y) 1 b (exp y)‖ ^ 2

end Run

theorem exists_run (ha : R.IsRealVector W ι β a) (integral : R.IsIntegral W)
    (stages : ∀ N, ∃ S : W.Stage, S.level ≤ L.kernel N ∧ S.HasVariation) (n : ℕ) {p : ℕ → ℝ → Prop}
    (hp : ∀ t, ∃ᶠ x in atTop, p t x) : ∃ r : Run W L, (∀ t, p t (r.x t)) ∧ r.Walks β a R ι B.Digits ∧
      r.Walks β a R ι fun t => Fin n → B.Digits t := by
  obtain ⟨C, -, walk⟩ := integral.exists_le_norm_sloped
  choose x hx large one many using fun t => ((hp t).and_eventually ((eventually_ge_atTop ((t : ℝ) * t)).and
    ((walk ha t (B.Digits t) t).and (walk ha t (Fin n → B.Digits t) t)))).exists
  choose N hN one many using fun t => ((eventually_ge_atTop t).and ((one t).and (many t))).exists
  choose S level variation using fun t => stages (N t)
  refine ⟨⟨S, x, fun t => (level t).trans (L.kernel_anti (hN t)), large⟩, hx,
    ⟨C, fun t c hc b hb y hy => ?_⟩, ⟨C, fun t c hc b hb y hy => ?_⟩⟩
  all_goals
    choose κ hκ eq using hc
    dsimp only at eq
    simp only [← centre_eq, eq]
  · exact one t _ (level t) (variation t) κ hκ hb (exp_le_exp.2 hy) 1
  · exact many t _ (level t) (variation t) κ hκ hb (exp_le_exp.2 hy) 1

theorem log_sub_mem {p : ℕ} {w : ℝ} (h : p ∈ window w (exp x)) : 0 ≤ log p - x ∧ log p - x ≤ w := by
  obtain ⟨-, lo, hi⟩ := mem_window.1 h
  have pos := (exp_pos x).trans_le lo
  rw [← exp_add, ← log_lt_iff_lt_exp pos] at hi
  exact ⟨sub_nonneg.2 ((le_log_iff_exp_le pos).2 lo), by linarith⟩

theorem exists_deficit (ha : R.IsRealVector W ι β a) (K : ℝ) {g : Γ} (marked : R.weight g ≠ 0) {m : ℝ}
    (hm : 0 < m) : ∃ θ > 0, ∀ r : Run W L, ∀ᶠ t : ℕ in atTop, ∀ c, IsSlope β a (r.x t) K c → m ≤ ‖c 0 g‖ →
      ((r.S t).integral (window 1 (exp (r.x t))) fun p v =>
        ⟪(r.S t).sum ((r.S t).whole _) 0, data R t (r.S t) (line ι t c) (r.x t) p v⟫) ≤
        (R.total * B.unit - θ) * t := by
  classical
  obtain ⟨C, hC, bound⟩ := IsSlope.exists_bound ha.bounded β K
  obtain ⟨w, hw, w_le, w_small⟩ : ∃ w > 0, w ≤ 1 ∧ C * w ≤ m / 2 :=
    ⟨min 1 (m / 2 / C), by positivity, min_le_left _ _, (le_div_iff₀' hC).1 (min_le_right _ _)⟩
  have index := Nat.pos_of_ne_zero L.finiteIndex.index_ne_zero
  have share : 0 < w / L.coarse.index / 2 := by positivity
  have hθ : 0 < R.weight g * (w / L.coarse.index / 2) / 4 := by positivity
  refine ⟨_, hθ, fun r => ?_⟩
  filter_upwards [B.eventually_inner_reading_sub_smul_seed_le (K := max C (m / 2)⁻¹) (by positivity), r.weight R,
    r.pow_le (W.chebotarev L.coarse), eventually_le_mul 2 two_pos, eventually_le_mul B.unit hθ,
    eventually_le_mul (w / L.coarse.index / 2)⁻¹ two_pos] with t hidden total far two last many c hc large
  have classes := neg_le_of_abs_le (((r.S t).equidistributed L.coarse (r.coarse t) g two far hw.le).trans
    (inv_le_of_inv_le₀ share many))
  generalize r.S t = S, r.x t = x at *
  set f : ∀ p, S.Place p → ℝ := fun p v =>
    R.weight (S.frob v) * (t * B.unit) - ⟪S.sum (S.whole _) 0, data R t S (line ι t c) x p v⟫
  have nonneg (p v) : 0 ≤ f p v := by
    have fills := R.fills_displaced (le_refl t) (S.frob v) (line ι t c (log p - x) (S.frob v))
    simp only [f, data, AdicRep.Reader.displaced, EuclideanCone.inner_smul_right, sub_nonneg, ← S.info_fst]
    grw [S.inner_info_reading_le_mass fills, S.mass_reading_le fills]
  have more : S.integral (window w (exp x)) f ≤ S.integral (window 1 (exp x)) f :=
    sum_le_sum_of_subset_of_nonneg (fun p hp => mem_window.2 ⟨(mem_window.1 hp).1, (mem_window.1 hp).2.1,
      (mem_window.1 hp).2.2.trans_le (by gcongr)⟩)
      fun p _ _ => mul_nonneg (by positivity) (expect_nonneg fun v _ => nonneg p v)
  have main : (R.weight g * (t / 2) * S.integral (window w (exp x)) fun _ v =>
      if g⁻¹ * S.frob v ∈ L.coarse then 1 else 0) ≤ S.integral (window w (exp x)) f := by
    rw [← S.integral_const_mul]
    refine S.integral_mono fun p hp v => ?_
    split_ifs with mem
    swap
    · simpa using nonneg p v
    have hw := R.weight_mul _ (L.normal.mem_comm mem) g
    have eq := hc.congr (ha.coarse_mul _ (L.normal.mem_comm mem) g) (log p - x)
    rw [inv_mul_cancel_right] at hw eq
    obtain ⟨lo, hi⟩ := log_sub_mem hp
    obtain ⟨up, near⟩ := bound hc g le_rfl lo (hi.trans w_le)
    have := hidden S.toPoints (c := Pi.single ι (c (log p - x) g)) (R.surjective (S.frob v)) le_rfl
      ((inv_le_of_inv_le₀ (half_pos hm) (le_max_right _ _)).trans (by
        rw [Pi.norm_single]
        nlinarith [norm_le_insert (c (log p - x) g) (c 0 g)]))
      (le_max_of_le_left (by rwa [Pi.norm_single]))
    simp only [mul_comm _ (B.seed _), ← Pi.single_mul_right, ← along_apply] at this
    simp only [f, data, AdicRep.Reader.displaced, EuclideanCone.inner_smul_right, line, hw, eq]
    linarith [mul_le_mul_of_nonneg_left this (R.weight g).coe_nonneg]
  replace main := main.trans more
  simp only [f, S.integral_sub, S.integral_mul_const] at main
  linarith [mul_le_mul_of_nonneg_left classes (by positivity : (0 : ℝ) ≤ R.weight g * (t / 2)),
    mul_le_mul_of_nonneg_left (le_of_abs_le total) B.unit_pos.le]

theorem norm_whole_reg (P : Points) (t : ℕ) : ‖P.whole (L.Reg t)‖ = √(L.rank * B.unit) * √t := by
  rw [← sqrt_mul' _ t.cast_nonneg, ← L.log_card_reg, ← P.norm_whole_sq, sqrt_sq (EuclideanCone.norm_nonneg _)]

end FontaineMazurTheory.Boxes.Mean
