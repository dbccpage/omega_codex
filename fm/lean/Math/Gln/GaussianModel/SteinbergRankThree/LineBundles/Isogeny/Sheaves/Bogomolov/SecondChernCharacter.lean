import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Bogomolov.DegreeLowerBounds
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf.Bogomolov
open GaussianFoundations Lin.Sub Filter Matrix Topology MeasureTheory
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] [Complete K] {ν ι α : Type} [Fintype ν] [Fintype ι] [Fintype α] {τ : Bool → ℍ} {f : Bool} {t w : ν → ℤ}
  {Z : Cls ν} {D : ℕ} {V : ι → Twist τ ν} {m n : ℤ} {U : Subsheaf K ν ι} {T a b δ δ' : ℝ} {F : α → Subsheaf K ν ι} {P : ℝ → Subsheaf K ν ι}

private theorem bisect {Q : ℝ → ℝ → Prop} {μ : ℝ → ℝ} (h : ∀ a b δ δ', a ≤ b → Q a δ → δ' < δ - (b - a) * (μ a - μ b) → Q b δ')
    (l : a ≤ b) (q : Q a δ) (d : δ' < δ) : Q b δ' := by
  have (k : ℕ) : ∀ a b δ δ', a ≤ b → Q a δ → δ' < δ - (1 / 2) ^ k * ((b - a) * (μ a - μ b)) → Q b δ' := by
    induction k with
    | zero => simpa using h
    | succ k i =>
      intro a b δ δ' l q d
      obtain ⟨c, x, y⟩ : ∃ c, δ' + (1 / 2) ^ k * ((b - a) / 2 * (μ ((a + b) / 2) - μ b)) < c ∧ c < δ - (1 / 2) ^ k * ((b - a) / 2 * (μ a - μ ((a + b) / 2))) :=
        exists_between (by linear_combination d)
      exact i ((a + b) / 2) b c δ' (by linarith) (i a _ δ c (by linarith) q (by linarith)) (by linarith)
  have t := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_const ((b - a) * (μ a - μ b))).const_sub δ
  exact (t.eventually_const_lt (by simpa using d)).exists.elim fun k => this k a b δ δ' l q

theorem count_mono : Monotone (count (K := K) f t V n) := fun A B l => by
  obtain ⟨x, a, b, c⟩ := ((dim_eq_count f t V n A).and ((dim_eq_count f t V n B).and (sections_inf V A B))).exists
  exact a ▸ b ▸ isSpace_sections.dim_mono isSpace_sections (by simpa [l] using c f t n 0)

section
variable (h : IsWeightedMaximiser V Z T F P)
include h

private theorem integrable_count : IntervalIntegrable (fun u => count f t V m (P u) - m * rk (P u)) volume a b :=
  (count_mono.comp_antitone h.anti).intervalIntegrable.sub ((rk_strictMono.monotone.comp_antitone h.anti).intervalIntegrable.const_mul _)

private theorem measurable_count : Measurable fun u => count f t V m (P u) - m * rk (P u) :=
  (count_mono.comp_antitone h.anti).measurable.sub ((rk_strictMono.monotone.comp_antitone h.anti).measurable.const_mul _)

variable (f t a b)

private theorem exists_bound : ∃ g, IntervalIntegrable g volume a b ∧ ∀ᶠ m in atTop, ∀ u, ‖count f t V m (P u) - m * rk (P u)‖ ≤ g u := by
  obtain ⟨c, p, z⟩ := exists_pos_sub h.pos f (real t)
  obtain ⟨B, l⟩ := Finite.exists_le fun i => (V i).cls.deg (Z - c • .line f (real t))
  have r : IntervalIntegrable (rk <| P ·) volume a b := (rk_strictMono.monotone.comp_antitone h.anti).intervalIntegrable
  refine ⟨_, (integrable_count (f := f) (t := t) (m := 0) h).abs.add
    (r.continuousOn_mul (g := fun u => (u - T * Fintype.card α - B) / c) (by fun_prop)).abs, (eventually_ge_atTop 2).mono fun m g u => ?_⟩
  obtain ⟨x, e, e', k⟩ := ((dim_eq_count f t V m (P u)).and ((dim_eq_count f t V 0 (P u)).and (dim_sections_le V (P u)))).exists
  specialize k f t 0 m 0 0 g
  have : (u - T * Fintype.card α - B) / c * rk (P u) ≤ degree V (P u) f t := by
    have up := (h.algebraic u).deg_le (fun f => (z f).posSemidef) l
    rw [deg_swap, ← against_apply, map_sub, map_smul] at up
    simp only [against_apply, deg_swap _ (cls _ _), smul_eq_mul] at up
    have low := h.best u ⊥ algebraic_bot
    have s := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := .univ) fun a _ => rk_mono (inf_le_left (a := P u) (b := F a))) h.nonneg
    simp [weighted, show Cls.deg 0 Z = 0 from map_zero (against Z)] at low s
    rw [(h.algebraic u).degree_eq, div_mul_eq_mul_div, div_le_iff₀ p]; linarith
  have := this.trans (le_count (n := m) (h.algebraic u))
  refine (abs_le_max_abs_abs this (show _ ≤ count f t V 0 (P u) - (0 : ℤ) * rk (P u) by linarith)).trans (by simp [-abs_mul])

theorem integrable_degree : IntervalIntegrable (fun u => degree V (P u) f t) volume a b := by
  obtain ⟨g, i, l⟩ := exists_bound f t a b h
  exact i.mono_fun' (aestronglyMeasurable_of_tendsto_ae atTop (fun _ => (measurable_count h).aestronglyMeasurable)
    (.of_forall fun u => tendsto_count (h.algebraic u))) (.of_forall fun u => le_of_tendsto (tendsto_count (h.algebraic u)).norm (l.mono fun _ l => l u))

private theorem tendsto_integral : Tendsto (fun m => ∫ u in a..b, (count f t V m (P u) - m * rk (P u))) atTop (𝓝 (∫ u in a..b, degree V (P u) f t)) := by
  obtain ⟨g, i, l⟩ := exists_bound f t a b h
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence g (.of_forall fun _ => (measurable_count h).aestronglyMeasurable)
    (l.mono fun _ l => .of_forall fun u _ => l u) i (.of_forall fun u _ => tendsto_count (h.algebraic u))

variable {f t a b}

private theorem window {Φ : Frame f t D V n w} (r : Φ.Reaches Z (P a) δ) (p : 0 ≤ m) (g : m + 2 ≤ n) (l : a ≤ b)
    (d : δ' + (Φ.weight T b F (Φ.all (P b)) - n * weighted V Z T F b (P b)) + ∫ u in a..b, (count f t V m (P u) - m * rk (P u)) <
      δ + (Φ.weight T a F (Φ.all (P a)) - n * weighted V Z T F a (P a))) : Φ.Reaches Z (P b) δ' := by
  let ψ v := Φ.weight T v F (Φ.all (P v)) - n * weighted V Z T F v (P v) + ∫ u in a..v, (count f t V m (P u) - m * rk (P u))
  refine (bisect (Q := fun v δ => Φ.Reaches Z (P v) (δ - ψ v)) (μ := fun v => count f t V m (P v) + n * rk (P v)) (δ := δ + ψ a) (δ' := δ' + ψ b)
    (fun v v' δ δ' l r d => r.step h (h.anti l) ?_) l (by simpa) (by simp only [ψ, intervalIntegral.integral_same]; linarith)).mono (by simp)
  have i := intervalIntegral.integral_mono_on l (intervalIntegrable_const (c := count f t V m (P v') - m * rk (P v))) (integrable_count h) fun u k =>
    sub_le_sub (count_mono (h.anti k.2)) (by gcongr; exact h.anti k.1 : (m : ℝ) * _ ≤ _)
  have k := mul_le_mul_of_nonneg_left (h.best v _ (h.algebraic v')) (show (0 : ℝ) ≤ n from mod_cast by omega)
  rw [show weighted V Z T F v (P v') = weighted V Z T F v' (P v') + (v' - v) * rk (P v') by unfold weighted; ring] at k
  rw [intervalIntegral.integral_const, smul_eq_mul, ← intervalIntegral.integral_interval_sub_left (a := a) (integrable_count h) (integrable_count h)] at i
  simp only [ψ, Frame.weight]
  linarith [mul_le_mul_of_nonneg_left (Φ.rk_all_le (P v) g) (sub_nonneg.2 l)]

end

variable (f t w Z V U δ) in
def ChernGe : Prop := ∀ δ' < δ, ∀ᶠ n : ℤ in atTop, ∀ᶠ k : ℕ in atTop, ∀ Φ : Frame f t k.factorial V n w,
  Φ.Reaches Z U (n * against Z (cls V U) + δ' - tilt V Z f (real t) (real w) U)

private theorem frames (V : ι → Twist τ ν) (f w) (even : ∀ j, Even (t j)) : ∀ᶠ n : ℤ in atTop, ∀ᶠ k : ℕ in atTop, Nonempty (Frame f t k.factorial V n w) :=
  (eventually_all.2 fun i => eventually_gt_atTop (-(V i).deg f t)).mono fun _ h => exists_frame w even fun i => by linarith [h i]

namespace ChernGe

theorem top (z : Z.Nonneg) : ChernGe f t w Z V (⊤ : Subsheaf K ν ι) (chern V Z f (real t)) := fun δ l => .of_forall fun n => .of_forall fun k Φ Y => by
  refine ⟨Y ×ˢ {⊤}, fun _ => by aesop, by simp, ?_⟩
  rw [show Φ.cut (Y ×ˢ {(⊤ : Subsheaf K ν ι)}) = ⊤ by simp [Frame.cut, Frame.cond, Frame.up, preimage_top (Φ.entire _)], cls_top (V := Φ.W), map_sum, Φ.deg]
  grw [l]; refine le_of_eq (congrArg _ ?_)
  have e (i) : ((V i).deg f t : ℝ) = (V i).cls.deg (.line f (real t)) := by simp [deg_line, Twist.deg, Twist.cls, dotProduct, mulVec]
  simp only [tilt, chern, cls_top, map_sum, Finset.sum_apply, sum_mulVec, mulVec_sum, dotProduct_sum, e, mulVec_add, dotProduct_add, add_dotProduct,
    swap (symm z f) (_ *ᵥ _) (real w), add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [mul_comm]; ring

theorem bot (h : ChernGe f t w Z V (⊥ : Subsheaf K ν ι) δ) (z : Z.Pos) (even : ∀ j, Even (t j)) : δ ≤ 0 := not_lt.1 fun p => by
  obtain ⟨n, r, e, s⟩ := ((h _ (half_lt_self p)).and ((frames V f w even).and (eventually_ge_atTop 0))).exists
  obtain ⟨k, r, ⟨Φ⟩⟩ := (r.and e).exists
  have e : Φ.all (⊥ : Subsheaf K ν ι) = ⊥ := by
    obtain ⟨x, a, b⟩ := ((Φ.dim_eq (K := K) ⊥).and (Φ.generic_base (generic_ray (at_bot (K := K) (ι := ι))))).exists
    rw [← rk_eq_zero, ← a, sections, lineSections.congr (b f t), lineSections.bot, dim_bot]
  have q : 0 < (k.factorial : ℝ) ^ 2 * (δ / 4) := by positivity
  obtain ⟨Y, y⟩ := Φ.exists_near (e ▸ (algebraic_bot (K := K) (V := Φ.W)).semicontinuous z q)
  obtain ⟨X, a, m, d⟩ := r Φ Y
  have := y X a m (Φ.algebraic_cut fun p m => (a p m).1)
  simp [tilt, e, show Cls.deg 0 Z = 0 from map_zero (against Z)] at d this
  linarith

theorem twist (h : ChernGe f t w Z V U δ) (u : Algebraic V U) (z : Z.Pos) (even : ∀ j, Even (t j)) (w') : ChernGe f t w' Z V U δ := by
  obtain ⟨v, rfl⟩ := (⟨w - w', by simp⟩ : ∃ v, w = w' + v)
  obtain rfl | nz := eq_or_ne v 0
  · simpa using h
  intro δ' l
  obtain ⟨c, l, l'⟩ := exists_between l
  filter_upwards [eventually_reaches (t := t) f w' u z nz (sub_pos.2 l),
    (tendsto_atTop_add_const_right _ 1 tendsto_id).eventually ((h c l').and (frames V f (w' + v) even))] with n k r
  filter_upwards [r.1, r.2] with _ r ⟨Ψ⟩ Φ
  exact k Φ Ψ ((r Ψ).mono (by simp only [id]; push_cast; linarith))

theorem window (c : ChernGe f t w Z V (P a) δ) (h : IsWeightedMaximiser V Z T F P) (l : a ≤ b)
    (d : δ' - tilt V Z f (real t) (real w) (P b) + (T * ∑ j, degree V (P b ⊓ F j) f t - b * degree V (P b) f t) + ∫ u in a..b, degree V (P u) f t ≤
      δ - tilt V Z f (real t) (real w) (P a) + (T * ∑ j, degree V (P a ⊓ F j) f t - a * degree V (P a) f t)) : ChernGe f t w Z V (P b) δ' := fun γ g => by
  obtain ⟨ε, p, e⟩ : ∃ ε > 0, δ' = γ + 4 * ε := ⟨(δ' - γ) / 4, by linarith, by ring⟩
  obtain ⟨m, m₀, i⟩ := ((eventually_ge_atTop 0).and ((tendsto_integral f t a b h).eventually_lt_const (lt_add_of_pos_right _ p))).exists
  let 𝓕 : Filter (Σ n D, Frame f t D V n w) := .comap Sigma.fst atTop
  have r {U : Subsheaf K ν ι} (u : Algebraic V U) : Tendsto (fun s => rk (s.2.2.all U) - s.1 * rk U) 𝓕 (𝓝 (degree V U f t)) :=
    tendsto_order.2 ⟨fun _ _ => .of_forall fun s => by linarith [s.2.2.le_rk_all u],
      fun _ l => ((eventually_rk_all f t u (sub_pos.2 l)).comap _).mono fun s k => by linarith [k s.2.2]⟩
  have k (u) := ((tendsto_finsetSum .univ fun j _ => r ((h.algebraic u).inf (h.algebraic_weight j))).const_mul T).sub ((r (h.algebraic u)).const_mul u)
  filter_upwards [c _ (sub_lt_self _ p), eventually_ge_atTop (m + 2),
    eventually_comap.1 (((k a).eventually_const_lt (sub_lt_self _ p)).and ((k b).eventually_lt_const (lt_add_of_pos_right _ p)))] with n c g k
  refine c.mono fun _ c Φ => Bogomolov.window h (c Φ) m₀ g l ?_
  obtain ⟨x, y⟩ := k ⟨n, _, Φ⟩ rfl
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Frame.all_inf, Frame.weight, weighted, against_apply] at x y ⊢
  linarith

end ChernGe
