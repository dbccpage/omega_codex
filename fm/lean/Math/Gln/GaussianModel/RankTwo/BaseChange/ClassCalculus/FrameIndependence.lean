import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.PetridisFlag
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.StableHulls
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.StableAbsorption

noncomputable section
namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois RankTwoForms.Change Filter Topology

private theorem le_of_flags {H h : ℝ → ℝ} {v Λ : ℝ} (p : 0 < Λ) (c : ContinuousAt (H - h) Λ) (le : ∀ Λ > 0, h Λ ≤ H Λ) (v0 : 0 < v) (full : ∀ Λ > 0, Λ ≤ v → Λ ≤ h Λ)
    (tight : ∀ ε > 0, ∃ᶠ L in atTop, h L ≤ ε * L) (flags : ∀ ε > 0, ∃ φ : ℝ → ℝ, ∀ θ > 0, φ θ ∈ Set.Icc 0 (1 + ε) ∧ ∃ σ d, (∀ s > 0, φ s ≤ φ θ + (s - θ) * d) ∧
      H θ⁻¹ ≤ d + θ⁻¹ * σ ∧ ∀ μ > 0, μ ≤ θ⁻¹ → σ * (θ⁻¹ - μ) ≤ h θ⁻¹ - h μ + ε * θ⁻¹) : H Λ ≤ h Λ := by
  by_contra! lt
  obtain ⟨γ, g0, g⟩ := exists_between (sub_pos.2 lt)
  obtain ⟨r, r0, near⟩ := Metric.eventually_nhds_iff.1 ((c.tendsto.comp (by simpa using tendsto_inv₀ (inv_ne_zero p.ne') :
    Tendsto (·⁻¹) (𝓝 Λ⁻¹) (𝓝 Λ))).eventually_const_le g)
  obtain ⟨L, small, L0, big, big'⟩ := ((tight (γ * r / 2) (by positivity)).and_eventually ((eventually_gt_atTop 0).and
    ((tendsto_inv_atTop_zero.eventually_le_const (inv_pos.2 p)).and (tendsto_inv_atTop_zero.eventually_le_const r0)))).exists
  obtain ⟨δ, d0, rfl⟩ : ∃ δ > 0, L = (2 * δ)⁻¹ := ⟨L⁻¹ / 2, by positivity, by field_simp⟩
  rw [inv_inv] at big big'
  obtain ⟨m, hm⟩ := exists_nat_gt (max v⁻¹ (Λ⁻¹ + r) / δ)
  rw [div_lt_iff₀ d0, max_lt_iff] at hm
  obtain ⟨ε, e0, e⟩ := exists_pos_mul_lt (show 0 < γ * r / 2 by positivity) (2 * m + 1)
  obtain ⟨φ, f⟩ := flags ε e0
  let F t := γ * max Λ⁻¹ (min t (Λ⁻¹ + r)) + t * h t⁻¹ - φ (t - δ)
  have step t (l : δ < t) : F (t + δ) ≤ F t + 2 * ε := by
    have t0 := d0.trans l
    obtain ⟨-, σ, d, a, b, c⟩ := f t t0
    replace a := a (t - δ) (sub_pos.2 l)
    replace c := mul_le_mul_of_nonneg_left (c (t + δ)⁻¹ (by positivity) (by gcongr; linarith)) (add_pos t0 d0).le
    rw [show (t + δ) * (σ * (t⁻¹ - (t + δ)⁻¹)) = δ * (t⁻¹ * σ) by field_simp; ring] at c
    have x : (t + δ) * t⁻¹ ≤ 2 := (div_le_iff₀ t0).2 (by linarith)
    have y : γ * (max Λ⁻¹ (min (t + δ) (Λ⁻¹ + r)) - max Λ⁻¹ (min t (Λ⁻¹ + r))) ≤ (H t⁻¹ - h t⁻¹) * δ := by
      generalize Λ⁻¹ = s at near
      by_cases n : dist t s < r
      · exact (mul_le_mul_of_nonneg_left (show _ ≤ δ by clear * - d0; grind) g0.le).trans (mul_le_mul_of_nonneg_right (near n) d0.le)
      · exact (mul_nonpos_of_nonneg_of_nonpos g0.le (by rw [Real.dist_eq] at n; clear * - d0 n big'; grind)).trans (mul_nonneg (sub_nonneg.2 (le _ (inv_pos.2 t0))) d0.le)
    simp only [F, add_sub_cancel_right]
    linarith [mul_le_mul_of_nonneg_left b d0.le, mul_le_mul_of_nonneg_left x e0.le]
  have sum (m : ℕ) : F ((m + 2) * δ) ≤ F (2 * δ) + 2 * m * ε := by
    induction m with
    | zero => simp
    | succ m ih =>
      have := step ((m + 2) * δ) (by nlinarith [m.cast_nonneg (α := ℝ)])
      rw [show ((m + 1 : ℕ) + 2) * δ = (m + 2) * δ + δ by push_cast; ring]; push_cast; linarith
  have a := full ((m + 2) * δ)⁻¹ (by positivity) (inv_le_of_inv_le₀ v0 (by linarith [hm.1]))
  rw [inv_le_iff_one_le_mul₀ (by positivity)] at a
  rw [le_mul_inv_iff₀ (by positivity)] at small
  have b := sum m
  simp only [F] at b
  rw [min_eq_right (by linarith [hm.2]), max_eq_right (by linarith), max_eq_left (min_le_of_left_le big)] at b
  linarith [(f (2 * δ - δ) (by linarith)).1.1, (f ((m + 2) * δ - δ) (by nlinarith [m.cast_nonneg (α := ℝ)])).1.2]

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {B P T X Y : ∀ n, Sys (Ω n)} {κ : I → ℝ} {a : Fin 2 → ℝ} {C Λ : ℝ}

variable (𝓕) in
def Fits (B P : ∀ n, Sys (Ω n)) (κ : I → ℝ) : Prop := ∀ ε > 0, ∀ᶠ m : ℕ in atTop, 𝓕.hullIn (P * B ^ m) κ (m ^ 2 / ε) ≤ (1 + ε) * m ^ 2

variable [∀ n, Complete (Ω n)]

theorem Fits.of_mul (f : 𝓕.Fits B (X * Y) κ) (b : 𝓕.Over B) (x : 𝓕.Over X) (y : 𝓕.Over Y) (p : ∀ n, 0 < κ n) : 𝓕.Fits B X κ := fun ε e =>
  (f ε e).mono fun m h => (hullIn_le_mul (x.mul (b.pow m)) y p (by positivity)).trans (by rwa [mul_right_comm])

theorem IsPad.hullIn_box_pow (t : 𝓕.IsPad T κ a) (b : 𝓕.Box B 1) (m : ℕ) : 𝓕.hullIn (T * B ^ m) κ (m ^ 2) = m ^ 2 :=
  (hullIn_le (t.box.even.over.mul (b.even.over.pow m)) t.unit_pos (by positivity)).antisymm <| by
    simpa [(Stable.box_pow b m).hull_eq, ← sq] using t.hull_le (b.even.over.pow m) (sq_nonneg (m : ℝ))

theorem IsPad.hull_mul_le_hullIn (t : 𝓕.IsPad T κ a) (b : 𝓕.Box B 1) (f : 𝓕.Fits B T κ) (x : 𝓕.Over X) (c : ∀ᶠ n in 𝓕.𝒰, (X n).size ≤ C * (X n).rank) (l : 0 ≤ Λ) :
    𝓕.hull (T * X) Λ ≤ 𝓕.hullIn (T * X) κ Λ := by
  have o := t.box.even.over
  have p := t.unit_pos
  have c0 := size_bound_nonneg x c
  obtain ⟨v, e, v0⟩ : ∃ v, ∏ i, a i = v ∧ 0 < v := ⟨_, rfl, Finset.prod_pos fun i _ => t.pos i⟩
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun η : ℝ => (1 + η) * (𝓕.hullIn (T * X) κ Λ + 2 * η ^ 4 * Λ) + 3 * η * v * C)
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with η ⟨e0, e1⟩
  have s0 : 0 < 1 - η ^ 2 := by nlinarith
  have L0 : 0 < (1 + η ^ 2) * v / η ^ 4 := by positivity
  obtain ⟨S, few⟩ := ((tendsto_hullIn_hull o L0.le).eventually_le_const (u := (1 + η ^ 2) * v) (by
    rw [t.box.hull_eq L0.le, e]; exact min_lt_of_left_lt (lt_mul_left v0 (by simpa using pow_pos e0 2)))).exists
  have unit : (fun n => κ n * (S.κ n / κ n)) = S.κ := funext fun n => mul_div_cancel₀ _ (p n).ne'
  obtain ⟨σ, d, ρ, h⟩ := exists_isFlags o S.over p (fun n => div_pos (S.κ_pos n) (p n)) L0
  rw [unit, mul_comm T] at h
  generalize 𝓕.hullIn (S.sys * T) S.κ _ = u at few h
  have hz : u / ((1 + η ^ 2) * v / η ^ 4) ≤ η ^ 4 := (div_le_iff₀ L0).2 (few.trans_eq (by field_simp))
  generalize u / _ = z at hz h
  have h₁ := h _ s0
  have h₂ := h (1 + η) (by positivity)
  have share : σ (1 - η ^ 2) * η ^ 2 ≤ z := by
    refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε : ℝ => z + (1 - η ^ 2) * ε) ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT s0] with ε ⟨e0, e1⟩
    obtain ⟨m, f, m0⟩ := ((f ε e0).and (eventually_gt_atTop 0)).exists
    have om := b.even.over.pow m
    have k := h₁.lower (μ := m ^ 2) (Λ := m ^ 2 / (1 - η ^ 2)) om p (by positivity) (le_div_self (by positivity) s0 (by simp [sq_nonneg]))
    have g := (hullIn_mono (Λ := m ^ 2 / (1 - η ^ 2)) (o.mul om) p (by positivity) (by gcongr)).trans f
    rw [unit, mul_comm (B ^ m), mul_add, mul_left_comm _ z, mul_div_cancel₀ _ s0.ne', S.isPad.hullIn_box_pow b, t.hullIn_box_pow b] at k
    exact le_of_mul_le_mul_right (a := (m : ℝ) ^ 2) (by linarith [mul_le_mul_of_nonneg_left g s0.le]) (by positivity)
  replace share : σ (1 - η ^ 2) ≤ η ^ 2 := le_of_mul_le_mul_right (by linarith) (pow_pos e0 2)
  have corank : (1 - η ^ 2) * v ≤ d (1 - η ^ 2) := by linarith [e ▸ t.full, h₁.hull v0.le, mul_le_mul_of_nonneg_left share v0.le]
  have rest : u - ρ (1 + η) ≤ 3 * η * v := by
    have k : (1 - η ^ 2) ^ 2 * v ≤ ρ (1 + η) + (1 - η ^ 2) * d (1 + η) := by
      linarith [h₁.min (s := 1 + η) (by positivity), h₁.nonneg, mul_le_mul_of_nonneg_left corank s0.le]
    have q : 0 < 1 + η := by positivity
    refine le_of_mul_le_mul_right ?_ (mul_pos e0 q)
    linarith [mul_le_mul_of_nonneg_left (add_le_add k few) q.le, mul_le_mul_of_nonneg_left h₂.total s0.le, show 0 ≤ (1 + η) * η ^ 4 * v by positivity]
  have k := h₂.upper x c l
  rw [unit, mul_comm _ S.sys] at k
  refine (S.isPad.hull_le (o.mul x) l).trans ((hullIn_mono (S.over.mul (o.mul x)) S.κ_pos l (by nlinarith)).trans (k.trans ?_))
  gcongr

theorem IsPad.hullIn_eq_hull (t : 𝓕.IsPad T κ a) (b : 𝓕.Box B 1) (f : 𝓕.Fits B (T * X) κ) (x : 𝓕.Over X) (c : ∀ᶠ n in 𝓕.𝒰, (X n).size ≤ C * (X n).rank) (l : 0 ≤ Λ) :
    𝓕.hullIn (T * X) κ Λ = 𝓕.hull (T * X) Λ := by
  have ot := t.box.even.over
  have ob := b.even.over
  have o := ot.mul x
  have p := t.unit_pos
  have le {Λ} := t.hull_mul_le_hullIn (Λ := Λ) b (f.of_mul ob ot x p) x c
  refine le_antisymm ?_ (le l)
  obtain rfl | l := l.eq_or_lt
  · simpa using hull_nonneg o le_rfl
  refine le_of_flags l (((continuousOn_hullIn o p).sub ((continuousOn_hullOver o).congr fun _ l => (hullOver_univ o l).symm)).continuousAt (Ici_mem_nhds l))
    (fun _ l => le l.le) (Finset.prod_pos (s := .univ) fun i _ => t.pos i) (fun Λ l h => ?_) (fun ε e => ?_) fun ε e => ?_
  · exact (le_min h le_rfl).trans (t.box.hull_eq l.le ▸ (covers_mul ot x).hull_le o ot l.le)
  all_goals obtain ⟨δ, d0, small⟩ := Degree.exists_small (fun δ => δ * (1 + δ)) (b := ε) (by simpa)
  · refine (((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).atTop_div_const d0).frequently ((f δ d0).frequently.mono fun m h => ?_)
    have z : 0 ≤ m ^ 2 / δ := by positivity
    exact (le z).trans ((hullIn_le_mul o (ob.pow m) p z).trans (h.trans ((mul_le_mul_of_nonneg_right small.le z).trans_eq' (by field_simp))))
  obtain ⟨m, few, m0⟩ := ((f δ d0).and (eventually_gt_atTop 0)).exists
  have u0 : (0 : ℝ) < m ^ 2 := by positivity
  obtain ⟨σ, d, ρ, h⟩ := exists_isFlags o (ob.pow m) p (fun _ => u0) (inv_pos.2 d0)
  rw [hullIn_unit (o.mul (ob.pow m)) p u0 (by positivity), inv_mul_eq_div, div_inv_eq_mul] at h
  rw [← div_le_iff₀ u0] at few
  generalize 𝓕.hullIn (T * X * B ^ m) κ _ / _ = u at few h
  refine ⟨fun θ => ρ θ + θ * d θ, fun θ z => ?_⟩
  have k := h θ z
  refine ⟨⟨add_nonneg k.nonneg (mul_nonneg z.le k.corank), by nlinarith [k.total]⟩, σ θ, d θ, fun s q => by linarith [(h s q).min z], k.hull (by positivity), fun μ q w => ?_⟩
  refine ge_of_tendsto' (((tendsto_hullIn_hull o (inv_pos.2 z).le).sub (tendsto_hullIn_hull o q.le)).add_const _) fun S => le_of_mul_le_mul_left ?_ z
  have := k.lower S.over S.κ_pos q.le w
  rw [mul_inv_cancel₀ z.ne', hullIn_unit (S.over.mul (ob.pow m)) S.κ_pos u0 zero_le_one, one_mul, S.isPad.hullIn_box_pow b, div_self u0.ne', mul_comm _ S.sys] at this
  exact (this.trans_eq' (by field_simp)).trans (by gcongr θ * (_ + ?_ * _); nlinarith)

variable (𝓕) in
structure Modest (X : ∀ n, Sys (Ω n)) : Prop where
  «over» : 𝓕.Over X
  size : ∃ C, ∀ᶠ n in 𝓕.𝒰, (X n).size ≤ C * (X n).rank
  tilt (i) : ∀ ε > 0, ∃ Λ > 0, 𝓕.tilt X i Λ < ε * Λ

theorem Modest.fits (x : 𝓕.Modest X) (t : 𝓕.IsPad T κ a) (b : 𝓕.Box B 1) (h : ∀ m : ℕ, 𝓕.Absorbed (T * (X * B ^ m)) κ) : 𝓕.Fits B (T * X) κ := fun ε e => by
  have r := t.box.even.rational
  have o := r.over.mul x.over
  have p := t.unit_pos
  suffices ∀ᶠ m : ℕ in atTop, ∀ᶠ n in 𝓕.𝒰, (T n * X n * B n ^ m).hull (𝓕.const n) (m ^ 2 / ε * κ n) ≤ (1 + ε) * m ^ 2 * κ n from
    this.mono fun m h => le_of_tendsto (tendsto_hullIn (o.mul (b.even.over.pow m)) p (by positivity)) (h.mono fun n => (div_le_iff₀ (p n)).2)
  refine eventually_of_slow ?_
  filter_upwards [slow_pos, slow_tendsto, b.slow, Stable.absorbed_diag h fun _ => p] with k z l v ab
  have few := Absorbed.hullIn_le_one (X := T * X) (by simpa only [← mul_assoc] using! ab) p z
    (by simpa using (r.over.even_of_tilt z l r.exists_tilt_lt).mul (x.over.even_of_tilt z l x.tilt)) v (inv_pos.2 e).le
  refine (Stable.eventually_hull_le (o.mul v.even.over) (fun n => by have := p n; have := z n; positivity) (inv_pos.2 e).le (few.trans_lt (lt_add_of_pos_right _ e))).mono fun n h => ?_
  rw [show k n ^ 2 / ε * κ n = ε⁻¹ * (κ n * k n ^ 2) by ring]
  exact h.trans_eq (by ring)

theorem exists_fits {α : Type} [Countable α] {X : α → ∀ n, Sys (Ω n)} (x : ∀ j, 𝓕.Modest (X j)) (b : 𝓕.Box B 1) (p : ∀ i, 0 < a i) :
    ∃ T κ, 𝓕.IsPad T κ a ∧ 𝓕.Swallows T κ ∧ ∀ j, 𝓕.Fits B (T * X j) κ := by
  obtain ⟨Z, z, s⟩ := exists_swallows (Over.one (𝓕 := 𝓕))
  obtain ⟨T, rfl, h⟩ := exists_pad (𝓕 := 𝓕) (X := fun j : Option (α × ℕ) => j.elim (1 * Z) fun j => X j.1 * B ^ j.2)
    (Option.rec (Over.one.mul z) fun j => (x j.1).over.mul (b.even.over.pow _)) p
  exact ⟨_, _, T.isPad, by simpa using s T.isPad (h none), fun j => (x j).fits T.isPad b fun m => h (some (j, m))⟩

theorem Modest.hullAt_eq (x : 𝓕.Modest X) (v : 𝓕.Box T a) (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) : 𝓕.hullAt X a Λ = 𝓕.hull (T * X) Λ := by
  obtain ⟨B, b⟩ := 𝓕.exists_box (a := 1) (by simp)
  obtain ⟨C, c⟩ := x.size
  obtain ⟨S, κ, s, h⟩ := exists_isPad (fun m : ℕ => x.over.mul (b.even.over.pow m)) p
  rw [v.hull_mul_congr s.box x.over c l, ← s.hullIn_eq_hull b (x.fits s b fun m => (h m).1) x.over c l]
  simpa using ((h 0).2 Λ l).symm

theorem Fits.hullAt_le (f : 𝓕.Fits B (T * X) κ) (t : 𝓕.IsPad T κ a) (b : 𝓕.Box B 1) (x : 𝓕.Over X) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, 𝓕.hullAt (X * B ^ m) a (m ^ 2 / ε) ≤ (1 + ε) * m ^ 2 := by
  have o m := x.mul (b.even.over.pow m)
  obtain ⟨δ, d, h⟩ := 𝓕.hullAt_le_hull_mul (ε := ε ^ 2 / 3) (by positivity)
  obtain ⟨j, l⟩ := (eventually_all.2 fun i => (tendsto_natCast_atTop_atTop.const_mul_atTop d).eventually_ge_atTop (a i)).exists
  filter_upwards [(tendsto_add_atTop_nat j).eventually (f (ε / 3) (by positivity)), eventually_gt_atTop 0,
    ((((tendsto_const_div_atTop_nhds_zero_nat (j : ℝ)).const_add 1).pow 2).const_mul (1 + ε / 3)).eventually_le_const (u := 1 + 2 * ε / 3) (by linarith)] with m f z k
  have u := h (Λ := m ^ 2 / ε) (o m) (Stable.box_pow b j) (fun i => ⟨t.pos i, by simpa using l i⟩) (by positivity)
  rw [mul_assoc, ← pow_add] at u
  rw [mul_assoc] at f
  have v := (t.hull_le (Λ := m ^ 2 / ε) (o _) (by positivity)).trans ((hullIn_mono (t.box.even.over.mul (o _)) t.unit_pos (by positivity) (by gcongr <;> linarith)).trans f)
  refine (u.trans (add_le_add v le_rfl)).trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (show (1 + ε / 3) * (1 + j / m) ^ 2 + ε / 3 ≤ _ by linarith) (sq_nonneg _)))
  push_cast; field_simp

theorem Fits.hullIn_eq_hullAt (f : 𝓕.Fits B (T * X) κ) (t : 𝓕.IsPad T κ a) (b : 𝓕.Box B 1) (x : 𝓕.Over X) (c : ∀ᶠ n in 𝓕.𝒰, (X n).size ≤ C * (X n).rank) (l : 0 ≤ Λ) :
    𝓕.hullIn (T * X) κ Λ = 𝓕.hullAt X a Λ := by
  obtain ⟨S, u, s, h⟩ := exists_isPad (fun m : ℕ => x.mul (b.even.over.pow m)) t.pos
  rw [t.hullIn_eq_hull b f x c l, t.box.hull_mul_congr s.box x c l,
    ← s.hullIn_eq_hull b (fun ε e => (f.hullAt_le t b x e).mono fun m k => by rwa [mul_assoc, (h m).2 _ (by positivity)]) x c l]
  simpa using (h 0).2 Λ l

theorem IsPad.hullIn_eq_hullAt (t : 𝓕.IsPad T κ a) (b : 𝓕.Box B 1) (f : 𝓕.Fits B (T * X) κ) (x : 𝓕.Modest X) (l : 0 ≤ Λ) : 𝓕.hullIn (T * X) κ Λ = 𝓕.hullAt X a Λ :=
  f.hullIn_eq_hullAt t b x.over x.size.choose_spec l

end Maass.Varieties
