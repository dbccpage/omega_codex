import Gln.GaussianModel.RankTwo.Descent.Frames.GenericSurface
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.FrameIndependence

namespace RankTwoForms.Descent.Image
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology

section
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {h : Fin 2 → Height k F} {B B' : Fin 2 → Sys Ω} {a a' : Fin 2 → ℝ} {t η : ℝ}

theorem isBox_mul (b : Height.IsBox h B a t η) (c : Height.IsBox h B' a' t η) (l : η ≤ 1) :
    Height.IsBox h (fun i => B i * B' i) (fun i => a i + a' i) (4 * t) (3 * η) :=
  ⟨fun i => (b.over i).mul (c.over i), fun i => (b.same i).mul (c.same i) (b.over i) (c.over i) l,
    fun n => by simpa using (b.other n).mul (c.other n) (b.over _) (c.over _) l⟩

theorem tilt_mul_le {h : Height k F} {X Y : Sys Ω} {c d Λ : ℝ} (x : X.Over k F) (y : Y.Over k F) (a : ∀ Λ ≥ 0, h.tilt X Λ ≤ c) (b : ∀ Λ ≥ 0, h.tilt Y Λ ≤ d)
    (l : 0 ≤ Λ) : h.tilt (X * Y) Λ ≤ c + d := by
  refine ge_of_tendsto (by simpa using (tendsto_id.const_div_atTop (c * d)).const_add (c + d) : Tendsto (fun L => c + d + c * d / L) atTop _) ?_
  filter_upwards [eventually_ge_atTop Λ] with L g
  have z := l.trans g
  have := h.tilt_nonneg Y z
  have := (h.tilt_nonneg X z).trans (a L z)
  refine (h.tilt_mono _ l g).trans ((h.tilt_mul_le x y z).trans ?_)
  gcongr <;> first | exact a L z | exact b L z

end

section
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] (𝓕 : Varieties Ω (Fin 2)) (B T : ∀ n, Sys (Ω n)) (κ : I → ℝ) (a : ℝ)

structure Grows : Prop where
  pos : 0 < a
  unit_pos (n) : 0 < κ n
  one : 𝓕.Box B 1
  box : 𝓕.Box T fun _ => a
  hull (m : ℕ) {Λ} : 0 ≤ Λ → 𝓕.hullIn (T * B ^ m) κ Λ = min ((a + m) ^ 2) Λ

variable {𝓕 B T κ a}

theorem eventually_sq_le (a : ℝ) {ε : ℝ} (e : 0 < ε) : ∀ᶠ m : ℕ in atTop, (a + m) ^ 2 ≤ (1 + ε) * m ^ 2 := by
  filter_upwards [(((tendsto_const_div_atTop_nhds_zero_nat a).add_const 1).pow 2).eventually_le_const (u := 1 + ε) (by simpa), eventually_gt_atTop 0] with m h p
  exact le_of_eq_of_le (by field) (mul_le_mul_of_nonneg_right h (sq_nonneg (m : ℝ)))

theorem Grows.fits (g : Grows 𝓕 B T κ a) : 𝓕.Fits B T κ := fun ε e =>
  (eventually_sq_le a e).mono fun m h => (g.hull m (by positivity)).trans_le (min_le_of_left_le h)

theorem Grows.isPad [∀ n, Complete (Ω n)] (g : Grows 𝓕 B T κ a) : 𝓕.IsPad T κ fun _ => a := by
  refine ⟨fun _ => g.pos, g.unit_pos, g.box, by simpa using g.hull 0 (sq_nonneg a), fun ε e => ?_⟩
  obtain ⟨m, h, p⟩ := ((eventually_sq_le a (half_pos e)).and (eventually_gt_atTop 0)).exists
  have b := Stable.box_pow g.one m
  have t {Λ : ℝ} (l : 0 ≤ Λ) := g.hull m l ▸ tendsto_hullIn (g.box.even.over.mul b.even.over) g.unit_pos l
  have lt : min ((a + m) ^ 2) (2 * m ^ 2) - min ((a + m) ^ 2) (m ^ 2) < ε * m ^ 2 := by
    rw [min_eq_right (b := (m : ℝ) ^ 2) (by gcongr; linarith [g.pos])]
    linarith [min_le_left ((a + m) ^ 2) (2 * m ^ 2), show 0 < ε * m ^ 2 by positivity]
  filter_upwards [b ε e, ((t (by positivity)).sub (t (by positivity))).eventually_le_const lt] with n ⟨V, v, q⟩ h
  refine ⟨V, fun _ => m, fun _ => by positivity, by simpa using v, ?_⟩
  rw [← sub_div, div_le_iff₀ (g.unit_pos n), sub_le_iff_le_add'] at h
  rw [q]
  simpa [mul_comm (κ n), mul_assoc] using h

end

variable {Ω : Lin} [Tensor Ω] [Complete Ω] (V : Variety Ω (Fin 2)) {X : Sys Ω} {x y γ Λ : ℝ}

theorem small {ε : ℝ} (e : 0 < ε) : ∀ᶠ n : ℕ in hyperfilter ℕ, 1 / (n + 1) ≤ ε :=
  Nat.hyperfilter_le_atTop (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const e)

theorem exists_le_hull (y0 : 0 < y) (g : 0 < γ) : ∃ η > 0, ∀ᶠ z in atTop, ∀ B, Height.IsBox V.height B (fun _ => z) η η →
    (1 - γ) * z ^ 2 ≤ V.hull (∏ i, B i) (fun _ => y) (z ^ 2) := by
  by_contra! h
  choose z big B b lt using fun n : ℕ => frequently_atTop.1 (h (1 / (n + 1)) (by positivity)) (n + 1)
  have z1 (n) : 1 ≤ z n := le_trans (by simp) (big n)
  have z0 (n) := one_pos.trans_le (z1 n)
  let 𝓖 := { V.family with unit := z, unit_pos := z0 }
  let Z (n) := ∏ i, B n i
  have le {ε} (e : 0 < ε) (n) : ε ≤ ε * z n := le_mul_of_one_le_right e.le (z1 n)
  have box : 𝓖.Box Z 1 := fun ε e => (small e).mono fun n l => ⟨B n, by simpa [𝓖] using! (b n).mono (l.trans (le e n)) l, rfl⟩
  suffices ∀ᶠ n in hyperfilter ℕ, ∀ᶠ p in V.pads (y * 1), (1 - γ) * z n ^ 2 ≤ (p.1 * Z n).hull V.const (z n ^ 2 * p.2) / p.2 by
    obtain ⟨n, h⟩ := this.exists
    have := V.pads_neBot y0
    exact (lt n).not_ge (ge_of_tendsto (V.tendsto_pads y (.prod fun i _ => (b n).over i) (sq_nonneg _)) (mul_one y ▸ h))
  refine V.family.eventually_pads (X := fun _ : Unit => Z) (fun _ => box.even.over) y0 fun T κ t ab _ => ?_
  have x := t.box.even
  have q (n) := mul_pos (t.unit_pos n) (pow_pos (z0 n) 2)
  have o := x.over.mul box.even.over
  have zero : 𝓖.Even T 0 := Over.even_of_tendsto (𝓕 := 𝓖) (d := fun n _ => y / z n) x.over
    (fun _ => ((tendsto_atTop_mono (fun n => by linarith [big n]) tendsto_natCast_atTop_atTop).const_div_atTop y).mono_left Nat.hyperfilter_le_atTop)
    fun i ε e => (x.even i ε e).mono fun n h => by simpa [𝓖, (z0 n).ne'] using h.mono ((mul_one ε).trans_le (le e n)) le_rfl
  have abs : 𝓖.Absorbed (T * Z) fun n => κ n * z n ^ 2 := fun ε e => (ab () ε e).mono fun n ⟨W, s, s0, w, h⟩ => by
    have := z0 n
    refine ⟨W, fun i => s i / z n, fun i => div_pos (s0 i) this, by simpa [𝓖, this.ne'] using w.mono ((mul_one ε).trans_le (le e n)) le_rfl, ?_⟩
    rwa [show κ n * z n ^ 2 * ∏ i, s i / z n = κ n * ∏ i, s i by simp; field]
  have lo := yomdin_at .univ (V := B) (t := fun n _ => z n) (b := fun _ => y) x.over t.unit_pos (by positivity) t.full (fun _ _ => y0) (fun i _ => x.tilt_le i)
    (fun n _ _ => z0 n) fun ε e => (small e).mono fun n l => by simpa using! (b n).mono l l
  have flat := abs.even q (zero.mul box.even) (Λ := 3) (by simp)
  have u := hullIn_unit (𝓕 := V.family) o q (c := (y ^ 2)⁻¹) (Λ := 3 * y ^ 2) (by positivity) (by positivity)
  replace lo : y ^ 2 ≤ V.family.hullIn (T * Z) (fun n => κ n * z n ^ 2 * (y ^ 2)⁻¹) (3 * y ^ 2) := by
    convert lo using 2 <;> first | rfl | (funext n; simp; field) | norm_num
  rw [u, mul_inv_cancel_right₀ (by positivity), div_inv_eq_mul, le_mul_iff_one_le_left (by positivity)] at lo
  filter_upwards [Stable.eventually_le_hull (𝓕 := V.family) o q zero_le_one ((sub_lt_self 1 g).trans_le (lo.trans_eq (flat.trans (by simp; rfl))))] with n h
  simpa [le_div_iff₀ (t.unit_pos n), mul_comm (κ n), mul_assoc] using! h

theorem tendsto_hull_mul (o : X.Over V.const V.field) (x0 : 0 < x) (y0 : 0 < y) (l : 0 ≤ Λ) :
    Tendsto (fun p => V.hull (p.1 * X) (fun _ => y) Λ) (V.pads x) (𝓝 (V.hull X (fun _ => x + y) Λ)) := by
  have := V.pads_neBot y0
  refine (closed_nhds_basis _).tendsto_right_iff.2 fun s ⟨m, c⟩ => ?_
  filter_upwards [V.pads_mul x0 y0 ((V.tendsto_pads _ o l).eventually_mem m), V.pads_over x] with p h v
  exact c.mem_of_tendsto (V.tendsto_pads y (v.1.mul o) l) (h.mono fun q h => by rwa [mul_left_comm, ← mul_assoc])

omit [Complete Ω] in
theorem hull_le_of_covers {Y : Sys Ω} (c : Sys.Covers V.const γ X Y) (o : X.Over V.const V.field) (o' : Y.Over V.const V.field) (y0 : 0 < y) (l : 0 ≤ Λ) :
    V.hull Y (fun _ => y) Λ ≤ V.hull X (fun _ => y) Λ + γ * Λ := by
  have := V.pads_neBot y0
  refine le_of_tendsto_of_tendsto (V.tendsto_pads y o' l) ((V.tendsto_pads y o l).add_const _) ((V.pads_over y).mono fun p ⟨v, k⟩ => ?_)
  dsimp only
  rw [mul_comm p.1, mul_comm p.1, div_add' _ _ _ k.ne', mul_assoc]
  exact div_le_div_of_nonneg_right (c _ v.top _ (by positivity)) k.le

theorem hull_mono (o : X.Over V.const V.field) (y0 : 0 < y) (le : y ≤ x) (l : 0 ≤ Λ) : V.hull X (fun _ => y) Λ ≤ V.hull X (fun _ => x) Λ := by
  obtain rfl | lt := le.eq_or_lt
  · rfl
  have := V.pads_neBot (sub_pos.2 lt)
  refine sub_add_cancel x y ▸ ge_of_tendsto (tendsto_hull_mul V o (sub_pos.2 lt) y0 l) ((V.pads_over _).mono fun p ⟨v, _⟩ => ?_)
  simpa [mul_comm] using hull_le_of_covers V (Sys.covers_mul V.rich o v) (o.mul v) o y0 l

omit [Complete Ω] in
theorem hull_mem (o : X.Over V.const V.field) (y0 : 0 < y) (l : 0 ≤ Λ) : V.hull X (fun _ => y) Λ ∈ Set.Icc 0 Λ :=
  have := V.pads_neBot y0
  isClosed_Icc.mem_of_tendsto (V.tendsto_pads y o l) ((V.pads_over y).mono fun _ ⟨v, k⟩ =>
    ⟨div_nonneg (Sys.hull_nonneg (by positivity)) k.le, (div_le_iff₀ k).2 ((v.mul o).hull_le (by positivity))⟩)

end RankTwoForms.Descent.Image
