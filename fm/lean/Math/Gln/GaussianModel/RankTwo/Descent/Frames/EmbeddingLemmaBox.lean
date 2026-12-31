import Gln.GaussianModel.RankTwo.Descent.Frames.EmbeddingLemmaFamily
import Gln.GaussianModel.RankTwo.Descent.Frames.AuxiliarySystemProducts

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Varieties

theorem exists_box_margin (P : ∀ (Ω : Lin) [Tensor Ω] [Complete Ω], Variety Ω (Fin 2) → ℝ → (Fin 2 → ℝ) → Sys Ω → Prop)
    (h : ∀ (Ω : ℕ → Lin) [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] (𝓕 : Varieties Ω (Fin 2)) X (a : Fin 2 → ℝ) (d : ℕ → Fin 2 → ℝ), 𝓕.Box X a → (∀ i, a i ≤ 1) →
      (∀ i, Tendsto (fun n => d n i / 𝓕.unit n) 𝓕.𝒰 (𝓝 (a i))) → ∀ᶠ n in 𝓕.𝒰, P _ (𝓕.term n) (𝓕.unit n) (d n) (X n)) :
    ∃ η > 0, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] (V : Variety Ω (Fin 2)) {z a B} {Z : Sys Ω}, 0 < z → (∀ i, a i ∈ Set.Icc 0 z) → Height.IsBox V.height B a (η * z) η →
      Z.Over V.const V.field → (∀ i, (V.height i).tilt Z z ≤ η * z) → P Ω V z a ((∏ i, B i) * Z) := by
  by_contra! bad
  choose Ω _ _ V z d B Z z0 m b o small bad using fun n : ℕ => bad _ (Nat.one_div_pos_of_nat (n := n))
  let 𝓕 : Varieties Ω (Fin 2) := { 𝒰 := hyperfilter ℕ, term := V, unit := z, unit_pos := z0 }
  have late {ε : ℝ} (e : 0 < ε) : ∀ᶠ n : ℕ in 𝓕.𝒰, 1 / (n + 1) ≤ ε := Nat.hyperfilter_le_atTop (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const e)
  have mem (i) : ∀ᶠ n in 𝓕.𝒰, d n i / z n ∈ Set.Icc 0 1 := .of_forall fun n => ⟨div_nonneg (m n i).1 (z0 n).le, (div_le_one (z0 n)).2 (m n i).2⟩
  have lim (i) := 𝓕.tendsto_lim (mem i)
  have box := box_of_factors (X := fun n => ∏ i, B n i) (even_of_isBox (V := B) lim fun ε e => (late e).mono fun n l => by
    simpa [𝓕, (z0 n).ne'] using (b n).mono (mul_le_mul_of_nonneg_right l (z0 n).le) l) (by simp)
  have zero : 𝓕.Even Z 0 := 𝓕.scale_one ▸ Over.even_scale (k := 1) (.of_forall o) (by simp) fun i ε e => (late e).mono fun n l =>
    ⟨z n, z0 n, by simp [𝓕], (small n i).trans (mul_le_mul_of_nonneg_right l (z0 n).le)⟩
  obtain ⟨n, p⟩ := (h Ω 𝓕 _ _ d (box.mul (zero.box (i := 0) (by simp))) (fun i => by simpa using (𝓕.lim_mem (mem i)).2) fun i => by simpa using lim i).exists
  exact bad n p

theorem exists_embeds {ε c : ℝ} (e : 0 < ε) (l : 1 < c) : ∃ η > 0, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] (V : Variety Ω (Fin 2)) {z z' a B} {Z : Sys Ω},
    0 < z → c * z ≤ z' → (∀ i, a i ∈ Set.Icc 0 z) → Height.IsBox V.height B a (η * z) η → Z.Over V.const V.field → (∀ i, (V.height i).tilt Z z ≤ η * z) →
      ∀ᶠ p in V.pads z', Sys.Embeds V.const ε ((∏ i, B i) * Z) p.1 := by
  obtain ⟨η, p, h⟩ := exists_box_margin (fun _ _ _ V z _ X => ∀ᶠ p in V.pads (c * z), Sys.Embeds V.const ε X p.1) fun _ _ _ 𝓕 X a _ x le _ =>
    x.even.embeds (by rw [x.hull_eq (Finset.prod_nonneg fun i _ => x.even.nonneg i), min_self]) (fun i => (le i).trans_lt l) e
  refine ⟨η, p, fun V z z' a B Z z0 le m b o t => ?_⟩
  have c0 := one_pos.trans l
  rw [← le_div_iff₀' c0] at le
  rw [← mul_div_cancel₀ z' c0.ne']
  exact h V (z0.trans_le le) (fun i => ⟨(m i).1, (m i).2.trans le⟩) (b.mono (by gcongr) le_rfl) o fun i => Height.tilt_le_of_le _ _ z0 le (t i)

theorem exists_embeds_small {ε : ℝ} (e : 0 < ε) : ∃ η > 0, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] (V : Variety Ω (Fin 2)) {z} {Z : Sys Ω},
    0 < z → Z.Over V.const V.field → (∀ i, (V.height i).tilt Z z ≤ η * z) → ∀ᶠ p in V.pads z, Sys.Embeds V.const ε Z p.1 := by
  obtain ⟨η, p, h⟩ := exists_embeds e one_lt_two
  refine ⟨_, half_pos p, fun V z Z z0 o t => ?_⟩
  have one (i) : (V.height i).Even 1 0 (η * (z / 2)) η := by
    obtain ⟨_, h⟩ := ((Even.one (𝓕 := V.family)).even i _ (lt_min (mul_pos p (half_pos z0)) p)).exists
    simp only [Variety.family_unit, mul_one] at h
    exact h.mono (min_le_left ..) (min_le_right ..)
  simpa using h V (a := 0) (B := 1) (z' := z) (half_pos z0) (by linarith) (fun _ => ⟨le_rfl, (half_pos z0).le⟩) ⟨fun _ => .one, one, fun _ => one _⟩ o
    fun i => by linarith [t i, (V.height i).tilt_mono Z (half_pos z0).le (half_le_self z0.le)]

theorem exists_hull_box {ε c Λ : ℝ} (e : 0 < ε) (p : 0 < c) (l : 0 ≤ Λ) : ∃ η > 0, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] (V : Variety Ω (Fin 2)) {z a B} {Z : Sys Ω},
    0 < z → (∀ i, a i ∈ Set.Icc 0 z) → Height.IsBox V.height B a (η * z) η → Z.Over V.const V.field → (∀ i, (V.height i).tilt Z z ≤ η * z) →
      |V.hull ((∏ i, B i) * Z) (fun _ => c * z) (Λ * z ^ 2) - min (∏ i, (c * z + a i)) (Λ * z ^ 2)| ≤ ε * z ^ 2 := by
  refine exists_box_margin (fun _ _ _ V z a X => |V.hull X (fun _ => c * z) (Λ * z ^ 2) - min (∏ i, (c * z + a i)) (Λ * z ^ 2)| ≤ ε * z ^ 2) fun _ _ _ 𝓕 X a d x _ t => ?_
  have lim : Tendsto (fun n => Stable.termHull 𝓕 n (X n) (fun _ => c) Λ) 𝓕.𝒰 (𝓝 (𝓕.hullAt X (fun _ => c) Λ)) := 𝓕.tendsto_lim (x.even.over.mono fun n o => termHull_mem o p l)
  rw [x.hullAt_eq p l] at lim
  filter_upwards [(lim.sub ((tendsto_finsetProd .univ fun i _ => (t i).const_add c).min (tendsto_const_nhds (x := Λ)))).abs.eventually_le_const (u := ε) (by simpa)] with n h
  have := 𝓕.unit_pos n
  have u := pow_pos this 2
  rw [← div_le_iff₀ u, ← abs_of_pos u, ← abs_div, abs_of_pos u, sub_div, ← min_div_div_right u.le]
  convert h using 4
  · rfl
  · simp only [Fin.prod_univ_two]; field_simp
  · field_simp

theorem Variety.embeds_mul {Ω : Lin} [Tensor Ω] [Complete Ω] {X Y : Sys Ω} {ε : ℝ} (V : Variety Ω (Fin 2)) {x y z : ℝ} (x0 : 0 < x) (y0 : 0 < y) (l : x + y < z) (e0 : 0 < ε)
    (e1 : ε ≤ 1) (h : ∀ᶠ p in V.pads x, Sys.Embeds V.const ε X p.1) (h' : ∀ᶠ p in V.pads y, Sys.Embeds V.const ε Y p.1) :
    ∀ᶠ p in V.pads z, Sys.Embeds V.const (5 * ε) (X * Y) p.1 := by
  have s := add_pos x0 y0
  have := V.pads_neBot x0
  have := V.pads_neBot y0
  obtain ⟨η, pos, f⟩ := exists_embeds (show 0 < ε / 6 by positivity) ((one_lt_div s).2 l)
  obtain ⟨p, a, m⟩ := (h.and (V.pads_mul x0 y0 (V.pads_isPad ∅ _ (lt_min (mul_pos pos s) pos)))).exists
  obtain ⟨q, b, ⟨B, v, e⟩, -⟩ := (h'.and m).exists
  filter_upwards [f V s (div_mul_cancel₀ z s.ne').le (fun _ => ⟨s.le, le_rfl⟩) (v.mono (min_le_left ..) (min_le_right ..)) .one
    fun i => (Height.tilt_one _ s.le).trans_le (by positivity)] with r c
  rw [mul_one, e, mul_comm] at c
  exact (((a.mul_right Y).trans (mul_comm Y p.1 ▸ b.mul_right p.1) e0.le).trans c (by positivity)).mono (by nlinarith [mul_pos e0 e0])

end Maass
