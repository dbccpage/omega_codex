import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Ultraproduct.Representatives.Terms
import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation.Absorption

namespace SteinbergRankThree.Descent.Base.Terms
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Filter Topology Power Surface.Var

variable {G : HaarGroup} {B F : Base G} {𝓕 : Family F.V} (σ : Terms B F 𝓕) {X : Sys B.Ω} {w m c η η' δ ε Λ : ℝ}

theorem vol_le_of_width {X : ℕ → Sys F.Ω} (x : ∀ᶠ n in 𝓕.𝒰, F.V.Width (X n) (w * 𝓕.unit n)) : 𝓕.vol X ≤ w ^ 2 := by
  obtain ⟨C, c⟩ := F.V.exists_norm_cls_le
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨n, h, k⟩ := (x.and (Family.vol_le_cls (.of_width x) (x.mono fun n h => ⟨.of_width h, (c _ _ h).trans (mul_assoc ..).ge⟩) e)).exists
  exact sub_le_iff_le_add.1 (le_of_mul_le_mul_right (k.trans ((F.v.tower.volume_le h).trans (mul_pow ..).le)) (𝓕.sq_unit_pos n))

theorem level_pad (P : Sys B.Ω) (a : ℝ) : level B.V X m Λ (P, 1 / a) = a * (P * X).hull B.v.const (m ^ 2 * Λ / a) / m ^ 2 := by
  simp only [level, one_mul, div_mul_eq_mul_div, div_div_eq_mul_div, mul_comm a]; rfl

theorem level_lt (x : B.V.Narrow X (w * m) δ) (m0 : 0 < m) (z : 0 < η) (l : 0 ≤ Λ) (lt : (η + w) ^ 2 + δ * Λ < c) :
    ∀ᶠ p in B.V.pads (η * m), level B.V X m Λ p < c := by
  obtain ⟨-, Y, y, h⟩ := x
  obtain ⟨ε, e, lt⟩ := exists_between (sub_pos.2 lt)
  suffices ∀ᶠ p in B.V.pads (η * m), level B.V Y m Λ p ≤ (η + w) ^ 2 + ε by
    filter_upwards [this, B.V.pad_over (mul_pos z m0)] with p k o
    linarith [level_le_of_covers h m0 l o]
  refine eventually_pads.2 fun T t q => ?_
  filter_upwards [Width.hull_le B.v.tower.small (mul_pos z m0) y (ε := ε * m ^ 2 / (1 + m ^ 2 * Λ)) (by positivity)] with β k
  grw [level_pad, k T t q _ (by positivity)]
  field_simp; linarith

theorem exists_wide (x : X.Over B.V.const B.V.field) (m0 : 0 < m) (z : 0 < η) (d : 0 < δ) :
    ∃ w > 0, ∀ᶠ y in B.V.pads (w * m), ∀ᶠ p in B.V.pads (η * m), level B.V (X * y.1) m (w ^ 2 / δ) p < (1 + δ) * w ^ 2 := by
  obtain ⟨ε, e, lt⟩ := (((by fun_prop : Continuous fun ε : ℝ => (1 + ε) ^ 3 + ε / δ).tendsto 0).eventually_lt_const (u := 1 + δ) (by simpa)).exists_gt
  obtain ⟨W, h⟩ := B.v.star_absorbs B.v.tower.small (X := X) (B.v.fieldAt_bot ▸ x) e
  obtain ⟨w, p, big, wide⟩ := ((eventually_gt_atTop 0).and (((tendsto_id.atTop_mul_const m0).eventually_gt_atTop W).and
    ((tendsto_id.atTop_mul_const e).eventually_ge_atTop η))).exists
  dsimp only [id] at big wide
  refine ⟨w, p, eventually_pads.2 fun L l q => ?_⟩
  have t := (Level.tendsto_peak B.v.tower.level).const_mul B.S.bound
  filter_upwards [B.v.tower.thin_fits l, t.eventually_lt_const (u := η * m) (by simp [z, m0]),
    ((t.const_add 1).const_mul W).eventually_le_const (u := w * m) (by simpa)] with α f a b
  refine eventually_pads.2 fun T t r => ?_
  filter_upwards [h (ι := Unit) (w := η * m + w * m) ⟨B.v.tower.small, t, fun _ => l, fun _ => f.fits, fun _ => f.fixes, fun _ => f.ne_zero, by simpa [r]⟩
    (by simp [r, q]) (by simpa using b.trans (le_add_of_nonneg_left (mul_pos z m0).le))] with β k
  simp only [Fintype.prod_unique, mul_left_comm X] at k
  grw [level_pad, k _ (by positivity), wide]
  exact lt_of_eq_of_lt (by field_simp; ring) (mul_lt_mul_of_pos_right lt (pow_pos p 2))

theorem pads (m0 : 0 < m) (z : 0 < η') (lt : η < w) (e : 0 < ε) : ∀ᶠ p in B.V.pads (η * m), ∃ P, σ.Rep P p.1 ∧
    (∀ n, F.V.Width (P n) (w * (𝓕.unit n * m))) ∧
      ∀ n, ∀ᶠ q in F.V.pads (η' * (𝓕.unit n * m)), ∀ Λ ≥ 0, Λ ≤ (η' + η) ^ 2 → Λ - ε ≤ level F.V (P n) (𝓕.unit n * m) Λ q := by
  refine eventually_pads.2 fun T' t' q => ?_
  obtain ⟨T, t, r, k⟩ := σ.frame t'
  have lim := ((Level.tendsto_peak B.v.tower.level).const_mul F.S.bound).div_const m
  filter_upwards [B.v.tower.thin_fits t', Level.thin_support _ F.v.tower.small, lim.eventually_le_const (u := η') (by simpa),
    lim.eventually_le_const (u := η) (by simpa [q, m0] using T'.width_pos), ((lim.const_mul 2).const_add η).eventually_le_const (u := w) (by simpa),
    (lim.const_mul (14 * (η' + η))).eventually_le_const (u := ε / 2) (by simpa)] with α f small h₁ h₂ h₃ h₄
  obtain ⟨p, ep⟩ : ∃ p, F.S.bound * α.peak / m = p := ⟨_, rfl⟩
  rw [ep] at h₁ h₂ h₃ h₄
  have u := 𝓕.unit_pos
  have s (n) := mul_pos (u n) m0
  have peak (n) : F.S.bound * (𝓕.unit n • α).peak = p * (𝓕.unit n * m) := by rw [Divisor.peak_smul, max_eq_left (u n).le, ← ep]; field_simp
  replace r (n) : (T n).width = η * (𝓕.unit n * m) := by rw [r, q]; ring
  have fits (n) : F.v.tower.Fits (T n) (𝓕.unit n • α) := ⟨t n, ⟨F.v.subset (t n), (Divisor.tsupport_smul_subset ..).trans small,
    by rw [peak, r]; exact mul_le_mul_of_nonneg_right h₂ (s n).le⟩, by simp,
    fun h => f.ne_zero (by ext g; simpa [(u n).le, (u n).ne'] using congr($h g))⟩
  have l (ψ) : σ.Lifts _ _ := ⟨.of_forall fun n => F.v.field_K (t n) _, B.v.field_K t' ψ, k ψ⟩
  have zero (c : ℝ) : c • (0 : Profile G) = 0 := by ext; simp
  refine ⟨fun n => F.v.pad (T n) (𝓕.unit n • α), ⟨.of_forall fun n => (fits n).over, f.over, _, _, _, _, l 0, l α,
    by simp [pad, zero, Frame.K_zero], by simp [pad, Frame.K_zero]⟩, fun n => (fits n).width.mono ?_, fun n => eventually_pads.2 fun R a b => ?_⟩
  · linarith [r n, peak n, mul_le_mul_of_nonneg_right h₃ (s n).le]
  specialize s n; specialize peak n; specialize r n
  generalize 𝓕.unit n * m = v at s peak r b ⊢
  filter_upwards [Leaves.le_hull (ι := Unit) (w := (η' + η) * v) (p := p * v) (ε := ε / 2 * v ^ 2) F.v.tower.small (mul_pos z s)
    ⟨fun _ => t n, fun _ => (fits n).fits, fun _ => (fits n).fixes, fun _ => (fits n).ne_zero⟩ (by simp [r, add_mul])
    (by rwa [Fintype.sum_unique]) (by gcongr) (by positivity)] with β h Λ l le
  have := h R a b (v ^ 2 * Λ) (by positivity)
  rw [Fintype.prod_unique, min_eq_left (by grw [le]; linarith)] at this
  rw [level_pad, le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right h₄ (sq_nonneg v)]

end SteinbergRankThree.Descent.Base.Terms
