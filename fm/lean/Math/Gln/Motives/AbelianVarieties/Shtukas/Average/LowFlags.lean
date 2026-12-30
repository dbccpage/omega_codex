import Gln.Motives.AbelianVarieties.Shtukas.Average.Fibres
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAll
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Set
open scoped ENNReal
namespace Average

section
variable {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {y : ∀ i, W.Flag (Ω i)} {H : I → ℝ}

theorem light_iff : W.Light y H ↔ ∀ ε > 0, ∀ δ > 0, ∀ᶠ i in I.𝒰,
    ∃ z, dist (y i) z ≤ ε * √(I.U i) ∧ W.height z ≤ .ofReal δ * .ofReal (H i * √(I.U i)) := by
  refine ⟨fun h ε hε δ hδ => (h _ (lt_min hε hδ)).mono fun i ⟨z, d, l⟩ => ⟨z, d.trans (by gcongr; simp), l.trans ?_⟩,
    fun h ε hε => by simpa only [mul_assoc, ENNReal.ofReal_mul hε.le] using h ε hε ε hε⟩
  rw [mul_assoc, ENNReal.ofReal_mul (lt_min hε hδ).le]
  gcongr; simp

theorem light_map₂ {Ω' Γ : I → Type} [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)] [∀ i, Finite (Γ i)] [∀ i, Nonempty (Γ i)]
    {z : ∀ i, W.Flag (Ω' i)} (h : W.Light y H) (k : W.Light z H) (f : ∀ i, W.Flag (Ω i) → W.Flag (Ω' i) → W.Flag (Γ i))
    {K : ℝ} (hK : 0 < K) (d : ∀ i y z y' z', dist (f i y z) (f i y' z') ≤ K * (dist y y' + dist z z'))
    (t : ∀ i y z, W.height (f i y z) ≤ .ofReal K * (W.height y + W.height z)) : W.Light (fun i => f i (y i) (z i)) H := by
  rw [light_iff] at *
  intro ε hε δ hδ
  filter_upwards [h (ε / K / 2) (by positivity) (δ / K / 2) (by positivity),
    k (ε / K / 2) (by positivity) (δ / K / 2) (by positivity)] with i ⟨a, da, ha⟩ ⟨b, db, hb⟩
  refine ⟨f i a b, (d _ _ _ _ _).trans ((mul_le_mul_of_nonneg_left (add_le_add da db) hK.le).trans (le_of_eq (by field_simp; ring))),
    (t _ _ _).trans ((mul_le_mul' le_rfl (add_le_add ha hb)).trans ?_)⟩
  rw [← add_mul, ← mul_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hK.le, add_halves,
    mul_div_cancel₀ _ hK.ne']

theorem light_map {Γ : I → Type} [∀ i, Finite (Γ i)] [∀ i, Nonempty (Γ i)] (h : W.Light y H) (f : ∀ i, W.Flag (Ω i) → W.Flag (Γ i))
    {K : ℝ} (hK : 0 < K) (d : ∀ i y y', dist (f i y) (f i y') ≤ K * dist y y') (t : ∀ i y, W.height (f i y) ≤ .ofReal K * W.height y) :
    W.Light (fun i => f i (y i)) H :=
  light_map₂ h h (fun i y _ => f i y) hK (fun i y _ y' _ => (d i y y').trans (by gcongr; simp)) fun i y _ => (t i y).trans (by gcongr; simp)

theorem light_cap (t : I.Tame y) (h : W.Light y H) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b in atTop, ∀ δ > 0, ∀ᶠ i in I.𝒰,
    ∃ z, (z ∈ Set.Icc (GaussianFoundations.Flag.const (-(b * √(I.U i)))) (GaussianFoundations.Flag.const (b * √(I.U i)))) ∧ dist (y i) z ≤ ε * √(I.U i) ∧ W.height z ≤ .ofReal (δ * (H i * √(I.U i))) := by
  filter_upwards [tame_large t (half_pos hε), eventually_gt_atTop 0] with b t hb δ hδ
  filter_upwards [t, light_iff.1 h _ (half_pos hε) δ hδ] with i t ⟨z, d, l⟩
  refine ⟨_, inCap_clip' z hb _, (dist_triangle _ _ _).trans ((add_le_add t ((dist_truncation_le _ _ _ _).trans d)).trans (by linarith)), ?_⟩
  rw [ENNReal.ofReal_mul hδ.le]
  exact (height_clip_le_height W _ _ _).trans l

end

theorem light_of_neutral {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H : I → ℝ} :
    (∀ᶠ i in I.𝒰, W.height (y i) = 0) → W.Light y H := fun h ε hε => h.mono fun i h => ⟨y i, by rw [dist_self]; positivity, by simp [h]⟩

theorem light_congr {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {H : I → ℝ} :
    W.Light y H → (W.generic I).Same y z → W.Light z H := fun h s => light_iff.2 fun ε hε δ hδ => by
  filter_upwards [light_iff.1 h _ (half_pos hε) δ hδ, same_generic.1 s _ (half_pos hε)] with i ⟨x, d, l⟩ s
  exact ⟨x, by linarith [dist_triangle_left (z i) x (y i)], l⟩

theorem light_move {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H : I → ℝ} {Ω' : I → Type} :
    W.Light y H → ∀ e : ∀ i, Ω i ≃ Ω' i, W.Light (fun i => W.move (e i) (y i)) H := fun h e =>
  have _ (i) : Finite (Ω' i) := .of_equiv _ (e i)
  have _ (i) : Nonempty (Ω' i) := (e i).symm.nonempty
  light_map h (fun i => W.move (e i)) one_pos (by simp) (by simp [height_move])

theorem light_along {W : HeightedPlaceSystem} {I : Index} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)]
    {y : ∀ i, W.Flag (X i)} {H : I → ℝ} :
    W.Light y H → ∀ j : ∀ i, X i →+ X' i, W.Light (fun i => W.along (j i) (y i)) H := fun h j =>
  light_map h (fun i => W.along (j i)) one_pos (fun i y z => by simpa using dist_along_le W.toSystem (j i) y z) (by simp [height_along])

theorem light_dil {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H : I → ℝ} :
    W.Light y H → ∀ t : ℝ, W.Light (fun i => ((t : ℝ) • y i : GaussianFoundations.Flag _)) H := fun h t =>
  light_map h (fun _ => @HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul t) (K := max t 1) (by positivity) (fun i y z => by rw [dist_dil_all]; gcongr; simp)
    fun i y => by rw [height_dil]; gcongr; simp

theorem light_add {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {H : I → ℝ} :
    W.Light y H → W.Light z H → W.Light (fun i => (y i + z i)) H := fun h k =>
  light_map₂ h k (fun _ => (@HAdd.hAdd (GaussianFoundations.Flag _) _ _ instHAdd)) one_pos (by simp [dist_coneAdd_le₂]) (by simp [height_add_le₂])

theorem light_oplus {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {Ω' : I → Type} [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)] {y : ∀ i, W.Flag (Ω i)} {z : ∀ i, W.Flag (Ω' i)} {H : I → ℝ} :
    W.Light y H → W.Light z H → W.Light (fun i => W.oplus (y i) (z i)) H := fun h k =>
  light_map₂ h k (fun _ => W.oplus) one_pos (by simp [System.dist_oplus_le]) (by simp [height_oplus])

theorem light_mono {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H H' : I → ℝ} {C : ℝ} :
    W.Light y H → 0 < C → (∀ᶠ i in I.𝒰, H i ≤ C * H' i) → W.Light y H' := fun h hC le => light_iff.2 fun ε hε δ hδ => by
  filter_upwards [light_iff.1 h ε hε _ (div_pos hδ hC), le] with i ⟨z, d, l⟩ le
  refine ⟨z, d, l.trans ?_⟩
  rw [← ENNReal.ofReal_mul hδ.le, ← ENNReal.ofReal_mul (div_pos hδ hC).le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ δ / C * (C * H' i * √(I.U i)) := by gcongr
    _ = _ := by field_simp

theorem light_heightLE {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H : I → ℝ} :
    W.Light y H → W.HeightLE y H := fun h => by
  obtain ⟨ε, -, t, k⟩ := I.diagonal_pos fun ε hε => light_iff.1 h ε hε 1 one_pos
  have _ (i) : Nonempty (W.Flag (Ω i)) := ⟨0⟩
  obtain ⟨z, k⟩ := I.skolem k
  refine ⟨z, same_generic.2 fun δ hδ => ?_, k.mono fun i k => by simpa using k.2⟩
  filter_upwards [k, t.eventually_le_const hδ] with i k l using k.1.trans (by gcongr)

theorem heightLE_light {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H H' : I → ℝ} :
    W.HeightLE y H → (∀ ε > 0, ∀ᶠ i in I.𝒰, H i ≤ ε * H' i) → W.Light y H' := fun ⟨z, s, h⟩ le ε hε => by
  filter_upwards [same_generic.1 s ε hε, h, le ε hε] with i s h le using ⟨z i, s, h.trans (by gcongr)⟩

theorem low_of_light {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {s : I → ℝ} :
    (∀ m, I.HasSize m 0 → W.Light y fun i => s i / m i) → W.Low y s := fun h m hm => light_heightLE (h m hm)

theorem low_iff {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {y : ∀ i, W.Flag (Ω i)} {s : I → ℝ} :
    W.Low y s ↔ ∀ m, I.HasSize m 0 → W.Light y fun i => s i / m i := by
  refine ⟨fun h m hm => light_iff.2 fun ε hε δ hδ => ?_, low_of_light⟩
  obtain ⟨z, d, l⟩ := h _ (hm.div₀ (.const hδ))
  filter_upwards [same_generic.1 d ε hε, l] with i d l
  refine ⟨z i, d, l.trans ?_⟩
  rw [← ENNReal.ofReal_mul hδ.le, div_div_eq_mul_div]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

theorem low_light {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {s : I → ℝ} :
    W.Low y s → W.Light y s := fun h => by simpa using low_iff.1 h _ .one

theorem low_of_neutral {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H : I → ℝ} :
    (∀ᶠ i in I.𝒰, W.height (y i) = 0) → W.Low y H := fun h => low_iff.2 fun _ _ => light_of_neutral h

theorem low_congr {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {H : I → ℝ} :
    W.Low y H → (W.generic I).Same y z → W.Low z H := fun h k => low_iff.2 fun m hm => light_congr (low_iff.1 h m hm) k

theorem low_move {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H : I → ℝ} {Ω' : I → Type} :
    W.Low y H → ∀ e : ∀ i, Ω i ≃ Ω' i, W.Low (fun i => W.move (e i) (y i)) H := fun h k =>
  have _ (i) : Finite (Ω' i) := .of_equiv _ (k i)
  have _ (i) : Nonempty (Ω' i) := (k i).symm.nonempty
  low_iff.2 fun m hm => light_move (low_iff.1 h m hm) k

theorem low_along {W : HeightedPlaceSystem} {I : Index} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)]
    {y : ∀ i, W.Flag (X i)} {H : I → ℝ} :
    W.Low y H → ∀ j : ∀ i, X i →+ X' i, W.Low (fun i => W.along (j i) (y i)) H := fun h k => low_iff.2 fun m hm => light_along (low_iff.1 h m hm) k

theorem low_dil {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H : I → ℝ} :
    W.Low y H → ∀ t : ℝ, W.Low (fun i => ((t : ℝ) • y i)) H := fun h k => low_iff.2 fun m hm => light_dil (low_iff.1 h m hm) k

theorem low_add₂ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {H : I → ℝ} :
    W.Low y H → W.Low z H → W.Low (fun i => (y i + z i)) H := fun h k =>
  low_iff.2 fun m hm => light_add (low_iff.1 h m hm) (low_iff.1 k m hm)

theorem low_oplus {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {Ω' : I → Type} [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)] {y : ∀ i, W.Flag (Ω i)} {z : ∀ i, W.Flag (Ω' i)} {H : I → ℝ} :
    W.Low y H → W.Low z H → W.Low (fun i => W.oplus (y i) (z i)) H := fun h k =>
  low_iff.2 fun m hm => light_oplus (low_iff.1 h m hm) (low_iff.1 k m hm)

theorem low_mono {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {s s' : I → ℝ} :
    W.Low y s → (∀ᶠ i in I.𝒰, 0 < s' i) →
    I.Negligible (fun i => s i / s' i) → W.Low y s' := fun h p n => low_iff.2 fun m hm => by
  have k : I.HasSize (fun i => max (s i / s' i) 1) 0 := Index.Negligible.hasSize (n.max (.const 1)) (.of_forall fun _ => le_max_right _ _)
  refine light_mono (low_iff.1 h _ (k.mul₀ hm)) one_pos ?_
  filter_upwards [p, hm.pos] with i p q
  rw [one_mul, ← div_div]
  refine div_le_div_of_nonneg_right ?_ q.le
  rw [div_le_comm₀ (by positivity) p]
  exact le_max_left _ _

theorem load_above {W : HeightedPlaceSystem} {I : Index} (p : I → ℕ) {s : I → ℝ} :
    (∀ᶠ i in I.𝒰, 0 < s i) → W.Load (fun i => W.above (p i)) s s := fun h => h.mono fun i h => ⟨h, fun A => mul_le_mul' le_rfl (W.above_le_volume _ A)⟩

theorem load_weighted {W : HeightedPlaceSystem} {I : Index} {w : I → Weight} {Δ H : I → ℝ} :
    (∀ᶠ i in I.𝒰, 0 < H i ∧ ∀ v, H i * (w i).d v ≤ Δ i) → W.Load (fun i => W.weighted (w i)) Δ H := fun h => h.mono fun i ⟨p, h⟩ => ⟨p, fun A => by
  have := W.weighted_le_volume (w := w i) (c := Δ i / H i) (fun v => (le_div_iff₀' p).2 (h v)) A
  simp only [Measure.smul_apply, smul_eq_mul] at this ⊢
  refine (mul_le_mul' le_rfl this).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul p.le, mul_div_cancel₀ _ p.ne']⟩

def bad (W : HeightedPlaceSystem) {Ω : Type} (y z : W.Flag Ω) (Δ e : ℝ) : Set W.Place :=
  {ω | GaussianFoundations.Flag.pair y z + e < GaussianFoundations.Flag.pair ((W.red ω Δ).flag y) ((W.red ω Δ).flag z)}

section
variable {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {y z : ∀ i, W.Flag (Ω i)} {H : I → ℝ}

theorem abs_pair_sub {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {y z y' z' : GaussianFoundations.Flag L} {K η : ℝ} (a : dist y y' ≤ η) (b : dist z z' ≤ η)
    (c : ‖y‖ ≤ K) (d : ‖z'‖ ≤ K) : |GaussianFoundations.Flag.pair y z - GaussianFoundations.Flag.pair y' z'| ≤ 2 * (K * η) := by
  have p := (abs_pair_sub_right y z z').trans (mul_le_mul c b dist_nonneg ((GaussianFoundations.Flag.norm_nonneg _).trans c))
  have q := (abs_pair_sub_left y y' z').trans (mul_le_mul a d (GaussianFoundations.Flag.norm_nonneg _) (dist_nonneg.trans a))
  linarith [abs_sub_le (GaussianFoundations.Flag.pair y z) (GaussianFoundations.Flag.pair y z') (GaussianFoundations.Flag.pair y' z')]

theorem load_bad (ty : I.Tame y) (tz : I.Tame z) (hy : W.Light y H) (hz : W.Light z H) (pos : ∀ᶠ i in I.𝒰, 0 < H i)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ i in I.𝒰, ∀ Δ, ENNReal.ofReal Δ * volume (bad W (y i) (z i) Δ (ε * I.U i)) ≤ .ofReal (δ * H i) := by
  obtain ⟨A, ny⟩ := Index.Tame.normed (S := fun _ => W.toSystem) ty
  obtain ⟨B, nz⟩ := Index.Tame.normed (S := fun _ => W.toSystem) tz
  obtain ⟨K, hK, hA, hB⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop A).and (eventually_ge_atTop (B + 1)))).exists
  obtain ⟨η, hη, one, small⟩ : ∃ η > 0, η ≤ 1 ∧ 8 * K * η ≤ ε :=
    ⟨min 1 (ε / (8 * K)), by positivity, min_le_left _ _, (le_div_iff₀' (by positivity)).1 (min_le_right _ _)⟩
  obtain ⟨b, hb, cy, cz⟩ := ((eventually_gt_atTop 0).and ((light_cap ty hy hη).and (light_cap tz hz hη))).exists
  have p : 0 < δ * ε / (8 * b) := by positivity
  filter_upwards [ny, nz, cy _ p, cz _ p, pos] with i ny nz ⟨y', cy, dy, hy⟩ ⟨z', cz, dz, hz⟩ pos Δ
  rcases le_or_gt Δ 0 with hΔ | hΔ
  · simp [ENNReal.ofReal_of_nonpos hΔ]
  have hu := I.sqrt_pos i
  rw [← I.sq_sqrt i]
  generalize √(I.U i) = u at *
  have sy : ‖y i‖ ≤ K * u := ny.trans (by gcongr)
  have sz : ‖z'‖ ≤ K * u := by nlinarith [(abs_le.1 (abs_size_sub (z i) z')).1]
  have e : 0 < ε / 2 * u ^ 2 := by positivity
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 e).ne' ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul e.le,
    ← ENNReal.ofReal_mul e.le]
  refine le_trans (le_trans (mul_le_mul' le_rfl (measure_mono fun ω h => ENNReal.ofReal_le_ofReal ?_)) (mul_meas_ge_le_lintegral
    (((measurable_pair_red W y' z' (Δ := fun _ => Δ) measurable_const).sub_const (GaussianFoundations.Flag.pair y' z')).const_mul Δ).ennreal_ofReal _))
    ((liouville_pair W (Δ := fun _ => Δ) cy cz measurable_const).trans ?_)
  · have a := abs_le.1 (abs_pair_sub dy dz sy sz)
    have c := abs_le.1 (abs_pair_sub (((W.red ω Δ).dist_flag_le _ _).trans dy) (((W.red ω Δ).dist_flag_le _ _).trans dz)
      (((W.red ω Δ).size_flag _).trans_le sy) (((W.red ω Δ).size_flag _).trans_le sz))
    rw [mul_comm Δ]
    refine mul_le_mul_of_nonneg_right ?_ hΔ.le
    simp only [bad, mem_setOf_eq] at h
    linarith [a.1, c.2, mul_le_mul_of_nonneg_right small (sq_nonneg u)]
  · refine (add_le_add (mul_le_mul' le_rfl hy) (mul_le_mul' le_rfl hz)).trans ?_
    rw [sub_neg_eq_add, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp; ring))

theorem measure_le {μ : Measure W.Place} {A : Set W.Place} {H Δ c δ : ℝ} (hc : 0 < c)
    (l : 0 < H ∧ ENNReal.ofReal H • μ ≤ ENNReal.ofReal Δ • volume) (h : ENNReal.ofReal (c * Δ) * volume A ≤ .ofReal (c * H * δ)) :
    μ A ≤ .ofReal δ := by
  have e := mul_pos hc l.1
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 e).ne' ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul e.le]
  refine le_trans ?_ h
  simp only [ENNReal.ofReal_mul hc.le, mul_assoc]
  exact mul_le_mul' le_rfl (l.2 A)

theorem pairing_of_not_bad (ty : I.Tame y) (tz : I.Tame z) {ω : I → W.Place} {Δ : I → ℝ}
    (h : ∀ k : ℕ, ∀ᶠ i in I.𝒰, ω i ∉ bad W (y i) (z i) (1 / (k + 1) * Δ i) (1 / (k + 1) * I.U i)) :
    (W.fibre I ω Δ).pairing y z = (W.generic I).pairing y z := by
  refine le_antisymm ?_ (finer_pairing_le (generic_finer W _) ty tz)
  have ny := Index.Tame.normed (S := fun _ => W.toSystem) ty
  have nz := Index.Tame.normed (S := fun _ => W.toSystem) tz
  have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine (le_of_tendsto_of_tendsto' (((W.fibre I ω Δ).tendsto_pairing ny nz).comp (tendsto_nhdsWithin_iff.2
    ⟨t, .of_forall fun k => mem_Ioi.2 (Nat.one_div_pos_of_nat (α := ℝ) (n := k))⟩)) (t.const_add ((W.generic I).pairing y z)) fun k => ?_).trans (add_zero _).le
  refine le_of_tendsto_of_tendsto ((W.fibre I ω Δ).tendsto_pair ny nz _) ((tendsto_generic ty tz).add_const _) ((h k).mono fun i h => ?_)
  simp only [div_add' _ _ _ (I.U_ne_zero i)]
  exact div_le_div_of_nonneg_right (not_lt.1 h) (I.U_nonneg i)

theorem tendsto_bad {μ : I → Measure W.Place} {Δ : I → ℝ} (l : W.Load μ Δ H) (ty : I.Tame y) (tz : I.Tame z)
    (hy : W.Light y H) (hz : W.Light z H) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    Tendsto (fun i => μ i (bad W (y i) (z i) (c * Δ i) (ε * I.U i))) I.𝒰 (𝓝 0) :=
  Index.tendsto_ennreal_zero.2 fun δ hδ => by
    filter_upwards [l, load_bad ty tz hy hz (l.mono fun _ h => h.1) hε (mul_pos hc hδ)] with i l h
    exact measure_le hc l ((h _).trans (by rw [mul_right_comm]))

end

theorem load_pair_at {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {μ : I → Measure W.Place} {Δ H : I → ℝ} :
    W.Load μ Δ H →
    I.Tame y → I.Tame z → W.Light y H → W.Light z H → ∀ ε > 0, Tendsto (fun i =>
      μ i {ω | GaussianFoundations.Flag.pair (y i) (z i) + ε * I.U i < GaussianFoundations.Flag.pair ((W.red ω (Δ i)).flag (y i)) ((W.red ω (Δ i)).flag (z i))}) I.𝒰 (𝓝 0) := fun l ty tz hy hz ε hε => by
  have := tendsto_bad l ty tz hy hz one_pos hε
  simp only [one_mul] at this
  exact this

theorem load_pairing {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {μ : I → Measure W.Place} {Δ H : I → ℝ} :
    W.Load μ Δ H →
    I.Tame y → I.Tame z → W.Light y H → W.Light z H → ∀ᶠ ω in I.nearly μ, (W.fibre I ω Δ).pairing y z = (W.generic I).pairing y z := fun l ty tz hy hz =>
  (Index.nearly_forall fun k : ℕ => Index.eventually_nearly.2
    ⟨_, tendsto_bad l ty tz hy hz (Nat.one_div_pos_of_nat (n := k)) (Nat.one_div_pos_of_nat (n := k)), fun _ h => h⟩).mono
    fun _ => pairing_of_not_bad ty tz

theorem load_pairing_all {W : HeightedPlaceSystem} {I : Index} {α : I → Type} {A : ∀ i, Finset (α i)} {Ω : ∀ i, α i → Type} [∀ i a, Finite (Ω i a)] [∀ i a, Nonempty (Ω i a)]
    {y z : ∀ i a, W.Flag (Ω i a)} {μ : I → Measure W.Place} {Δ H : I → ℝ} :
    W.Load μ Δ H → I.Negligible (fun i => (A i).card) →
    (∀ a : ∀ i, α i, (∀ i, a i ∈ A i) → (I.Tame fun i => y i (a i)) ∧ (I.Tame fun i => z i (a i)) ∧
      W.Low (fun i => y i (a i)) H ∧ W.Low (fun i => z i (a i)) H) →
    ∀ᶠ ω in I.nearly μ, ∀ a : ∀ i, α i, (∀ i, a i ∈ A i) → (W.fibre I ω Δ).pairing (fun i => y i (a i)) (fun i => z i (a i)) =
      (W.generic I).pairing (fun i => y i (a i)) fun i => z i (a i) := fun l n h => by
  by_cases ne : ∀ i, ∃ a, a ∈ A i
  swap
  · exact .of_forall fun _ a m => (ne fun i => ⟨_, m i⟩).elim
  have m : I.HasSize (fun i => (A i).card + 1) 0 := Index.Negligible.hasSize (n.add (.const 1)) (by simp)
  suffices ∀ k : ℕ, ∀ᶠ ω in I.nearly μ, ∀ᶠ i in I.𝒰, ω i ∉ ⋃ a ∈ A i, bad W (y i a) (z i a) (1 / (k + 1) * Δ i) (1 / (k + 1) * I.U i) from
    (Index.nearly_forall this).mono fun ω e a m => pairing_of_not_bad (h a m).1 (h a m).2.1 fun k =>
      (e k).mono fun i e b => e (mem_biUnion (m i) b)
  refine fun k => Index.eventually_nearly.2 ⟨_, Index.tendsto_ennreal_zero.2 fun δ hδ => ?_, fun _ h => h⟩
  have hc : (0 : ℝ) < 1 / (k + 1) := by positivity
  generalize (1 / (k + 1) : ℝ) = c at *
  have := I.uniform_mem ne (P := fun i a => ∀ Δ, ENNReal.ofReal Δ * volume (bad W (y i a) (z i a) Δ (c * I.U i)) ≤
    .ofReal (c * δ * (H i / ((A i).card + 1)))) fun a k => load_bad (h a k).1 (h a k).2.1 (low_iff.1 (h a k).2.2.1 _ m)
      (low_iff.1 (h a k).2.2.2 _ m) (l.mono fun _ h => div_pos h.1 (by positivity)) hc (mul_pos hc hδ)
  filter_upwards [l, this] with i l h
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (.ofReal (δ / ((A i).card + 1))) fun a m =>
    measure_le hc l ((h a m _).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))))).trans ?_)
  rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul, ← mul_div_assoc]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).2 (by linarith))

theorem load_quot {W : HeightedPlaceSystem} {I : Index} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, W.Flag (X i)}
    {μ : I → Measure W.Place} {Δ H : I → ℝ} (l : W.Load μ Δ H) (s : (W.generic I).State Y) (h : W.Light Y H) (D : ∀ i, AddSubgroup (X i)) :
    ∀ᶠ ω in I.nearly μ, (W.fibre I ω Δ).pairing Y (fun i => W.quot (D i)) = (W.generic I).pairing Y fun i => W.quot (D i) :=
  have := s.finite
  load_pairing l s.tame (tame_quot (S := fun _ => W.toSystem) s.sample D) h (light_of_neutral (.of_forall fun _ => height_quot W _))

theorem load_rk {W : HeightedPlaceSystem} {I : Index} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)]
    {Y : ∀ i, W.Flag (X i)} {μ : I → Measure W.Place} {Δ H : I → ℝ} :
    W.Load μ Δ H → (W.generic I).State Y → W.Light Y H →
    ∀ f : ∀ i, X i →+ X' i, ∀ᶠ ω in I.nearly μ, (W.fibre I ω Δ).rk Y f = (W.generic I).rk Y f := fun l s h _ => (load_quot l s h _).mono fun _ => congrArg Neg.neg

theorem load_box {W : HeightedPlaceSystem} {I : Index} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, W.Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    {μ : I → Measure W.Place} {Δ H : I → ℝ} :
    W.Load μ Δ H → (W.generic I).Box Y D → W.Light Y H → ∀ᶠ ω in I.nearly μ, (W.fibre I ω Δ).Box Y D := fun l b h =>
  (load_quot l b.toState h D).mono fun _ e => box_of_le (finer_state (generic_finer W _) b.toState) b e.le

theorem pairing_index {W : HeightedPlaceSystem} {I : Index} (φ : W.Fibre I) {Ω : ℕ → Type} (y z : I → ∀ n, ℕ → W.Flag (Ω n)) {n t n' t' : I → ℕ}
    (h : ∀ᶠ i in I.𝒰, n i = n' i ∧ t i = t' i) : φ.pairing (fun i => y i (n i) (t i)) (fun i => z i (n i) (t i)) =
      φ.pairing (fun i => y i (n' i) (t' i)) fun i => z i (n' i) (t' i) := by
  unfold Fibre.pairing
  refine congrArg (limUnder _) (funext fun c => Index.lim_congr (h.mono fun i e => ?_))
  exact congrArg₂ (fun n t => GaussianFoundations.Flag.pair ((φ.red c i).flag (y i n t)) ((φ.red c i).flag (z i n t)) / I.U i) e.1 e.2

theorem load_moduli {W : HeightedPlaceSystem} {I : Index} {Ω : ℕ → Type} [∀ n, Finite (Ω n)] [∀ n, Nonempty (Ω n)]
    (y z : I → ∀ n, ℕ → W.Flag (Ω n)) {μ : I → Measure W.Place} {Δ H : I → ℝ} (l : W.Load μ Δ H)
    (h : ∀ n t : I → ℕ, I.Modulus n → t ≤ n → (I.Tame fun i => y i (n i) (t i)) ∧ (I.Tame fun i => z i (n i) (t i)) ∧
      W.Low (fun i => y i (n i) (t i)) H ∧ W.Low (fun i => z i (n i) (t i)) H) :
    ∀ᶠ ω in I.nearly μ, ∀ n t : I → ℕ, I.Modulus n → t ≤ n →
      (W.fibre I ω Δ).pairing (fun i => y i (n i) (t i)) (fun i => z i (n i) (t i)) =
        (W.generic I).pairing (fun i => y i (n i) (t i)) fun i => z i (n i) (t i) := by
  have all (k : ℕ) := load_pairing_all (α := fun _ => ℕ × ℕ)
    (A := fun i => {a ∈ Finset.range (⌊k * I.U i⌋₊ + 1) ×ˢ Finset.range (⌊k * I.U i⌋₊ + 1) | a.2 ≤ a.1})
    (Ω := fun _ a => Ω a.1) (y := fun i a => y i a.1 a.2) (z := fun i a => z i a.1 a.2) l
  have m (k : ℕ) : I.Modulus fun i => ⌊k * I.U i⌋₊ := ⟨k, .of_forall fun i => Nat.floor_le (mul_nonneg k.cast_nonneg (I.U_nonneg i))⟩
  refine (Index.nearly_forall fun k => all k ?_ fun a ha => ?_).mono fun ω e n t ⟨C, hn⟩ le => ?_
  · refine ((((m k).add (.const 1)).poly.pow 2).of_le (.of_forall fun i => ?_)).negligible
    rw [Nat.abs_cast, ← Nat.cast_pow, Nat.cast_le]
    exact (Finset.card_filter_le _ _).trans (by simp [sq])
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range_succ_iff] at ha
    exact h (fun i => (a i).1) (fun i => (a i).2) ((m k).mono fun i => (ha i).1.1) fun i => (ha i).2
  obtain ⟨k, hk⟩ := exists_nat_ge C
  have ea : ∀ᶠ i in I.𝒰, n i = min (n i) ⌊k * I.U i⌋₊ ∧ t i = min (t i) ⌊k * I.U i⌋₊ := hn.mono fun i h => by
    have := Nat.le_floor (h.trans (mul_le_mul_of_nonneg_right hk (I.U_nonneg i)))
    have : t i ≤ n i := le i
    omega
  rw [pairing_index _ y z ea, pairing_index _ y z ea]
  refine e k (fun i => (min (n i) ⌊k * I.U i⌋₊, min (t i) ⌊k * I.U i⌋₊)) fun i => ?_
  have : t i ≤ n i := le i
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range_succ_iff]
  omega

theorem load_isLattice {W : HeightedPlaceSystem} {I : Index} {R M : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M]
    {Y : I → W.Boxes R M} {μ : I → Measure W.Place} {Δ H : I → ℝ} :
    W.Load μ Δ H → W.LowLattice Y H → ∀ᶠ ω in I.nearly μ, (W.fibre I ω Δ).IsLattice Y := fun l h => by
  have _ (n) : Finite (Res R M n) := (h.box (fun _ => n) (fun _ => n) (.const n) le_rfl).finite (Classical.arbitrary I)
  filter_upwards [load_moduli (Ω := Res R M) Y (fun _ n t => W.quot (Res.down R M n t).ker) l fun n t a b =>
    ⟨(h.box n t a b).tame, tame_quot (S := fun _ => W.toSystem) (h.box n t a b).sample _, h.low n t a b,
      low_of_neutral (.of_forall fun _ => height_quot W _)⟩] with ω e
  exact finer_isLattice_of_rk (generic_finer W _) h.toIsLattice fun n t a b => neg_le_neg (e n t a b).le

theorem load_same {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {μ : I → Measure W.Place} {Δ H : I → ℝ} :
    W.Load μ Δ H →
    I.Tame y → I.Tame z → W.Light y H → W.Light z H → (∃ᶠ ω in I.nearly μ, (W.fibre I ω Δ).Same y z) → (W.generic I).Same y z := fun l ty tz hy hz f => by
  obtain ⟨ω, s, e⟩ := (f.and_eventually (load_pairing l ty tz hy hz)).exists
  rw [Fibre.same_iff_pairing (Index.Tame.normed (S := fun _ => W.toSystem) ty) (Index.Tame.normed (S := fun _ => W.toSystem) tz)] at s ⊢
  simpa only [Fibre.pairing_self, e] using s

theorem load_mor {W : HeightedPlaceSystem} {I : Index} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)]
    {Y : ∀ i, W.Flag (X i)} {Y' : ∀ i, W.Flag (X' i)} {f : ∀ i, X i →+ X' i} {μ : I → Measure W.Place} {Δ H : I → ℝ} :
    W.Load μ Δ H →
    I.Tame Y → I.Tame Y' → W.Light Y H → W.Light Y' H → (∃ᶠ ω in I.nearly μ, (W.fibre I ω Δ).Mor Y Y' f) → (W.generic I).Mor Y Y' f := fun l ty tz hy hz =>
  have t := tame_oplus (S := fun _ => W.toSystem) ty tz
  load_same l (tame_move (S := fun _ => W.toSystem) t _) t (light_move (light_oplus hy hz) _) (light_oplus hy hz)

theorem load_bdd {W : HeightedPlaceSystem} {I : Index} {R M : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M] {M' : Type} [AddCommGroup M'] [Module R M']
    {Y : I → W.Boxes R M} {Y' : I → W.Boxes R M'} {f : I → M →ₗ[R] M'} {a : ℝ} {μ : I → Measure W.Place} {Δ H : I → ℝ} :
    W.Load μ Δ H →
    W.LowLattice Y H → W.LowLattice Y' H → (∃ᶠ ω in I.nearly μ, (W.fibre I ω Δ).Bdd Y Y' f a) → (W.generic I).Bdd Y Y' f a := fun l h k f n t t' a b c d =>
  have := (h.box n t a b).finite
  have := (k.box n t' a c).finite
  load_mor l (h.box n t a b).tame (k.box n t' a c).tame (low_light (h.low n t a b)) (low_light (k.low n t' a c))
    (f.mono fun _ e => e n t t' a b c d)

end Average
end ShtukaTheory
