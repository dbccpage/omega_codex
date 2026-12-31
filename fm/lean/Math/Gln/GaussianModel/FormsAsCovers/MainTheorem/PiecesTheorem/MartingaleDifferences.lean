import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.OneBand

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent MeasureTheory Filter Topology Finset
open GaussianFoundations.Galois (SubField)
open Grand.Volume (Exact)

variable {Z : Type} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] {μ ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {𝓕 : ℕ → Set C(Z, ℝ)} {g : ℕ → C(Z, ℝ)} {D δ : ℝ}

variable (μ 𝓕 g) in
structure IsMartingale : Prop where
  mem (j) : g j ∈ 𝓕 j
  same {j k u} : u ∈ 𝓕 j → u ∈ 𝓕 k → ∫ z, u z * g k z ∂μ = ∫ z, u z * g j z ∂μ

theorem integrable {f : Z → ℝ} (c : Continuous f := by fun_prop) : Integrable f μ := c.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integral_sq (f u : C(Z, ℝ)) : ∫ z, (f + u) z ^ 2 ∂μ = ∫ z, f z ^ 2 ∂μ + 2 * ∫ z, f z * u z ∂μ + ∫ z, u z ^ 2 ∂μ := by
  rw [← integral_const_mul, ← integral_add integrable integrable, ← integral_add integrable integrable]; congr 1 with z; simp; ring

theorem IsMartingale.orthogonal (h : IsMartingale μ 𝓕 g) {j k} (l : 𝓕 j ⊆ 𝓕 k) (u) (m : u ∈ 𝓕 j) : ∫ z, u z * (g k - g j) z ∂μ = 0 := by
  simp only [ContinuousMap.sub_apply, mul_sub]; rw [integral_sub integrable integrable, h.same m (l m), sub_self]

namespace Banded
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] [Wild k] {G I ι : Type} [Group G] [TopologicalSpace G] [MulAction G Z] [ContinuousSMul G Z]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Countable I] {𝒰 : Ultrafilter I} {B : Banded k Z G} {rows shared : Set Site} {count : (rows ∪ shared).Countable}
  {apart : Disjoint rows shared} (c : (B.ground count apart).Cell 𝒰)

theorem exists_square (pos : 0 < δ) : ∃ ε > 0, ∀ (f : C(Z, ℝ)) m, ∫ z, f z ^ 2 ∂B.μ ≤ ε → |integral (B.length (c.slow m)) f| ≤ δ := by
  obtain ⟨r, low⟩ := exists_below c
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt pos (2 * r.toNNReal)
  refine ⟨ε ^ 2, by positivity, fun f m l => abs_integral_le_integral_abs.trans ((integral_le_mul ((low m).isLength.le_smul (low m)) (fun _ => abs_nonneg _) integrable).trans ?_)⟩
  grw [integral_mono (g := fun z => f z ^ 2 / ε + ε) integrable integrable fun z => by dsimp; field_simp; nlinarith [sq_abs (f z), sq_nonneg (|f z| - ε)],
    integral_add integrable integrable, integral_div, l, ← small]
  simp [sq]; linarith

variable (B 𝓕 D) in
def gap (j : ℕ) (N : ℕ → B.ring → ℝ) : ℝ :=
  sSup {|B.mean (f - u) N| | (f : C(Z, ℝ)) (u : C(Z, ℝ)) (_ : (∃ i k, f ∈ 𝓕 k ∧ u ∈ 𝓕 i) ∧ (∀ z, |f z - u z| ≤ D + D) ∧ ∀ v ∈ 𝓕 j, ∫ z, v z * (f - u) z ∂B.μ = 0)}

theorem abs_mean_le (f : C(Z, ℝ)) {N : ℕ → _} (h : ∀ m, |integral (B.length (N m)) f| ≤ δ) : |B.mean f N| ≤ δ := le_of_tendsto' (B.tendsto_mean f.norm_coe_le_norm N).abs h

theorem le_gap (h : IsMartingale B.μ 𝓕 g) {j k} (l : 𝓕 j ⊆ 𝓕 k) (x : ∀ z, |g j z| ≤ D) (y : ∀ z, |g k z| ≤ D) (N) : |B.mean (g k - g j) N| ≤ B.gap 𝓕 D j N :=
  le_csSup ⟨D + D, by rintro _ ⟨f, u, h, rfl⟩; exact abs_mean_le (f - u) fun _ => B.abs_integral_le h.2.1 _⟩
    ⟨_, _, ⟨⟨j, k, h.1 k, h.1 j⟩, fun z => (abs_sub ..).trans (add_le_add (y z) (x z)), h.orthogonal l⟩, rfl⟩

theorem tendsto_gap (nested : ∀ i, ∀ᶠ j in atTop, 𝓕 i ⊆ 𝓕 j) : Tendsto (B.gap 𝓕 D · c.slow) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (Real.sSup_nonneg (by rintro _ ⟨_, _, _, rfl⟩; positivity)), fun δ pos => by_contra fun no => ?_⟩
  have lim (f : C(Z, ℝ)) := B.tendsto_mean f.norm_coe_le_norm c.slow
  have linear (f u : C(Z, ℝ)) (s : ℝ) : B.mean ⇑(f + s • u) c.slow = B.mean f c.slow + s * B.mean u c.slow := tendsto_nhds_unique (lim _) <|
    ((lim f).add ((lim u).const_mul s)).congr fun _ => by rw [← integral_const_mul]; exact (integral_add integrable integrable).symm
  have key (n : ℕ) : ∃ f : C(Z, ℝ), n * (δ / 2) ≤ B.mean f c.slow ∧ ∫ z, f z ^ 2 ∂B.μ ≤ n * (D + D) ^ 2 ∧
      ∀ᶠ j in atTop, ∀ v : C(Z, ℝ), (∀ u ∈ 𝓕 j, ∫ z, u z * v z ∂B.μ = 0) → ∫ z, f z * v z ∂B.μ = 0 := by
    induction n with
    | zero => exact ⟨0, by have := linear 0 0 1; simp at this ⊢; linarith, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨f, large, small, old⟩ := ih
      obtain ⟨j, big, zero⟩ := ((not_eventually.1 no).and_eventually old).exists
      obtain ⟨_, ⟨a, b, ⟨⟨j, k, ak, bj⟩, bound, fresh⟩, rfl⟩, big⟩ := not_forall₂.1 fun h => big ((Real.sSup_le h (half_pos pos).le).trans_lt (half_lt_self pos))
      obtain ⟨s, one, sign⟩ : ∃ s : ℝ, |s| = 1 ∧ δ / 2 < s * B.mean ⇑(a - b) c.slow := (lt_abs.1 (not_le.1 big)).elim
        (⟨1, by simp, ·.trans_eq (one_mul _).symm⟩) (⟨-1, by simp, ·.trans_eq (neg_one_mul _).symm⟩)
      refine ⟨f + s • (a - b), by rw [linear, Nat.cast_succ]; linarith, ?_, ?_⟩
      · grw [integral_sq, small, integral_mono (f := fun z => (s • (a - b)) z ^ 2) integrable (integrable_const ((D + D) ^ 2)) fun z => by
          dsimp; grw [← sq_abs, abs_mul, one, one_mul, bound]]
        simp only [ContinuousMap.smul_apply, mul_smul_comm, integral_smul, zero _ fresh]; simp [add_mul]
      filter_upwards [old, nested j, nested k] with i old x y v all
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply, add_mul, smul_mul_assoc, sub_mul]
      rw [integral_add integrable integrable, integral_smul, integral_sub integrable integrable, old v all, all _ (x bj), all _ (y ak)]; simp
  obtain ⟨ε, p, le⟩ := exists_square c (half_pos (half_pos pos))
  obtain ⟨n, n0, small⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat ((D + D) ^ 2)).eventually_le_const p)).exists
  obtain ⟨f, large, sq, -⟩ := key n
  have := le_of_tendsto' ((lim f).div_const n) fun m => (integral_div ..).ge.trans <| le_of_abs_le <| le ⟨(f · / n), by fun_prop⟩ m <| by
    simp only [ContinuousMap.coe_mk, div_pow]; grw [integral_div, sq, ← small]; exact le_of_eq (by field_simp)
  rw [← le_div_iff₀' (by positivity)] at large; linarith

theorem eventually_swap {l : Ultrafilter ι} {g : ι → C(Z, ℝ)} (le : ∀ᶠ v in l, ∀ z, |g v z| ≤ D) (pos : 0 < δ) :
    ∀ᶠ m in hyperfilter ℕ, ∀ᶠ v in l, |integral (B.length (c.slow m)) (g v) - B.mean (g v) c.slow| ≤ δ := by
  obtain ⟨ε, p, small⟩ := exists_square c (show 0 < δ / 4 by positivity)
  have lim (f : C(Z, ℝ)) := B.tendsto_mean f.norm_coe_le_norm c.slow
  let e m (f : C(Z, ℝ)) := integral (B.length (c.slow m)) f - B.mean f c.slow
  have linear m : IsLinearMap ℝ (e m) := by
    refine ⟨fun f u => ?_, fun s f => ?_⟩ <;> simp only [e]
    · rw [tendsto_nhds_unique (lim (f + u)) (((lim f).add (lim u)).congr fun _ => (integral_add' integrable integrable).symm), ContinuousMap.coe_add,
        integral_add' integrable integrable]; ring
    rw [tendsto_nhds_unique (lim (s • f)) (((lim f).const_smul s).congr fun _ => (integral_smul ..).symm), smul_sub, ← integral_smul]; rfl
  let n (f : C(Z, ℝ)) := ∫ z, f z ^ 2 ∂B.μ
  let S := {x | ∃ K, Convex ℝ K ∧ (∀ᶠ v in l, g v ∈ K) ∧ ∀ f ∈ K, x ≤ n f}
  have bdd : BddAbove S := ⟨D ^ 2, fun x ⟨K, _, m, k⟩ => let ⟨v, m, h⟩ := (m.and le).exists
    (k _ m).trans ((integral_mono (f := (g v · ^ 2)) integrable (integrable_const (D ^ 2)) fun z => sq_le_sq' (abs_le.1 (h z)).1 (le_of_abs_le (h z))).trans (by simp))⟩
  obtain ⟨x, ⟨K, cv, mem, low⟩, high⟩ := exists_lt_of_lt_csSup (s := S) ⟨0, _, convex_univ, by simp, fun _ _ => by positivity⟩ (sub_lt_self _ (show 0 < ε / 4 by positivity))
  have pick {L} (c : Convex ℝ L) (m : ∀ᶠ v in l, g v ∈ L) : ∃ f ∈ L, n f < x + ε / 4 := by by_contra! no; linarith [le_csSup bdd ⟨L, c, m, no⟩]
  obtain ⟨f, fK, short⟩ := pick cv mem
  refine ((lim f).eventually (eventually_abs_sub_lt _ (half_pos pos))).mono fun m (near : |e m f| < _) => ?_
  have key {L} (c' : Convex ℝ L) (k : ∀ᶠ v in l, g v ∈ L) : ∃ u ∈ L, |e m u| ≤ δ := by
    obtain ⟨u, ⟨uK, uL⟩, less⟩ := pick (cv.inter c') (mem.and k)
    have law : n (u - f) + 4 * n ((2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • f) = 2 * n u + 2 * n f := by
      simp only [n, ← integral_const_mul]; rw [← integral_add integrable integrable, ← integral_add integrable integrable]; congr 1 with z; simp; ring
    have t i := small (u - f) i (show n _ ≤ _ by linarith [low _ (cv uK fK (a := 2⁻¹) (b := 2⁻¹) (by simp) (by simp) (by norm_num))])
    have : |e m (u - f)| ≤ _ := (abs_sub ..).trans (add_le_add (t m) (abs_mean_le _ t))
    rw [(linear m).map_sub] at this; exact ⟨u, uL, by linarith [abs_sub_abs_le_abs_sub (e m u) (e m f)]⟩
  by_contra no
  obtain k | k := Ultrafilter.eventually_or.1 ((Ultrafilter.eventually_not.2 no).mono fun _ h => (lt_abs.1 (not_le.1 h)).imp_right lt_neg.1)
  · exact let ⟨u, a, b⟩ := key (convex_halfSpace_gt (linear m) δ) k; (le_of_abs_le b).not_gt a
  exact let ⟨u, a, b⟩ := key (convex_halfSpace_lt (linear m) (-δ)) k; (abs_le.1 b).1.not_gt a

theorem eventually_gap {l : Ultrafilter ι} {g : ι → ℕ → C(Z, ℝ)} (nested : ∀ i, ∀ᶠ j in atTop, 𝓕 i ⊆ 𝓕 j) (h : ∀ᶠ v in l, IsMartingale B.μ 𝓕 (g v))
    (bound : ∀ k, ∀ᶠ v in l, ∀ z, |g v k z| ≤ D) (j) (pos : 0 < δ) : ∀ᶠ m in hyperfilter ℕ, ∀ᶠ k in atTop, ∀ᶠ v in l,
      |integral (B.length (c.slow m)) (g v k) - B.mean (g v j) c.slow| ≤ B.gap 𝓕 D j c.slow + 2 * δ := by
  obtain ⟨ε, p, le⟩ := exists_square c pos
  have each k : ∃ x ∈ Set.Icc 0 (D ^ 2), Tendsto (∫ z, g · k z ^ 2 ∂B.μ) l (𝓝 x) := isCompact_Icc.ultrafilter_le_nhds' (l.map _) <| (bound k).mono fun v h =>
    ⟨by positivity, (integral_mono (f := (g v k · ^ 2)) integrable (integrable_const (D ^ 2)) fun z => sq_le_sq' (abs_le.1 (h z)).1 (le_of_abs_le (h z))).trans (by simp)⟩
  choose x mem lim using each
  have eq {v j k} (h : IsMartingale B.μ 𝓕 (g v)) (l : 𝓕 j ⊆ 𝓕 k) : ∫ z, g v k z ^ 2 ∂B.μ = ∫ z, g v j z ^ 2 ∂B.μ + ∫ z, (g v k - g v j) z ^ 2 ∂B.μ := by
    simpa only [add_sub_cancel, h.orthogonal l _ (h.mem j), mul_zero, add_zero] using integral_sq (μ := B.μ) (g v j) (g v k - g v j)
  obtain ⟨o, high⟩ := exists_lt_of_lt_ciSup (sub_lt_self (iSup x) p)
  obtain ⟨i, above, old⟩ := ((nested o).and (nested j)).exists
  have mono := le_of_tendsto_of_tendsto (lim o) (lim i) (h.mono fun v h => (le_add_of_nonneg_right (by positivity)).trans (eq h above).ge)
  refine (eventually_swap c (bound i) pos).mono fun m swap => (nested i).mono fun k new => ?_
  filter_upwards [h, swap, bound i, bound j, ((lim k).sub (lim i)).eventually_le_const (u := ε)
    (by linarith [le_ciSup (f := x) ⟨_, Set.forall_mem_range.2 (mem · |>.2)⟩ k])] with v h swap a b small
  have x := le (g v k - g v i) m (by linarith [eq h new]); have y := le_gap h old b a c.slow
  have mean (f : C(Z, ℝ)) := B.tendsto_mean f.norm_coe_le_norm c.slow
  rw [ContinuousMap.coe_sub, integral_sub' integrable integrable] at x
  rw [← ContinuousMap.coe_sub, tendsto_nhds_unique (mean (g v i - g v j)) (((mean (g v i)).sub (mean (g v j))).congr fun _ => (integral_sub' integrable integrable).symm)] at y
  rw [abs_le] at *; constructor <;> linarith

end Banded
end FormsAsCovers.Summit.Prime
