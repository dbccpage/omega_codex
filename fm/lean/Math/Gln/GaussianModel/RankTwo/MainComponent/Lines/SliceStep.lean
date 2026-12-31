import Gln.GaussianModel.RankTwo.MainComponent.Lines.RowOrder
import Gln.GaussianModel.RankTwo.MainComponent.Basic.TensorFactor

noncomputable section
namespace RankTwoForms.Component.Surface
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology MeasureTheory

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} {κ : I → ℝ} {N V : Fam K P I} {Y : I → K.Mod Unit}
  {S : I → Set Site} {a b c d k m w A ε θ τ : ℝ}

variable (𝓢 𝒰 κ N Y) in
def Reaches (b k θ τ c : ℝ) : Prop := ∃ S E Z, (∀ i, 0 < rk (E i)) ∧ N.IsSupportedOn S ∧ (∀ i, On (S i)ᶜ (E i)) ∧ (∀ i, Lies (S i) (Y i)) ∧ 𝓢.Has 𝒰 (N.times E) Z 0 k ∧
  𝓢.Order 𝒰 (N.times E) Z b (k + θ) τ ∧ 𝓢.LengthLe 𝒰 κ (N.times E) (Y ⊓ fun i => lat (E i)) Z c

variable (𝓢 𝒰) in
def SliceLe (a b k θ τ c : ℝ) : Prop := ∀ ⦃N : Fam K P I⦄ ⦃κ Y⦄, 𝓢.IsFrame 𝒰 N.familySample κ a b → 𝓢.Has 𝒰 N Y 0 k → 𝓢.Order 𝒰 N Y b (k + θ) τ → 𝓢.dim 𝒰 κ N Y 0 (k + θ) ≤ c

variable [Unbounded (𝒰 : Filter I)] [Rows 𝓢 𝒰] [OppositeSectionBounds 𝓢 𝒰] [Maximum 𝓢 𝒰] [Curve 𝓢 𝒰] [Pencils 𝓢 𝒰] [Diagonal 𝓢 𝒰] (hk : 0 ≤ k) (hθ : 0 < θ)
include hk hθ

omit [Rows 𝓢 𝒰] [OppositeSectionBounds 𝓢 𝒰] [Maximum 𝓢 𝒰] [Curve 𝓢 𝒰] in
theorem IsFrame.reaches (h : 𝓢.IsFrame 𝒰 N.familySample κ a b) (v : 𝓢.Rect 𝒰 V.familySample A 0) (f : 𝓢.Flat 𝒰 (N * V).familySample κ (a + A) b) (s : ∀ i, (S i).Countable)
    (o : N.IsSupportedOn S) (o' : V.IsSupportedOn Sᶜ) (y : ∀ i, Lies (S i) (Y i)) (hY : 𝓢.Has 𝒰 N Y 0 k) (hτ : max 0 (k - b) ≤ τ) (hw : a + b + 2 * (τ - k) + 140 * θ ≤ w)
    (p : 0 < w) (hA : 0 < A) (hc : w * d < A * c) (H : ∀ E n, 𝓢.Spans 𝒰 V Sᶜ E n → ∃ J J', 𝓢.Has 𝒰 (N * V) J 0 (k + θ) ∧
      𝓢.Has 𝒰 (N * V) J' (τ + 20 * θ : ℝ) 0 ∧ 𝓢.LengthLe 𝒰 κ (N * V) (Y ⊓ fun i => lat (E i)) (J ⊔ J') d) : 𝓢.Reaches 𝒰 κ N Y b k θ τ c := by
  obtain ⟨n, ⟨n0, nd⟩, nw⟩ : ∃ n, (0 < n ∧ d < n * c) ∧ n < A / w :=
    ((((eventually_gt_nhds (div_pos hA p)).and ((continuous_mul_const c).continuousAt.eventually_const_lt
      (by dsimp only; rwa [div_mul_eq_mul_div, lt_div_iff₀' p]))).filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Set.Iio _))).exists
  obtain ⟨E, e, q⟩ := Pencils.exists_pencil h.flat.toRect v s o o' n0 p ((lt_div_iff₀ p).1 nw)
  obtain ⟨J, J', j, j', l⟩ := H E n e
  have t := (h.times e.pos o e.on).flat
  have z := (hY.times e.pos o e.on y).of_le t.toEven (inf_le_left (b := J ⊔ J'))
  rw [max_le_iff] at hτ
  refine ⟨S, E, _, e.pos, o, e.on, y, z, ?_, fun ε u => ?_⟩
  · simpa using Diagonal.order t.toRect f.toRect o o' e q hk hθ (by linarith) (by linarith) (by linarith) z j j' inf_le_right
  filter_upwards [l (n * ε) (by positivity), e.rk_eq] with i ⟨x, l⟩ r
  refine ⟨(Within.refl _).inf x, (len_inf ..).trans_le <| l.trans ?_⟩
  calc _ ≤ (n * c + n * ε) * (κ i * 𝓢.w ((N * V).familySample i).rank) := mul_le_mul_of_nonneg_right (by linarith) (f.scaled.pos i).le
    _ = _ := by rw [rank_times e.pos o e.on, r, v.rank_mul o o']; ring

omit [Pencils 𝓢 𝒰] [Diagonal 𝓢 𝒰] in
theorem eventually_rate (hb : 0 < b) (hτ : 0 ≤ τ) (l : τ ≤ m) (u : m ≤ k + θ) (hc : θ * (m - τ) < c) : ∀ᶠ a in atTop, ∀ (N : Fam K P I) κ Y,
    𝓢.IsFrame 𝒰 N.familySample κ a b → 𝓢.Has 𝒰 N Y 0 k → (∀ J, 𝓢.Has 𝒰 N J 0 (k + θ) → 𝓢.RowLe 𝒰 N (Y ⊔ J) τ (∫ σ in 0..τ, (σ + b - (k + θ))⁺)) →
      ∃ J J', 𝓢.Has 𝒰 N J 0 (k + θ) ∧ 𝓢.Has 𝒰 N J' m 0 ∧ 𝓢.LengthLe 𝒰 κ N Y (J ⊔ J') (a * c) := by
  obtain ⟨ε, p, rfl⟩ : ∃ ε > 0, c = θ * (m - τ) + 2 * ε := ⟨(c - θ * (m - τ)) / 2, by linarith, by ring⟩
  obtain ⟨x, ex⟩ : ∃ x, (∫ σ in 0..τ, (σ + b - (k + θ))⁺) + ∫ σ in τ..m, (σ + b - k)⁺ = x := ⟨_, rfl⟩
  have i (k s t) : IntervalIntegrable (fun σ => (σ + b - k)⁺) volume s t := by simpa only [add_sub_assoc] using (monotone_line (b - k)).intervalIntegrable
  have hx : x ≤ (∫ σ in 0..m, (σ + b - (k + θ))⁺) + θ * (m - τ) := by
    have := intervalIntegral.integral_mono l (i k ..) ((i (k + θ) ..).add (intervalIntegrable_const (c := θ))) fun σ => by
      simp only [posPart_def]; grind
    rw [intervalIntegral.integral_add (i ..) intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at this
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := τ) (i ..) (i ..)]; linarith
  have m0 : (0 : Level) ≤ m := fun _ => hτ.trans l
  filter_upwards [Curve.le_dim (𝓢 := 𝓢) (𝒰 := 𝒰) (k := k + θ) hb m0 (by simp [u, hb.le]) ε p, eventually_ge_atTop (m * x / ε)] with a low big N κ Y h y r
  have e := h.sized
  have j := e.has_largest 0 (k + θ)
  have z := y.sup e.toEven (j.mono e.toEven le_rfl le_rfl (by linarith))
  have up := OppositeSectionBounds.dim_le_row (m := m) (t := m) (c := x) h z.le (fun _ => ⟨hτ.trans l, le_rfl⟩) fun ε p =>
    ((ex ▸ (r _ j).raise h.flat.toRect z hk hτ l) ε p).mono fun _ => Eventually.frequently
  have eq := e.dim_of_has j m 0
  rw [sup_of_le_left m0, max_eq_right (by linarith), e.dim_largest m0 le_rfl] at eq
  refine ⟨_, _, j, e.has_largest m 0, .weaken e.toScaled (.of_tendsto e.toScaled (fun i => ?_)
    (((e.tendsto_dim z.le m 0).sub (e.tendsto_dim j.le m 0)).congr fun i => ?_)) ?_⟩
  · exact (e.within_largest m 0 i).mono (y.le i) le_sup_right
  · rw [Pi.sup_apply, len_sup_eq _ _ _ ((e.within_largest m 0 i).mono (z.le i) le_rfl), Pi.sup_apply]; ring
  · simp only [SimpleFunc.const_apply, integral_const, probReal_univ, one_smul] at low
    linarith [low N κ h, (div_le_iff₀ p).1 big, mul_le_mul_of_nonneg_left hx h.flat.fst_nonneg]

theorem Order.reaches (r : 𝓢.Order 𝒰 N Y b (k + θ) τ) (h : 𝓢.IsFrame 𝒰 N.familySample κ a b) (hY : 𝓢.Has 𝒰 N Y 0 k) (hτ : τ ∈ Set.Icc 0 (k + θ))
    (hm : max τ (k - b) ≤ m) (hw : a + b + 2 * (m - k) + 140 * θ ≤ w) (p : 0 < w) (hc : w * (θ * (min (m + 20 * θ) (k + θ) - τ)) < c) :
    𝓢.Reaches 𝒰 κ N Y b k θ m c := by
  obtain ⟨d, d1, d2⟩ := exists_between ((lt_div_iff₀' p).2 hc)
  rw [lt_div_iff₀' p] at d2
  have ⟨m1, m2⟩ := max_le_iff.1 hm
  obtain ⟨A, H, hA, big⟩ := (((tendsto_atTop_add_const_left _ a tendsto_id).eventually (eventually_rate (𝓢 := 𝓢) (𝒰 := 𝒰) hk hθ h.flat.snd_pos hτ.1
    (le_min (by linarith) hτ.2) (min_le_right ..) d1)).and ((eventually_gt_atTop 0).and (eventually_gt_atTop (w * a * d / (c - w * d))))).exists
  obtain ⟨S, s, o, y⟩ := N.exists_on Y
  obtain ⟨V, o', v, f⟩ := h.exists_block o s hA
  rw [div_lt_iff₀ (by linarith)] at big
  refine h.reaches hk hθ (d := (a + A) * d) v f.flat s o o' y hY (max_le (hτ.1.trans m1) m2) hw p hA (by linarith) fun E n e => ?_
  have ev := f.flat.toEven
  obtain ⟨J, J', j, j', l⟩ := H _ κ (Y ⊓ fun i => lat (E i)) f ((hY.mul_lat v.toEven o o' y).of_le ev (inf_le_inf_left _ fun i => lat_mono (e.le i)))
    fun J => r.rowLe hτ.1 o y o' e f.flat.toRect
  obtain x | x := min_choice (m + 20 * θ) (k + θ) <;> rw [x] at j'
  · exact ⟨J, J', j, j', l⟩
  · exact ⟨_, _, j.sup ev (f.flat.has_const j').snd, f.sized.has_largest .., l.mono le_rfl le_sup_left⟩

theorem sliceLe_self : 𝓢.SliceLe 𝒰 a b k θ (k + θ) 0 := fun N κ Y h y r => h.sized.dim_le_of_times y.le fun ε p => by
  obtain ⟨m, l, big⟩ := ((eventually_ge_atTop (k + θ)).and (eventually_ge_atTop ((b ^ 2 / 2 + 4 * (k + θ) * (b + 1 + (k + θ)) + 3) / ε))).exists
  have := h.flat.fst_pos; have := h.flat.snd_pos
  obtain ⟨S, E, Z, e, o, o', y, z, r, c⟩ := r.reaches hk hθ (m := m) (c := 0 + ε) h y ⟨by linarith, le_rfl⟩ (max_le l (by linarith)) le_rfl (by linarith)
    (by rw [min_eq_right (by linarith)]; simpa)
  refine ⟨S, E, Z, e, o, o', y, z.le, z.points.trans_le p.le, le_of_mul_le_mul_left ?_ (by linarith : 0 < m), c⟩
  exact (r.gaussShare_le (h.times e o o').flat.toRect z.le (by linarith) l).trans ((div_le_iff₀ p).1 big)

omit hk hθ [Rows 𝓢 𝒰] [OppositeSectionBounds 𝓢 𝒰] [Curve 𝓢 𝒰] [Pencils 𝓢 𝒰] [Diagonal 𝓢 𝒰] in
theorem Reaches.dim_le (r : 𝓢.Reaches 𝒰 κ N Y b k θ τ c) (h : 𝓢.IsFrame 𝒰 N.familySample κ a b) (l : Y ≤ N.lat) (s : 𝓢.SliceLe 𝒰 a b k θ τ d) :
    𝓢.dim 𝒰 κ N Y 0 (k + θ) ≤ c + d := by
  obtain ⟨S, E, Z, e, o, o', y, z, r, c⟩ := r
  have t := h.times e o o'
  grw [← h.sized.dim_times e o o' y l, t.sized.dim_le_add_length z.le c, s t z r]

theorem SliceLe.step (s : 𝓢.SliceLe 𝒰 a b k θ m d) (u : k ≤ min a b) (hτ : τ ∈ Set.Icc 0 (k + θ)) (l : τ ≤ m) :
    𝓢.SliceLe 𝒰 a b k θ τ ((a + b + 2 * (m - k) + 140 * θ) * (θ * (m + 20 * θ - τ)) + d) := fun N κ Y h y r => by
  rw [le_min_iff] at u
  have p : 0 < a + b + 2 * (m - k) + 140 * θ := by linarith [hτ.1]
  refine sub_le_iff_le_add.1 <| le_of_forall_gt_imp_ge_of_dense fun c hc => sub_le_iff_le_add.2 <|
    (r.reaches hk hθ h y hτ (max_le l (by linarith [hτ.1])) le_rfl p ?_).dim_le h y.le s
  grw [min_le_left]; exact hc

theorem IsFrame.matching_slice (h : 𝓢.IsFrame 𝒰 N.familySample κ a b) (v : 𝓢.Rect 𝒰 V.familySample A 0) (f : 𝓢.Flat 𝒰 (N * V).familySample κ (a + A) b)
    (s : ∀ i, (S i).Countable) (o : N.IsSupportedOn S) (o' : V.IsSupportedOn Sᶜ) (y : ∀ i, Lies (S i) (Y i)) (hY : 𝓢.Has 𝒰 N Y 0 k) (hA : 0 < A) :
    A * 𝓢.dim 𝒰 κ N Y 0 (k + θ) ≤ (a + b + 142 * θ) * 𝓢.dim 𝒰 κ (N * V) (Y ⊓ V.lat) 0 (k + θ) := by
  have := h.flat.fst_pos; have := h.flat.snd_pos
  refine (le_div_iff₀' hA).1 <| le_of_forall_gt_imp_ge_of_dense fun c hc => (Reaches.dim_le ?_ h hY.le (sliceLe_self hk hθ)).trans_eq (add_zero c)
  exact h.reaches hk hθ v f s o o' y hY (max_le (by linarith) (by linarith)) (by linarith) (by linarith) hA ((div_lt_iff₀' hA).1 hc) fun E n e =>
    ⟨_, _, f.sized.has_largest .., f.sized.has_largest ..,
      (f.sized.lengthLe_dim (Fam.inf_le_lat hY.le V) _ _).mono (inf_le_inf_left _ fun i => lat_mono (e.le i)) le_sup_left⟩

end RankTwoForms.Component.Surface
