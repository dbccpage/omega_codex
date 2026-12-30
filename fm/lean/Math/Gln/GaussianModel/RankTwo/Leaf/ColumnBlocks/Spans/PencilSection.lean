import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Spans.CastelnuovoBound

namespace RankTwoForms.Component.Surface
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology
variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} {κ : I → ℝ} {N V : Fam K P I}
  {S U : I → Set Site} {Y Z : I → K.Mod Unit} {A c n t u γ θ Θ : ℝ}

theorem len_divided_le {L Z : K.Mod Unit} (w : L ≲ Z) (p : 0 < n) (q : 0 < θ) : len L (L ⊓ twist (-n) Z ⊔ twist θ L) ≤ θ / n * len L Z := by
  have h := (concaveOn_len_sup_twist L Z).slope_anti_adjacent (le_refl (0 : ℝ)) (add_pos p q).le p (lt_add_of_pos_right n q)
  have l : twist (n + θ) L ≤ twist n L := twist_le_twist (le_add_of_nonneg_right q.le) le_rfl
  rw [len_eq_of_le_left (twist_le L p.le) (Z ⊔ twist (n + θ) L), sup_left_comm, sup_of_le_left l, add_sub_cancel_left,
    add_sub_cancel_left, twist_zero, len_of_le (le_sup_right (b := L)), sub_zero, sub_zero,
    len_twist_left n L (Z ⊔ twist (n + θ) L), Hom.map_sup, twist_twist, neg_add_cancel_left,
    div_le_iff₀ q] at h
  rw [inf_sup_assoc_of_le _ (twist_le L q.le), len_inf]
  grw [h, len_mono_right L le_sup_left w]; exact le_of_eq (by ring)

theorem LengthLe.of_rank (h : 𝓢.LengthLe 𝒰 κ N Y Z c) (p : 0 < n) (r : ∀ᶠ i in 𝒰, 𝓢.w (N.familySample i).rank = n * 𝓢.w (V.familySample i).rank) :
    𝓢.LengthLe 𝒰 κ V Y Z (n * c) := fun ε e => by
  filter_upwards [h (ε / n) (by positivity), r] with i h r using ⟨h.1, h.2.trans_eq (by rw [r]; field_simp)⟩

variable [Unbounded (𝒰 : Filter I)]

theorem Sized.le_lenHull_of_dim (e : 𝓢.Sized 𝒰 κ N) (l : Y ≤ N.lat) (p : 0 ≤ t) (q : c < u)
    (h : ∀ Z ≤ Y, u + 𝓢.dim 𝒰 κ N Z θ 0 ≤ 𝓢.dim 𝒰 κ N Y θ 0 + t * 𝓢.share 𝒰 N Z θ) :
    ∀ᶠ i in 𝒰, c * (κ i * 𝓢.w (N.familySample i).rank) ≤ 𝓢.w.lenHull (t * κ i) (Y i) (vanish (N.lat i) (N.kernel i) fun _ => θ) := by
  by_contra k
  replace k := (Ultrafilter.eventually_not.2 k).mono fun i => mt 𝓢.w.le_lenHull
  simp only [not_forall, not_le] at k
  obtain ⟨Z, k⟩ := k.choice
  have j := (inf_le_left (b := Z)).trans l
  have := e.dim_le_add_length (Y := Y) (c := c - t * 𝓢.share 𝒰 N (Y ⊓ Z) θ) j (fun ε o => ?_) θ 0
  · linarith [h _ (inf_le_left (b := Z))]
  filter_upwards [k, ((e.tendsto_share (𝒰 := 𝒰) j θ).const_mul t).eventually_const_le (sub_lt_self _ o)] with i ⟨z, w, k⟩ s
  simp only [Pi.inf_apply, inf_of_le_right z, ← mul_div_assoc, le_div_iff₀ (e.rank_pos i), MeasureTheory.SimpleFunc.const_apply] at s ⊢
  have := e.unit_pos i
  exact ⟨w, by linear_combination k + κ i * s⟩

theorem IsFrame.exists_cut (h : 𝓢.IsFrame 𝒰 N.familySample κ (u + t) A) (o : N.IsSupportedOn S) (cS : ∀ i, (S i).Countable) (o' : N.IsSupportedOn U) (i : Sᶜ ≤ U) (u0 : 0 < u)
    (t0 : 0 < t) (p : 0 < Θ) (g0 : 0 < γ) : ∃ E, ∃ Y ≤ (N.times E).lat, (∀ i, 0 < rk (E i)) ∧ (∀ i, On (S i)ᶜ (E i)) ∧ (∀ i, (N.times E).lat i ≲ Y i) ∧
    (∀ i, Lies (U i) (Y i)) ∧ 𝓢.grids.swap.Determined 𝒰 (N.times E) Y Θ (Θ + t) ∧ ∀ᶠ θ : ℝ in 𝓝[>] 0,
      (∀ᶠ i in 𝒰, (t * A - 3 * γ) * θ * (κ i * 𝓢.w ((N.times E).familySample i).rank) ≤
        𝓢.w.lenHull (t * A * κ i) (Y i) (vanish ((N.times E).lat i) (N.kernel i) fun _ => θ)) ∧
      ∀ J ≤ N.lat, (∀ i, Lies (S i) (J i)) → ∀ c, 𝓢.LengthLe 𝒰 κ (N.times E) (N.times E).lat ((J ⊓ fun i => lat (E i)) ⊔ Y) c →
        u * A * (θ - 𝓢.share 𝒰 N J θ) ≤ c + 2 * γ * θ := by
  have A0 := h.flat.snd_pos
  obtain ⟨δ, d0, small⟩ := ((show Continuous fun δ => (u + (u + t + 1) * δ) * A * (1 + Θ * δ) by fun_prop).tendsto 0).eventually_le_const
    (u := u * A + γ) (by simpa) |>.exists_gt
  obtain ⟨V, v, r, f⟩ := h.exists_block (c := δ⁻¹ * u + 1) o cS (by positivity)
  have n0 := inv_pos.2 d0
  obtain ⟨E, s, pencil⟩ := Pencils.exists_pencil h.flat.toRect r cS o v n0 u0 (lt_add_one _)
  rw [add_sub_cancel_left] at pencil
  have h' := h.times s.pos o s.on
  have rank : ∀ᶠ i in 𝒰, 𝓢.w ((N.times E).familySample i).rank = δ⁻¹ * 𝓢.w ((N * V).familySample i).rank := by
    simpa only [rank_times s.pos o s.on] using (s.rank h.flat.toEven o v).2
  set L := (N.times E).lat
  have le : L ≤ (N * V).lat := fun i => lat_mono (inf_le_inf_left _ (s.le i))
  have det {Y θ} l y := pencil.determined (Y := Y) (θ := θ) h.flat.toEven f.flat.toRect o v s l y
  let Z := f.sized.largest (Θ + δ⁻¹ : ℝ) 0
  let Y i := L i ⊓ twist (-δ⁻¹) (Z i)
  have l : Y ≤ L := fun _ => inf_le_left
  have w (i) : L i ≲ Z i := (le i).within.trans (f.sized.within_largest ..)
  have y : 𝓢.Has 𝒰 (N * V) Y Θ 0 := .of_share (l.trans le) <| by
    have := ((f.sized.has_largest (Θ + δ⁻¹ : ℝ) 0).of_le (Y := fun i => twist δ⁻¹ (Y i)) f.flat.toEven fun i => twist_le_iff.2 inf_le_right).points
    rw [share_twist (l.trans le)] at this; convert this; ext; simp
  refine ⟨E, Y, l, s.pos, s.on, fun i => by have := w i; dsimp only [Y]; within, fun j => ?_, det l y p.le, ?_⟩
  · exact Class.inf _ ((o'.times fun j => On.mono (s.on j) (i j)).lies j) (Lies.twist (f.sized.lies_largest (o'.mul (v.mono i)) _ _ j) _)
  filter_upwards [Ioc_mem_nhdsGT p, (((show Continuous fun θ => (θ + t) * (θ + A) by fun_prop).tendsto 0).eventually_le_const
    (u := t * A + γ) (by simpa)).filter_mono nhdsWithin_le_nhds] with θ ⟨q, lt⟩ near
  have m : (0 : Level) ≤ θ := fun _ => q.le
  replace y : 𝓢.Has 𝒰 (N * V) Y θ 0 := y.mono f.flat.toEven le_rfl (fun _ => lt) le_rfl
  have top {Z} (z : Z ≤ L) : 𝓢.share 𝒰 (N.times E) Z θ ≤ θ := by simpa using h'.flat.share_le_integral (𝒰 := 𝒰) z m
  have bound {Z} (z : Z ≤ L) (k : 𝓢.Has 𝒰 (N * V) Z θ 0) : 𝓢.dim 𝒰 κ (N.times E) Z θ 0 ≤ t * A * 𝓢.share 𝒰 (N.times E) Z θ + γ * θ := by
    have := h'.flat.share_nonneg (𝒰 := 𝒰) z θ
    grw [h'.dim_le_of_determined (x := θ + t) (y := θ + A) (has_zero z) m (by positivity) (by positivity) fun _ _ => ⟨det z k q.le, by simp⟩, near]
    linear_combination γ * top z
  have all := h'.flat.dim_const q.le q.le
  refine ⟨h'.sized.le_lenHull_of_dim (u := (t * A - 2 * γ) * θ) l (by positivity) (by linarith [mul_pos g0 q]) fun X x => ?_, fun J j on c k => ?_⟩
  · have deep := has_twist_lat (𝓢 := 𝓢) (𝒰 := 𝒰) (N := N.times E) (m := θ) q.le (fun _ => le_rfl) q.le
    have := h'.sized.dim_le_add_length (Y := L) (c := θ * ((u + (u + t + 1) * δ) * A * (1 + Θ * δ))) (sup_le l deep.le) (fun ε e => ?_) θ 0
    · rw [h'.sized.dim_sup_has l deep, all] at this
      linear_combination this + θ * small + bound (x.trans l) (y.of_le f.flat.toEven x)
    filter_upwards [rank, f.sized.lengthLe_dim le_rfl (Θ + δ⁻¹ : ℝ) 0 (ε / θ / δ ^ 2) (by positivity)] with i rank k
    rw [f.flat.dim_const (by positivity) (by positivity)] at k
    refine ⟨⟨θ, le_sup_right⟩, (len_divided_le (w i) n0 q).trans ?_⟩
    grw [len_mono_left (le i) (Z i) k.1, k.2, rank]; exact le_of_eq (by field_simp; ring)
  have z := f.sized.isLargest θ 0
  have zl : L ⊓ f.sized.largest θ 0 ≤ L := inf_le_left
  have first := h'.sized.dim_le_add_length zl (((f.sized.lengthLe_dim le θ 0).of_len_le (Z := L) (J' := L ⊓ f.sized.largest θ 0)
    fun i w => ⟨by dsimp; within, (len_inf ..).le⟩).of_rank d0 (rank.mono fun _ h => by rw [h]; field_simp)) θ 0
  have jv := N.inf_le_lat j V
  have second := f.sized.dim_le_add_length (sup_le jv y.le)
    ((k.of_rank n0 rank).mono le_rfl (sup_le_sup_right (inf_le_inf_left J fun i => lat_mono (s.le i)) _)) θ 0
  grw [f.sized.dim_sup_has jv y, f.flat.dim_le_share jv q.le q.le, r.share_mul o v on j] at second
  grw [all, bound zl (z.of_le f.flat.toEven inf_le_right), top zl, second] at first
  have a : 𝓢.share 𝒰 N J θ ≤ θ := by simpa using h.flat.share_le_integral (𝒰 := 𝒰) j m
  have b : 0 ≤ θ * ((u + (u + t + 1) * δ) * A * (Θ * δ)) := by positivity
  linear_combination first + (u + t + 1) * δ * A * a + θ * small + b + (c + u * A * 𝓢.share 𝒰 N J θ) * mul_inv_cancel₀ d0.ne'

end RankTwoForms.Component.Surface
