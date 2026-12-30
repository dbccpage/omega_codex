import Gln.GaussianModel.RankTwo.Descent.Frames.Absorption
import Gln.GaussianModel.RankTwo.Descent.Frames.ShortCuts
import Gln.GaussianModel.MaassForms.Variety.Cut.Rulings

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology RankTwoForms.Descent.Frames
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X T : ∀ n, Sys (Ω n)} {κ : I → ℝ} {a : Fin 2 → ℝ} {z ε : ℝ}

variable (𝓕) in
def EmbedsInSubsystems (ε : ℝ) (T : ∀ n, Sys (Ω n)) (κ : I → ℝ) (X : ∀ n, Sys (Ω n)) : Prop :=
  ∃ c > 0, ∀ᶠ n in 𝓕.𝒰, ∀ K : Sys (Ω n), K.IsSub (𝓕.const n) (T n) → (T n).size - K.size ≤ c * (κ n * (T n).rank) → Sys.Embeds (𝓕.const n) ε (X n) K

theorem EmbedsInSubsystems.mono {δ} (h : 𝓕.EmbedsInSubsystems ε T κ X) (l : ε ≤ δ) : 𝓕.EmbedsInSubsystems δ T κ X := h.imp fun _ h => ⟨h.1, h.2.mono fun _ h K s c => (h K s c).mono l⟩

theorem EmbedsInSubsystems.embeds (h : 𝓕.EmbedsInSubsystems ε T κ X) (t : 𝓕.IsPad T κ a) : ∀ᶠ n in 𝓕.𝒰, Sys.Embeds (𝓕.const n) ε (X n) (T n) := by
  obtain ⟨c, p, h⟩ := h
  filter_upwards [h, t.box.even.over] with n h o using h _ (.refl o.source) ((sub_self _).trans_le (mul_pos p (mul_pos (t.unit_pos n) o.pos)).le)

variable [∀ n, Complete (Ω n)]

theorem EmbedsInSubsystems.of_mul {Y} (h : 𝓕.EmbedsInSubsystems ε T κ (Y * X)) (y : 𝓕.Over Y) : 𝓕.EmbedsInSubsystems (2 * ε) T κ X := h.imp fun _ h => ⟨h.1, by
  filter_upwards [h.2, y] with n h y K s c
  have i := Sys.incl_mul (𝓕.term n).rich (𝓕.term n).swaps (X n) y
  rw [mul_comm] at i
  exact (i.embeds.trans (h K s c) le_rfl).mono (by simp)⟩

private theorem houses {F : Fin 2 → _} {j : Fin 2 → _} {τ b c : Fin 2 → ℝ} {u : I → ℝ} {D δ : ℝ} (time : ∀ i, 𝓕.Timed (F i) (j i) (τ i))
    (f : ∀ i, 𝓕.Even (F i) (Pi.single i D)) (x : 𝓕.Even X b) (t : 𝓕.IsPad T κ c) (u0 : ∀ n, 0 < u n) (ax : ∀ i, 𝓕.Absorbed (X * F i) u)
    (at' : ∀ i, 𝓕.Absorbed (T * F i) κ) (both : 𝓕.Absorbed (T * X) κ) (wx : ∀ i, τ i * D < b i) (wt : ∀ i, τ i * D < c i) (d0 : 0 < δ) (de : δ < ε) (e1 : ε < 1 / 2)
    (fx : ∃ Λ ≥ 0, (1 + τ 0 + τ 1) * ∏ i, b i ≤ 𝓕.hullIn X u Λ + δ * ∏ i, (b i - τ i * D)) (ft : (1 + τ 0 + τ 1) * ∏ i, c i ≤ ∏ i, c i + δ * ∏ i, (c i - τ i * D))
    (fills : ∏ i, (c i + b i - τ i * D) < (∏ i, c i) * (1 - δ) + ε ^ 2 * (∏ i, (c i - τ i * D)) / 2)
    (room : ∀ᶠ n in 𝓕.𝒰, 2 * (X n).size / (ε * (X n).rank) / ∏ i, (c i - τ i * D) ≤ κ n) : 𝓕.EmbedsInSubsystems (32 * ε) T κ X := by
  have p := t.unit_pos
  have e0 := d0.trans de
  have c0 := Finset.prod_pos (s := .univ) fun i _ => t.pos i
  have m0 := Finset.prod_pos (s := .univ) fun i _ => sub_pos.2 (wt i)
  have m1 := Finset.prod_pos (s := .univ) fun i _ => sub_pos.2 (wx i)
  obtain ⟨Λ, l, fx⟩ := fx
  obtain ⟨_, _, σ, C', C, c₀, c₁, cut, flat⟩ := exists_cuts (ε := δ) time f t.box.even at' p wt (by linarith) c0.le (by rwa [t.full])
  obtain ⟨_, _, ρ, G', G, g₀, g₁, gut, share⟩ := exists_cuts time f x ax u0 wx (by linarith) l fx
  replace share : 1 - δ ≤ ρ := by
    have r : 0 < ρ := gut.nonneg.lt_of_ne (by rintro rfl; nlinarith)
    exact le_of_mul_le_mul_right (share.trans (by grw [hullIn_le (gut.over_left r) u0 m1.le])) m1
  generalize ∏ i, (c i - τ i * D) = μ at *
  obtain ⟨η, η0, lim, h⟩ := exists_slow_pos fun η e => (c₀.cut η e).and ((c₁.cut η e).and ((g₀.cut η e).and (g₁.cut η e)))
  obtain ⟨R, h⟩ := (Filter.skolem (F := (𝓕.𝒰 : Filter I))).1 (show ∀ᶠ n in 𝓕.𝒰, ∃ R, IsRoof (𝓕.const n) (T n) (X n) (C n) (G n) R ∧
      ∀ i, Sys.IsCut (𝓕.const n) (F i n) (j i n) (2 * η n) R (T n * X n) by
    filter_upwards [h, eventually_all.2 fun i => (f i).over, cut.over, x.over] with n ⟨a, b, c, d⟩ f v x
    exact exists_isRoof_isCut (F := (F · n)) (j := (j · n)) a b c d (𝓕.term n).rich (fun i => (f i).source) v.source x.source (η0 n).le)
  obtain ⟨s, roof⟩ : ∃ s, ∀ i, 𝓕.IsCut (F i) (j i) s R (T * X) := ⟨_, fun i => ⟨cut.over.mul x.over,
    fun θ e => by filter_upwards [h, lim.eventually_le_const (half_pos e)] with n h l using (h.2 i).mono (by linarith),
    𝓕.tendsto_lim (h.mono fun n h => ⟨div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _), div_le_one_of_le₀ (h.2 0).isSub.rank_le (Sys.rank_nonneg _)⟩)⟩⟩
  obtain ⟨L, big, few⟩ := ((eventually_ge_atTop (∏ i, c i)).and ((tendsto_id.const_mul_atTop (half_pos e0)).eventually_gt_atTop (∏ i, (c i + b i - τ i * D)))).exists
  have l0 := c0.trans_le big
  have bound : s * 𝓕.hullIn R κ L ≤ ∏ i, (c i + b i - τ i * D) := by
    have n : 0 ≤ ∏ i, (c i + b i - τ i * D) := Finset.prod_nonneg fun i _ => by linarith [wx i, t.pos i]
    obtain rfl | s0 := (roof 0).nonneg.eq_or_lt
    · rwa [zero_mul]
    have := hullIn_le_of_cuts roof time f s0 (t.box.even.mul x) both p l0.le
    simp only [Pi.single_eq_same, Pi.add_apply] at this
    grw [this, hullIn_le ((roof 0).over_left s0) p n]
    exact mul_le_of_le_one_left n (((roof 0).share_le (time 0)).trans (by simpa using (time 0).nonneg))
  obtain ⟨d, pos, small⟩ := Degree.exists_small id (lt_min (sub_pos.2 fills) (mul_pos (sub_pos.2 de) m0))
  rw [lt_min_iff, id] at small
  have top := tendsto_hullIn cut.over p l0.le
  rw [t.hullIn_eq l0.le, min_eq_left big] at top
  refine ⟨d, pos, ?_⟩
  filter_upwards [h, cut.over, x.over, room, (tendsto_raw_hullIn cut p m0.le).eventually_const_le (show (1 - ε) * μ + d < _ by linarith),
    gut.share.eventually_const_le (show 1 - ε < _ by linarith), (tendsto_raw_hullIn (roof 0) p l0.le).eventually_le_const (bound.trans_lt few),
    (tendsto_raw_hullIn (roof 0) p l0.le).eventually_lt ((top.mul gut.share).add_const (ε ^ 2 * μ / 2 - d)) (by linarith [mul_le_mul_of_nonneg_left share c0.le])]
    with n h v x room flat share few fills K sub codim
  have k := p n
  have v0 := v.pos
  have x0 := x.pos
  have old := (𝓕.term n).rich.swaps_iff_le_exchangeable.1 (𝓕.term n).swaps
  rw [Pi.mul_apply, Sys.rank_mul] at few fills
  rw [le_div_iff₀ (by positivity)] at flat share
  rw [div_le_iff₀ (by positivity), id] at few
  rw [div_le_iff₀' m0, div_le_iff₀ (by positivity)] at room
  refine h.1.embeds (𝓕.term n).rich (v.mono le_rfl old) (x.mono le_rfl old) sub codim e0 e1 (mul_pos m0 k) (mul_pos l0 k) (by linarith) share ?_ (by linarith) room
  grw [((div_lt_iff₀ (by positivity)).1 fills).le, v.raw_eq_rank_mul_hull]
  exact le_of_eq (by field_simp; ring)

private theorem near {f g : ℝ → ℝ} (h : f 0 < g 0) (a : Continuous f := by fun_prop) (b : Continuous g := by fun_prop) : ∀ᶠ t in 𝓝[>] 0, f t < g t :=
  (a.continuousAt.eventually_lt b.continuousAt h).filter_mono nhdsWithin_le_nhds

private theorem houses_of_pos (x : 𝓕.Even X a) (full : ∏ i, a i ≤ 𝓕.hull X (∏ i, a i)) (p : ∀ i, 0 < a i) (l : ∀ i, a i < z) (e0 : 0 < ε) (e1 : ε < 1 / 2) :
    ∃ Y, 𝓕.Over Y ∧ ∀ {T κ}, 𝓕.IsPad T κ (fun _ => z) → 𝓕.Absorbed (T * Y) κ → 𝓕.EmbedsInSubsystems (2 * (32 * ε)) T κ X := by
  have a0 := (Finset.prod_pos (s := .univ) fun i _ => p i).le
  obtain ⟨δ, d0 : 0 < δ, de, da, fills⟩ := (eventually_mem_nhdsWithin.and ((near (f := fun δ => δ) (g := fun _ => ε) e0).and
    ((eventually_all.2 fun i => near (f := fun δ => δ) (g := fun _ => a i) (p i)).and
    (near (f := fun δ => (z + δ) ^ 2) (g := fun δ => z ^ 2 * (1 - δ) + ε ^ 2 * (∏ i, (z - (a i - δ))) / 2) (by simp [l, e0]))))).exists
  have wt (i) : a i - δ < z := by linarith [l i]
  obtain ⟨y, y0 : 0 < y, fx, ft, fills⟩ := (eventually_mem_nhdsWithin.and
    ((near (f := fun y => (1 + (a 0 - δ) * y + (a 1 - δ) * y) * ∏ i, (y + a i)) (g := fun y => ∏ i, a i + δ * ∏ i, (y + a i - (a i - δ))) (by simp [d0])).and
    ((near (f := fun y => (1 + (a 0 - δ) * y + (a 1 - δ) * y) * ∏ _ : Fin 2, z) (g := fun _ => ∏ _ : Fin 2, z + δ * ∏ i, (z - (a i - δ))) (by simp [d0, wt])).and
    (near (f := fun y => ∏ i, (z + (y + a i) - (a i - δ))) (g := fun _ => (∏ _ : Fin 2, z) * (1 - δ) + ε ^ 2 * (∏ i, (z - (a i - δ))) / 2) (by simpa [sq, add_sub_assoc] using fills))))).exists
  choose F f using fun i => 𝓕.exists_axis i (inv_pos.2 y0).le
  choose j time using fun i => exists_timed (f i).even.over ((f i).even.thin (by simp [y0.ne'])) (mul_pos (sub_pos.2 (da i)) y0).le
  obtain ⟨S, u, s, ab⟩ := exists_isPad (fun i => x.over.mul (f i).even.over) fun _ => y0
  obtain ⟨Z, oz, room⟩ := 𝓕.exists_large_unit fun n => 2 * ((S * X) n).size / (ε * ((S * X) n).rank) / ∏ i, (z - (a i - δ))
  have even := s.box.even.mul x
  obtain ⟨Y, o, all⟩ := exists_absorbed_all (X := Sum.elim F ![S * X, Z]) (Sum.rec (fun i => (f i).even.over) (Fin.forall_fin_two.2 ⟨even.over, oz⟩))
  refine ⟨Y, o, fun t h => (houses time (fun i => (f i).even) even t s.unit_pos (fun i => mul_assoc S X _ ▸ (ab i).1) (fun i => all t h (.inl i)) (all t h (.inr 0))
    ?_ ?_ d0 de e1 ⟨_, a0, ?_⟩ ?_ ?_ ?_).of_mul s.box.even.over⟩ <;> simp only [mul_inv_cancel_right₀ y0.ne', Pi.add_apply]
  exacts [fun i => by linarith, wt, by linarith [s.hull_le x.over a0], ft.le, fills, room t (all t h (.inr 1))]

theorem Even.exists_houses (x : 𝓕.Even X a) (full : ∏ i, a i ≤ 𝓕.hull X (∏ i, a i)) (l : ∀ i, a i < z) :
    ∃ Y, 𝓕.Over Y ∧ ∀ {T κ}, 𝓕.IsPad T κ (fun _ => z) → 𝓕.Absorbed (T * Y) κ → ∀ ε > 0, 𝓕.EmbedsInSubsystems ε T κ X := by
  obtain ⟨B, b, o, x, full, p, l⟩ : ∃ B b, 𝓕.Over B ∧ 𝓕.Even (B * X) b ∧ ∏ i, b i ≤ 𝓕.hull (B * X) (∏ i, b i) ∧ (∀ i, 0 < b i) ∧ ∀ i, b i < z := by
    by_cases! p : ∀ i, 0 < a i
    · exact ⟨1, a, .one, by rw [one_mul]; exact ⟨x, full, p, l⟩⟩
    obtain ⟨i, p⟩ := p
    obtain ⟨δ, d0 : 0 < δ, h⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun i => near (f := (· + a i)) (g := fun _ => z) (by simp [l]))).exists
    obtain ⟨B, b⟩ := 𝓕.exists_box fun _ => d0.le
    have v := b.mul (x.box (i := i + 1) fun j n => (show i = j by omega) ▸ p.antisymm (x.nonneg i))
    exact ⟨B, _, b.even.over, v.even, by rw [v.hull_eq (Finset.prod_nonneg fun i _ => v.even.nonneg i), min_self], fun i => add_pos_of_pos_of_nonneg d0 (x.nonneg i), h⟩
  obtain ⟨η, -, m, lim⟩ := exists_seq_strictAnti_tendsto' (one_half_pos (α := ℝ))
  choose Z oz h using fun j => houses_of_pos x full p l (m j).1 (m j).2
  obtain ⟨Y, y, all⟩ := exists_absorbed_all oz
  refine ⟨Y, y, fun t a ε e => ?_⟩
  obtain ⟨j, le⟩ := (lim.eventually_le_const (show 0 < ε / 128 by positivity)).exists
  exact ((h j t (all t a j)).of_mul o).mono (by linarith)

theorem Box.exists_houses (x : 𝓕.Box X a) (l : ∀ i, a i < z) : ∃ Y, 𝓕.Over Y ∧ ∀ {T κ}, 𝓕.IsPad T κ (fun _ => z) → 𝓕.Absorbed (T * Y) κ → ∀ ε > 0, 𝓕.EmbedsInSubsystems ε T κ X :=
  x.even.exists_houses (by rw [x.hull_eq (Finset.prod_nonneg fun i _ => x.even.nonneg i), min_self]) l

theorem Box.exists_embeds (x : 𝓕.Box X a) (l : ∀ i, a i < z) : ∃ Y, 𝓕.Over Y ∧ ∀ T κ, 𝓕.IsPad T κ (fun _ => z) → 𝓕.Absorbed (T * Y) κ →
    ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Sys.Embeds (𝓕.const n) ε (X n) (T n) := (x.exists_houses l).imp fun _ h => ⟨h.1, fun _ _ t a ε e => (h.2 t a ε e).embeds t⟩

theorem Even.embeds (x : 𝓕.Even X a) (full : ∏ i, a i ≤ 𝓕.hull X (∏ i, a i)) (l : ∀ i, a i < z) (e : 0 < ε) :
    ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in (𝓕.term n).pads (z * 𝓕.unit n), Sys.Embeds (𝓕.const n) ε (X n) p.1 :=
  have ⟨_, y, h⟩ := x.exists_houses full l
  eventually_pads (fun _ : Unit => y) ((x.nonneg 0).trans_lt (l 0)) fun _ _ t a _ => (h t (a ()) ε e).embeds t

end Maass.Varieties
