import Gln.GaussianModel.RankTwo.Descent.Frames.ShortCuts
import Gln.GaussianModel.MaassForms.Variety.Cut.Rulings

namespace RankTwoForms.Descent.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Lin.Sub Filter Topology
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X Y M S T V : ∀ n, Sys (Ω n)} {κ κ' : I → ℝ} {a b : Fin 2 → ℝ} {σ c Λ ε η : ℝ}

variable (𝓕) in
structure HasShare (σ : ℝ) (Y X : ∀ n, Sys (Ω n)) : Prop where
  pos : 0 < σ
  whole : 𝓕.Over X
  sub : ∀ᶠ n in 𝓕.𝒰, (Y n).IsSub (𝓕.const n) (X n)
  share : Tendsto (fun n => (Y n).rank / (X n).rank) 𝓕.𝒰 (𝓝 σ)

namespace HasShare
variable (h : HasShare 𝓕 σ Y X)
include h

theorem half : ∀ᶠ n in 𝓕.𝒰, (Y n).IsSub (𝓕.const n) (X n) ∧ σ / 2 * (X n).rank ≤ (Y n).rank := by
  filter_upwards [h.sub, h.whole, h.share.eventually_const_le (half_lt_self h.pos)] with n s o l using ⟨s, (le_div_iff₀ o.pos).1 l⟩

theorem «over» : 𝓕.Over Y := h.whole.of_share (half_pos h.pos) h.half

theorem mul_right (m : 𝓕.Over M) : HasShare 𝓕 σ (Y * M) (X * M) :=
  ⟨h.pos, h.whole.mul m, (h.sub.and m).mono fun _ h => h.1.mul_right h.2.source, h.share.congr' (m.mono fun n o => by simp [mul_div_mul_right _ _ o.pos.ne'])⟩

theorem mul_left (m : 𝓕.Over M) : HasShare 𝓕 σ (M * Y) (M * X) := by simpa only [mul_comm M] using h.mul_right m

variable [∀ n, Complete (Ω n)]

theorem tendsto (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) : Tendsto (fun n => (Y n).raw (𝓕.const n) (Λ * κ n) / (κ n * (X n).rank)) 𝓕.𝒰 (𝓝 (σ * 𝓕.hullIn Y κ Λ)) :=
  (h.share.mul (tendsto_hullIn h.over p l)).congr' (h.sub.mono fun n s => by simp only [← Sys.rank_mul_hull s.source (mul_nonneg l (p n).le)]; ring)

theorem hullIn_le {μ : ℝ} (x : 𝓕.Even X a) (o : 𝓕.Absorbed X κ) (p : ∀ n, 0 < κ n) (m : ∏ i, a i ≤ μ) (l : 0 ≤ Λ) : 𝓕.hullIn Y κ Λ ≤ 𝓕.hullIn Y κ μ := by
  obtain le | le := le_total Λ μ
  · exact hullIn_mono h.over p l le
  have := hullIn_sub_le x.over (half_pos h.pos) h.half p ((Finset.prod_nonneg fun i _ => x.nonneg i).trans m) le
  rw [o.even p x m, o.even p x (m.trans le)] at this
  nlinarith [h.pos]

theorem hull_le_erase {w : ℝ} {i} (x : 𝓕.Even X a) (lt : a i < w) (l : 0 ≤ Λ) (e : 0 < ε) :
    𝓕.hull Y Λ ≤ w * (𝓕.hullOver (.erase .univ i) Y (2 * (1 + a (i + 1))) + ε) := by
  have a0 := x.nonneg i
  have a1 := x.nonneg (i + 1)
  obtain ⟨D, big, f⟩ := ((eventually_ge_atTop (1 + a i)).and (eventually_hullOver_le (Λ := 2 * (1 + a (i + 1))) (Finset.mem_univ i) h.over (by positivity) e)).exists
  have d0 : 0 < D := by linarith
  have w0 : 0 < w := by linarith
  obtain ⟨F, v⟩ := 𝓕.exists_axis i d0.le
  obtain ⟨j, t⟩ := exists_timed v.even.over (v.even.thin (by simp [d0.ne'])) (div_pos w0 d0).le
  refine le_trans (b := w / D * 𝓕.hullOver .univ (Y * F) (D * (2 * (1 + a (i + 1))))) ?_ (by grw [f F v]; exact le_of_eq (by field_simp))
  refine ge_of_tendsto ((tendsto_hullOver _ (h.over.mul v.even.over) (by positivity)).const_mul _) ?_
  filter_upwards [eventually_absorbed_sys_mul _ (x.over.mul v.even.over), eventually_width_le_of_mem .univ one_pos, eventually_width_le_of_mem .univ (half_pos (sub_pos.2 lt))] with S ab one small
  have k := h.mul_left S.over
  obtain ⟨ρ, C, c, le⟩ := exists_cut (μ := D * (2 * (1 + a (i + 1)))) t k.over S.κ_pos (by positivity) l
    ((k.mul_right v.even.over).hullIn_le ((S.even.mul x).mul v.even) (mul_assoc S.sys X F ▸ ab) S.κ_pos (by
      have := S.width_pos (i + 1)
      calc _ = (S.width i + a i + D) * (S.width (i + 1) + a (i + 1)) := by fin_cases i <;> simp [mul_comm]
        _ ≤ _ := by grw [one i (by simp), one _ (by simp), big]; linarith) (by positivity))
  obtain rfl | r0 := c.nonneg.eq_or_lt
  · simpa [mul_assoc] using (S.isPad.hull_le h.over l).trans le
  have cut : 𝓕.IsCut F j (ρ * σ) C (S.sys * X) := ⟨k.whole,
    fun η e => by filter_upwards [c.cut η e, k.sub, v.even.over] with n h s o using isCut_of_sub h s (𝓕.term n).rich o.source e.le,
    (c.share.mul k.share).congr' (c.over.mono fun n o => div_mul_div_cancel₀ o.pos.ne')⟩
  have := (deg_nonneg C i).trans (cut.deg_le t (mul_pos r0 h.pos) (S.even.mul x) v.even i)
  simp [d0.ne'] at this
  linarith [small i (by simp)]

theorem exists_le_axis {δ t : ℝ} {i} (x : 𝓕.Even X a) (p : 0 < a i) (v : 𝓕.Box V (Pi.single i δ)) (l : 0 ≤ Λ) (le : t ≤ 𝓕.hull Y Λ) :
    ∃ L ≥ 0, (1 + δ / a i) * t ≤ 𝓕.hull (Y * V) L := by
  have d : 0 ≤ δ := by simpa using v.even.nonneg i
  have := x.nonneg (i + 1)
  have n := newton (Λ' := 2 * (1 + a (i + 1))) (Finset.mem_univ i) h.over v l (by positivity)
  rw [hullOver_univ h.over l, hullOver_univ (h.over.mul v.even.over) (by positivity)] at n
  refine ⟨_, by positivity, le_trans ?_ n⟩
  have := Degree.le_of_small (b := a i * 𝓕.hullOver (.erase .univ i) Y (2 * (1 + a (i + 1)))) _ fun ε e => le.trans (h.hull_le_erase x (lt_add_of_pos_right (a i) e) l e)
  rw [← div_le_iff₀' p] at this
  linear_combination le + δ * this

theorem exists_le_box (x : 𝓕.Even X a) (p : ∀ i, 0 < a i) (v : 𝓕.Box V b) (l : 0 ≤ Λ) : ∃ L ≥ 0, (∏ i, (1 + b i / a i)) * 𝓕.hull Y Λ ≤ 𝓕.hull (V * Y) L := by
  obtain ⟨W, w, e⟩ := v.exists_factors
  have box (i) := (w i).box (i := i) (by simp +contextual)
  obtain ⟨L, l, le⟩ := h.exists_le_axis x (p 0) (box 0) l le_rfl
  obtain ⟨L, l, le⟩ := (h.mul_right (w 0).over).exists_le_axis (x.mul (w 0)) (by simpa using p 1) (box 1) l le
  rw [← hullOver_univ ((h.over.mul (w 0).over).mul (w 1).over) l, hullOver_congr (Y := V * Y) (e.mono fun n e => by simp [← e, mul_rotate (Y n)]),
    hullOver_univ (v.even.over.mul h.over) l] at le
  exact ⟨L, l, le.trans_eq' (by simp; ring)⟩

end HasShare

variable [∀ n, Complete (Ω n)]

theorem eventually_tame (t : 𝓕.IsPad T κ a) (s : 𝓕.IsPad S κ' b) (e0 : 0 < η) (e1 : η ≤ 1 / 4) : ∀ᶠ n in 𝓕.𝒰, letI ρ := κ' n / κ n * (S n).rank
    ∀ Y : Sys (Ω n), Y.IsSub (𝓕.const n) (T n) → 0 < Y.rank → ∀ L > 0, (Y * S n).raw (𝓕.const n) L ≤ L * (η ^ 2 / 3 * ((T n).rank * (S n).rank)) → ∀ θ,
      ∃ (X : Sys (Ω n)) (z : ℝ), X.IsSub (𝓕.const n) Y ∧ z ≤ η ^ 2 / 3 * ((T n).rank * (S n).rank) ∧ Petridis.Tame (𝓕.const n) (S n) z ((1 - 2 * η + θ) * ρ) X ∧
        ρ * ((1 - 2 * η) * ((1 - 3 * η) * (∏ i, a i) * (κ n * (T n).rank) - ((T n).size - Y.size)) + θ * (Y.size - X.size)) ≤ (Y * S n).raw (𝓕.const n) L := by
  have a0 := Finset.prod_pos (s := .univ) fun i _ => t.pos i
  have b0 := Finset.prod_pos (s := .univ) fun i _ => s.pos i
  have ot := t.box.even.over
  have os := s.box.even.over
  obtain ⟨M, m, om, m0, hi, lo⟩ := Stable.exists_free t .univ
  simp only [Finset.compl_univ, Finset.prod_empty] at hi
  have tm {Λ} (l : 0 ≤ Λ) := tendsto_hullIn (ot.mul om) (fun n => mul_pos (t.unit_pos n) (m0 n)) l
  have inc := (tm (Λ := 2 * 3) (by simp)).sub (tm zero_le_one)
  rw [hi _ (by norm_num), sub_self] at inc
  filter_upwards [ot, os, om, Stable.eventually_le_hull ot t.unit_pos a0.le ((mul_lt_of_lt_one_left a0 (sub_lt_self 1 e0)).trans_eq t.full.symm),
    inc.eventually_le_const (pow_pos e0 2), Stable.eventually_le_hull (os.mul om) (fun n => mul_pos (s.unit_pos n) (div_pos (m0 n) b0)) (by positivity)
      ((mul_lt_of_lt_one_left b0 (sub_lt_self 1 e0)).trans_le (lo s))] with n ot os om full hi lo Y y pos L l few θ
  have := t.unit_pos n; have := s.unit_pos n; have := m0 n; have t0 := ot.pos; have s0 := os.pos
  obtain ⟨K, k, cost, -⟩ := Sys.exists_minimiser (Sys.source_mem_mul y.source os.source) l.le
  obtain ⟨X, X', x, x', slow, tame, count⟩ := Petridis.exists_tame (𝓕.term n).rich (y.over ot pos).top os.top k ((1 - 2 * η) * (κ' n / κ n) * (S n).rank)
    ((1 - 2 * η + θ) * (κ' n / κ n * (S n).rank))
  have small : K.rank ≤ η ^ 2 / 3 * ((T n).rank * (S n).rank) := le_of_mul_le_mul_left (by linarith [k.size_le]) l
  have share := Petridis.Tame.rank_le (ζ := K.rank / ((T n).rank * (S n).rank)) (P := 3) (v := κ n * m n) (by rwa [mul_assoc _ (T n).rank, div_mul_cancel₀ _ (by positivity)])
    (𝓕.term n).rich (x.trans y) ot.top os.top om.top e0 e1 (show 0 < κ' n / κ n by positivity) (by positivity) (by simp) (by grw [small]; exact le_of_eq (by field_simp))
    (by rw [mul_comm (M n)]; convert lo using 1; field_simp; congr 1; simp only [Fintype.card_fin]; field)
    (by rwa [← sub_div, div_le_iff₀ (by positivity), sub_le_iff_le_add', one_mul] at hi)
  have h := (x.trans y).cost_raw_le_size_sub_add_mul_rank (Λ := (∏ i, a i) * κ n) (by positivity)
  grw [ot.raw_eq_rank_mul_hull, ← full, share] at h
  have : 0 ≤ 1 - 2 * η := by linarith
  exact ⟨X', _, x', small, tame, by linear_combination (1 - 2 * η) * (κ' n / κ n * (S n).rank) * h + count - cost + L * K.rank_nonneg⟩

theorem HasShare.exists_le_hull {m : ℝ} (h : HasShare 𝓕 σ Y T) (t : 𝓕.IsPad T κ a) (codim : ∀ᶠ n in 𝓕.𝒰, (T n).size - (Y n).size ≤ c * (κ n * (T n).rank))
    (lt : m < ∏ i, a i - c) : ∃ Λ ≥ 0, m ≤ σ * 𝓕.hull Y Λ := by
  obtain ⟨η, e0, e⟩ := Degree.exists_small (fun η => max (η - 1 / 4) (m - (1 - 2 * η) * ((1 - 3 * η) * ∏ i, a i - c))) (b := 0) (by simpa using lt)
  simp only [max_lt_iff, sub_neg] at e
  obtain ⟨Λ, l, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.atTop_mul_const (show 0 < η ^ 2 / 3 by positivity)).eventually_ge_atTop m)).exists
  refine ⟨Λ, l.le, hullOver_univ h.over l.le ▸ ge_of_tendsto' ((tendsto_hullOver .univ h.over l.le).const_mul σ) fun S => ?_⟩
  rw [S.unit_univ, mul_comm S.sys]
  refine ge_of_tendsto ((h.mul_right S.over).tendsto S.κ_pos l.le) ?_
  filter_upwards [eventually_tame t S.isPad e0 e.1.le, h.sub, h.over, h.whole, S.over, codim] with n f sub y o s codim
  have := t.unit_pos n; have := S.κ_pos n; have := o.pos; have := s.pos
  rw [Pi.mul_apply T, Sys.rank_mul, le_div_iff₀ (by positivity)]
  refine le_of_not_gt fun few => few.not_ge ?_
  obtain ⟨X, z, -, -, -, le⟩ := f _ sub y.pos (Λ * S.κ n) (by positivity) (few.le.trans (by grw [big]; exact le_of_eq (by simp only [id]; ring))) 0
  have : 0 ≤ 1 - 2 * η := by linarith
  refine le_trans ?_ le
  grw [codim, e.2]
  exact le_of_eq (by field_simp; ring)

end RankTwoForms.Descent.Frames
