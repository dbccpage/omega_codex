import Gln.GaussianModel.RankTwo.Descent.Frames.EmbeddingLemmaFamily
import Gln.GaussianModel.RankTwo.Descent.Frames.Growth

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Hulls Filter Topology Varieties RankTwoForms.Descent.Frames

theorem Sys.spanned_of_growth {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {X V : Sys Ω} {ρ ε δ L : ℝ} (r : k.Rich) (x : X.Over k F) (v : V.Over k F) (r0 : 0 ≤ ρ)
    (d0 : 0 < δ) (l : 0 < L) (few : (X * V).raw k L ≤ L * (ε * (X.rank * V.rank)))
    (h : ∀ Y : Sys Ω, Y.IsSub k X → (X * V).raw k L ≤ (Y * V).raw k L + ρ * V.rank * (X.size - Y.size) + δ / 2 * (X.rank * V.rank)) : Spanned k ρ ε δ X V := by
  rintro S T R N A N' A' c sub d n a n' a' rfl rfl
  obtain ⟨kn, -, x⟩ := over_sys.1 x
  obtain ⟨km, -, v⟩ := over_sys.1 v
  obtain ⟨K, m, on⟩ : ∃ K, IsMinimiser k L (N ⊓ N') (A ⊔ A') K ∧ On (S ∪ T) K := ⟨_, isMinimiser (k.inf kn km) l.le _, on_minimiser l.le (by sites) (by sites)⟩
  simp only [sys_mul_of_disjoint (d.mono_left sub) n a n' a', raw_sys_eq_unnormalisedHull, rank_sys, size_sys] at few h
  have small := le_of_mul_le_mul_left (m.mul_share_le.trans few) l
  obtain le | le := le_total (rk N') (ρ * exc N' A')
  · exact ⟨N', K, km, m.mem, le_rfl, m.le, by sites, on, le, small, (excess_eq_zero₂.2 le_sup_left).trans_le (by positivity)⟩
  obtain ⟨W, w, o, o'⟩ := exists_sites N' A'
  have e0 : 0 < δ / 4 * (exc N A * exc N' A') := by positivity
  obtain ⟨Q, U, C, ku, ru, q, hall, j⟩ := exists_isHall (J := fun _ : Unit => K) r (w.mono Set.inter_subset_left) c km (On.inter o n') (by positivity) le e0 fun _ => le_baseConstantPart m.mem
  obtain ⟨-, J, j, near⟩ := j ()
  have := hall.on_sites
  refine ⟨U, K, ku, m.mem, hall.le, m.le, by sites, on, ru.le, small, ?_⟩
  have key := hall.near (X := N) (by sites) j K
  have e (Q : Ω.Sub Unit) : Q.pow Unit = Q := by ext x; simp
  simp only [hallRank, e, ru] at key
  have grow := h _ (isSub_sys (hallSub_mem (S := W ∩ T) (r := ρ * exc N' A') km kn m.mem) hallSub_le A)
  grw [sys_mul (hallSub_off (by sites)) (by sites) (by sites) (by sites), raw_sys_eq_unnormalisedHull, size_sys, m.eq, rawHull_le l.le m.mem] at grow
  rw [sup_comm, exc_sup_eq_sub_of_le (inf_le_inf_left _ hall.le)]
  linarith [mul_le_mul_of_nonneg_left (rk_le_one N) e0.le]

namespace Varieties
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {B X T T' : ∀ n, Sys (Ω n)} {κ κ' : I → ℝ} {a : Fin 2 → ℝ} {x y Λ : ℝ}

theorem IsPad.hull_le_of_houses (t : 𝓕.IsPad T κ a) (b : 𝓕.Over B) (h : ∀ ε > 0, 𝓕.EmbedsInSubsystems ε T κ B) (x : 𝓕.Over X) (l : 0 ≤ Λ) :
    𝓕.hull (B * X) Λ ≤ 𝓕.hullIn (T * X) κ Λ := by
  have a0 := Finset.prod_pos (s := .univ) fun i _ => t.pos i
  have o := t.box.even.over
  refine Degree.le_of_small (fun ε => (1 + ε) * 𝓕.hullIn (T * X) κ Λ + 5 * ε * Λ) fun ε e => ?_
  obtain ⟨c, c0, h⟩ := h ε e
  obtain ⟨η, e0, small⟩ := Degree.exists_small (fun η => max (max (η - 1 / 4) (η ^ 2 / 3 - ε)) (6 * η * ∏ i, a i - ε * min c (ε * ∏ i, a i))) (b := 0)
    (by simp [-Fin.prod_univ_two, e, c0, a0])
  simp only [max_lt_iff, sub_neg] at small
  have L0 : 0 < (1 + η) * (∏ i, a i) / (η ^ 2 / 3) := by positivity
  obtain ⟨S, few⟩ := ((tendsto_hullOver .univ o L0.le).eventually_lt_const ((t.box.hullOver_eq L0.le).trans_lt (min_lt_of_left_lt (lt_mul_left a0 (lt_add_of_pos_right 1 e0))))).exists
  rw [S.unit_univ, mul_comm S.sys] at few
  refine (S.isPad.hull_le (b.mul x) l).trans (le_of_tendsto_of_tendsto (tendsto_hullIn (S.over.mul (b.mul x)) S.κ_pos l)
    (((tendsto_hullIn (o.mul x) t.unit_pos l).const_mul _).add_const _) ?_)
  filter_upwards [h, eventually_tame t S.isPad e0 small.1.1.le, o, S.over, b, x, Stable.eventually_hull_le (o.mul S.over) S.κ_pos L0.le few,
    Stable.eventually_le_hull o t.unit_pos a0.le ((mul_lt_of_lt_one_left a0 (sub_lt_self 1 e)).trans_eq t.full.symm)] with n h f o s b x few full
  have u := t.unit_pos n; have v := S.κ_pos n; have t0 := o.pos; have s0 := s.pos; have x0 := x.pos
  generalize ∏ i, a i = μ at *
  simp only [Pi.mul_apply] at few ⊢
  obtain ⟨K, z, k, rel, tame, count⟩ := f _ (.refl o.source) t0 _ (mul_pos L0 v) (by grw [(o.mul s).raw_eq_rank_mul_hull, Sys.rank_mul, few]; exact le_of_eq (by field_simp)) ε
  have codim : (T n).size - K.size ≤ min c (ε * μ) * (κ n * (T n).rank) := by
    grw [(o.mul s).raw_eq_rank_mul_hull, Sys.rank_mul, few, show (T n).rank * (S.sys n).rank * ((1 + η) * μ * S.κ n) = S.κ n / κ n * (S.sys n).rank * ((1 + η) * μ * (κ n * (T n).rank)) by field_simp,
      mul_le_mul_iff_right₀ (by positivity)] at count
    exact le_of_mul_le_mul_left (by linear_combination count + κ n * (T n).rank * small.2.le + 6 * μ * κ n * (T n).rank * sq_nonneg η) e
  have share : (1 - 2 * ε) * (T n).rank ≤ K.rank := by
    have := k.cost_raw_le_size_sub_add_mul_rank (mul_pos a0 u).le
    grw [o.raw_eq_rank_mul_hull, ← full, codim, min_le_right] at this
    exact le_of_mul_le_mul_left (by linarith) (mul_pos a0 u)
  have covers : K.rank * (S.sys n * (B n * X n)).hull (𝓕.const n) (Λ * S.κ n) ≤ K.rank * ((K * X n * S.sys n).hull (𝓕.const n) (Λ * S.κ n) + 2 * ε * (Λ * S.κ n)) := by
    obtain z | z := K.rank_nonneg.eq_or_lt
    · simp [← z]
    rw [← mul_rotate', mul_assoc K]
    exact mul_le_mul_of_nonneg_left (by simpa only [mul_rotate' (X n)] using (mul_rotate' (S.sys n) (B n) (X n)) ▸ (h K k (by grw [codim, min_le_left])).covers (𝓕.term n).rich b (k.over o z) _ (x.mul s).top (Λ * S.κ n) (by positivity)) z.le
  obtain ⟨Y, y, cost, -⟩ := Sys.exists_minimiser (Sys.source_mem_mul k.source x.source) (mul_nonneg l u.le)
  have key : K.rank * (K * X n * S.sys n).hull (𝓕.const n) (Λ * S.κ n) ≤ (T n).rank * (S.κ n * ((1 + ε) * ((T n * X n).hull (𝓕.const n) (Λ * κ n) / κ n) + ε * Λ)) := by
    have top := cost ▸ (k.mul_right x.source).raw_le_raw (mul_nonneg l u.le)
    have := tame _ Y x.top y _ (mul_nonneg l v.le)
    have y0 := Y.rank_nonneg
    have d0 := sub_nonneg.2 y.size_le
    simp only [Sys.rank_mul, (o.mul x).raw_eq_rank_mul_hull] at this top
    grw [Sys.hull_le (Sys.source_mem_mul y.source s.source) (by positivity), rel, small.1.2.le] at this
    refine le_of_mul_le_mul_left ?_ (mul_pos x0 s0)
    linear_combination (norm := exact le_of_eq (by field_simp; ring)) this + (1 + ε) * (S.κ n / κ n * (S.sys n).rank) * top + 2 * η * (S.κ n / κ n * (S.sys n).rank) * d0 +
      ε * Λ * S.κ n * (S.sys n).rank * y0
  have less := (s.mul (b.mul x)).hull_le (mul_nonneg l v.le)
  rw [div_le_iff₀ v]
  exact le_of_mul_le_mul_left (by linear_combination covers + key + mul_le_mul_of_nonneg_left less (sub_nonneg.2 k.rank_le) + Λ * S.κ n * share + 2 * ε * Λ * S.κ n * k.rank_le) t0

private theorem growth {b m : ℝ} (t : 𝓕.IsPad T κ fun _ => x) (t' : 𝓕.IsPad T' κ' fun _ => y) (ab : 𝓕.Absorbed (T' * T) κ') (v : 𝓕.Box B fun _ => b)
    (h : ∀ ε > 0, 𝓕.EmbedsInSubsystems ε T' κ' B) (big : (y + x) ^ 2 ≤ Λ) (lt : m < (x + b) ^ 2) : ∀ᶠ n in 𝓕.𝒰, ∀ Y : Sys (Ω n), Y.IsSub (𝓕.const n) (T n) →
      m ≤ (T' n * Y).raw (𝓕.const n) (Λ * κ' n) / (κ' n * (T' n * T n).rank) + (1 + b / x) ^ 2 * (((T n).size - Y.size) / (κ n * (T n).rank)) := by
  have x0 := t.pos 0
  have b0 : 0 ≤ b := v.even.nonneg 0
  have l := (sq_nonneg _).trans big
  have o := t.box.even.over
  have r0 : 0 < (1 + b / x) ^ 2 := by positivity
  rw [show (x + b) ^ 2 = (1 + b / x) ^ 2 * x ^ 2 by field_simp] at lt
  by_contra bad
  simp only [← Ultrafilter.eventually_not, not_forall, not_le, exists_prop] at bad
  obtain ⟨Y, bad⟩ := Filter.skolem.1 bad
  have sub := bad.mono fun _ h => h.1
  have mem : ∀ᶠ n in 𝓕.𝒰, ((T n).size - (Y n).size) / (κ n * (T n).rank) ∈ Set.Icc 0 (m / (1 + b / x) ^ 2) := bad.mono fun n h =>
    ⟨div_nonneg (sub_nonneg.2 h.1.size_le) (mul_nonneg (t.unit_pos n).le (Sys.rank_nonneg _)), (le_div_iff₀' r0).2 (le_of_add_le_of_nonneg_right h.2.le
      (div_nonneg (Sys.unnormalised_nonneg (mul_nonneg l (t'.unit_pos n).le)) (mul_nonneg (t'.unit_pos n).le (Sys.rank_nonneg _))))⟩
  obtain ⟨c, codim, -, le⟩ : ∃ c, Tendsto _ _ (𝓝 c) ∧ c ∈ Set.Icc _ _ := ⟨_, 𝓕.tendsto_lim mem, 𝓕.lim_mem mem⟩
  obtain ⟨σ, share⟩ : ∃ σ, Tendsto (fun n => (Y n).rank / (T n).rank) 𝓕.𝒰 (𝓝 σ) :=
    ⟨_, 𝓕.tendsto_lim (sub.mono fun n h => ⟨div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _), div_le_one_of_le₀ h.rank_le (Sys.rank_nonneg _)⟩)⟩
  have flat := le_of_tendsto_of_tendsto (tendsto_hullIn o t.unit_pos (sq_nonneg x)) (codim.add (share.const_mul (x ^ 2))) (by
    filter_upwards [sub, o] with n s o
    have := t.unit_pos n; have := o.pos
    grw [Sys.hull_eq_div, s.cost_raw_le_size_sub_add_mul_rank (by positivity)]
    exact le_of_eq (by field_simp))
  rw [← div_lt_iff₀' r0] at lt
  simp [t.hullIn_eq (sq_nonneg x)] at flat
  have k : HasShare 𝓕 σ Y T := ⟨pos_of_mul_pos_right (by linarith) (sq_nonneg x), o, sub, share⟩
  obtain ⟨δ, d0, d⟩ := exists_pos_mul_lt (sub_pos.2 lt) 2
  obtain ⟨L, p, first⟩ := k.exists_le_hull (c := c + δ) (m := x ^ 2 - c - 2 * δ) t
    (by filter_upwards [codim.eventually_le_const (lt_add_of_pos_right c d0), o] with n h o using (div_le_iff₀ (mul_pos (t.unit_pos n) o.pos)).1 h) (by simp; linarith)
  obtain ⟨L, p, second⟩ := k.exists_le_box t.box.even t.pos v p
  have k' := k.mul_left t'.box.even.over
  grw [t'.hull_le_of_houses v.even.over h k.over p, k'.hullIn_le (μ := Λ) (t'.box.mul t.box).even ab t'.unit_pos (by simpa) p, Fin.prod_const] at second
  have last := le_of_tendsto ((k'.tendsto t'.unit_pos l).add (codim.const_mul ((1 + b / x) ^ 2))) (bad.mono fun _ h => h.2.le)
  rw [lt_sub_comm, div_lt_iff₀' r0] at d
  linarith [mul_le_mul_of_nonneg_left first r0.le, mul_le_mul_of_nonneg_left second k.pos.le]

theorem IsPad.exists_spanned (t : 𝓕.IsPad T κ fun _ => x) (p : 0 < y) : ∃ Y, 𝓕.Over Y ∧ ∀ T' κ', 𝓕.IsPad T' κ' (fun _ => y) → 𝓕.Absorbed (T' * Y) κ' →
    ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Sys.Spanned (𝓕.const n) ((1 + y / x) ^ 2 * (κ' n / κ n)) ε (ε * κ' n) (T n) (T' n) := by
  have x0 := t.pos 0
  obtain ⟨b, -, m, lim⟩ := exists_seq_strictMono_tendsto' p
  choose B v using fun j => 𝓕.exists_box fun _ => (m j).1.le
  choose Z z h using fun j => (v j).exists_houses fun _ => (m j).2
  obtain ⟨Y, o, all⟩ := exists_absorbed_all (X := fun j : Option ℕ => j.elim T Z) (Option.rec t.box.even.over z)
  refine ⟨Y, o, fun T' κ' t' ab ε e => ?_⟩
  obtain ⟨j, lt⟩ := (((lim.const_add x).pow 2).eventually_const_lt (sub_lt_self _ (show 0 < ε / 4 by positivity))).exists
  obtain ⟨L, big, large⟩ := ((eventually_ge_atTop ((y + x) ^ 2)).and ((tendsto_id.atTop_mul_const e).eventually_ge_atTop ((y + x) ^ 2 + ε / 4))).exists
  have l : 0 < L := lt_of_lt_of_le (by positivity) big
  have even := (t'.box.mul t.box).even
  have few := ((all t' ab none).even (Λ := L) t'.unit_pos even (by simpa)).trans_le (hullIn_le even.over t'.unit_pos (by simp [sq_nonneg]))
  filter_upwards [growth t t' (all t' ab none) (v j) (h j t' (all t' ab (some j))) big lt, t.box.even.over, t'.box.even.over,
    Stable.eventually_hull_le (c := (y + x) ^ 2 + ε / 4) even.over t'.unit_pos l.le (few.trans_lt (by simpa))] with n g o o' few
  have := t.unit_pos n; have := t'.unit_pos n; have := o.pos; have := o'.pos
  rw [Pi.mul_apply, mul_comm (T' n)] at few
  refine Sys.spanned_of_growth (L := L * κ' n) (𝓕.term n).rich o o' (by positivity) (by positivity) (by positivity) ?_ fun K k => ?_
  · grw [(o.mul o').raw_eq_rank_mul_hull, Sys.rank_mul, few, large]; exact le_of_eq (by simp only [id]; ring)
  have g := g K k
  have := sub_nonneg.2 k.size_le; have := (m j).1
  grw [(m j).2.le, Sys.rank_mul, mul_comm _ K] at g
  grw [(o.mul o').raw_eq_rank_mul_hull, Sys.rank_mul, few]
  linear_combination (norm := exact le_of_eq (by field_simp; ring)) κ' n * ((T' n).rank * (T n).rank) * g

end Varieties

theorem Variety.pads_spanned {Ω : Lin} [Tensor Ω] [Complete Ω] {ε : ℝ} (V : Variety Ω (Fin 2)) {x y : ℝ} (x0 : 0 < x) (y0 : 0 < y) (e : 0 < ε) :
    ∀ᶠ p in V.pads x, ∀ᶠ q in V.pads y, Sys.Spanned V.const ((1 + y / x) ^ 2 * (q.2 / p.2)) ε (ε * q.2) p.1 q.1 :=
  V.pads_of_family (fun _ : Unit => .one) x0 fun T κ t _ => by
    obtain ⟨Y, o, h⟩ := t.exists_spanned y0
    simpa using! Varieties.eventually_pads (P := fun n q => Sys.Spanned V.const ((1 + y / x) ^ 2 * (q.2 / κ n)) ε (ε * q.2) (T n) q.1) (fun _ : Unit => o) y0
      fun T' κ' t' a _ => by simpa using! h T' κ' t' (a ()) ε e

end Maass
