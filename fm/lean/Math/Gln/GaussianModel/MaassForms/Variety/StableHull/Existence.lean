import Gln.GaussianModel.MaassForms.Variety.StableHull.Defs
import Gln.GaussianModel.MaassForms.Variety.Yomdin.Main

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι} {a : ι → ℝ} {ε Λ : ℝ} {α : Type}

namespace Stable

variable (𝓕) in
def termHull (n) (X : Sys (Ω n)) (a : ι → ℝ) (Λ : ℝ) : ℝ :=
  (𝓕.term n).hull X (fun i => a i * 𝓕.unit n) (Λ * 𝓕.unit n ^ Fintype.card ι) / 𝓕.unit n ^ Fintype.card ι

theorem small (e : 0 < ε) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ ε := (eventually_le_nhds e).filter_mono nhdsWithin_le_nhds

theorem exists_near (n) (s : Finset α) (X : α → Sys (Ω n)) (L e : α → ℝ) (p : ∀ i, 0 < a i) (e0 : 0 < ε) (pos : ∀ j, 0 < e j) :
    ∃ V κ, Height.IsBox (𝓕.term n).height V (fun i => a i * 𝓕.unit n) (ε * 𝓕.unit n) ε ∧ 0 < κ ∧ ∀ j ∈ s, (X j).Over (𝓕.const n) (𝓕.field n) →
      0 ≤ L j → |((∏ i, V i) * X j).hull (𝓕.const n) (L j * κ) / κ - termHull 𝓕 n (X j) a (L j)| ≤ e j := by
  classical
  have u := 𝓕.unit_pos n
  have u' := pow_pos u (Fintype.card ι)
  obtain ⟨δ, d0, d1, d2, d3⟩ := (eventually_mem_nhdsWithin.and ((small e0).and ((small (mul_pos e0 u)).and
    (s.eventually_all.2 fun j _ => small (mul_pos (pos j) u'))))).exists
  obtain ⟨V, κ, b, k, h⟩ := (𝓕.term n).exists_pad (s.image fun j => (X j, L j * 𝓕.unit n ^ Fintype.card ι)) (fun i => mul_pos (p i) u) d0
  refine ⟨V, 𝓕.unit n ^ Fintype.card ι * κ, b.mono d2 d1, by positivity, fun j m x l => ?_⟩
  rw [termHull, ← mul_assoc, mul_comm (_ ^ _) κ, ← div_div, ← sub_div, abs_div, abs_of_pos u', div_le_iff₀ u']
  exact (h _ (Finset.mem_image_of_mem _ m) x (by positivity)).trans (d3 j m)

theorem exists_large (n) {X : Sys (Ω n)} (x : X.Over (𝓕.const n) (𝓕.field n)) (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) (e : 0 < ε) :
    ∃ (V : _) (t : ι → ℝ), (∀ i, 0 < t i) ∧ Height.IsBox (𝓕.term n).height V (fun i => t i * 𝓕.unit n) (ε * 𝓕.unit n) ε ∧
      termHull 𝓕 n (X * ∏ i, V i) a (Λ * ∏ i, t i) ≤ (1 + ε) * ∏ i, t i := by
  have u := 𝓕.unit_pos n
  obtain ⟨V, t, t0, b, h⟩ := (𝓕.term n).absorbs x (fun i => mul_pos (p i) u) l (lt_min (mul_pos e u) e)
  refine ⟨V, fun i => t i / 𝓕.unit n, fun i => div_pos (t0 i) u, by simpa [u.ne'] using b.mono (min_le_left ..) (min_le_right ..), ?_⟩
  have := Finset.prod_pos (s := .univ) fun i _ => t0 i
  rw [termHull, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, mul_assoc, div_mul_cancel₀ _ (by positivity), ← mul_div_assoc]
  gcongr
  exact h.trans (by gcongr; exact min_le_right ..)

theorem exists_term (n) (s : Finset α) (X : α → Sys (Ω n)) {L : α → ℝ} (l : ∀ j, 0 ≤ L j) (p : ∀ i, 0 < a i) (e : 0 < ε) :
    ∃ V κ, Height.IsBox (𝓕.term n).height V (fun i => a i * 𝓕.unit n) (ε * 𝓕.unit n) ε ∧ 0 < κ ∧ ∀ j ∈ s, (X j).Over (𝓕.const n) (𝓕.field n) →
      |((∏ i, V i) * X j).hull (𝓕.const n) (L j * κ) / κ - termHull 𝓕 n (X j) a (L j)| ≤ ε ∧
      ∃ (W : _) (t : ι → ℝ), (∀ i, 0 < t i) ∧ Height.IsBox (𝓕.term n).height W (fun i => t i * 𝓕.unit n) (ε * 𝓕.unit n) ε ∧
        ((∏ i, V i) * X j * ∏ i, W i).hull (𝓕.const n) (L j * (κ * ∏ i, t i)) ≤ (1 + ε) * (κ * ∏ i, t i) := by
  classical
  let β := {j // (X j).Over (𝓕.const n) (𝓕.field n)}
  choose W t t0 w h using fun j : β => exists_large n j.2 p (l j) (half_pos e)
  have pos (j) := Finset.prod_pos (s := .univ) fun i _ => t0 j i
  obtain ⟨V, κ, v, k, near⟩ := exists_near (𝓕 := 𝓕) (α := β ⊕ β) n ((s.subtype _).disjSum (s.subtype _)) (Sum.elim (X ·) fun j => X j * ∏ i, W j i)
    (Sum.elim (L ·) fun j => L j * ∏ i, t j i) (Sum.elim (fun _ => ε) fun j => ε / 2 * ∏ i, t j i) p e
    (Sum.rec (fun _ => e) fun j => mul_pos (half_pos e) (pos j))
  have u := 𝓕.unit_pos n
  refine ⟨V, κ, v, k, fun j m x => ⟨near (.inl ⟨j, x⟩) (Finset.inl_mem_disjSum.2 (Finset.mem_subtype.2 m)) x (l j), _, _, t0 ⟨j, x⟩,
    (w _).mono (by gcongr; linarith) (by linarith), ?_⟩⟩
  have := (abs_le.1 (near (.inr ⟨j, x⟩) (Finset.inr_mem_disjSum.2 (Finset.mem_subtype.2 m)) (x.mul (.prod fun i _ => (w _).over i))
    (mul_nonneg (l j) (pos _).le))).2
  simp only [Sum.elim_inr, sub_le_iff_le_add, div_le_iff₀ k] at this
  rw [mul_assoc, mul_comm κ, ← mul_assoc (L j)]
  linear_combination this + κ * h ⟨j, x⟩

end Stable

theorem hullAt_one (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) : 𝓕.hullAt 1 a Λ = min (∏ i, a i) Λ := by
  refine (𝓕.lim_congr (.of_forall fun n => ?_)).trans (𝓕.lim_const _)
  have u := 𝓕.unit_pos n
  rw [Pi.one_apply, (𝓕.term n).hull_one (fun i => mul_pos (p i) u) (by positivity), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← min_mul_of_nonneg _ _ (by positivity), mul_div_cancel_right₀ _ (by positivity)]

variable [∀ n, Complete (Ω n)]

theorem Stable.price_exists_isPad_hullIn_eq_hullAt [Countable α] {X : α → ∀ n, Sys (Ω n)} (x : ∀ j, 𝓕.Over (X j)) (p : ∀ i, 0 < a i) {D : Set NNReal} (c : D.Countable)
    (d : Dense D) : ∃ T κ, 𝓕.IsPad T κ a ∧ ∀ j, 𝓕.Absorbed (T * X j) κ ∧ ∀ Λ ∈ D, 𝓕.hullIn (T * X j) κ Λ = 𝓕.hullAt (X j) a Λ := by
  have := c.to_subtype
  let Y : Option α → ∀ n, Sys (Ω n) := fun j => j.elim 1 X
  have y : ∀ j, 𝓕.Over (Y j) := Option.rec .one x
  obtain ⟨f, tf⟩ := 𝓕.unbounded.out
  obtain ⟨s, ts⟩ := exists_seq_tendsto (atTop : Filter (Finset (Option α × D)))
  have mem (j) : ∀ᶠ n in 𝓕.𝒰, j ∈ s (f n) := ((ts.comp tf).eventually_ge_atTop {j}).mono (by simp)
  have te : Tendsto (fun n => 1 / (f n + 1 : ℝ)) 𝓕.𝒰 (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp tf
  choose V κ v k h using fun n => exists_term (𝓕 := 𝓕) n (s (f n)) (fun j => Y j.1 n) (fun j => j.2.1.coe_nonneg) p
    (show 0 < 1 / (f n + 1 : ℝ) by positivity)
  let T n := ∏ i, V n i
  have b : 𝓕.Box T a := fun ε e => (te.eventually_le_const e).mono fun n l =>
    ⟨_, (v n).mono (mul_le_mul_of_nonneg_right l (𝓕.unit_pos n).le) l, rfl⟩
  have eq (j) (Λ) (m : Λ ∈ D) : 𝓕.hullIn (T * Y j) κ Λ = 𝓕.hullAt (Y j) a Λ :=
    (𝓕.lim_eq ((tendsto_hullIn (b.even.over.mul (y j)) k Λ.2).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (by filter_upwards [mem (j, ⟨Λ, m⟩), y j] with n m y using (h n _ m y).1) te))).symm
  have full : 𝓕.hullIn T κ (∏ i, a i) = ∏ i, a i := by
    have e : (fun Λ : NNReal => 𝓕.hullIn T κ Λ) = fun Λ : NNReal => min (∏ i, a i) (Λ : ℝ) :=
      ((continuousOn_hullIn b.even.over k).comp_continuous NNReal.continuous_coe NNReal.coe_nonneg).ext_on d (by fun_prop)
        fun Λ m => by simpa [Y, hullAt_one p] using eq none Λ m
    exact (congrFun e ⟨_, Finset.prod_nonneg fun i _ => (p i).le⟩).trans (min_self _)
  have ab (j) : 𝓕.Absorbed (T * Y j) κ := absorbed_of_mean b p k full (y j) fun Λ l ε e => by
    obtain ⟨L, m, lt⟩ := d.exists_ge ⟨Λ, l.le⟩
    filter_upwards [mem (j, ⟨L, m⟩), y j, te.eventually_le_const e] with n m y le
    obtain ⟨W, t, t0, w, h⟩ := (h n _ m y).2
    have := mul_pos (k n) (Finset.prod_pos (s := .univ) fun i _ => t0 i)
    exact ⟨W, t, t0, w.mono (mul_le_mul_of_nonneg_right le (𝓕.unit_pos n).le) le,
      ((Sys.hull_mono (by positivity) (mul_le_mul_of_nonneg_right lt this.le)).trans h).trans (by gcongr)⟩
  exact ⟨T, κ, ⟨p, k, b, full, by simpa [Y] using ab none⟩, fun j => ⟨ab (some j), eq (some j)⟩⟩

open Stable in
theorem exists_isPad [Countable α] {X : α → ∀ n, Sys (Ω n)} (x : ∀ j, 𝓕.Over (X j)) (p : ∀ i, 0 < a i) :
    ∃ T κ, 𝓕.IsPad T κ a ∧ ∀ j, 𝓕.Absorbed (T * X j) κ ∧ ∀ Λ, 0 ≤ Λ → 𝓕.hullIn (T * X j) κ Λ = 𝓕.hullAt (X j) a Λ := by
  obtain ⟨D, c, d⟩ := TopologicalSpace.exists_countable_dense NNReal
  obtain ⟨T, κ, t, h⟩ := price_exists_isPad_hullIn_eq_hullAt x p c d
  refine ⟨T, κ, t, fun j => ⟨(h j).1, fun Λ l => ?_⟩⟩
  lift Λ to NNReal using l
  obtain ⟨T', κ', t', h'⟩ := price_exists_isPad_hullIn_eq_hullAt x p (c.insert Λ) (d.mono (Set.subset_insert ..))
  have cont {T κ} (t : 𝓕.IsPad T κ a) : Continuous fun Λ : NNReal => 𝓕.hullIn (T * X j) κ Λ :=
    (continuousOn_hullIn (t.box.even.over.mul (x j)) t.unit_pos).comp_continuous NNReal.continuous_coe NNReal.coe_nonneg
  exact (congrFun ((cont t).ext_on d (cont t') fun L m => ((h j).2 L m).trans ((h' j).2 L (.inr m)).symm) Λ).trans ((h' j).2 Λ (.inl rfl))

end
end Maass.Varieties
