import Gln.GaussianModel.SteinbergRankThree.Surface.Profile.Area
import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Profiles

noncomputable section

namespace SteinbergRankThree.Lam.Lists

open Maass Function Filter Topology Set MeasureTheory

theorem exists_tile {G : HaarGroup} {Y O : Set G} (m : MeasurableSet Y) (f : volume Y ≠ ⊤) (o : IsOpen O) (s : Y ⊆ O) {ε : ℝ} (p : 0 < ε) :
    ∃ (C : Set G) (ρ : Profile G), IsCompact C ∧ C ⊆ Y ∧ support ρ ⊆ O ∧ (∀ u, ρ u ≤ 1) ∧ (∀ u ∈ C, ρ u = 1) ∧
      volume.real Y ≤ volume.real C + ε ∧ ρ.area ≤ volume.real Y + ε := by
  have n := (ENNReal.ofReal_pos.2 p).ne'
  have r {A B : Set G} (f : volume B ≠ ⊤) (l : volume A < volume B + .ofReal ε) : volume.real A ≤ volume.real B + ε := by
    simpa [p.le, Measure.real] using ENNReal.toReal_le_add l.le f (by simp)
  obtain ⟨⟨C, a, c, l⟩, U, b, u, k⟩ := And.intro (m.exists_isCompact_lt_add f n) (Y.exists_isOpen_lt_add f n)
  obtain ⟨ρ, x, y, z⟩ := exists_profile c (o.inter u) (a.trans (subset_inter s b))
  refine ⟨C, ρ, c, a, y.trans inter_subset_left, z, x, r c.measure_ne_top l, le_trans ?_ (r f k)⟩
  rw [← integral_indicator_one u.measurableSet]
  exact integral_mono ρ.integrable_sq ((integrableOn_const k.ne_top).integrable_indicator u.measurableSet) <|
    le_indicator (fun g _ => pow_le_one₀ (ρ.nonneg g) (z g)) fun g n => by simp [notMem_support.1 fun h => n (y h).2]

structure Tiling {G : HaarGroup} (Y U : Set G) (ε : ℝ) where
  n : ℕ
  C : Fin n → Set G
  x : Fin n → G
  ρ : Fin n → Profile G
  compact (k) : IsCompact (C k)
  subset (k) : C k ⊆ Y
  disjoint : Pairwise (Disjoint on C)
  small (k) : support (ρ k) ⊆ U
  le_one (k u) : ρ k u ≤ 1
  eq_one (k) : ∀ u ∈ C k, ρ k (u * (x k)⁻¹) = 1
  le_sum : volume.real Y ≤ ∑ k, volume.real (C k) + ε
  sum_le : ∑ k, (ρ k).area ≤ volume.real Y + ε

theorem exists_tiling {G : HaarGroup} {Y U : Set G} (m : MeasurableSet Y) (c : IsCompact (closure Y)) (u : U ∈ 𝓝 1) {ε : ℝ} (p : 0 < ε) :
    Nonempty (Tiling Y U ε) := by
  have o (x : G) : IsOpen ((· * x⁻¹) ⁻¹' interior U) := isOpen_interior.preimage (continuous_mul_const _)
  obtain ⟨t, s⟩ := c.elim_finite_subcover _ o fun x _ => mem_iUnion.2 ⟨x, by simpa [mem_interior_iff_mem_nhds]⟩
  let x (k : Fin t.card) : G := t.equivFin.symm k
  let O (k) := (· * (x k)⁻¹) ⁻¹' interior U
  have y (k) : MeasurableSet (Y ∩ disjointed O k) :=
    m.inter (disjointedRec (f := O) (p := MeasurableSet) (fun _ j a => a.diff (o _).measurableSet) (o _).measurableSet)
  have f (k) : volume (Y ∩ disjointed O k) ≠ ⊤ := measure_ne_top_of_subset (fun _ a => subset_closure a.1) c.measure_ne_top
  have d : Pairwise (Disjoint on fun k => Y ∩ disjointed O k) := fun _ _ n => (disjoint_disjointed O n).mono inter_subset_right inter_subset_right
  have e := measureReal_iUnion_fintype d y f
  rw [← inter_iUnion, iUnion_disjointed, inter_eq_left.2 fun g a => let ⟨x, i, b⟩ := mem_iUnion₂.1 (s (subset_closure a))
    mem_iUnion.2 ⟨t.equivFin ⟨x, i⟩, by simpa +zetaDelta only [Equiv.symm_apply_apply] using b⟩] at e
  obtain ⟨δ, q, l⟩ := exists_pos_mul_lt p t.card
  choose C ρ c a s r i v w using fun k => exists_tile (y k) (f k) (o (x k)) (fun _ a => disjointed_subset O k a.2) q
  refine ⟨_, C, x, fun k => (ρ k).about (x k)⁻¹, c, fun k _ h => (a k h).1, fun _ _ n => (d n).mono (a _) (a _),
    fun k g h => interior_subset (by simpa using @s k (g * x k) (by simpa using h)), by simp [r], by simpa, ?_, ?_⟩
  · grw [e, v, Finset.sum_add_distrib]; simpa using l.le
  · simp only [Divisor.area_about]; grw [e, w, Finset.sum_add_distrib]; simpa using l.le

variable [Datum] {δ : ℝ}

def inner (δ : ℝ) (α : Profile 𝔾) : Gt → ℝ := below (δ / 2) (α.lower (δ / 2))

theorem isSimple_inner (p : 0 < δ) (α) : IsSimple (inner δ α) := isSimple_below (half_pos p) _

theorem inner_le (p : 0 < δ) (α u) : inner δ α u ≤ α.lower (δ / 2) u := below_le (half_pos p) ..

theorem support_inner (δ α) : support (inner δ α) ⊆ support α :=
  support_below.trans fun u h => ((Divisor.apply_pos.2 h).trans_le (α.lower_le_self _ u)).ne'

theorem tendsto_inner (α) : Tendsto (fun δ => ∫ u, inner δ α u ^ 2) (𝓝[>] 0) (𝓝 α.area) := by
  refine tendsto_integral_sq α (fun _ p => isSimple_inner p α) (support_inner · α) fun δ p u => ?_
  have a := (inner_le p α u).trans (Divisor.le_def.1 (α.lower_le_self _) u)
  have b : _ < inner δ α u + _ := lt_below_add (half_pos p) (α.lower (δ / 2)) u
  rw [Divisor.lower_apply, max_eq_left (half_pos p).le, max_lt_iff] at b
  exact abs_le.2 ⟨by linarith, by linarith⟩

end SteinbergRankThree.Lam.Lists
