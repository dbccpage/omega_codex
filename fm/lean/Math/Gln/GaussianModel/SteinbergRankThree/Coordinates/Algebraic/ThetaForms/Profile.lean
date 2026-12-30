import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Profiles
import Gln.GaussianModel.SteinbergRankThree.Surface.Profile.Area

namespace SteinbergRankThree.Coordinates.Theta.Forms
open Filter Topology Maass Lam MeasureTheory Set
open scoped Pointwise

variable [Datum] {V : Set G} {δ : ℝ}

structure Shape (V : Set G) (δ : ℝ) where
  (Z₀ W Z₁ Z₂ : Set G)
  α : Profile 𝔾
  compact₀ : IsCompact Z₀
  compact₁ : IsCompact Z₁
  isOpen : IsOpen W
  isOpen₂ : IsOpen Z₂
  finite₂ : volume Z₂ ≠ ⊤
  le₀ : Z₀ ⊆ V
  le : W ⊆ V
  le₁ : Z₁ ⊆ Z₂
  le₂ : Z₂ ⊆ V
  div_le : Z₀ / Z₀ ⊆ V
  mul_le : W / Z₀ * Z₁ ⊆ Z₂
  pos₀ : 0 < volume.real Z₀
  pos₁ : 0 < volume.real Z₁
  near : volume.real Z₂ ≤ (1 + δ) * volume.real Z₁
  area_le : haarRatio * α.area ≤ (1 + δ) * volume.real Z₀
  le_one (u) : α u ≤ 1
  eq_one : ∀ g ∈ Z₀, α (onLeaf 1 g) = 1
  support_le : tsupport α ⊆ onLeaf 1 '' W

theorem exists_near_nhds (h : V ∈ 𝓝 1) (p : 0 < δ) : ∃ Z W : Set G, IsCompact Z ∧ IsOpen W ∧ Z ⊆ W ∧ W ⊆ V ∧ volume W ≠ ⊤ ∧ 0 < volume.real Z ∧
    volume.real W ≤ (1 + δ) * volume.real Z := by
  obtain ⟨Z, n, l, c⟩ := local_compact_nhds (interior_mem_nhds.2 h)
  have z : 0 < volume.real Z := ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ n).ne' c.measure_ne_top
  obtain ⟨W, a, o, b⟩ := c.exists_isOpen_lt_of_lt (μ := volume) (.ofReal ((1 + δ) * volume.real Z))
    ((ENNReal.lt_ofReal_iff_toReal_lt c.measure_ne_top).2 (lt_mul_left z (by simpa)))
  have b := (measure_mono (inter_subset_left (t := interior V))).trans b.le
  exact ⟨Z, _, c, o.inter isOpen_interior, subset_inter a l, inter_subset_right.trans interior_subset, ne_top_of_le_ne_top ENNReal.ofReal_ne_top b, z,
    ENNReal.toReal_le_of_le_ofReal (by positivity) b⟩

theorem nonempty_shape (h : V ∈ 𝓝 1) (p : 0 < δ) : Nonempty (Shape V δ) := by
  obtain ⟨Z₁, Z₂, c₁, o₂, l₁, l₂, f₂, p₁, n₁⟩ := exists_near_nhds h p
  obtain ⟨N, n, m⟩ := compact_open_separated_mul_left c₁ o₂ l₁
  obtain ⟨U, u, d⟩ := exists_nhds_split_inv (inter_mem h n)
  obtain ⟨Z₀, W, c₀, o, l₀, l, f, p₀, n₀⟩ := exists_near_nhds (inter_mem h u) p
  have e := isOpenEmbedding_onLeaf 1
  obtain ⟨O, oo, a, b⟩ := (c₀.image e.continuous).exists_isOpen_closure_subset ((e.isOpenMap _ o).mem_nhdsSet.2 (image_mono l₀))
  obtain ⟨α, x, y, z⟩ := exists_profile (G := 𝔾) (c₀.image e.continuous) oo a
  have s := (closure_mono y).trans b
  refine ⟨Z₀, W, Z₁, Z₂, α, c₀, c₁, o, o₂, f₂, fun _ k => (l (l₀ k)).1, fun _ k => (l k).1, l₁, l₂,
    div_subset_iff.2 fun _ j _ k => (d _ (l (l₀ j)).2 _ (l (l₀ k)).2).1,
    (mul_subset_mul_right (div_subset_iff.2 fun _ j _ k => (d _ (l j).2 _ (l (l₀ k)).2).2)).trans m, p₀, p₁, n₁, ?_, z, forall_mem_image.1 x, s⟩
  obtain ⟨Y, k, t⟩ := subset_image_iff.1 s
  have := haarRatio_pos
  have := α.peak_nonneg
  grw [← n₀, ← measureReal_mono k f, volume_onLeaf 1, t, α.area_le, Divisor.peak_le.2 z]; simp [tsupport]

end SteinbergRankThree.Coordinates.Theta.Forms
