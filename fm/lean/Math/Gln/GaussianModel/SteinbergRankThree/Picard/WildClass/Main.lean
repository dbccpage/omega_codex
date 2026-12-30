import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Eigenvector
import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.LineBundleClass
import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Main

namespace SteinbergRankThree.Picard.Wild

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology MeasureTheory Descent Bundles
open scoped RealInnerProductSpace Pointwise

variable [Datum] {f : SteinbergForm} {v : 𝔾 → Lp ℝ 2 Γ.prob}

theorem IsType.exists_class (t : IsType f v) {A : Base 𝔾} {κ : ℝ} (n : κ ≠ 0) (h : Exact A.v.toGround fun u => κ * ⟪v u, v 1⟫) :
    ∃ y ≠ 0, A.IsTrue y ∧ A.OfType v y :=
  have ⟨_, _, y, gram⟩ := h.exists_class fun u => congrArg _ (t.inner_inv u)
  t.exists_of_gram y n gram

variable (f) in
theorem exists_type {V : Set G} (n : V ∈ 𝓝 1) : ∃ U ⊆ V, IsOpen U ∧ 1 ∈ U ∧ U⁻¹ = U ∧ ∃ v, IsType f v ∧ ∃ F : RealForm, IsSteinberg F.φ ∧
    (∀ h s, |F.φ h s| ≤ 1) ∧ (∀ u, ∫ y, cochainMul F.φ F.φ u y ∂Γ.prob = ⟪v u, v 1⟫) ∧
      ∃ μ ≠ 0, ∀ u, ∫ a in U, ⟪v (G.toGt a * u), v 1⟫ = μ * ⟪v u, v 1⟫ := by
  obtain ⟨W, m, k⟩ := exists_eigencochain f
  obtain ⟨C, m, sub, compact⟩ := local_compact_nhds (inter_mem n m)
  obtain ⟨U, le, o, one, symm⟩ : ∃ U ⊆ C, IsOpen U ∧ 1 ∈ U ∧ U⁻¹ = U := ⟨interior C ∩ (interior C)⁻¹, fun _ h => interior_subset h.1,
    isOpen_interior.inter isOpen_interior.inv, by simpa [mem_interior_iff_mem_nhds], by simp [Set.inter_comm]⟩
  have even : IsEven (U.indicator 1) := ⟨measurable_one.indicator o.measurableSet, ⟨1, fun _ => (norm_indicator_le_norm_self ..).trans_eq norm_one⟩,
    .intro compact fun _ h => Set.indicator_of_notMem (mt (le ·) h) _, fun u => congr(Set.indicator $symm (1 : G → ℝ) u)⟩
  obtain ⟨c⟩ := k _ even (Set.indicator_nonneg fun _ _ => zero_le_one) (Set.support_indicator_subset.trans fun _ h => (sub (le h)).2) <| by
    rw [integral_indicator_one o.measurableSet]
    exact ENNReal.toReal_pos (o.measure_ne_zero _ ⟨1, one⟩) (measure_ne_top_of_subset le compact.measure_ne_top)
  refine ⟨U, fun _ h => (sub (le h)).1, o, one, symm, c.v, c.isType even,
    ⟨c.φ, c.invariant.left, c.invariant.harmonic, fun s => c.continuous.comp (.prodMk_left s)⟩, ⟨c.continuous, c.invariant.left, c.invariant.harmonic⟩,
    c.le_one, fun u => (c.inner_eq u).symm, c.μ, c.μ_ne_zero, fun u => ?_⟩
  have i : IntegrableOn (fun a => c.v (G.toGt a * u)) U :=
    ((c.v.continuous.comp (G.isOpenEmbedding_toGt.continuous.mul_const u)).continuousOn.integrableOn_compact compact).mono_set le
  have e : ∫ a in U, c.v (G.toGt a * u) = c.μ • c.v u := by
    rw [← c.eigen, ← integral_indicator o.measurableSet]; congr 1; funext a; by_cases h : a ∈ U <;> simp [h]
  simp only [real_inner_comm (c.v 1)]
  rw [integral_inner i, e, inner_smul_right]

variable [Isogeny.Tate] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

variable (f) in
theorem exists_wild {D : Isogeny.TwistData₂ K (Fin 2) Unit} (h : D.IsStandard) (L : Lam.Label K Half.Hs Γ G) : ∃ v, IsType f v ∧
    ∃ (F : Lin) (_ : Tensor F) (_ : Complete F) (_ : IsRich F) (j : SitedFieldEmbedding K F), Picard.Adic j ∧
      ∃ κ ≠ 0, WideFramesNearlyContain ((·.map j) '' {T ∈ Lam.frames K | T.space = ⊤}) fun u => κ * ⟪v u, v 1⟫ := by
  obtain ⟨V, n, small⟩ := exists_small
  obtain ⟨U, sub, o, -, -, v, t, F, s, le, e, μ, n, eigen⟩ := exists_type f n
  exact ⟨v, t, exists_recurs h L s le e (t.eigen.choose_spec.continuous.inner continuous_const) t.inner_inv o (small U sub) n eigen⟩

end SteinbergRankThree.Picard.Wild
