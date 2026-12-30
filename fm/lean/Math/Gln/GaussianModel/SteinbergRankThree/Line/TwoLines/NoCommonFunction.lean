import Gln.GaussianModel.MaassForms.Line.TwoLines.NoCommonFunction
import Gln.GaussianModel.SteinbergRankThree.Line.Frames.Main
import Gln.GaussianModel.SteinbergRankThree.Line.Sites.Density
import Gln.GaussianModel.SteinbergRankThree.Line.Sites.Pullback

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Set
open Maass.Line (Interpolable)
open scoped Pointwise
variable {k k' : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor k'] [Complete k'] [IsRich k'] {R : Set Site} {a δ : ℝ}
  {F : Type} [Field F] [NumberField F] {𝔩 : Ideles.Place F} {t : (Away 𝔩)ˣ} (h : ∀ a, t.1 ≠ addr 𝔩 a)
include h

theorem neBot_prod_inf_diagonal (x y : Away 𝔩) : (second x ×ˢ second (t⁻¹ • y) ⊓ map (fun u => (u, t⁻¹ • u)) (cocompact _)).NeBot := by
  refine (((hasBasis_second x).prod (hasBasis_second _)).inf_basis_neBot_iff (hasBasis_cocompact.map _)).2 ?_
  rintro ⟨⟨V, r⟩, V', r'⟩ ⟨v, v'⟩ K c
  obtain ⟨B, b, n⟩ := exists_compact_mem_nhds (y - x)
  have e : ∀ᶠ u in 𝓝 (y - x), u ∈ B ∧ t⁻¹ • (u - (y - x)) ∈ V' :=
    inter_mem n (Continuous.tendsto' (f := fun u => t⁻¹ • (u - (y - x))) (by fun_prop) _ _ (by simp) v')
  have line : Tendsto (fun s : ℝ => y - x + realAddr 𝔩 (s • 1)) (𝓝 0) (𝓝 (y - x)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨u, z, e⟩ : ∃ u ≠ 0, ∀ᶠ u in 𝓝 u, u ∈ B ∧ t⁻¹ • (u - (y - x)) ∈ V' := by
    by_cases z : y - x = 0
    · obtain ⟨s, p, e⟩ := (line.eventually e.eventually_nhds).exists_gt
      exact ⟨_, fun k => p.ne' (by simpa [z] using congr(Away.inf $k)), e⟩
    · exact ⟨_, z, e⟩
  obtain ⟨s, l, l', small, small'⟩ := ((eventually_le_atBot r).and ((eventually_le_atBot r').and
    ((eventually_site_eq_zero (c.vadd (-x))).and (eventually_site_eq_zero (b.neg.smul t⁻¹))))).exists
  obtain ⟨_, ⟨⟨b, e⟩, z⟩, a, d, a', d', rfl⟩ := mem_closure_iff_nhds.1 (dense_sites h s u) _ (e.and (eventually_ne_nhds z))
  refine ⟨(x + addr 𝔩 a, t⁻¹ • (x + addr 𝔩 a)), ⟨⟨0, mem_of_mem_nhds v, a, disc_mono l d, by simp⟩, _, e, a', disc_mono l' d', ?_⟩, _,
    fun k => ?_, rfl⟩
  · simp only [smul_sub, smul_add, inv_smul_smul]; abel
  obtain rfl := small a d ⟨_, k, neg_add_cancel_left _ _⟩
  obtain rfl := small' a' d' (mem_inv_smul_set_iff.2 (by simpa using b))
  simp at z

theorem TwoLines.constant {σ : Scale} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] {Q : Embedding 𝔩 E} {𝒜 : Adic σ E k}
    {m C} {C' : Curve k' (Shift 𝔩) (Away 𝔩)} {A : Away 𝔩 → k'.Sub Unit} (line : IsLine Q 𝒜 m C) (j : SitedFieldEmbedding k k')
    (sub : ∀ T ∈ C.frames, T.map j ∈ C'.frames) (c : R.Countable) (o : ∀ᶠ u in cocompact _, On R (A u) ∧ rk (A u) = a)
    (i : Interpolable C' (cocompact _) A a) (i' : Interpolable C' (cocompact _) (fun u => A (t • u)) a) : ∃ Y, Tendsto A (cocompact _) (𝓝 Y) := by
  rw [← map_smul_cocompact t⁻¹] at i'
  set l := cocompact (Away 𝔩)
  have f : l ≤ far (Shift 𝔩) _ := far_plane.ge
  have f' : map (t⁻¹ • ·) l ≤ far (Shift 𝔩) _ := (map_smul_cocompact t⁻¹).trans_le f
  have o' : ∀ᶠ u in map (t⁻¹ • ·) l, On R (A (t • u)) ∧ rk (A (t • u)) = a := by simpa only [eventually_map, smul_inv_smul]
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε p => ?_⟩)
  have d : 0 < ε / 50 := by positivity
  obtain ⟨α, w, z, i⟩ := i.interpolates f o d
  obtain ⟨α', w', z', i'⟩ := i'.interpolates f' o' d
  obtain ⟨T, mem, T', mem', e, e', r, r', dd, s⟩ := line.exists_semicontinuous z z' c
  obtain ⟨S, i⟩ := i _ (sub T mem) e r.symm
  obtain ⟨S', i'⟩ := i' _ (sub T' mem') e' r'.symm
  have s : (T.map j).Semicontinuous (T'.map j) α α' second second := fun I _ => by
    have (q : I → _) : (T.map j).pairKernel (T'.map j) α α' q = j (T.pairKernel T' α α' q) := by simp [Maass.Frame.pairKernel]
    simpa only [this, j.rk_eq] using s α α' I
  obtain ⟨v, b⟩ := (i.constant (𝓕 := map (fun u => (u, t⁻¹ • u)) l) i' d dd c r.symm r'.symm (o.mono fun _ => And.left) (o'.mono fun _ => And.left) s
    (tendsto_id.prodMk tendsto_map) (by simp [d.le]) (.filter_mono (.of_forall fun u =>
      Frequently.filter_mono (f := map (t⁻¹ • ·) l) (frequently_map.2 (.of_forall (neBot_prod_inf_diagonal h u))) f') f)).exists
  exact ⟨Metric.closedBall (A (t • v)) _, b, fun Y y Z z => by linarith [dist_triangle_right Y Z (A (t • v)), y.out, z.out]⟩

end SteinbergRankThree.Line
