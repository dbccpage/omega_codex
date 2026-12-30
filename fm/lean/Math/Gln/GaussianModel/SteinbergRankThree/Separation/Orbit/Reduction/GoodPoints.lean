import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.Reduction.GenericReduction
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic

namespace SteinbergRankThree.Separation.Orbit
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

theorem eventually_on_compact {A T : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] {l : Filter T} {C : Set A} (c : IsCompact C)
    (f : T → A → ℝ) {r ε : ℝ} (e : ∀ᶠ v in 𝓝 0, ∀ t u, f t u ≤ f t (u + v) + ε) (h : ∀ u ∈ C, ∀ᶠ t in l, r ≤ f t u) :
    ∀ᶠ t in l, ∀ u ∈ C, r ≤ f t u + ε := by
  refine (Eventually.curry (c.mem_prod_nhdsSet_of_forall (s := {p : T × A | r ≤ f p.1 p.2 + ε}) fun u m => ?_)).mono fun _ k => k.self_of_nhdsSet
  exact ((h u m).prod_mk ((tendsto_sub_nhds_zero_iff.2 (tendsto_id (x := 𝓝 u))).eventually e)).mono fun p k => k.1.trans (by simpa using k.2 p.1 u)

variable [Datum] {K : Lin} [Tensor K] [Complete K] {Z : Flow} {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {𝒞 : Coords K} (r : 𝓜.Reads 𝒞)
  {V : Set 𝔾} (b : ℝ) (v : V ∈ 𝓝 1) {ε : ℝ}
include r

theorem tame_val (a u) : Tame 𝓜 (𝒞.val a · 0 u) := by
  obtain ⟨c, e⟩ := 𝒞.affine a 1 u
  simpa only [e, mul_zero, zero_add, Tame] using r c

include v

theorem eventually_le_gap (a) {C : Set (Addr × Addr)} (c : IsCompact C) (e : 0 < ε) :
    ∀ᶠ q in general 𝓜 V b, ∀ u ∈ C, dist (𝒞.val a q.2 0 u.1) (𝒞.val a q.2 0 u.2) ≤ 𝒞.gap q.1 a q.2 q.2 u.1 u.2 + 5 * ε := by
  refine (eventually_on_compact c (fun (q : Val K × CMPoint) u => 𝒞.gap q.1 a q.2 q.2 u.1 u.2 - dist (𝒞.val a q.2 0 u.1) (𝒞.val a q.2 0 u.2))
    (r := -ε) (ε := 4 * ε) ?_ fun u _ => ?_).mono fun q k u m => by linarith [k u m]
  · filter_upwards [(𝒞.continuous a e).prod_nhds (𝒞.continuous a e)] with w ⟨k, k'⟩ ⟨P, y⟩ u
    have l := (abs_le.1 (𝒞.abs_gap_sub_le P a y y (u.1 + w.1) (u.2 + w.2) u.1 u.2)).1
    dsimp only [Prod.fst_add, Prod.snd_add]
    linarith [k y 0 u.1, k' y 0 u.2, 𝒞.gap_le_dist P a y y (u.1 + w.1) u.1, 𝒞.gap_le_dist P a y y (u.2 + w.2) u.2,
      dist_triangle4_right (𝒞.val a y 0 (u.1 + w.1)) (𝒞.val a y 0 (u.2 + w.2)) (𝒞.val a y 0 u.1) (𝒞.val a y 0 u.2)]
  · exact ((tame_val r a u.1).dist_le b v (tame_val r a u.2) e).mono fun q k => by unfold Coords.gap; linarith

theorem eventually_good (m : 𝒞.Measures (𝓜.S.generic.comap 𝓜.cm)) : ∃ δ > 0, ∀ᶠ R₀ in atTop, ∀ R₁, ∀ᶠ q in general 𝓜 V b, 𝒞.Good δ R₀ R₁ q.1 q.2 := by
  obtain ⟨δ, p, m⟩ := m
  have e : 0 < δ / 8 := by positivity
  refine ⟨_, e, m.mono fun R m R₁ => ?_⟩
  refine (eventually_on_compact (((isCompact_closedBall (0 : RealAddress) R₁).prod isCompact_shell).image (f := fun p => (re p.1, re p.1 + re p.2)) (by fun_prop))
    (fun (q : Val K × CMPoint) u => 𝒞.meanGap q.1 R 𝒞.ruler q.2 q.2 u.1 u.2) (r := δ - 5 * (δ / 8)) (ε := δ / 4) ?_ ?_).mono fun q k u n w s => by
      linarith [k _ ⟨(u, w), ⟨mem_closedBall_zero_iff.2 n, s⟩, rfl⟩]
  · filter_upwards [(𝒞.eventually_meanGap 𝒞.ruler e).prod_nhds (𝒞.eventually_meanGap 𝒞.ruler e)] with w ⟨k, k'⟩ ⟨P, y⟩ u
    dsimp only [Prod.fst_add, Prod.snd_add]
    linarith [(abs_le.1 (𝒞.abs_meanGap_sub_le P R 𝒞.ruler y y (u.1 + w.1) (u.2 + w.2) u.1 u.2)).1, k P R y u.1, k' P R y u.2]
  rintro _ ⟨⟨u, w⟩, ⟨-, s⟩, rfl⟩
  filter_upwards [(tendsto_generic b v).eventually (m (re u) w s), eventually_le_gap r b v 𝒞.ruler
    ((isCompact_closedBall (0 : RealAddress) |R|).image (f := fun t => (re u + re t, re u + re w + re t)) (by fun_prop)) e] with q a k
  simp only [Set.forall_mem_image, mem_closedBall_zero_iff, Coords.meanGap] at k ⊢
  exact sub_le_iff_le_add.2 (a.trans (mean_le_add_const fun t n => k n))

end SteinbergRankThree.Separation.Orbit
