import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.Base.BoundedDegree
import Gln.GaussianModel.RankTwo.Points.Balance.Frames.NarrowBases
import Gln.GaussianModel.RankTwo.Descent.Sides.AuxiliarySystems.Basic

namespace RankTwoForms.Descent.Rectangles
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points
variable {Ω K : Lin} [Tensor Ω] {S : GenericSurface Ω} {X Y M : Sys Ω} {c a : Fin 2 → ℝ} {D t δ ε τ Λ : ℝ}

theorem even_of_moves {i} (m : Diagonals.Moves δ X Y) (x : X.Over S.const ⊤) (h : (S.height i).Even X D t t) (t0 : 0 ≤ t) (d0 : 0 ≤ δ) (d1 : δ ≤ 1 / 2) :
    (S.height i).Even Y D (2 * (t + δ)) (2 * (t + δ)) := by
  obtain ⟨N, A, A', rfl, rfl, d⟩ := m
  have r : exc N A ≤ 2 * exc N A' := by
    have := excess_triangle₄ N (N ⊓ A') (N ⊓ A)
    simp only [Hulls.excess_self_inf₃] at this
    nlinarith [excess_le_dist₂ (N ⊓ A') (N ⊓ A), exc_nonneg N A]
  rw [Height.even_sys _ (Sys.over_sys.1 x).1 trivial] at h ⊢
  obtain ⟨B, b, le, k, g, e⟩ := h
  have := exc_nonneg N A'
  have eq (C C' : Ω.Sub Unit) : exc ((S.height i).emb C) ((S.height i).emb C') = exc C C' := by
    simp only [exc, ← (S.height i).emb.map_sup trivial trivial, (S.height i).emb.rk_eq trivial]
  rw [dist_eq_excess_add_excess, ← eq, ← eq (N ⊓ A), ← dist_eq_excess_add_excess, PHom.map_inf _ trivial trivial, PHom.map_inf _ trivial trivial] at d
  rw [eq] at k e
  refine ⟨B, b, le, ((dist_triangle_right ..).trans (add_le_add k d)).trans ?_, g.mono (by linarith), e.trans ?_⟩ <;> rw [eq]
  exacts [by linear_combination (t + δ) * r, by linear_combination t * r + 2 * exc N A' * d0]

theorem hull_of_moves (m : Diagonals.Moves δ X Y) (x : X.Over S.const ⊤) (o : M.Over S.const ⊤) (l : 0 ≤ Λ) :
    |(Y * M).hull S.const Λ - (X * M).hull S.const Λ| ≤ δ * Λ := by
  obtain ⟨N, A, A', rfl, rfl, d⟩ := m
  obtain ⟨n, -, p⟩ := Sys.over_sys.1 x
  grw [← mul_le_mul_iff_right₀ p, Varieties.Stable.abs_hull_sub_le n o l, dist_comm, d]; linarith

theorem isBox_shift {B} (b : Height.IsBox S.height B a t t) (n : ∀ i, |a i - c i| ≤ t) (t1 : t ≤ 1) : Height.IsBox S.height B c (3 * t) (3 * t) :=
  have t0 := (abs_nonneg _).trans (n 0)
  ⟨b.over, fun i => (((b.same i).block (b.over i)).shift _).even (by grw [n i]; nlinarith) (by linarith) (by linarith),
    fun n => (b.other n).mono (by linarith) (by linarith)⟩

variable (S) [Complete Ω]

theorem frequently_tilt_le (t0 : 0 < τ) : ∃ᶠ q in S.variety.pads τ, ∀ i, ∀ Λ ≥ 0, (S.height i).tilt q.1 Λ ≤ 24 * τ := fun h => by
  obtain ⟨s, ε, e, h⟩ := S.variety.eventually_pads.1 h
  have small (C : ℝ) {ε : ℝ} (e : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, δ * C ≤ ε :=
    nhdsWithin_le_nhds (((continuous_mul_const C).tendsto' 0 0 (by simp)).eventually_le_const e)
  obtain ⟨δ, (d0 : 0 < δ), d1, d2, d⟩ := (eventually_mem_nhdsWithin.and ((small 2 one_pos).and ((small 4 e).and
    (s.eventually_all.2 fun p _ => small (2 * p.2 + 1) e)))).exists
  obtain ⟨Λ, l, move⟩ := Diagonals.exists_moves S (η := 2 * τ) (by positivity) d0 (by linarith)
  obtain ⟨η, ⟨η0, le⟩, le'⟩ := (Eventually.and (Ioc_mem_nhdsGT d0) (small (1 + τ + Λ) t0)).exists
  obtain ⟨B, κ, b, k, hull⟩ := S.variety.exists_pad s (fun _ => t0) η0
  have tilt (i j) : (S.height j).tilt (B i) Λ ≤ 2 * τ := by
    obtain rfl | n := eq_or_ne j i
    exacts [((b.same j).tilt_le (b.over j) l).trans (by rw [abs_of_pos t0]; linarith), ((b.other n).tilt_le (b.over i) l).trans (by rw [abs_zero]; nlinarith)]
  choose Y m y low using fun i => move (B i) (b.over i) (tilt i)
  have even {i j D} (h : (S.height j).Even (B i) D η η) : (S.height j).Even (Y i) D ε ε :=
    (even_of_moves (m i) (b.over i) h η0.le d0.le (by linarith)).mono (by linarith) (by linarith)
  refine h (Y 0 * Y 1) κ ⟨⟨Y, ⟨y, fun i => even (b.same i), fun n => even (b.other n)⟩, by simp⟩, k, fun p i o l => ?_⟩
    fun i Λ l => (Image.tilt_mul_le (y 0) (y 1) (low 0 i) (low 1 i) l).trans (by linarith)
  have a := hull_of_moves (m 0) (b.over 0) ((y 1).mul o) (mul_nonneg l k.le)
  have a' := hull_of_moves (m 1) (b.over 1) ((b.over 0).mul o) (mul_nonneg l k.le)
  rw [mul_left_comm (Y 1), mul_left_comm (B 1)] at a'
  refine (abs_sub_le ..).trans ((add_le_add (b := 2 * δ * p.2) ?_ (hull p i o l)).trans (by linarith [d p i]))
  rw [← sub_div, abs_div, abs_of_pos k, div_le_iff₀ k, Fin.prod_univ_two, mul_assoc, mul_assoc]
  exact (abs_sub_le ..).trans ((add_le_add a a').trans (by linarith))

theorem eventually_exists_isBox_prod_eq (c0 : ∀ i, 0 < c i) (t0 : 0 < t) (t1 : t ≤ 1) :
    ∀ᶠ p in late, ∃ B, Height.IsBox S.height B c (3 * t) (3 * t) ∧ ∏ i, B i = S.prod (blocksOf p (c 0) (c 1)) := by
  obtain ⟨u, u0, le⟩ : ∃ u > 0, ∀ i, 2 * u ≤ c i ∧ c i ≤ c 0 + c 1 := by
    have := c0 0; have := c0 1
    exact ⟨min (c 0) (c 1) / 2, by positivity, Fin.forall_fin_two.2 (by grind)⟩
  obtain ⟨θ, (θ0 : 0 < θ), h⟩ := (eventually_mem_nhdsWithin.and (S.eventually_isBox t0 u0 (c 0 + c 1))).exists
  filter_upwards [eventually_pos_and_pos, tendsto_fst_nhdsGT_zero (Ioc_mem_nhdsGT (lt_min θ0 (lt_min u0 t0))), tendsto_snd_eventualFilter_atTop.eventually_ge_atTop θ⁻¹] with p ⟨d, r⟩ ⟨_, k⟩ big
  simp only [le_min_iff] at k
  have sc (i : Fin 2) : (![skew p.1 p.2, (skew p.1 p.2).mirror] i).scale i = p.1 ∧ (![skew p.1 p.2, (skew p.1 p.2).mirror] i).scale i.rev = p.1 / p.2 := by
    have := div_pos d r
    fin_cases i <;> simp [*]
  have mem i := floor_mul_mem d (c0 i).le
  refine ⟨_, isBox_shift (h (skew p.1 p.2) (skew p.1 p.2).mirror (fun i => ?_) (fun i => ⌊c i / p.1⌋₊) fun i => ?_) (fun i => ?_) t1, by simp [blocksOf, blocks]⟩ <;>
    simp only [sc]
  · exact ⟨k.1, by grw [← big]; simp [mul_comm]⟩
  · constructor <;> linarith [(mem i).1, (mem i).2, le i]
  · rw [abs_le]; constructor <;> linarith [(mem i).1, (mem i).2]

theorem pads_isBox [Tensor K] [ValuedField K] (f : SitedFieldEmbedding S.const.lin K) (c0 : ∀ i, 0 < c i) (e : 0 < ε) : ∀ᶠ τ in 𝓝[>] 0, ∀ᶠ p in late, ∀ᶠ q in S.variety.pads τ,
    ∃ B, Height.IsBox (S.surf.map f).V.height B c ε ε ∧ ∏ i, B i = sysOver S f (S.prod (blocksOf p (c 0) (c 1))) * sysOver S f q.1 := by
  obtain ⟨u, u1, lt⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun i => eventually_gt_atTop (c i))).exists
  obtain ⟨η, η0, η1, le⟩ : ∃ η > 0, η ≤ 1 ∧ η * (66 * u) ≤ ε := ⟨min 1 (ε / (66 * u)), by positivity, by simp, (le_div_iff₀ (by positivity)).1 (by simp)⟩
  have t0 : 0 < η ^ 2 / 12 := by positivity
  have t1 : η ^ 2 ≤ 1 := pow_le_one₀ η0.le η1
  filter_upwards [Ioc_mem_nhdsGT t0] with τ ⟨τ0, small⟩
  filter_upwards [eventually_exists_isBox_prod_eq S c0 t0 (by linarith)] with p ⟨B, b, eq⟩
  filter_upwards [S.variety.pads_isPad ∅ τ t0] with q ⟨⟨B', b', eq'⟩, _, _⟩
  have box := (Image.isBox_mul b (isBox_shift (c := 0) b' (by simpa [abs_of_pos τ0]) (by linarith)) (by linarith)).mono (t' := η ^ 2 * u) (η' := η ^ 2)
    (by nlinarith) (by linarith)
  simp only [Pi.zero_apply, add_zero] at box
  refine ((S.toMap f).isBox_sys box (fun i => ⟨(c0 i).le, lt i⟩) η0 η1).imp fun _ h => ⟨h.1.mono (by linarith) (by nlinarith), ?_⟩
  rw [h.2, Finset.prod_mul_distrib, eq, eq', toMap_eq_sysOver, sysOver_mul]

end RankTwoForms.Descent.Rectangles
