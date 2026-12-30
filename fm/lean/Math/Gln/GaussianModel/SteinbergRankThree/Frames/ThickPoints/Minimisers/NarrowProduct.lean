import Gln.GaussianModel.SteinbergRankThree.Frames.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Minimisers.ConstantSubspace
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Minimisers.FrameProduct
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Minimisers.Radius

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Hulls SteinbergRankThree.Core Filter Topology MeasureTheory

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}
  (v : S.Var) {ε : ℝ}

structure IsNarrow (ε : ℝ) (T : Frame Ω G P) (ψ β : Profile G) (U : Set Site) (C N : Ω.Sub Unit) (D : ℝ → Ω.Sub Unit) : Prop where
  const_source : v.const N
  on_source : On T.sites N
  le : N ≤ T.space
  large : exc T.space N ≤ ε * rk T.space
  mono : Monotone D
  const (τ) : v.const (D τ)
  on (τ) : On (T.sites ∪ U) (D τ)
  le_floor (τ) : D τ ≤ v.floor (τ * (ψ.area / T.width ^ 2)) (T.space ⊓ (T.K v.pt β ⊔ C))
  shade : ∫ τ in 0..1, exc (D τ) (v.shade ψ τ (T.space ⊓ (T.K v.pt β ⊔ C))) ≤ ε * (T.unit * β.area * exc ⊤ C)
  free {Q B} : v.const Q → On (T.sites ∪ U)ᶜ Q → On Uᶜ B →
    ∫ τ in 0..1, exc (N ⊓ Q) (D τ ⊔ B) ≤ β.area / ψ.area * exc ⊤ C * (exc (N ⊓ Q) B + ε * (rk T.space * rk Q))

theorem floor_K_large {T : Frame Ω G P} {E : Profile G} {N} {n : ℝ} (m : T ∈ v.frames) (f : S.Fits T E) (e : 0 < ε) (n0 : 0 < n)
    (l : n * E.area ≤ (1 - ε) * T.width ^ 2) (h : v.floor n⁻¹ (T.K v.pt E) = N)
    (own : (1 - ε ^ 2) * (T.unit * E.area) ≤ E.area / T.width ^ 2 * exc T.space N + exc N (T.K v.pt E)) (t : N ≤ T.space) :
    (1 - ε) * (T.unit * E.area) ≤ exc N (T.K v.pt E) ∧ exc T.space N ≤ ε * rk T.space := by
  have s := v.mul_excess_floor_le (v.const_space m) n⁻¹ (T.K v.pt E)
  have w := T.width_pos; have u := T.unit_pos; have a := E.area_nonneg
  rw [h, inv_mul_le_iff₀ n0] at s
  have x := exc_nonneg T.space (N ⊔ T.K v.pt E)
  have k : E.area / T.width ^ 2 * exc T.space N ≤ (1 - ε) * exc T.space (N ⊔ T.K v.pt E) := by
    grw [s, ← mul_assoc]; gcongr; rwa [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm]
  rw [sup_comm, exc_sup_eq_sub_of_le t, S.exc_K f] at s k
  have b : T.unit * E.area - exc N (T.K v.pt E) ≤ ε * (T.unit * E.area) := le_of_mul_le_mul_left (by linarith) e
  refine ⟨by linarith, ?_⟩
  grw [s, b, T.rk_space, ← show n * E.area ≤ T.width ^ 2 by nlinarith]; apply le_of_eq; ring

noncomputable def _root_.SteinbergRankThree.Core.loss (ε η : ℝ) : ℝ :=
  (1 + η + (1 + η - (1 - η) / (1 + η) * (1 - 4 * η)) / (ε / 2)) / ((1 - η) / (1 + η) / (1 + ε / 2)) + 2 * η + (1 - η) / (1 + η) * (4 * η - 1)

theorem _root_.SteinbergRankThree.Core.le_loss {η w u μ μ' ν r q n b f s g l : ℝ} (e : 0 < ε) (_ : 0 < η) (_ : 0 < 1 - η) (_ : 0 < w) (_ : 0 < u) (_ : 0 < μ)
    (_ : 0 < ν) (_ : 0 < r) (_ : 0 ≤ q) (hn : n = (1 - η) / (1 + η) * (w ^ 2 / μ)) (small : loss ε η ≤ ε) (lo : μ ≤ μ') (hi : μ' ≤ μ + η * μ)
    (fill : (1 - η) * (u * μ') ≤ f) (share : (1 - 2 * η) * (u * ν) ≤ s)
    (glob : g ≤ ((1 + η) * w ^ 2 * (u * ν * r) / μ + ((1 + η) * w ^ 2 * (u * ν * r) / μ - n * (s * r - (η * (u * ν * r) + η * (u * ν * r)))) / (ε / 2)) /
      (n * (μ / w ^ 2) / (1 + ε / 2)) + (η * (u * ν * r) + η * (u * ν * r)) / (μ / w ^ 2)) (loc : l ≤ η * (u * ν * r) + η * (u * ν * r)) :
    (b - n * f * q) * (r / (μ / ν)) + q * (g + n * (l + (μ' / μ - 1) * (u * ν * r))) ≤ ν / μ * r * (b + ε * (u * w ^ 2 * q)) := by
  have n0 : 0 < n := by rw [hn]; positivity
  grw [glob, loc, hi, ← fill, ← lo, ← share]
  refine le_trans (le_of_eq ?_) (show ν / μ * r * (b + loss ε η * (u * w ^ 2 * q)) ≤ _ by gcongr)
  rw [loss, hn]; field_simp; ring

variable [v.Pointed]

theorem exists_isNarrow (e : 0 < ε) : ∃ δ > 0, ∀ {ψ : Profile G}, S.nhd ∈ 𝓝ˢ (tsupport ψ) → S.nhd ∈ 𝓝ˢ (tsupport ψ.star) → ψ ≠ 0 → ∀ᶠ β in thin G, ∀ᶠ w : ℝ in atTop,
    ∀ T ∈ v.frames, T.width = w → ∀ {C U}, U.Countable → Disjoint T.sites U → v.field C → On U C → v.DegLe (sys ⊤ C) (δ * w) →
      ∃ N D, v.IsNarrow ε T ψ β U C N D := by
  have lim : ContinuousAt (loss ε) 0 := by unfold loss; fun_prop (disch := norm_num <;> positivity)
  obtain ⟨η, η0, small, η1, ηε⟩ := ((lim.eventually_le_const (show loss ε 0 < ε by norm_num [loss, e])).and
    ((eventually_lt_nhds one_pos).and (eventually_lt_nhds (half_pos e)))).exists_gt
  obtain ⟨δ, δ0, radius⟩ := v.exists_hull_narrow η0
  have η' := sub_pos.2 η1
  refine ⟨δ, δ0, fun {ψ} s s' z => ?_⟩
  have k : S.IsCell ψ := ⟨subset_of_mem_nhdsSet s, z⟩
  have μ := k.pos
  obtain ⟨w₀, p₀, frame⟩ := v.exists_spectator_width k
  obtain ⟨E, inside, supp, -, area⟩ := ψ.exists_outside (inter_mem s
    (continuous_inv.tendsto_nhdsSet (t := tsupport ψ.star) (fun g h => by simpa [ψ.tsupport_star_eq]) s')) (mul_pos η0 μ)
  have kE : S.IsCell E := ⟨fun _ h => (supp h).1, fun h => z (le_antisymm (h ▸ inside.le) ψ.nonneg)⟩
  filter_upwards [radius w₀ p₀, inside.margin_left, S.thin_isCell, tendsto_star_thin.eventually S.thin_isCell, thin_area_lt μ]
    with β radius margin kβ kβ' tiny
  have ν := kβ.pos
  have sq := tendsto_pow_atTop (α := ℝ) two_ne_zero
  filter_upwards [radius, v.eventually_le_mul_exc_space_inf_add kE (fun g h => by simpa using (supp (show g ∈ (tsupport E)⁻¹ from E.tsupport_star_eq ▸ h)).2) (pow_pos η0 2),
    v.eventually_le_mul_exc_space_inf_add kβ kβ'.small η0, eventually_ge_atTop (S.bound * E.peak), eventually_ge_atTop (S.bound * β.peak), sq.eventually_ge_atTop ψ.area,
    ((sq.atTop_div_const μ).const_mul_atTop (by positivity : 0 < (1 - η) / (1 + η))).eventually_gt_atTop 1] with w radius ownE ownβ wE wβ wide n1
  rintro T m rfl C U cU d c oC deg
  have fE : S.Fits T E := ⟨v.subset m, kE.small, wE⟩
  have fβ : S.Fits T β := ⟨v.subset m, kβ.small, wβ⟩
  have w := T.width_pos; have u := T.unit_pos; have r := (Sys.over_sys.1 deg.over).2.2
  obtain ⟨n, hn⟩ : ∃ n, n = (1 - η) / (1 + η) * (T.width ^ 2 / ψ.area) := ⟨_, rfl⟩
  rw [← hn] at n1
  have n0 := one_pos.trans n1
  obtain ⟨N, hN⟩ : ∃ N, v.floor n⁻¹ (T.K v.pt E) = N := ⟨_, rfl⟩
  have cN : v.const N := hN ▸ v.const_floor ..
  have oN : On T.sites N := hN ▸ v.on_floor (T.on_K ..) _
  have lN : N ≤ T.space := hN ▸ v.floor_le_const (v.const_space m) (T.K_le ..) (inv_lt_one_of_one_lt₀ n1)
  have ⟨fill, large⟩ := v.floor_K_large m fE η0 n0 (by grw [area, hn]; apply le_of_eq; field_simp) hN
    (by simpa using ownE T m rfl (Class.top _) (Class.top _) cN) lN
  have share : (1 - 2 * η) * (T.unit * β.area) ≤ exc N (T.K v.pt β) := by
    have h := ownβ T m rfl (Class.top _) (Class.top _) cN
    grw [inf_top_eq, large, T.rk_space, show β.area / T.width ^ 2 * (η * (T.unit * T.width ^ 2)) = η * (T.unit * β.area) by field_simp] at h
    simp at h; linarith
  obtain ⟨T₀, m₀, rfl, f₀, a₀, d₀⟩ := frame (T.countable.union cU)
  have oT {X : Ω.Sub Unit} (o : On T.sites X) : On (T.sites ∪ U) X := On.mono o Set.subset_union_left
  obtain ⟨κ, J, D, h, cD, near, size⟩ := v.exists_sees_narrow m fβ kβ.ne_zero m₀ f₀ z a₀ cU d d₀ c oC r η0 (radius T m rfl T₀ m₀ rfl deg)
  replace size := (excess_mono₃ lN le_rfl).trans size
  have θ : n * (ψ.area / T.width ^ 2) = (1 - η) / (1 + η) := by rw [hn]; field_simp
  obtain ⟨X, x, spec, loc, glob⟩ := h.exists_flag (K := N ⊓ T.K v.pt E) (q := 1 + ε / 2) cN cD (oT oN) (oT (Class.inf _ oN (T.on_K ..))) inf_le_left
    (le_antisymm ((v.acts_mono k h.mem (v.field_K m β) inf_le_right (le_inf (T.K_le ..) le_sup_left)).trans (v.acts_K_eq_zero k m fβ margin).le)
      (v.acts_nonneg ..))
    (fun Y y => by
      have h := v.excess_floor_le_mul (v.const.inf cN y) n⁻¹ (T.K v.pt E)
      rw [hN, le_inv_mul_iff₀ n0, excess_self_inf₃, ← excess_inf_self₂, sup_inf_assoc_of_le _ inf_le_left] at h
      exact le_trans (by gcongr n * exc N ?_; order) h)
    n0 (by linarith) (by positivity) (div_le_one_of_le₀ wide (sq_nonneg _)) (by rw [θ, div_div, div_le_one (by positivity)]; nlinarith) near size
  refine ⟨N, X, cN, oN, lN, large.trans (mul_le_mul_of_nonneg_right (by linarith) (rk_nonneg _)), x, fun τ => (spec τ).1, fun τ => (spec τ).2.1,
    fun τ => (spec τ).2.2.2, loc.trans (by rw [← add_mul]; gcongr; linarith), fun {Q B} _ oQ oB => ?_⟩
  rw [excess_inf_right_of_le₂ lN, excess_sup_eq_mul oN (T.on_K ..) (On.compl oC d), add_sub_cancel_left] at glob
  rw [T.rk_space]
  exact (v.integral_le_of_jets m fE fβ kβ' k margin tiny.le hN n1 d c oC x (fun τ => ⟨(spec τ).1, (spec τ).2.1, (spec τ).2.2.1⟩) oQ oB).trans
    (le_loss e η0 η' w u μ ν r (rk_nonneg Q) hn small (Divisor.area_mono inside.le) area fill share glob loc)

end SteinbergRankThree.Surface.Var
