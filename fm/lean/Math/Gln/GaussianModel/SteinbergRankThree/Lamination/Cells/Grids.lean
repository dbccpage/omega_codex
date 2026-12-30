import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Frame
import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Connected

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Filter Topology MeasureTheory Finset Cuts

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

local instance : DistribMulAction Gt (Profile 𝔾) := Divisor.instDistribMulActionCarrier (G := 𝔾)

theorem Sparse.support_smul {B} {V : Set Gt} (h : Sparse B V) {ψ : Profile 𝔾} (l : tsupport ψ ⊆ V) (g : 𝔾) :
    Sparse B (Function.support (g • ψ : Profile 𝔾)) :=
  (h.translate g⁻¹ 1).mono le_rfl fun u m => l (subset_closure (by rw [mul_one]; exact m))

variable (K) in
theorem eventually_excess_kernel : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, ∀ T ∈ frames K, ∀ ψ : Profile 𝔾, tsupport ψ ⊆ V → b * ψ.peak ≤ T.width →
    ∀ x, exc T.space (T.K x ψ) = T.unit * ψ.area := by
  obtain ⟨B, C, h⟩ := Label.exists_rdim_sections_inf_cellKer (K := K)
  have r := rate_pos
  filter_upwards [eventually_sparse B] with V sp
  filter_upwards [eventually_ge_atTop (rate * |C|)] with b big T m ψ l wide x
  refine le_antisymm (by simpa [T.K_zero] using T.exc_le x (zero_le (a := ψ))) ?_
  obtain ⟨F, g, rfl⟩ := m
  rw [← ψ.area_translate (g := g)]
  refine le_of_tendsto ((tendsto_below _).const_mul _) (eventually_mem_nhdsWithin.mono fun ε p => ?_)
  have := h F.label F.w _ (isSimple_below p (g • ψ)) ((sp.support_smul l g).mono le_rfl support_below) (fun u => le_of_mul_le_mul_left (by
    have := (isSimple_below p (g • ψ)).nonneg u; have := ψ.peak_nonneg
    grw [← mul_assoc, le_abs_self C, below_le p, Divisor.le_peak, Divisor.peak_translate, big]; exact wide) r) x
  change F.label.cellUnit * _ ≤ exc F.source.space (F.source.sub _)
  grw [cellKer_anti (below_le p (g • ψ)), ← F.source.sub_top, F.excess_sub_eq le_top, this]; simp

variable (K) in
theorem exists_card_mul_area_le_excess (R : ℕ) : ∃ R' : ℕ, ∃ C > (0 : ℝ), ∀ {ι : Type} [Fintype ι] {y : ι → Hs} {Y} {d : ℕ},
    (∀ k, Y k ⊆ region Hs R ∧ ∃ r > 0, disc (y k) r = Y k) → Separates y Y d → 0 < d → ∀ T ∈ frames K, ∀ ψ : Profile 𝔾,
    LeafSeparated R R' (Function.support ψ) → C * d * ψ.peak ≤ T.width →
      T.unit * (Fintype.card ι * ψ.area) ≤ exc T.space (univ.inf fun k => T.K (point (y k)) ψ) := by
  obtain ⟨R', C, c, h⟩ := exists_rdim_sections_inf_iInf_cellKer K R
  have r := rate_pos
  refine ⟨R', rate * C, by positivity, ?_⟩
  rintro ι _ y Y d hY sep d0 _ ⟨F, g, rfl⟩ ψ sp (wide : _ ≤ rate * F.w)
  rw [← ψ.area_translate (g := g)]
  refine le_of_tendsto (((tendsto_below _).const_mul _).const_mul _) (eventually_mem_nhdsWithin.mono fun ε p => ?_)
  have := h hY sep d0 F.label F.w _ (isSimple_below p (g • ψ))
    (fun u δ a b => sp (g⁻¹ * u) δ (support_below a :) (by rw [mul_assoc]; exact (support_below b :)))
    fun u => le_of_mul_le_mul_left (by grw [below_le p, Divisor.le_peak, Divisor.peak_translate]; linarith) r
  have i : F.source.space ⊓ (univ.inf fun k => (F.frame.translate g).K (point (y k)) ψ) ≤
      F.source.sub (⨅ k, F.label.cellKer (point (y k)) (below ε (g • ψ : Profile 𝔾))) := by
    rw [F.source.sub_iInf fun _ => full_cellKer .., inf_univ_eq_iInf]
    exact inf_le_inf_left _ (iInf_mono fun k => F.source.sub_mono (cellKer_anti (below_le p _)))
  change F.label.cellUnit * _ ≤ exc F.source.space _
  refine le_trans ?_ ((excess_inf_le₂ _ F.source.space _).trans_eq (add_eq_right.2 (excess_self₃ _)))
  grw [i, ← F.source.sub_top, F.excess_sub_eq le_top, this]; simp [mul_left_comm]

variable (K) in
theorem eventually_grids : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ ψ : Profile 𝔾, tsupport ψ ⊆ V → ∃ δ > (0 : ℝ), ∃ w : ℝ, ∀ t > (0 : ℝ),
    ∀ W ≥ t * w, ∀ x : Point, ∃ (n : ℕ) (u : Fin n → 𝔾), δ * (W / t) ^ 2 ≤ n ∧ ∀ T ∈ frames K, W ≤ T.width →
      T.unit * (n * (t • ψ).area) ≤ exc T.space (univ.inf fun j => T.K (u j • x) (t • ψ)) := by
  obtain ⟨R, r⟩ := exists_smul_point_region
  obtain ⟨R', C, c, h⟩ := exists_card_mul_area_le_excess K R
  obtain ⟨B, lonely⟩ := exists_leafSeparated R R'
  filter_upwards [eventually_sparse B] with V sp ψ l
  have := ψ.peak_nonneg; have := (Fact.out : ℓ.Prime).pos
  have o : (1 : ℝ) < ℓ := one_lt_ell
  refine ⟨(ℓ * (C * (18 * (R + 1)) * (ψ.peak + 1)))⁻¹ ^ 2, by positivity, C * (18 * (R + 1)) * (ψ.peak + 1), fun t t0 W big x => ?_⟩
  obtain ⟨j, a, b⟩ := exists_nat_pow_near ((one_le_div (by positivity)).2 big) o
  obtain ⟨u, z, m, rfl⟩ := r x
  obtain ⟨δ, Y, hY, sep⟩ := exists_grid m j
  refine ⟨_, fun k => toGt (δ k) * u⁻¹, ?_, fun T m wide => ?_⟩
  · have : 0 < W := big.trans_lt' (by positivity)
    rw [pow_succ, ← div_lt_iff₀ (by positivity)] at b
    push_cast; grw [← b]; exact le_of_eq (by field_simp)
  have := h (fun k => (hY k).imp_right (.imp fun _ h => ⟨h.1, h.2.2⟩)) sep (by positivity) T m (t • ψ)
    (lonely _ (sp.mono le_rfl (subset_closure.trans ((ψ.tsupport_smul_subset t).trans l)))) (by
      grw [Divisor.peak_smul, max_eq_left t0.le, (lt_add_one ψ.peak).le]; push_cast; linarith [(le_div_iff₀ (by positivity)).1 a])
  simpa only [Fintype.card_fin, mul_smul, inv_smul_smul, point_smul] using this

theorem Label.connected (L : Label K Hs Γ G) {ψ : Profile 𝔾} (n : ψ ≠ 0) :
    ∃ s : ℝ, ∀ w > 0, ∃ T ∈ frames K, T.width = w ∧ ∀ x, T.K x ((s * w) • ψ) = ⊥ := by
  obtain ⟨s, h⟩ := exists_cellKer_eq_bot K L.isOpen_window L.nonempty n
  refine ⟨s / rate, fun w p => ?_⟩
  obtain ⟨F, a, b⟩ := L.exists_framing (div_pos p rate_pos)
  refine ⟨_, F.frame_mem, by rw [F.frame_width, a, mul_div_cancel₀ _ rate_pos.ne'], fun x => ?_⟩
  rw [F.frame_K, ← F.source.sub_sections_inf, show s / rate * w = s * F.w by rw [a]; ring, h _ b _ F.pos, F.source.sub_bot]

end SteinbergRankThree.Lam
