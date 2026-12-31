import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Limit.Edges
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Limit.SmallIdealPerturbation

noncomputable section

namespace SteinbergRankThree.Picard

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam Filter Topology Set Function

variable [Datum] {ι κ : Type} [Fintype ι] [Fintype κ] {μ ξ : admissible ι}

def fill (ξ : admissible ι) (N : ℕ) : admissible ι := ξ + ∑ a, (N - degree ξ a) • ⟨_, canon_mem a⟩

abbrev Frac.pure (μ : admissible ι) (r : ℕ+) : Frac ι := (2 • μ + (r : ℕ) • ∑ a, ⟨_, canon_mem a⟩, 2 * r)

abbrev Frac.near (ξ : admissible ι) (N : ℕ+) (μ : admissible ι) (r : ℕ+) : Frac ι := ((2 * N : ℕ) • μ + (r : ℕ) • fill ξ N, 2 * N * r)

theorem fill_eq (ξ : admissible ι) (N) : fill ξ N = ξ + canonicalLineProduct fun a => N - degree ξ a := rfl

theorem degree_fill {N} (l : ∀ a, degree ξ a ≤ N) (a) : degree (fill ξ N) a = N := by simp [fill_eq, l]

theorem eventually_degree_le (ξ : admissible ι) : ∀ᶠ N : ℕ+ in atTop, ∀ a, degree ξ a ≤ N :=
  eventually_all.2 fun _ => tendsto_PNat_val_atTop_atTop.eventually_ge_atTop _

theorem Frac.broad_pure (μ : admissible ι) (r) : (pure μ r).Broad := by simp [Broad, sum_canon]

theorem Frac.broad_near {N : ℕ+} (l : ∀ a, degree ξ a ≤ N) (μ r) : (near ξ N μ r).Broad := fun a => by simp [degree_fill l]; nlinarith

private theorem below_nsmul {μ ν : admissible ι} (h : μ.1.Below ν.1) (n : ℕ) : (n • μ).1.Below (n • ν).1 := by
  induction n with | zero => rfl | succ _ k => exact k.add h

theorem Frac.near_below {N : ℕ+} (l : ∀ a, degree ξ a ≤ N) (μ r) :
    (((pure μ r).2 : ℕ) • (near ξ N μ r).1).1.Below (((near ξ N μ r).2 : ℕ) • (pure μ r).1).1 := by
  have : (fill ξ N).1.Below ((N : ℕ) • canonicalLineProduct 1).1 := by
    rw [show (N : ℕ) • canonicalLineProduct 1 = canonicalLineProduct (degree ξ) + canonicalLineProduct fun a => N - degree ξ a by
      simp only [canonicalLineProduct, ← Finset.sum_add_distrib, ← add_smul, Nat.add_sub_cancel' (l _), Finset.smul_sum, Pi.one_apply, one_smul]]
    exact (below_canons ξ).add .rfl
  rw [show ((near ξ N μ r).2 : ℕ) • (pure μ r).1 = ((2 * r : ℕ+) : ℕ) • ((2 * N : ℕ) • μ + (r : ℕ) • (N : ℕ) • canonicalLineProduct 1) by simp only [sum_canon]; push_cast; module]
  exact below_nsmul (.add .rfl (below_nsmul this _)) _

variable [DecidableEq ι] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]
  {𝒰 : Ultrafilter ℕ} {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction 𝔾 P] {S : Surface Ω 𝔾 P} {v : S.Var} (τ : RescaledFrameLimit K 𝒰 v)

theorem Roots.At.line_eq_thick {R : Roots K ι} (A : R.At) {W : ι → ℝ} {u} (p : 0 ≤ W) (q : 0 ≤ u) (e : ∀ a, A.w a = W a + degree μ a * u) :
    A.line W u μ = thick A.framings (reduced μ) u := by rw [thick, ← T_eq_ideal A.framings p q e]; rfl

variable {τ} in
theorem RescaledFrameLimit.Scales.line_eq_thick {B r} (𝒮 : τ.Scales ι B) (h : Inside B μ r) (s) :
    (𝒮.line μ r).space s = τ.sub fun n => thick ((𝒮.win s).term n (ratio μ r)).framings (reduced μ) (τ.step s r n) := by
  simp only [line_space, fun n => (𝒮.term μ r s n).line_eq_thick (fun a => (τ.extra_pos s n a).le) (τ.step s r n).2.le (𝒮.w_eq h s n)]

variable {τ} in
theorem RescaledFrameLimit.Window.tendsto_rk {D : Type} {w : D → ι → ℝ} (𝒲 : τ.Window w) (d) :
    Tendsto (fun n => rk (𝒲.term n d).source.space) 𝒰 (𝓝 (∏ a, rk (𝒲.frame d a).space)) := by
  have (a : ι) := τ.tendsto_excess₂ (fun n => ((𝒲.term n d).frame a).space) fun _ => ⊥
  simp only [(𝒲.lim ..).space, sub_bot, excess_bot₂] at this
  refine (tendsto_finsetProd _ fun a _ => this a).congr fun n => ?_
  generalize 𝒲.term n d = A
  rw [← rk_finsetInf_indep fun a _ b _ e => On.indep (A.frame a).on_space (A.frame b).on_space (A.framings.disjoint e), Finset.inf_univ_eq_iInf]
  exact congrArg _ (Label.Source.space_pi ..).symm

theorem reduced_edgeLine_mem (e : κ → Edge ι) (t w) : reduced (edgeLine e t w) ∈ gaps ι := by
  let M := (AddSubmonoid.closure (range Line.basic)).comap (admissible ι).subtype
  exact reduced_mem (show edgeLine e t w ∈ M from add_mem (sum_mem fun j _ => M.nsmul_mem (AddSubmonoid.subset_closure (by exact ⟨.inr (e j), rfl⟩)) _)
    (sum_mem fun a _ => M.nsmul_mem (AddSubmonoid.subset_closure (by exact ⟨.inl a, rfl⟩)) _))

theorem RescaledFrameLimit.excess_near (e : κ → Edge ι) (t w) : ∀ᶠ r in atTop, ∀ ξ, ∀ δ > 0, ∀ᶠ N in atTop, ∀ᶠ D in atTop, ∀ s, letI M := (τ.windows ι).sheaves D s
    exc (M.space (.pure (edgeLine e t w) r)) (M.space (.near ξ N (edgeLine e t w) r)) ≤ δ * ∏ a, rk (M.frame (.pure (edgeLine e t w) r) a).space := by
  have h := eventually_excess_thick_le τ.lam (reduced_edgeLine_mem e t w)
  generalize edgeLine e t w = μ at *
  have top := tendsto_PNat_val_atTop_atTop
  filter_upwards [top.eventually h] with r h ξ δ p
  obtain ⟨ν, g, below⟩ : ∃ ν : admissible ι, reduced ν ∈ gaps ι ∧ ν.1.Below ξ.1 := let ⟨_, m, h⟩ := ξ.2; ⟨_, reduced_mem m, h⟩
  filter_upwards [eventually_degree_le ν, (top.const_mul_atTop' two_pos).eventually (h _ g δ p)] with N deg key
  filter_upwards [eventually_ge_atTop {Frac.pure μ r}, eventually_ge_atTop {Frac.near ν N μ r}] with D m₁ m₂ s
  have := τ.space_le (x := .near ν N μ r) (y := .near ξ N μ r) D s (below_nsmul (.add .rfl (below_nsmul (by
    rw [fill_eq, fill_eq, degree_congr below.factor]; exact below.add .rfl) _)) _)
  have h := (Frac.broad_pure μ r).inside (m₁ (Finset.mem_singleton_self _))
  have k := (Frac.broad_near deg μ r).inside (m₂ (Finset.mem_singleton_self _))
  grw [← this]
  simp only [windows_space, windows_frame]
  generalize τ.scales ι (Frac.bound D) = 𝒮
  rw [𝒮.line_eq_thick h, 𝒮.line_eq_thick k, ratio_eq (Frac.near_below deg μ r)]
  refine le_of_tendsto_of_tendsto' (τ.tendsto_excess₂ _ _) (((𝒮.win s).tendsto_rk _).const_mul δ) fun n => ?_
  simp only [AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, fill_eq, congrArg reduced sum_canon, reduced_canonicalLineProduct, one_pow, mul_one, thick_pow]
  refine le_of_eq_of_le (congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_)) (key _ _ (τ.step s r n).2 fun a => (𝒮.w_eq h s n a).trans ?_) <;>
    simp [extra, sum_canon] <;> field_simp
  ring

end SteinbergRankThree.Picard
