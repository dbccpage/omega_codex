import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Limit.LimitLeaves
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Limit.Edges
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.LimitTerms

noncomputable section

namespace SteinbergRankThree.Picard.RescaledFrameLimit

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Lam Filter Topology Function Modules

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝒰 : Ultrafilter ℕ} {Ω : Lin} [Tensor Ω] [Complete Ω] {P ι : Type}
  [MulAction 𝔾 P] {S : Surface Ω 𝔾 P} {v : S.Var} [Fintype ι] [DecidableEq ι] {B : ℕ} (τ : RescaledFrameLimit K 𝒰 v) {μ : admissible ι} {r : ℕ+} {s : ℝ}

def Light (n : ℕ) (β : Profile 𝔾) : Prop := τ.HasSmallSupport β ∧ n * (τ.room * β.peak) ≤ 1

theorem thin_light (n) : ∀ᶠ β in thin 𝔾, τ.Light n β := τ.eventually_thin_hasSmallSupport.and (((tendsto_peak_thin.const_mul _).const_mul _).eventually_le_const (by simp))

namespace Scales

variable {τ} (𝒮 : τ.Scales ι B) {β : Profile 𝔾} {J : ι → ℕ} {b : ∀ i, Branch τ.limitLeafFamily (J i)}

structure LimForest (s : ℝ) (β : Profile 𝔾) (c : ∀ i, ℕ → Bough K (J i)) (b : ∀ i, Branch τ.limitLeafFamily (J i)) : Prop where
  lim (i) : τ.LimBranch (c i) (b i)
  suits (n) : Bough.Suits ((𝒮.win s).roots n) (τ.extra s n) (τ.t n • s • β) (c · n)
  forest (μ r k) : (𝒮.sheaves s).forest b k (𝒮.line μ r) = τ.sub fun n => (𝒮.term μ r s n).line (τ.extra s n) (τ.step s r n) μ ⊓ ⨅ i, (c i n).space (k i)
  ties (μ r k) : (𝒮.sheaves s).sheafRelations (s • β) b k (𝒮.line μ r) = τ.sub fun n => ⨆ i, (c i n).valuedBranchRelations (k i) ((𝒮.term μ r s n).frame i) (τ.t n • s • β)

theorem exists_limForest (light : τ.Light 1 β) (one : 1 ≤ s) (u : (𝒮.sheaves s).Suits b s τ.room {α | ∀ i, τ.Light (J i) α}) : ∃ c, 𝒮.LimForest s β c b := by
  choose c lim using fun i => τ.exists_limBranch (b i)
  have p := one_pos.trans_le one; have q := rate_pos
  have fits : τ.room * β.peak ≤ 1 := by simpa using light.2
  have sum i : ∑ j, τ.room * ((b i).α j).peak ≤ s := by
    grw [Finset.sum_le_sum fun j _ => (le_div_iff₀' (Nat.cast_pos.2 j.pos)).2 (u.thin i j i).2, ← one]
    simpa using mul_inv_le_one
  refine ⟨c, lim, fun n => ?_, fun μ r k => by simp only [sub_inf, sub_iInf, (lim _).space]; rfl, fun μ r k => ?_⟩
  · have t := τ.pos n; have f := (τ.cost_rate_mul_peak_le_room_mul_peak β).trans fits
    refine ⟨fun i j => (u.apart j).symm.mono (by rw [Window.roots_sites]; exact Set.subset_iUnion _ i) ((lim j).sites n),
      fun i j o => (u.disjoint o).mono ((lim i).sites n) ((lim j).sites n), ((light.1.smul _).smul _).sparse_star,
      fun i j => (lim i).α n j ▸ ((u.thin i j i).1.smul _).sparse, fun i => ?_, fun i => ?_, fun i j => ?_⟩
    · simp only [extra, Divisor.peak_smul, max_eq_left t.le, max_eq_left p.le, max_eq_right one]; field_simp; linarith
    · have := (Finset.sum_le_sum fun j _ => τ.cost_rate_mul_peak_le_room_mul_peak _).trans (sum i)
      simp only [(lim i).α, (lim i).root.width, u.root, Divisor.peak_smul, max_eq_left t.le, max_eq_left p.le, ← Finset.mul_sum] at this ⊢
      nlinarith [mul_pos t p]
    · rw [(lim i).α, (((lim i).leaf j).lim 0).width, Divisor.peak_smul, max_eq_left t.le]
      nlinarith [(τ.cost_rate_mul_peak_le_room_mul_peak _).trans (u.wide i j), (((b i).leaf j).frame 0).width_pos]
  rw [sub_iSup]
  refine iSup_congr fun i => ((lim i).sub_branchRelations_eq ((𝒮.win s).lim _ i) ((u.apart i).mono_right ((𝒮.sheaves s).sites_le (𝒮.line μ r) i)) (light.1.smul s)
    (le_trans ?_ (le_inf (u.root i).ge ((le_mul_of_one_le_right p.le (Sheaf.one_le_width ..)).trans (𝒮.width_eq one (𝒮.line μ r) i).ge)))
    (fun j => (u.thin i j i).1) (fun j => le_inf ?_ (u.wide i j)) _).symm
  · rw [Divisor.peak_smul, max_eq_left p.le]; nlinarith
  · grw [u.root, ← sum i]
    exact Finset.single_le_sum (fun j _ => (τ.cost_rate_mul_peak_le_room_mul_peak ((b i).α j)).trans' (mul_nonneg (by positivity) (Divisor.peak_nonneg _))) (Finset.mem_univ j)

variable {𝒮} [Nonempty ι] {c : ∀ i, ℕ → Bough K (J i)} {k : ∀ i, Fin (J i) → ℕ} (h : 𝒮.LimForest s β c b)
  (l : ∀ i j, k i j + netSize σ ≤ ((b i).leaf j).length)
include h l

theorem LimForest.long (n i j) : k i j + netSize σ ≤ ((c i n).leaf j).length := (l i j).trans (((h.lim i).leaf j).length n).ge

theorem LimForest.exact_leaf (a : Inside B μ r) (i j) : Exact (fun e => ((b i).leaf j).op (k i j + e))
    (fun e => (𝒮.sheaves s).forest b (update k i (k i + Pi.single j e)) (𝒮.line μ r))
    (fun e => (𝒮.sheaves s).sheafRelations (s • β) b (update k i (k i + Pi.single j e)) (𝒮.line μ r)) 0 := by
  simpa only [h.forest, h.ties, ((h.lim i).leaf j).op] using τ.exact fun n => (h.suits n).exact_leaf (h.long l n) (𝒮.holds a s n) i j

end Scales

abbrev whole (μ : admissible ι) : admissible ι := edgeLine Empty.elim 0 (degree μ)

theorem degree_whole (μ : admissible ι) : degree (whole μ) = degree μ := by
  ext a; simp only [whole, edgeLine, map_add, map_sum, map_nsmul, degree_canon]; simp [Pi.single_apply]

variable {τ} in
theorem Scales.line_whole (𝒮 : τ.Scales ι B) (h : Inside B μ r) (s) : (𝒮.line (whole μ) r).space s = ⨅ i, ((𝒮.win s).frame (ratio μ r) i).space := by
  have e : ratio μ r = ratio (whole μ) r := by unfold ratio; rw [degree_whole]
  simp only [e, line_space, ← ((𝒮.win s).lim _ _).space, ← sub_iInf, 𝒮.term_edgeLine (show Inside B (whole μ) r by rwa [Inside, degree_whole])]
  refine congrArg τ.sub (funext fun n => .trans ?_ (Ideals.sec_one.trans (𝒮.term (whole μ) r s n).framings.space_eq))
  unfold Edge.weight Ideals.sec; simp; rfl

theorem leafy [Nonempty ι] : (τ.windows ι).HasExactLeafNets τ.limitLeafFamily where
  whole x (h : x.Broad) := ⟨(whole x.1, x.2), show Frac.Broad _ by rwa [Frac.Broad, degree_whole], (eventually_ge_atTop {x}).mono fun D m => .of_forall fun s =>
    ⟨by simp only [windows_frame]; unfold ratio; rw [degree_whole], Scales.line_whole _ (h.inside (Finset.singleton_subset_iff.1 m)) s⟩⟩
  exact := (τ.thin_light 1).mono fun _ light x (h : x.Broad) => (eventually_ge_atTop {x}).mono fun D m J =>
    ⟨τ.room, _, eventually_all.2 fun i => τ.thin_light (J i), (eventually_ge_atTop 1).mono fun _ one _ u _ long =>
      ((τ.scales ι (Frac.bound D)).exists_limForest light one { u with }).elim fun _ f => f.exact_leaf long (h.inside (Finset.singleton_subset_iff.1 m))⟩

end SteinbergRankThree.Picard.RescaledFrameLimit
