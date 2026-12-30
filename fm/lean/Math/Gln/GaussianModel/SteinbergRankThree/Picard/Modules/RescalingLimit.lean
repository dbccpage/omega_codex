import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Axioms
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.TorsionFree
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Tree.LaminationFrames
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Limit.Edges

namespace SteinbergRankThree.Picard.RescaledFrameLimit

open GaussianFoundations Maass RankTwoForms Filter Topology Finset Divisor Modules

variable [Datum] {σ : Scale} {K Ω : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝒰 : Ultrafilter ℕ} [Tensor Ω] [Complete Ω] {P : Type}
  [MulAction 𝔾 P] {S : Surface Ω 𝔾 P} {v : S.Var} (τ : RescaledFrameLimit K 𝒰 v) {b : ℝ} {N : Set 𝔾}

include τ

theorem torsionFree : IsAddTorsionFree Ω.M := have := torsionFree_of_adic K; torsionFree_of_emb (τ.j.comp (udiag 𝒰 K))

theorem trees (l : τ.S₀.bound ≤ b) (h : (Frames.mk (Lam.frames K) b N).Trees) : (Frames.mk v.frames b N).Trees := fun ι _ U up ψ x => by
  choose T lim using fun i => τ.exists_lim (x.mem i)
  have p (n) : 0 < τ.t n := one_pos.trans_le (τ.one_le n)
  have wide (i j) (e : up i = j ∨ some i = j) : τ.S₀.bound * (ψ i).peak ≤ (U j).width := by
    refine (mul_le_mul l ?_ (by simp) (τ.S₀.bound_pos.le.trans l)).trans (x.wide j)
    obtain e | rfl := e
    · exact le_add_of_nonneg_of_le (by cases j <;> simp) (single_le_sum (f := fun i => (ψ i).peak) (by simp) (by simpa))
    · exact le_add_of_nonneg_right (sum_nonneg (by simp))
  have D (i) := (lim (up i)).D_wide (lim (some i)) (x.disjoint fun e => (x.depth.choose_spec i i e).false) (le_inf (wide i _ (.inl rfl)) (wide i _ (.inr rfl)))
  have t := τ.tendsto_excess₂ (fun n => univ.inf fun i => (T i n).space) fun n => univ.sup fun i => (T (up i) n).D (T (some i) n) (τ.t n • ψ i)
  simp only [sub_finsetInf, sub_finsetSup, (lim _).space, D] at t
  refine le_of_tendsto_of_tendsto' t ((tendsto_finsetProd _ fun i _ => (lim i).tendsto_unit).mul_const _) fun n => ?_
  have e : ∑ i, (τ.t n • ψ i).peak = τ.t n * ∑ i, (ψ i).peak := by simp [(p n).le, mul_sum]
  refine (h (T := (T · n)) ⟨fun i => (lim i).1 n, fun i j d => (lim i).disjoint (lim j) (x.disjoint d) n, x.depth,
    fun i => (x.small i).imp fun _ => .imp fun _ k u m => k u (tsupport_smul_subset _ _ m), fun i => ?_⟩).trans_eq ?_
  · refine le_of_eq_of_le ?_ ((lim i).width n ▸ mul_le_mul_of_nonneg_left (x.wide i) (p n).le)
    cases i <;> simp [(p n).le, ← mul_sum] <;> ring
  · simp only [e, (lim _).width, ← mul_sum, area_smul, max_eq_left (p n).le, prod_mul_distrib, prod_const, card_univ, Fintype.card_option]; ring

theorem remainders (l : τ.S₀.bound ≤ b) (h : (Frames.mk (Lam.frames K) b N).Remainders) : (Frames.mk v.frames b N).Remainders := by
  intro U U' ψ f f' d α a β k
  obtain ⟨T, lim⟩ := τ.exists_lim f.mem
  obtain ⟨T', lim'⟩ := τ.exists_lim f'.mem
  have p (n) : 0 ≤ τ.t n := zero_le_one.trans (τ.one_le n)
  have D {φ} (k : φ ≤ ψ) := lim.D_wide lim' d ((mul_le_mul l (peak_mono k) (by simp) (τ.S₀.bound_pos.le.trans l)).trans (le_inf f.wide f'.wide))
  have fits {T U} (lim : τ.Lim T U) (f : (Frames.mk v.frames b N).Fits U ψ) (n) : (Frames.mk (Lam.frames K) b N).Fits (T n) (τ.t n • ψ) :=
    ⟨lim.1 n, (tsupport_smul_subset ..).trans f.small, by
      rw [peak_smul, max_eq_left (p n), lim.width, mul_left_comm]; exact mul_le_mul_of_nonneg_left f.wide (p n)⟩
  rw [← D a, ← D k, ← D (inf_le_left.trans a), ← sub_sup]
  refine congrArg _ (funext fun n => ?_)
  have e (α β : Profile 𝔾) : τ.t n • (α ⊓ β) = τ.t n • α ⊓ τ.t n • β := by ext; simp [p n, mul_min_of_nonneg]
  have m {α} (a : α ≤ ψ) : τ.t n • α ≤ τ.t n • ψ := by rw [← inf_eq_left, ← e, inf_of_le_left a]
  exact e α β ▸ h (fits lim f n) (fits lim' f' n) (lim.disjoint lim' d n) _ (m a) _ (m k)

theorem hasRules : HasRules v.frames := by
  filter_upwards [Lam.eventually_trees K, Lam.eventually_remainders K] with N t r
  filter_upwards [t, r, eventually_ge_atTop τ.S₀.bound] with b t r l using ⟨τ.trees l t, τ.remainders l r⟩

end SteinbergRankThree.Picard.RescaledFrameLimit
