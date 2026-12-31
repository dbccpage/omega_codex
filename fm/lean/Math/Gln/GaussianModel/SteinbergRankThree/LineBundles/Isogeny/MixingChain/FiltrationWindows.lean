import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.FlagHalving
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.Moments.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.ChainAxioms
noncomputable section
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds
open GaussianFoundations Flag Lin.Sub Sheaf MeasureTheory Finset
open scoped UpperHalfPlane symmDiff
variable {K : Lin} [Ranked K] [Scalars K] [Complete K] {ν ι : Type} [Fintype ν] [Fintype ι] [Nonempty ι] {τ : Bool → ℍ} {V : ι → Twist τ ν} {Z : Cls ν}
  {y P : GaussianFoundations.Flag (Subsheaf K ν ι)} {a : ℝ}

theorem exists_offset {φ v} (i : Integrates φ v) (z : ∀ t ∉ Set.Ioc 0 1, φ t = 0) (p : 0 < a) {n : ℕ} (l : 1 ≤ -a + n * a) :
    ∃ u ∈ Set.Ioc (-a) 0, v / a ≤ ∑ j ∈ range n, φ (u + j * a) := by
  obtain ⟨u, m, h⟩ := exists_setAverage_le (μ := volume) (s := Set.Ioc (-a) 0) (by simpa) (by simp)
    (integrable_finsetSum (range n) fun j _ => i.1.comp_add_right (j * a)).integrableOn
  refine ⟨u, m, le_of_eq_of_le ?_ h⟩
  have e := intervalIntegral.sum_integral_adjacent_intervals (a := fun j => -a + j * a) (n := n) fun _ _ => i.1.intervalIntegrable
  rw [intervalIntegral.integral_eq_integral_of_support_subset fun t k => Set.Ioc_subset_Ioc (by simp [p.le]) l (not_imp_comm.1 (z t) k), i.2] at e
  rw [setAverage_eq, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_finsetSum fun (j : ℕ) _ => (i.1.comp_add_right (j * a)).intervalIntegrable, ← e]
  simp [p.le, div_eq_inv_mul, add_mul]

def meanOverlap (P : GaussianFoundations.Flag (Subsheaf K ν ι)) (a : ℝ) (S : Set ι) : ℝ :=
  (lag 0 P (P.map (signMap S)) - lag a P (P.map (signMap S))) / Fintype.card ι / a

namespace Cools
variable (h : Cools V Z y P) (s : y.LawSupportedIn (.Icc 0 1)) (t : P.LawSupportedIn (.Icc 0 1)) (p : 0 < a)
include h s t p

theorem exists_chain {J : Type} [Fintype J] (w : J → ℝ) (S : J → Set ι) : ∃ c : Sheaf.Chain K V,
    (∀ ε > (0 : ℝ), c.Tempered ∧ c.σ (ε • Z) ≤ ε * (1 + 2 * a)) ∧ ∑ j, w j * meanOverlap P a (S j) ≤ ∑ j, w j * overlap c (S j) := by
  let n := ⌈(1 + a) / a⌉₊
  have lo : 1 + a ≤ n * a := (div_le_iff₀ p).1 (Nat.le_ceil _)
  have hi : (n - 1) * a < 1 + a := (lt_div_iff₀ p).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (by positivity)))
  obtain ⟨t, bot⟩ := lawSupportedIn_Icc_iff.1 t
  have top {u} (l : u ≤ 0) : P u = ⊤ := top_unique (t ▸ P.antitone l)
  obtain ⟨u, ⟨u₀, u₁⟩, l⟩ := exists_offset (Integrates.sum univ fun j => ((integrates_meanExcess 0 P (P.map (signMap (S j)))).sub
    (integrates_meanExcess a P (P.map (signMap (S j))))).mul (w j / Fintype.card ι)) (fun u m => by
      obtain k | k := le_or_gt u 0
      · simp only [Flag.map_apply, top k, Flag.Map.top, excess_eq_zero₂.2 le_top]; simp
      · have : 1 < u := by simpa [k] using m
        simp [bot u this, bot (u + a) (by linarith)]) p (n := n) (by linarith)
  let c : Sheaf.Chain K V := ⟨n, fun j => P (u + (n - j) * a), fun i j l => P.antitone (by gcongr; exact l), bot _ (by simp; linarith),
    top (by simpa), fun _ => h.algebraic _⟩
  have T (i : Fin n) : c.top i = P (u + i.rev * a) := by simp [c, Sheaf.Chain.top, Nat.cast_sub (Nat.succ_le_of_lt i.2)]
  have B (i : Fin n) : c.bot i = P (u + i.rev * a + a) := by simp [c, Sheaf.Chain.bot, Nat.cast_sub (Nat.succ_le_of_lt i.2)]; ring_nf
  refine ⟨c, fun ε e => c.σ_le (Z := ε • Z) (fun f => (h.pos f).smul e) (by positivity) fun (i : Fin n) U m => ?_, le_of_eq_of_le ?_ (l.trans_eq ?_)⟩
  · have d (M N : Cls ν) : (M - N).deg (ε • Z) = ε * (M.deg Z - N.deg Z) := by simp [Cls.deg, sub_mul]; ring
    rw [T, B] at m ⊢; obtain ⟨k, b, t⟩ := m
    have j₀ : 0 ≤ i.rev * a := by positivity
    have j₁ : (i.rev + 1) * a ≤ n * a := by gcongr; exact_mod_cast i.rev.2
    simp only [d, mul_assoc, mul_le_mul_iff_right₀ e]
    constructor
    · nlinarith [le_best (h.best (u + i.rev * a + a)) k, le_meanOn_sub b (le_top.trans (lawSupportedIn_Icc_iff.1 s).1.ge), rk_mono b]
    · nlinarith [le_best (h.best (u + i.rev * a)) k, meanOn_sub_le t s, rk_mono t]
  · rw [sum_div]; congr! 1; unfold meanOverlap; ring
  rw [sum_comm]; congr! 1 with j
  rw [← mul_sum, overlap_eq, div_mul_eq_mul_div, mul_div_assoc, sum_range]; congr 2
  refine (Fintype.sum_equiv Fin.revPerm _ _ fun (i : Fin n) => ?_).symm
  simp only [Chain.gr, T, B, Fin.revPerm_apply, add_zero, Flag.map_apply, signMap_apply]
  generalize u + i.rev * a = v
  rw [← sup_sup_distrib_right, inf_comm (summand _), inf_comm (summand _), ← show _ = _ ⊓ summand _ ⊔ _ ⊓ summand _ from Halved.inf_signs (halved _) (P v) (S j)]
  have := rk_sup_add_inf (P v ⊓ (P v).map (signs (S j))) (P (v + a))
  rw [inf_right_comm, inf_eq_right.2 (P.antitone (le_add_of_nonneg_right p.le))] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith

theorem meanOverlap_le (S T) : meanOverlap P a S ≤ meanOverlap P a T + share (S ∆ T) := by
  obtain ⟨c, -, l⟩ := h.exists_chain s t p ![1, -1] ![S, T]
  simp at l; linarith [overlap_le c S T]

theorem meanOverlap_nonneg (S) : 0 ≤ meanOverlap P a S := by
  obtain ⟨c, -, l⟩ := h.exists_chain s t p ![-1] ![S]
  simp at l; linarith [overlap_nonneg c S]
