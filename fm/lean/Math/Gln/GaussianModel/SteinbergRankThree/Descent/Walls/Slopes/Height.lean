import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Defs
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Main
import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.GaussianFlags.TruncatedHeights
import Gln.GaussianModel.RankTwo.TameSystems.GaussianFlags.ClassIntegral
import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.SupermodularMaxima
import Gln.GaussianModel.Foundations.Slopes.HarderNarasimhanSteps

noncomputable section
namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf Filter Topology MeasureTheory

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {A B N : (Fun k).Sub Unit} {α : S.SystemClass₂} {μ : ℝ}

theorem dot_one_chern (a : S.V.Subsheaf A) : dot (1, 0) (S.chern A) = ∑ i, ht ((S.V.height i).emb A) := by
  simp [← poles_eq_chern, poles_fst a, add_comm]

namespace Slopes

theorem nef_one : Nef ((1, 0) : S.SystemClass₂) := S.nef_rulings zero_le_one

@[simp] theorem chern_top : S.chern ⊤ = 0 := Chern.const S.V.const.top

@[simp] theorem chern_bot : S.chern ⊥ = 0 := Chern.const (Class.bot _)

theorem height_nonneg (A) : 0 ≤ dot (1, 0) (S.chern A) := nef_one.dot_nonneg (nef_chern A)

theorem submodular (n : Nef α) (a : S.V.Subsheaf A) (b : S.V.Subsheaf B) :
    dot α (S.chern (A ⊔ B)) + dot α (S.chern (A ⊓ B)) ≤ dot α (S.chern A) + dot α (S.chern B) := by
  simpa using (Chern.submodular a b).dot n

theorem isClosed_height {φ : _ → ℝ} (c : Continuous φ) : IsClosed {A | S.V.Subsheaf A ∧ dot (1, 0) (S.chern A) ≤ φ A} :=
  isClosed_iff_frequently.2 fun A h => by
    have (v) (l : φ A < v) : S.V.Subsheaf A ∧ dot (1, 0) (S.chern A) ≤ v := by
      have := isClosed_dot_poles (ι := Unit) (nef_one (S := S)) (by simp) v
      simp only [poles_eq_chern] at this
      exact isClosed_iff_frequently.1 this A ((h.and_eventually ((c.tendsto A).eventually_le_const l)).mono fun _ h => ⟨h.1.1, h.1.2.trans h.2⟩)
    exact ⟨(this _ (lt_add_one _)).1, le_of_forall_gt_imp_ge_of_dense fun v l => (this v l).2⟩

variable (S) in
def degree : HarderNarasimhanLattice (fun A : (Fun k).Sub Unit => S.V.Subsheaf A) rk fun A => -dot (1, 0) (S.chern A) :=
  .ofRank (fun a b => ⟨Class.sup _ a b, Class.inf _ a b, by linarith [submodular nef_one a b]⟩) ⟨0, fun A _ => neg_nonpos.2 (height_nonneg A)⟩

instance : (degree S).IsComplete := HarderNarasimhanLattice.isComplete_of_closed _ fun c => by simpa only [le_neg (a := c)] using isClosed_height (S := S) continuous_const

theorem degree_le : (degree S).Le A B μ ↔ S.SlopeBound (1, 0) A B μ := by simp only [HarderNarasimhanLattice.Le, SlopeBound, neg_sub_neg]

theorem tendsto_chern {J : Type*} {l : Filter J} {Z : J → _} (a : S.V.Subsheaf A) (t : Tendsto Z l (𝓝 A))
    (z : ∀ᶠ j in l, S.V.Subsheaf (Z j) ∧ dot (1, 0) (S.chern (Z j)) ≤ dot (1, 0) (S.chern A)) : Tendsto (fun j => S.chern (Z j)) l (𝓝 (S.chern A)) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_
  obtain ⟨δ, d, k⟩ := (Maass.Gauss.family a).exists_length_le e
  filter_upwards [Metric.tendsto_nhds.1 t δ d, z] with j p ⟨z, q⟩
  simp only [dot_one_chern z, dot_one_chern a, ← Maass.Gauss.height_rulings z, ← Maass.Gauss.height_rulings a] at q
  simpa [dist_eq_norm, poles_eq_chern] using (Flags.norm_proj_le _).trans (k _ (Maass.Gauss.family z) (by simpa [Varieties.gap] using p.le) (le_add_of_le_of_nonneg q d.le))

theorem height_stack {u : Label (Fun k) ℝ} {A : ℝ → _} (h : u.HasIntegral A B) (c : u.In S.V.const.toClass) (s : ∀ᵐ t ∂u.law, S.V.Subsheaf (A t))
    (i : Integrable (fun t => dot (1, 0) (S.chern (A t))) u.law) : S.V.Subsheaf B ∧ dot (1, 0) (S.chern B) = ∫ t, dot (1, 0) (S.chern (A t)) ∂u.law := by
  classical
  obtain ⟨A', k, a, s⟩ : ∃ A', u.HasIntegral A' B ∧ A' =ᵐ[u.law] A ∧ ∀ t, S.V.Subsheaf (A' t) := by
    obtain ⟨U, n, m, s⟩ := s.exists_measurable_mem
    have a : ∀ᵐ t ∂u.law, U.piecewise A ⊤ t = A t := mem_of_superset n fun t m => by simp [m]
    have k := u.hasIntegral_of_off (A := U.piecewise A ⊤) (h.measurable.piecewise m stronglyMeasurable_const) fun t => by
      by_cases m : t ∈ U <;> simp [m, h.off]
    exact ⟨_, (k.eq_iff h).2 a ▸ k, a, fun t => by by_cases m : t ∈ U <;> simp [m, s]⟩
  replace a : (fun t => dot (1, 0) (S.chern (A t))) =ᵐ[u.law] fun t => ∑ i, ht ((S.V.height i).emb (A' t)) :=
    a.mono fun t e => by simpa only [← e] using dot_one_chern (s t)
  choose v e n g using fun j => Maass.Gauss.exists_label (S.V.height j) k c fun t => (s t).1
  have b : S.V.Subsheaf B := ⟨k.mem S.V.field.closed (fun _ => S.V.le (c _)) fun t => (s t).1, fun j => Maass.Gauss.bdl_of_eht_lt_top <| by
    rw [Maass.Gauss.eht_eq_lintegral_law (g j) (n j), e]
    refine (lintegral_mono fun t => ?_).trans_lt (i.congr a).lintegral_lt_top
    rw [Maass.Gauss.eht_eq_ofReal_ht ((s t).2 j)]
    exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum (fun j _ => ht_nonneg ((s t).2 j)) (Finset.mem_univ j))⟩
  choose _ i q using fun j => e j ▸ Maass.Gauss.ht_integral (g j) (n j) (b.2 j)
  exact ⟨b, by simp only [integral_congr_ae a, integral_finsetSum _ fun j _ => i j, dot_one_chern b, q]⟩

end Slopes
open Slopes

theorem exists_raise (_ : S.V.field A) (b : S.V.Subsheaf B) (l : A ≤ B) (μ : ℝ) : ∃ Y, S.V.Subsheaf Y ∧ A ≤ Y ∧ Y ≤ B ∧
    ∀ Z, S.V.Subsheaf Z → A ≤ Z → Z ≤ B → dot (1, 0) (S.chern Y) + μ * rk Y ≤ dot (1, 0) (S.chern Z) + μ * rk Z ∧
      (dot (1, 0) (S.chern Z) + μ * rk Z ≤ dot (1, 0) (S.chern Y) + μ * rk Y → Y ≤ Z) := by
  let T : Super ((Fun k).Sub Unit) := ⟨fun Z => Z ∈ Set.Icc A B ∧ S.V.Subsheaf Z, fun Z => -dot (1, 0) (S.chern Z), ⟨B, ⟨l, le_rfl⟩, b⟩,
    fun x y => ⟨⟨le_sup_of_le_left x.1.1, sup_le x.1.2 y.1.2⟩, Class.sup _ x.2 y.2⟩, fun x y => ⟨⟨le_inf x.1.1 y.1.1, inf_le_of_left_le x.1.2⟩, Class.inf _ x.2 y.2⟩,
    fun x y => (degree S).supermodular x.2 y.2, ⟨0, fun Z _ => neg_nonpos.2 (height_nonneg Z)⟩, fun c => by
      simp only [le_neg (a := c), and_assoc]; exact isClosed_Icc.inter (isClosed_height continuous_const)⟩
  let U : Super ((Fun k).Sub Unit) := ⟨fun Z => T.P Z ∧ T.gap (-μ) Z ≤ 0, fun _ => 0, ⟨_, T.best_mem _, (T.gap_best _).le⟩,
    fun x y => ⟨T.sup x.1 y.1, (T.gap_sup_le x.1 y.1 _).trans (add_nonpos x.2 y.2)⟩,
    fun x y => ⟨T.inf x.1 y.1, by linarith [T.gap_inf_add_sup x.1 y.1 (-μ) (-μ), T.gap_nonneg (T.sup x.1 y.1) (-μ), x.2, y.2]⟩,
    fun _ _ => le_rfl, ⟨0, fun _ _ => le_rfl⟩, fun _ => (T.isClosed_gap _ _).inter isClosed_const⟩
  obtain ⟨y, g⟩ := U.best_mem (-1)
  refine ⟨_, y.2, y.1.1, y.1.2, fun Z z i j => ?_⟩
  have p : T.P Z := ⟨⟨i, j⟩, z⟩
  have e Z : T.gap (-μ) Z = T.H (-μ) - (-dot (1, 0) (S.chern Z) + -μ * rk Z) := rfl
  refine ⟨by linarith [T.gap_nonneg p (-μ), e Z, e (U.best (-1))], fun m => ?_⟩
  have q : U.P Z := ⟨p, by linarith [e Z, e (U.best (-1))]⟩
  have := (U.le_H (U.inf ⟨y, g⟩ q) (-1)).trans_eq (U.H_eq _)
  simp only [show ∀ Z, U.d Z = 0 from fun _ => rfl] at this
  exact inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left (by linarith))

theorem _root_.RankTwoForms.Surf.SlopeBound.cls_le {α} (h : S.SlopeBound α A B μ) (nef : Nef α) (a : S.V.Subsheaf A) (l : A ≤ B) (n : S.V.const N) (le : N ≤ B)
    (p : 0 < exc N A) : dot α (S.cls (sys N A)) ≤ μ := by
  have := submodular nef (subsheaf_const n) a
  rw [Chern.kernel n a.1, Chern.const n, dot_smul_right, dot_zero_right] at this
  refine le_of_mul_le_mul_left ?_ p
  linear_combination this + h (Class.sup _ (subsheaf_const n) a) le_sup_right (sup_le le l) + μ * (rk_sup_add_inf N A - excess_eq_rank_sub_rank_inf₂ N A)

end SteinbergRankThree.Descent
