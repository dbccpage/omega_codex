import Gln.GaussianModel.SteinbergForms.Lamination.LocalIdeals.TaylorOneVariable
import Mathlib.MeasureTheory.Integral.Indicator

noncomputable section

namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal

namespace Diag

variable [SteinbergRankThree.Datum] {σ : Scale} {P Q H ι : Type} [Leaf P] [Leaf Q] {S : Fin 2 → Slot P Q} {φ : Fin 2 → P → Q} {θ : Fin 2 → P → ℝ≥0}

variable (S φ) in
def both (t : Fin 2 → ℝ) (j : Fin 2) (i : σ) (f : P → Cl) : P → Cl :=
  (S (j + 1)).poly (expo (t (j + 1)) i) (φ (j + 1)) ((S j).poly (expo (t j) i) (φ j) f)

variable (S φ θ) in
structure IsBox : Prop where
  axis (j) : (S j).IsAxis (φ j) (θ j)
  indep {j k} : k ≠ j → ∀ z y, θ k ((S j).set z y) = θ k z

theorem IsBox.isOper (h : IsBox S φ θ) (t j) : IsOper (both (σ := σ) S φ t j) := ((h.axis _).isOper _).comp ((h.axis _).isOper _)

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [TopologicalSpace H] [MeasureSpace H] {L : Cuts K P H} {s : L.Fun} {t : Fin 2 → ℝ}
  {Y : Set H}

theorem rank_cut_le (y : MeasurableSet Y) : (L.cut Y).rank ≤ L.unit * volume.real (Y ∩ L.window) := le_of_tendsto' (L.rank_cut y) fun i => by
  classical
  have := Fintype.card_le_of_injective (fun u v => (⟨_, L.deg_lt i u v⟩ : Fin (σ.N i))) fun a b e =>
    (L.deg i).injective (Finsupp.ext fun v => congrArg Fin.val (congrFun e v))
  exact mul_le_of_le_one_right (mul_nonneg L.unit_pos.le measureReal_nonneg) (div_le_one_of_le₀ (by norm_cast; simpa using this) (by positivity))

theorem IsBox.app_eq (h : IsBox S φ θ) (t j s) :
    L.app (both S φ t j) s = (S (j + 1)).along L (φ (j + 1)) (t (j + 1)) ((S j).along L (φ j) (t j) s) :=
  LinearMap.congr_fun (Jets.app_comp ((h.axis _).isOper _) ((h.axis _).isOper _)) s

variable [OpensMeasurableSpace H]

theorem only_eq_zero [IsFiniteMeasureOnCompacts (volume : Measure H)] {Z : ℝ → Set H} (y : MeasurableSet Y) (z : ∀ ε, MeasurableSet (Z ε))
    (l : ∀ g ∈ Y, ∀ᶠ ε in 𝓝 0, g ∈ Z ε) (h : ∀ ε > 0, L.only (Y ∩ Z ε) s = 0) : L.only Y s = 0 := by
  have k := tendsto_measure_of_tendsto_indicator (μ := volume) (A := ∅) (𝓝[>] 0) (fun ε => (y.diff (z ε)).inter L.isOpen_window.measurableSet)
    isClosed_closure.measurableSet L.bounded.measure_ne_top (.of_forall fun _ _ h => subset_closure h.2) fun g =>
      ((eventually_imp_distrib_left.2 (l g)).filter_mono nhdsWithin_le_nhds).mono (by grind)
  replace k := ((ENNReal.tendsto_toReal (by simp)).comp k).const_mul L.unit
  refine DFunLike.ext _ _ fun x => SteinbergRankThree.Bop.rank_eq_zero.1 ((SteinbergRankThree.Bop.rank_nonneg _).antisymm'
    ((ge_of_tendsto k (eventually_nhdsWithin_of_forall fun ε p => ?_)).trans (by simp)))
  conv_lhs => rw [← Set.inter_union_sdiff Y (Z ε), only_union (y.inter (z ε)) (y.diff (z ε)) disjoint_inf_sdiff, LinearMap.add_apply, h ε p, zero_add,
    only_apply]
  exact (SteinbergRankThree.Bop.rank_mul_le_left ..).trans (rank_cut_le (y.diff (z ε)))

namespace IsBox
variable (h : IsBox S φ θ)
include h

theorem app_mem {η : ι → P → ℝ≥0} {u} (l : s ∈ L.boxIdeal η u) (b : ∀ n z, η n z ≤ 1) (e : ∀ n j z y, η n ((S j).set z y) = η n z) (t j) :
    L.app (both S φ t j) s ∈ L.boxIdeal η u := by
  refine (iSup_le fun n s l => vanishTo_le_boxIdeal _ _ n ?_ : _ ≤ (L.boxIdeal η u).comap (L.app (both S φ t j))) l
  rw [h.app_eq]; exact (h.axis _).along_mem_vanishTo ((h.axis _).along_mem_vanishTo l (b n) (e n _) _) (b n) (e n _) _

theorem app_eq_zero (l : s ∈ L.boxIdeal θ t) (j) : L.app (both S φ t j) s = 0 := by
  refine (iSup_le fun k s l => ?_ : _ ≤ LinearMap.ker (L.app (both S φ t j))) l
  rw [LinearMap.mem_ker, h.app_eq]
  obtain rfl | n := eq_or_ne k j
  · rw [(h.axis k).along_eq_zero l le_rfl, map_zero]
  obtain rfl : k = j + 1 := by omega
  exact (h.axis _).along_eq_zero ((h.axis _).along_mem_vanishTo l (h.axis _).le_one (h.indep n) _) le_rfl

theorem mem_sup_iff {M : L.Sub} {j} (k : ∀ s ∈ M, L.app (both S φ t j) s ∈ M) (e : L.only .univ s = s) :
    s ∈ L.boxIdeal θ t ⊔ M ↔ L.app (both S φ t j) s ∈ M := by
  refine ⟨fun l => ?_, fun l => Submodule.mem_sup.2 ⟨_, ?_, _, l, sub_add_cancel ..⟩⟩
  · obtain ⟨x, a, y, b, rfl⟩ := Submodule.mem_sup.1 l
    simpa [h.app_eq_zero a] using k y b
  rw [h.app_eq, ← sub_add_sub_cancel _ ((S j).along L (φ j) (t j) s)]
  exact add_mem (vanishTo_le_boxIdeal _ _ _ ((h.axis _).sub_along_mem e _))
    (vanishTo_le_boxIdeal _ _ _ ((h.axis _).sub_along_mem (by rw [(h.axis j).only_along, e]) _))

theorem mem_iff (e : L.only .univ s = s) : s ∈ L.boxIdeal θ t ↔ L.app (both S φ t 0) s = 0 := by
  simpa using h.mem_sup_iff (M := ⊥) (j := 0) (t := t) (by simp) e

theorem only_mem_iff (y : MeasurableSet Y) : L.only Y s ∈ L.boxIdeal θ t ↔ L.only Y (L.app (both S φ t 0) s) = 0 := by
  rw [h.mem_iff (only_univ_cut y s), only_app _ (h.isOper ..)]

theorem comap_eq (y : MeasurableSet Y) (t) : (L.boxIdeal θ t).comap (L.only Y) = LinearMap.ker (L.only Y * L.app (both S φ t 0)) :=
  Submodule.ext fun _ => h.only_mem_iff y

end IsBox
end Diag
end SteinbergForms.Lam
