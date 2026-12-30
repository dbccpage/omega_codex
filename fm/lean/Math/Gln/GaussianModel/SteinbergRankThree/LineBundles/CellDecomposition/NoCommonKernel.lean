import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Koszul

noncomputable section

namespace SteinbergRankThree.Bundles

open GaussianFoundations Maass RankTwoForms Half Lam Filter MeasureTheory Topology
open scoped NNReal

variable [Datum] {P Γ H : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]
  {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {L : Cuts K P H} {s : L.Fun} {w : ℝ}

theorem _root_.SteinbergRankThree.Lam.Peaks.Full.exists_le {N : Peaks P H} {C R F g z k} (h : N.Full C R F) (m : g ∈ C) (r : z ∈ region P R) (n : k ≠ 0) :
    ∃ c, N.ω g z ^ k ≤ ‖N.part F g k c z‖₊ := by
  obtain ⟨c, -, l⟩ := (Finset.le_sup_iff (N.pos g z)).1 (h.sup_eq m r).ge
  have := nnnorm_sub_le_of le_sup_left ((N.part_sub_pow n F g c z).trans (le_sup_right (a := ‖N.part F g k c z‖₊)))
  grw [sub_sub_cancel, nnnorm_pow, ← l] at this
  exact ⟨c, (le_sup_iff.1 this).resolve_right (mul_lt_of_lt_one_left (pow_pos (N.pos g z) k) (inv_lt_one_of_one_lt₀ one_lt_ell)).not_ge⟩

theorem _root_.SteinbergRankThree.Lam.Peaks.eq_zero [OpensMeasurableSpace H] (N : Peaks P H) (p : 0 < w) (e : L.only .univ s = s) (h : ∀ c, N.scalar L w c s = 0) : s = 0 := by
  classical
  choose b l using fun R => s.exists_bdd (R + 1)
  choose t ge using fun R => (((N.isNef (σ := σ)).1.isMetric fun R g =>
    ((domain_region ⊥ R).exists_pos (N.nef g R) fun z _ => N.pos g z).imp fun _ h => ⟨h.1, fun _ => h.2⟩).power (.expo w) |>.eventually_ge R L.bounded).exists
  have lim c : Tendsto (N.partOp L · w c s) atTop (𝓝 0) := by
    rw [← h c]; simp only [Peaks.partOp, LinearMap.sum_apply]; exact (Tendsto.comp ((N.isScalar p c).hasSum s) (N.tendsto_colour c) :)
  choose F full small using fun R (n : ℤ) => ((N.eventually_full L.bounded R).and (eventually_all.2 fun c => Jets.tendsto_zero.1 (lim c) (R + 1) (t R + n))).exists
  have models F c : L.Models (fun s => N.partOp L F w c (s ())) fun i g f z => N.part F g (expo w i) c z * f () z :=
    (Cuts.Models.sum (F := F c) fun a _ => ((Cuts.Models.var ()).mul ((N.isScalar p c).isMult a)).only (N.measurable c a)).congr (by simp [Peaks.partOp])
      fun i g f => by ext; simp [Peaks.part, Finset.sum_filter, Finset.sum_mul, ite_apply]
  refine (Cuts.Models.var ()).eq_zero (s := fun _ => s) (fun _ => (isMetric_stair b).1) (fun _ => ⟨e, ⊥, Cuts.leOver_stair l⟩) (.of_forall fun 𝕜 => ?_)
  filter_upwards [L.shadow_obeys 𝕜 _ _, eventually_countable_forall.2 fun R => eventually_countable_forall.2 fun n => eventually_all.2 fun c =>
    (models (F R n) c).bdd (𝕜 := 𝕜) (s := fun _ => s) (small R n c) (.of_forall fun _ _ _ k => (N.isFn_part _ _ _ _).mul (k ()))] with x ob small R T
  filter_upwards [eventually_all.2 (small R ⌊T⌋), ge R, scaledExponent_pos p] with i small ge pos z r
  obtain ⟨c, l⟩ := (full R ⌊T⌋).exists_le (subset_closure (ob.1 i)) r pos.ne'
  specialize small c z r
  grw [nnnorm_mul, ← l, ← ge _ (subset_closure (ob.1 i)) z r, size_add, Int.floor_le T] at small
  exact le_of_mul_le_mul_left small (size_pos ..)

theorem BasePointFreeSections.eq_zero [IsFoliation P Γ H] (W : BasePointFreeSections P Γ H) (p : 0 < w) (e : L.only .univ s = s) (h : ∀ c, (W.sect c).scalar L w s = 0) : s = 0 := by
  lamination_instances P Γ H; exact W.peaks.eq_zero p e h

end SteinbergRankThree.Bundles
