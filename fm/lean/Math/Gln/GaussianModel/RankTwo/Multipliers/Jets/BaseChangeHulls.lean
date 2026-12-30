import Gln.GaussianModel.RankTwo.Multipliers.Jets.Cover
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Family
import Gln.GaussianModel.MaassForms.Variety.StableHull.Main

namespace RankTwoForms.Jets
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Maass.Varieties.Stable Maass.Yomdin Filter Topology

variable {I : Type} {Ω Ω' : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] [∀ n, Tensor (Ω' n)] [∀ n, Complete (Ω' n)]
  {𝓕 : Varieties Ω (Fin 2)} {𝓖 : Varieties Ω' (Fin 2)} (e : Changes 𝓕 𝓖) {X : ∀ n, Sys (Ω' n)} {Λ : ℝ} {α : Type} [Countable α]

theorem eventually_absorbed_map (x : 𝓖.Over X) : ∀ᶠ T : 𝓕.Pad in 𝓕.late .univ, 𝓖.Absorbed (e.sys T.sys * X) T.κ := by
  obtain ⟨f, top⟩ := 𝓖.unbounded.out
  obtain ⟨Y, h⟩ := (Eventually.mono x fun n x => exists_over_base_covers (e.term n) x (ε := 1 / (f n + 1)) (by positivity)) |> Filter.skolem.1
  have y : 𝓕.Over Y := by rw [Varieties.Over, ← e.filter_eq]; exact h.mono fun _ h => h.1
  have c : 𝓖.Covers (e.sys Y) X := fun ε p => by filter_upwards [h, (tendsto_inv top).eventually_le_const p] with n h l using h.2.mono l
  filter_upwards [eventually_swallows_sys_mul _ y, e.eventually_isPad₂ _] with T s t
  obtain ⟨k, B, z, b, le⟩ := e.absorbs_baseChange (T.over.mul y) T.κ_pos s
  have o := t.box.even.over
  have w : 𝓖.Over B := (b.box z).even.over
  refine t.absorbed_of_swallows x ⟨k, B, z, b, fun Λ l => ?_⟩
  refine (((c.mul_left o).mul_right w).hullIn_le ((o.mul (e.over y)).mul w) ((o.mul x).mul w)
    (fun n => by have := T.κ_pos n; have := z n; positivity) l).trans ((hullIn_congr ?_ (.of_forall fun _ => rfl)).ge.trans (le Λ l))
  exact (e.sys_mul T.over y).mono fun n => congrArg (· * B n)

theorem tendsto_hullIn_map (x : 𝓖.Over X) (l : 0 ≤ Λ) :
    Tendsto (fun T : 𝓕.Pad => 𝓖.hullIn (e.sys T.sys * X) T.κ Λ) (𝓕.late .univ) (𝓝 (𝓖.hull X Λ)) := by
  refine tendsto_order.2 ⟨fun c h => (e.eventually_isPad₂ _).mono fun _ t => h.trans_le (t.hull_le x l), fun c h => ?_⟩
  obtain ⟨S, h⟩ := ((tendsto_hullOver .univ x l).eventually_lt_const ((hullOver_univ x l).trans_lt h)).exists
  obtain ⟨ε, p, lt⟩ := exists_pos_mul_lt (sub_pos.2 h) Λ
  obtain ⟨δ, d, k⟩ := exists_corankDominated 𝓖 p
  filter_upwards [eventually_absorbed_map e S.over, eventually_width_le_and_le_width (fun i _ => mul_pos d (S.width_pos i)) 0, e.eventually_isPad₂ _] with T ab w t
  have := (k .univ S.isPad t .one (by rwa [mul_one]) (fun i m => ⟨w.1 i m, by simpa using (mul_pos d (S.width_pos i)).le⟩) (by simp)).hullIn_le x l
  simp only [Finset.compl_univ, Finset.prod_empty, mul_one, Pad.unit_univ] at this lt
  linarith

theorem exists_base_map {X : α → ∀ n, Sys (Ω' n)} {β : Type} [Countable β] {B : β → ∀ n, Sys (Ω n)} (x : ∀ j, 𝓖.Over (X j)) (b : ∀ j, 𝓕.Over (B j)) :
    ∃ O κ, 𝓕.Box O 0 ∧ (∀ n, 0 < κ n) ∧ (∀ j, 𝓕.Absorbed (O * B j) κ) ∧ ∀ j Λ, 0 ≤ Λ → 𝓖.hullIn (e.sys O * X j) κ Λ = 𝓖.hull (X j) Λ := by
  obtain ⟨D, c, dense⟩ := TopologicalSpace.exists_countable_dense NNReal
  have := c.to_subtype
  let f : Filter 𝓕.Pad := (⨅ i, comap (·.width i) (𝓝 0)) ⊓ (⨅ j, 𝓟 {T | 𝓕.Absorbed (T.sys * B j) T.κ}) ⊓
    ⨅ p : α × D, comap (fun T => 𝓖.hullIn (e.sys T.sys * X p.1) T.κ p.2) (𝓝 (𝓖.hull (X p.1) p.2))
  have : f.NeBot := neBot_of_le (f := 𝓕.late .univ) <| le_inf (le_inf (le_iInf fun i => (tendsto_width_free (Finset.mem_univ i)).le_comap)
    (le_iInf fun j => le_principal_iff.2 (eventually_absorbed_sys_mul _ (b j)))) (le_iInf fun p => (tendsto_hullIn_map e (x _) p.2.1.2).le_comap)
  obtain ⟨T, h⟩ := exists_seq_tendsto f
  simp only [f, tendsto_inf, tendsto_iInf, tendsto_comap_iff, tendsto_principal] at h
  have ab (j) : ∀ᶠ k in 𝓕.slow, 𝓕.Absorbed (fun n => (T (k n)).sys n * B j n) fun n => (T (k n)).κ n := by
    obtain ⟨m, h⟩ := eventually_atTop.1 (h.1.2 j)
    filter_upwards [absorbed_diag (fun k => h (max k m) (le_max_right ..)) fun _ => Pad.κ_pos _, slow_tendsto] with k h t ε p
    filter_upwards [h ε p, t.eventually_ge_atTop m] with n h l
    simpa only [max_eq_left l, Pi.mul_apply] using h
  have lim (p : α × D) := tendsto_diag (fun m => tendsto_hullIn ((e.over (T m).over).mul (x p.1)) (T m).κ_pos p.2.1.2) (h.2 p)
  simp only [Varieties.slow, e.filter_eq] at lim
  obtain ⟨k, o, ab, lim⟩ := ((box_diag (b := 0) (.of_forall fun m => (T m).box) h.1.1).and
    ((eventually_countable_forall.2 ab).and (eventually_countable_forall.2 lim))).exists
  have pos (n) := (T (k n)).κ_pos n
  refine ⟨_, _, o, pos, ab, fun j Λ l => Eq.trans ?_ (hullOver_univ (x j) l)⟩
  refine congrFun (((continuousOn_hullIn ((e.over o.even.over).mul (x j)) pos).comp_continuous NNReal.continuous_coe NNReal.coe_nonneg).ext_on dense
    ((continuousOn_hullOver (x j)).comp_continuous NNReal.continuous_coe NNReal.coe_nonneg) fun Λ m => ?_) ⟨Λ, l⟩
  exact (𝓖.lim_eq (e.filter_eq ▸ lim (j, ⟨Λ, m⟩))).trans (hullOver_univ (x j) Λ.2).symm

end RankTwoForms.Jets
