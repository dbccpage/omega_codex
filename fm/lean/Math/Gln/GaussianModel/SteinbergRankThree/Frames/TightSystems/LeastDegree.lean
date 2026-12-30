import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.LeastDegree.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.LeastDegree.Multiplicities
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.LeastDegree.ThickKernels
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.LeastDegree.ApproximateIsomorphisms
import Gln.GaussianModel.SteinbergRankThree.Frames.Conjugates
import Gln.GaussianModel.SteinbergRankThree.Frames.LeftFractions.Entropy.Main

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] [v.Pointed]

namespace Surface.Var.Setting
variable (R : v.Setting Φ)

theorem frequently_fills (c : v.Corrects) (h : ∀ t, ∀ w > 0, ∀ ε > 0, ∃ᶠ β in thin G, ∃ Y, R.IsTight t ε w ((1 + ε) * w) β Y)
    {T : Φ → Frame Ω G P} (m : ∀ φ, T φ ∈ v.frames ∧ (T φ).width = (R.scaling φ).scale) (t : Finset Φ) {δ : ℝ} (p : 0 < δ) (l : δ ≤ 1) :
    ∃ᶠ β : Profile G in thin G, ∃ N A, (sys N A).Over R.const R.field ∧ A ≤ N ∧ rk N ≤ (1 + δ) * (1 / β.area) * exc N A ∧
      ∀ φ ∈ t, Into v.const δ (v.pad (T φ) ((R.scaling φ).app β)) (R.conj φ (sys N A)) := by
  classical
  obtain ⟨ε, e, rfl⟩ : ∃ ε > 0, 26 * ε = δ := ⟨δ / 26, by positivity, by ring⟩
  refine ((h (insert 1 t) (1 + ε) (by positivity) ε e).and_eventually (thin_ne_zero.and ((Filling.thin_full (m 1).1 e).and
    (R.thin_all (t := insert 1 t) fun φ _ => S.thin_fits (v.subset (m φ).1))))).mono ?_
  rintro β ⟨⟨Y, y⟩, z, full, fits⟩
  have into {φ} (i : φ ∈ insert 1 t) : Into v.const (ε + 2 * ε) (v.pad (T φ) ((R.scaling φ).app β)) (R.conj φ Y) := by
    obtain ⟨T', m', w, -, h⟩ := (y.has i).into (2 * ε) (by linarith)
    exact (c.widen (m φ).1 m' (fits φ i) (y.has i).ne_zero (by nlinarith [(m φ).2, R.scale_pos φ]) ε e).trans h
  have one := t.mem_insert_self 1
  have lo := into one
  have hi := y.free one
  replace fits := fits 1 one
  simp only [R.one_conj y.over, R.app_one, R.scale_one] at lo hi fits
  have b := Divisor.area_pos.2 z
  have sq : ε * ε ≤ ε := by nlinarith
  have same {Λ} (l : 0 ≤ Λ) : Y.hull R.const Λ = Y.hull v.const Λ :=
    congr($(R.rawHull_eq R.values (R.le y.over.source) y.over.kernel l) / Y.rank).symm
  replace lo := (lo.covers v.rich (v.over_pad (m 1).1 fits z) (R.over y.over)).hull_le (Λ := 1 / β.area) (by positivity)
  replace hi := hi.hull_le (R.over y.over) z one_pos
  simp only [(m 1).2, R.scale_one, one_pow] at full hi
  obtain ⟨N, A, o, le, i, size⟩ := y.over.exists_small (L := 1 / β.area) (ε := 23 * ε) R.rich R.le (by positivity) (by positivity) (by linarith)
    (by rw [same (by positivity)]; linarith [show 0 < ε * (1 / β.area) by positivity]) (by
      rw [same (by positivity), show 4 * (1 / β.area) = (2 * 1) ^ 2 / β.area by ring]
      linear_combination (norm := (apply le_of_eq; field)) (hi + 3 * sq) / β.area + 2 * full + 2 * lo)
  exact ⟨N, A, o, le, size.trans (by have := exc_nonneg N A; gcongr; norm_num), fun φ f =>
    ((into (t.mem_insert_of_mem f)).trans (R.into_conj φ i y.over o)).mono (by linarith)⟩

theorem exists_nearIso_cells (k : R.ThickPointsRational) (c : v.Corrects) (h : ∀ t, ∀ w > 0, ∀ ε > 0, ∃ᶠ β in thin G, ∃ Y, R.IsTight t ε w ((1 + ε) * w) β Y)
    {T : Φ → Frame Ω G P} (m : ∀ φ, T φ ∈ v.frames ∧ (T φ).width = (R.scaling φ).scale) {t : Finset Φ} {J : Type} [Finite J] {χ : J → Profile G}
    (cell : ∀ j, S.IsCell (χ j)) (fits : ∀ φ ∈ t, ∀ j, S.Fits (T φ) ((R.scaling φ).app (χ j))) {ε : ℝ} (e : 0 < ε) :
    ∃ (N : _) (A : J → Ω.Sub Unit), R.const N ∧ (∀ j, R.field (A j)) ∧ ∀ φ ∈ t,
      NearIso v.const ε (T φ).space (fun j => (T φ).K v.pt ((R.scaling φ).app (χ j))) (R.act φ N) fun j => R.act φ (A j) := by
  have p : 0 < min (ε / 7800) 1 := by positivity
  obtain ⟨β, ⟨N, A, o, le, size, into⟩, price, near⟩ := ((R.frequently_fills c h m t p (min_le_right ..)).and_eventually
    ((eventually_all.2 fun j => Filling.price_eventually_area_div_mem_Ioo₂ (cell j).ne_zero).and
      (R.thin_all fun φ i => thin_nearIso_shade (m φ).1 (fits φ i) (fun j => R.app_ne_zero φ (cell j).ne_zero) p))).exists
  obtain ⟨n, a, -⟩ := Sys.over_sys.1 o
  refine ⟨N, _, n, fun j => k.mem (cell j).small (cell j).ne_zero (price j) a, fun φ i => ?_⟩
  have s := pow_ne_zero 2 (R.scale_pos φ).ne'
  convert (near φ i _ _ (R.conj_sys φ n a ▸ R.over_conj φ o) ((R.act φ).mono a (R.le n) le) (R.conj_sys φ n a ▸ into φ i) ?_).mono
    (δ' := ε) (by linarith [min_le_left (ε / 7800) 1]) using 2 with j
  · rw [k.act φ (cell j).small (fits φ i j).small (cell j).ne_zero (price j) a, Scaling.area_app, Scaling.area_app, mul_left_comm 2,
      mul_div_mul_left _ _ s]
  · rwa [(R.act φ).rk_eq (R.le n), (R.act φ).exc_apply_apply (R.le n) a, (m φ).2, Scaling.area_app, div_mul_cancel_left₀ s, ← one_div]

theorem nearFrames_of_tight (k : R.ThickPointsRational) (c : v.Corrects) (n : HasConnectedFamily v.frames)
    (h : ∀ t, ∀ w > 0, ∀ ε > 0, ∃ᶠ β in thin G, ∃ Y, R.IsTight t ε w ((1 + ε) * w) β Y) : R.NearFrames := by
  obtain ⟨T, all, n⟩ := n
  have m (φ) := all _ (R.scale_pos φ)
  refine ⟨1, fun φ => T (R.scaling φ).scale, by simpa using m, fun z => (n z).imp fun c h w p => ?_, _,
    (tendsto_peak_thin.const_mul S.bound).eventually_le_const (u := 1) (by simp), fun t _ ψ small ε e => ?_⟩
  · obtain ⟨φ, rfl, -⟩ := R.flow p
    exact ⟨_, ⟨φ, rfl⟩, (m φ).2, h _ p⟩
  have V : ∀ᶠ u in 𝓝 1, u ∈ S.nhd ∧ ∀ φ ∈ t, (R.scaling φ).aut u ∈ S.nhd :=
    .and S.nhd_mem (t.eventually_all.2 fun φ _ => (map_continuous (R.scaling φ).aut).tendsto' 1 1 (map_one _) S.nhd_mem)
  obtain ⟨J, _, χ, g, s, cells, sup⟩ := exists_small_cells ψ V
  choose z sub i peak using cells
  obtain ⟨δ, d, lt⟩ := exists_pos_mul_lt e (Fintype.card J)
  obtain ⟨N, A, n, a, near⟩ := R.exists_nearIso_cells k c h m (t := t) (χ := χ) (fun j => ⟨fun _ u => (sub j u).1, z j⟩) (fun φ f j =>
    ⟨v.subset (m φ).1, by rw [Scaling.tsupport_app]; exact Set.image_subset_iff.2 fun _ u => (sub j u).2 φ f, by
      rw [Scaling.peak_app, (m φ).2, mul_left_comm]
      exact mul_le_of_le_one_right (R.scale_pos φ).le ((mul_le_mul_of_nonneg_left (peak j) S.bound_pos.le).trans (small _))⟩) d
  have b (j) : R.field (v.act (g j) (A j)) := let ⟨φ, _, h⟩ := R.translate (g j); h (a j) ▸ R.act.mem φ (a j)
  have b' (i) : R.field ((s i).inf fun j => v.act (g j) (A j)) := Finset.inf_induction R.field.top (fun _ x _ => R.field.inf x) fun j _ => b j
  refine ⟨N, _, n, fun i => ⟨R.field.inf (R.le n) (b' i), inf_le_left⟩, fun φ f => ?_⟩
  convert (((near φ f).act (fun _ => v.field_K (m φ).1 _) (fun j => R.field_le (R.act.mem φ (a j)))
    fun j => (R.scaling φ).aut (g j)).finsetInf d.le s).mono lt.le using 2 with i i
  · simp only [← sup, Finset.apply_sup_eq_sup_comp _ (R.scaling φ).app_sup (R.scaling φ).app_zero, Frame.K_finsetSup, Function.comp_def,
      Scaling.app_about, v.act_K _ (m φ).1, Frame.K_smul]
  · rw [(R.act φ).map_inf (R.le n) (b' i), (R.act φ).map_finsetInf fun j _ => b j]
    simp only [R.act_act _ _ (a _)]

end Surface.Var.Setting
end SteinbergRankThree
