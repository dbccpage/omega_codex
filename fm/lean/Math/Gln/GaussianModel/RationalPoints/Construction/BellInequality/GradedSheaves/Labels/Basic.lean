import Gln.GaussianModel.RationalPoints.Construction.BellInequality.Defs
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.Labels.FourthMoments
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Limit
import Gln.GaussianModel.Foundations.Galois.Label.Extension

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology MeasureTheory Galois Poincare
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [Finite ι] {k : Type} [Field k] [Module k L.M] [Scalars k L] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]
  {W : Stages c U I} {𝒰 : Ultrafilter I} {g g' : ∀ n, (W n).J → Chern} {C A : ℝ} {B : Set Chern}

namespace Stages
section
variable (W) (s t : ∀ n, Set (W n).J)

theorem fin_select : W.Fin (W.select s) := by
  refine .of (fun n j => ?_) fun n j => ?_ <;> unfold select <;> split_ifs
  exacts [Piece.fin_hi _, Piece.fin_lo _, W.on_hi n j, W.on_lo n j]

theorem select_union (n j) : W.select (fun n => s n ∪ t n) n j = W.select s n j ⊔ W.select t n j := by
  by_cases a : j ∈ s n <;> by_cases b : j ∈ t n <;> simp [select, a, b, Piece.lo_le_hi]

theorem rk_select (n) : (W n).rk (W.select s n) = (W n).sum fun j => (W n j).size * (s n).indicator 1 j :=
  (W n).sum_congr fun j => by by_cases a : j ∈ s n <;> simp [select, a, Piece.rk, Piece.size]

variable (g) in
theorem exists_law (n) : ∃ μ : ProbabilityMeasure Chern, (W n).size ≠ 0 →
    ∀ f : Chern → ℝ, Integrable f μ ∧ (W n).sum (fun j => (W n j).size * f (g n j)) = (W n).size * ∫ r, f r ∂μ := by
  by_cases z : (W n).size = 0
  · exact ⟨default, absurd z⟩
  let w j := (W n).weight j * (W n j).size / (W n).size
  have p j : 0 ≤ w j := div_nonneg (mul_nonneg ((W n).nonneg j) (Piece.size_nonneg _)) (W n).size_nonneg
  have i (f : Chern → ℝ) j (_ : j ∈ Finset.univ) : Integrable f (ENNReal.ofReal (w j) • .dirac (g n j)) := (integrable_dirac (by simp)).smul_measure (by simp)
  refine ⟨⟨∑ j, ENNReal.ofReal (w j) • .dirac (g n j), ⟨?_⟩⟩, fun _ f => ⟨integrable_finsetSum_measure.2 (i f), ?_⟩⟩
  · simpa [← ENNReal.ofReal_sum_of_nonneg fun j _ => p j] using show ∑ j, w j = 1 from (Finset.sum_div ..).symm.trans (div_self z)
  · rw [ProbabilityMeasure.coe_mk, integral_finsetSum_measure (i f), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (p j)]
    simp only [w, smul_eq_mul]; field_simp

end

namespace Limit
variable (Λ : W.Limit 𝒰 k K) {l l' : Label K Chern}

include Λ in
theorem exists_law (m : ∀ᶠ n in 𝒰, (W n).sum (fun j => (W n j).size * ‖g n j‖ ^ 4) ≤ C) : ∃ μ ∈ fourth (E := Chern) (C + 1),
    (∀ B ∈ Label.cells (μ : Measure Chern), Tendsto (fun n => (W n).rk (W.select (fun n => g n ⁻¹' B) n)) 𝒰 (𝓝 ((μ : Measure Chern).real B))) ∧
    ∀ {f : Chern → ℝ} {A}, Continuous f → (∀ r, |f r| ≤ A * (1 + ‖r‖ ^ 2)) →
      Tendsto (fun n => (W n).sum fun j => (W n j).size * f (g n j)) 𝒰 (𝓝 (∫ r, f r ∂μ)) := by
  choose ν h using W.exists_law g
  have pos := Λ.tendsto_size.eventually_const_lt one_pos
  have mem : ∀ᶠ n in 𝒰, ν n ∈ fourth (C + 1) := by
    filter_upwards [pos, m, (Λ.tendsto_size.mul_const (C + 1)).eventually_const_le (u := C) (by simp)] with n p m l
    exact ⟨(h n p.ne' _).1, le_of_mul_le_mul_left ((h n p.ne' _).2.ge.trans (m.trans l)) p⟩
  obtain ⟨μ, four, t : Tendsto ν 𝒰 _⟩ := isCompact_fourth.ultrafilter_le_nhds' (𝒰.map ν) mem
  have key {f : Chern → ℝ} {a} (t : Tendsto (fun n => ∫ r, f r ∂ν n) 𝒰 (𝓝 a)) : Tendsto (fun n => (W n).sum fun j => (W n j).size * f (g n j)) 𝒰 (𝓝 a) :=
    (one_mul a ▸ Λ.tendsto_size.mul t :).congr' (pos.mono fun n p => (h n p.ne' f).2.symm)
  refine ⟨μ, four, fun B b => ?_, fun c b => key ((continuousOn_fourth c b μ four).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t, mem⟩))⟩
  refine (key (f := B.indicator 1) ?_).congr fun n => (W.rk_select (fun n => g n ⁻¹' B) n).symm
  simp only [integral_indicator_one b.1]
  exact (ENNReal.tendsto_toReal (by simp)).comp (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' t b.2)

theorem exists_labels [Complete K] (m : ∀ᶠ n in 𝒰, (W n).sum (fun j => (W n j).size * ‖g n j‖ ^ 4) ≤ C) : ∃ l, Λ.Labels g l := by
  obtain ⟨μ, -, r, -⟩ := Λ.exists_law m
  have t B := Λ.to_lim (W.fin_select fun n => g n ⁻¹' B).toHas
  obtain ⟨l, law, e⟩ := Label.exists_of_algebra μ (Label.isSetAlgebra_cells (μ : Measure Chern)) (Label.generate_cells _)
    (fun B => Λ.lim (W.select fun n => g n ⁻¹' B)) (fun B _ B' _ => (((t B).sup (t B')).of_eq fun n j => (W.select_union ..).symm).lim_eq)
    fun B b => tendsto_nhds_unique (t B).tendsto_rk (r B b)
  exact ⟨l, fun B a b => e B ⟨a, law ▸ b⟩ ▸ t B⟩

namespace Labels
variable {Λ} (h : Λ.Labels g l)
include h

theorem tendsto_rk (m : MeasurableSet B) (z : l.law (frontier B) = 0) :
    Tendsto (fun n => (W n).sum fun j => (W n j).size * B.indicator 1 (g n j)) 𝒰 (𝓝 (l.law.real B)) :=
  l.rk_eq m ▸ (h B m z).tendsto_rk.congr (W.rk_select _)

theorem unique (h' : Λ.Labels g l') : l = l' := by
  have key B (b : B ∈ Label.cells (l.law + l'.law)) : l B = l' B := (h B b.1 (add_eq_zero.1 b.2).1).unique (h' B b.1 (add_eq_zero.1 b.2).2)
  exact Label.ext_of_generators (Label.generate_cells _) fun B b => ⟨key B b, key _ ((Label.isSetAlgebra_cells _).compl_mem b)⟩

section
variable (m : ∀ᶠ n in 𝒰, (W n).sum (fun j => (W n j).size * ‖g n j‖ ^ 4) ≤ C) {f : Chern → ℝ}
include m

theorem moments : Integrable (‖·‖ ^ 4) l.law ∧ ∀ {f : Chern → ℝ} {A}, Continuous f → (∀ r, |f r| ≤ A * (1 + ‖r‖ ^ 2)) →
    Tendsto (fun n => (W n).sum fun j => (W n j).size * f (g n j)) 𝒰 (𝓝 (∫ r, f r ∂l.law)) := by
  obtain ⟨μ, four, r, t⟩ := Λ.exists_law m
  suffices l.law = μ from this ▸ ⟨four.1, t⟩
  refine ext_of_generate_finite _ (Label.generate_cells (l.law + (μ : Measure Chern))) (fun _ a _ b _ => (Label.isSetAlgebra_cells _).inter_mem a b) (fun B b => ?_) (by simp)
  rw [← measureReal_eq_measureReal_iff, ← l.rk_eq b.1]
  exact tendsto_nhds_unique (h B b.1 (add_eq_zero.1 b.2).1).tendsto_rk (r B ⟨b.1, (add_eq_zero.1 b.2).2⟩)

theorem integrable_four : Integrable (‖·‖ ^ 4) l.law := (h.moments m).1

protected theorem integrable (c : Continuous f) (b : ∀ r, |f r| ≤ A * (1 + ‖r‖ ^ 2)) : Integrable f l.law :=
  integrable_of_fourth (μ := ⟨l.law, l.prob⟩) c b ⟨h.integrable_four m, le_rfl⟩

protected theorem tendsto (c : Continuous f) (b : ∀ r, |f r| ≤ A * (1 + ‖r‖ ^ 2)) :
    Tendsto (fun n => (W n).sum fun j => (W n j).size * f (g n j)) 𝒰 (𝓝 (∫ r, f r ∂l.law)) := (h.moments m).2 c b

protected theorem memLp : MemLp id 2 l.law :=
  (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 (h.integrable m (A := 1) (by fun_prop) (by simp))

theorem integral_four_le : ∫ r, ‖r‖ ^ 4 ∂l.law ≤ C := by
  have b (n : ℕ) (x : Chern) : |min (‖x‖ ^ 4) n| ≤ n * (1 + ‖x‖ ^ 2) :=
    (abs_of_nonneg (by positivity)).trans_le (min_le_of_right_le (le_mul_of_one_le_right (by simp) (by simp)))
  refine le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone (fun n => h.integrable m (by fun_prop) (b n)) (h.integrable_four m)
    (.of_forall fun _ => monotone_const.min Nat.mono_cast) (.of_forall fun _ => ?_)) fun n => le_of_tendsto (h.tendsto m (by fun_prop) (b n)) ?_
  · exact tendsto_const_nhds.congr' ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).mono fun _ h => (min_eq_left h).symm)
  · exact m.mono fun n => ((W n).sum_le fun j => mul_le_mul_of_nonneg_left (min_le_left ..) (Piece.size_nonneg _)).trans

end

protected theorem congr (near : Tendsto (fun n => (W n).sum fun j => (W n j).size * ‖g' n j - g n j‖ ^ 2) 𝒰 (𝓝 0)) : Λ.Labels g' l := fun B m z => by
  obtain ⟨Y, y⟩ := Λ.exists_lim (W.fin_select fun n => g' n ⁻¹' B).toHas
  refine (eq_of_forall_dist_le fun ε pos => ?_ : Y = l B) ▸ y
  have t := (ENNReal.tendsto_toReal (by simp)).comp (tendsto_measure_thickening_of_isClosed (μ := l.law) ⟨1, by simp⟩ (isClosed_frontier (s := B)))
  obtain ⟨u, p, small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (t.eventually_le_const (u := ε) (by simpa [z]))
  obtain ⟨δ, i, null⟩ := exists_null_frontier_thickening l.law (frontier B) p
  refine (le_of_tendsto_of_tendsto' (y.tendsto_dist (h B m z)) ((h.tendsto_rk Metric.isOpen_thickening.measurableSet null).add (near.mul_const (δ ^ 2)⁻¹))
    fun n => ?_).trans (by rw [zero_mul, add_zero]; exact small i)
  gather_sums
  refine (W n).sum_le fun j => ?_
  rw [mul_assoc, ← mul_add]
  have s := (W n j).size_nonneg
  have ind : 0 ≤ (Metric.thickening δ (frontier B)).indicator (1 : Chern → ℝ) (g n j) := Set.indicator_nonneg (by simp) _
  by_cases e : g' n j ∈ B ↔ g n j ∈ B
  · exact (dist_eq_zero.2 (by classical exact if_congr e rfl rfl)).trans_le (by positivity)
  refine ((y.has.has n j).dist_le ((h B m z).has.has n j)).trans ((by simp : _ = _).trans_le (le_mul_of_one_le_right s ?_))
  rcases le_or_gt δ ‖g' n j - g n j‖ with far | close
  · exact le_add_of_nonneg_of_le ind ((one_le_div (pow_pos i.1 2)).2 (pow_le_pow_left₀ i.1.le far 2))
  have key {B : Set Chern} (a : g n j ∈ B) (b : g' n j ∉ B) : g n j ∈ Metric.thickening δ (frontier B) := by
    obtain ⟨r, f, e⟩ := exists_mem_frontier_infDist_compl_eq_dist a (by grind)
    exact Metric.mem_thickening_iff.2 ⟨r, f, e ▸ (Metric.infDist_le_dist_of_mem b).trans_lt (by rwa [dist_eq_norm'])⟩
  classical
  rw [Set.indicator_of_mem (if a : g n j ∈ B then key a (by tauto) else frontier_compl B ▸ key (B := Bᶜ) a (by simp; tauto))]
  exact le_add_of_nonneg_right (by positivity)

protected theorem inv (Y : K.Sub ι) : l.Inv Y := by
  refine fun _ => measurable_induction (P := (l.Cuts · Y)) (Label.generate_cells l.law) (fun B b => (Label.cuts_iff b.1).2 ?_) (by simp [Label.cuts_iff])
    (fun _ _ => .compl) (fun _ _ => .union) fun V B k m e q => (Label.cuts_iff m).2 <|
      ge_of_tendsto' ((tendsto_const_nhds.inf_nhds (tendsto_powSub (l.tendsto k m e))).sup_nhds
        (tendsto_const_nhds.inf_nhds (tendsto_powSub (l.tendsto_compl k m e)))) fun n => (Label.cuts_iff (k n)).1 (q n)
  obtain ⟨X, x⟩ := Λ.exists_to Y
  refine x.le ((x.inf (h B b.1 b.2).pow).sup (x.inf (h Bᶜ b.1.compl (by simpa using b.2)).pow)) fun n j => ?_
  by_cases a : g n j ∈ B <;> simp [select, a, (x.has.has n j).le_top]

end Labels
end Limit
end Stages
end GaussianFoundations.Points.Construction.Flat
