import Gln.GaussianModel.AbcAndZeta.Zeta.ApproximateHeightBound

noncomputable section

open NumberField Discrete Discrete.PartitionProfile CatZeroCone EuclideanCone EuclideanCone.Ultralimit
  ModP Filter Topology ParabolicBundle FiltrationCone
open scoped NNReal RealInnerProductSpace House

namespace FontaineMazurTheory.Model

theorem mean_filtration {K : Type} [Field K] (G : GaussianModel K) (x) : (G.filtration x).mean = 0 := by
  have keeps (g : Symmetry) (x) : (G.filtration (g • x)).mean = (G.filtration x).mean := by
    rw [G.filtration_smul]; exact RealFiltration.mean_map _ _
  obtain ⟨g, ξ, eq⟩ := x.exists_coeffs
  obtain rfl : x = Symmetry.ofLocalPerm g • ofCoeffs ξ := PartitionProfile.ext eq
  have rot (c : Fin 2 → ℝ≥0) (unit : c 0 ^ 2 + c 1 ^ 2 = 1) :
      (G.filtration (ofCoeffs (rotateCoeffs c ξ))).mean = (G.filtration (ofCoeffs ξ)).mean := by
    rw [← rotate_ofCoeffs]; exact keeps (.rotation unit) _
  have split : rotateCoeffs ![3 / 5, 4 / 5] ξ =
      (3 / 5 : ℝ≥0) • rotateCoeffs ![1, 0] ξ + (4 / 5 : ℝ≥0) • rotateCoeffs ![0, 1] ξ := by
    simp [rotateCoeffs]
  have := rot ![3 / 5, 4 / 5] (by norm_num)
  rw [split, G.filtration_ofCoeffs_add, RealFiltration.mean_coneAdd, ofCoeffs_smul, ofCoeffs_smul,
    G.filtration_nnreal_smul, G.filtration_nnreal_smul, RealFiltration.mean_smul,
    RealFiltration.mean_smul, rot _ (by simp), rot _ (by simp)] at this
  push_cast at this
  rw [keeps]
  linarith

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}

theorem inner_ofConst_const (x : X) (c : ℝ) : ⟪x, (ofConst _ (.const c) : X)⟫ = c * x.mean :=
  tendsto_nhds_unique (x.represents_out.tendsto_inner (.const _)) <| by
    simpa only [RealFiltration.inner_const_right] using x.represents_out.tendsto_mean.const_mul c

theorem mean_of_isCentered (x : X) [h : IsCentered x] : x.mean = 0 := by
  have nonneg (c : ℝ) : 0 ≤ ⟪x, (ofConst _ (.const c) : X)⟫ := by
    refine closure_minimal (t := {x : X | 0 ≤ ⟪x, (ofConst _ (.const c) : X)⟫})
      (Set.forall_mem_image.2 fun y hy => ?_) (isClosed_le (by fun_prop) (by fun_prop)) h.mem
    change 0 ≤ ⟪y 1, _⟫
    induction hy with
    | ray i =>
      simp only [one_smul]
      rw [isConeEmbedding_ofConst.map_inner, RealFiltration.inner_const_right, mean_filtration, mul_zero]
    | smul b _ ih => rw [Pi.smul_apply, CatZeroCone.inner_smul_left]; positivity
    | fibre _ _ ih =>
      exact (Finset.sum_nonneg fun v _ => ih v).trans (sum_inner_le_inner_harderNarasimhanFibre ..)
  simp only [inner_ofConst_const] at nonneg
  linarith [nonneg 1, nonneg (-1)]

theorem exists_heightLE_fibre {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint F} {s} (off : s ∉ Set.range ν)
    {z : ι → X} (hz : ∀ v, ∃ D, HeightLE (z v) D) : ∃ D, HeightLE (harderNarasimhanFibre ν z s) D := by
  classical
  choose D hD using hz
  obtain ⟨γ, a, eq⟩ := exists_smul_integer_eq (ν.optionElim s off)
  let μ := ν.trans (MulAction.toPerm γ⁻¹).toEmbedding
  have integral (i) : μ i = .map (algebraMap (𝓞 F) F) (a i) := inv_smul_eq_iff.2 (eq i).symm
  have off' : ↑(a none : F) ∉ Set.range μ :=
    fun ⟨i, node⟩ => off ⟨i, (inv_smul_eq_iff.1 node).trans (eq none)⟩
  obtain ⟨N, le⟩ := Finite.exists_le fun v => ‖a v‖₊
  have bound := lipschitzHeight_harderNarasimhanFibre_le integral off' (le_max_left 1 N)
    (fun v => le_max_of_le_right (by cases v <;> exact le _)) z
  rw [harderNarasimhanFibre_mobius ν z _ γ (ν' := μ) fun _ => smul_inv_smul .., eq] at bound
  exact ⟨_, fun L => ((bound L).trans (add_le_add (Finset.sum_le_sum (g := D) fun v _ => by
    simpa using hD v L) le_rfl)).trans (le_add_of_nonneg_right (mul_zero _).ge)⟩

theorem exists_heightLE_of_isGeneratedPath {x : ℝ≥0 → X}
    (hx : IsGeneratedPath (fun i => (ofConst _ (X.filtration i) : X)) x) : ∃ D, HeightLE (x 1) D := by
  induction hx with
  | ray i => exact ⟨0, fun L => by simpa using lipschitzHeight_ofConst_le _⟩
  | smul b _ ih => exact ih.elim fun D h => ⟨b * D, by simpa using h.smul b⟩
  | fibre off _ ih => exact exists_heightLE_fibre off ih

theorem mem_closure_of_isCentered (x : X) [h : IsCentered x] :
    x ∈ closure {ξ | ∃ c, (ξ, c) ∈ limitHeightBounds X} := by
  refine closure_minimal (Set.forall_mem_image.2 fun y hy => ?_) isClosed_closure h.mem
  obtain ⟨D, le⟩ := exists_heightLE_of_isGeneratedPath hy
  exact map_mem_closure (f := Prod.fst) continuous_fst le.mem_closure fun q hq => ⟨q.2, hq⟩

end FontaineMazurTheory.Model
