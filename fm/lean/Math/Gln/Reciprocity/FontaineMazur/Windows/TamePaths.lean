import Gln.Reciprocity.FontaineMazur.Windows.DigitProfiles
import Gln.GaussianModel.AbcAndZeta.WittVanishing.DigitHeight.ProjectionsAndTails
import Gln.Reciprocity.FontaineMazur.Ground.Limit.Filtration
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.AbstractPairings

open Filter Topology NumberField IsDedekindDomain Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Window

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ α β : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

open EuclideanCone.Ultralimit

variable {x y : ℝ → X}

theorem dist_truncate_le_of_bounded {η : X} {z : ℕ → X.M.Filtration} {R : ℝ≥0} (hz : Represents z η)
    (bounded : ∀ k, (z k).IsBounded R) (ξ : X) : dist ξ (ξ.truncate R) ≤ 2 * dist ξ η := by
  have := Ultralimit.dist_truncate_le ξ η R
  rw [(hz.truncate R).unique hz fun k => Pairing.truncate_eq_self (bounded k)] at this
  linarith [dist_triangle_right ξ (ξ.truncate R) η]

theorem isTame_point (z : PartitionProfile) : IsTame fun _ => EntropyCone.point X z where
  centered _ := inferInstance
  tails ε pos := by
    obtain ⟨R, h⟩ := (Metric.tendsto_nhds.1 (X.filtration z).tendsto_truncate ε pos).exists
    exact ⟨R, fun _ => le_of_tendsto' ((Represents.const _).tendsto_dist ((Represents.const _).truncate R))
      fun _ => (dist_comm ..).trans_le h.le⟩
  height ε pos := ⟨0, fun _ L => (lipschitzHeight_ofConst_le _).trans (by positivity)⟩

namespace IsTame

theorem shift (h : IsTame x) (v : ℝ) : IsTame fun u => x (u + v) where
  centered _ := h.centered _
  tails ε pos := (h.tails ε pos).imp fun _ h _ => h _
  height ε pos := let ⟨C, h⟩ := h.height ε pos
    ⟨C * exp v, fun u => (h _).mono le_rfl (by rw [Real.exp_add]; linarith)⟩

theorem coneAdd (hx : IsTame x) (hy : IsTame y) : IsTame fun u => x u ∔ y u where
  centered u := by have := hx.centered u; have := hy.centered u; infer_instance
  tails ε pos := by
    obtain ⟨R, h⟩ := hx.tails (ε / 4) (by positivity)
    obtain ⟨R', h'⟩ := hy.tails (ε / 4) (by positivity)
    refine ⟨R + R', fun u => (dist_truncate_le_of_bounded (((x u).represents_out.truncate R).coneAdd
      ((y u).represents_out.truncate R')) (fun k => ?_) _).trans ?_⟩
    · have h := ((x u).out k).isBounded_truncate R
      have h' := ((y u).out k).isBounded_truncate R'
      exact ⟨by simpa [RealFiltration.translate_coneAdd_translate, add_comm] using RealFiltration.coneAdd_mono h.1 h'.1,
        by simpa [RealFiltration.translate_coneAdd_translate] using RealFiltration.coneAdd_mono h.2 h'.2⟩
    · grw [dist_coneAdd_coneAdd_le, h, h']; linarith
  height ε pos := let ⟨C, h⟩ := hx.height _ (half_pos pos)
    let ⟨C', h'⟩ := hy.height _ (half_pos pos)
    ⟨C + C', fun u => ((h u).coneAdd (h' u)).mono (by linarith) (by linarith)⟩

theorem smul (hx : IsTame x) (t : ℝ≥0) : IsTame fun u => t • x u where
  centered u := by have := hx.centered u; infer_instance
  tails ε pos := by
    obtain ⟨δ, hδ, lt⟩ := exists_pos_mul_lt pos (2 * t)
    obtain ⟨R, h⟩ := hx.tails δ hδ
    refine ⟨t * R, fun u => (dist_truncate_le_of_bounded (R := t * R) (((x u).represents_out.truncate R).smul t)
      (fun k => (RealFiltration.isBounded_truncate _ R).smul t) _).trans ?_⟩
    grw [dist_smul_smul, h]; linarith
  height ε pos := let ⟨δ, hδ, lt⟩ := exists_pos_mul_lt pos t
    let ⟨C, h⟩ := hx.height δ hδ
    ⟨t * C, fun u => ((h u).smul t).mono lt.le (by linarith)⟩

theorem perm (hx : IsTame x) (g : LocalPerm) : IsTame fun u => g • x u where
  centered u := by have := hx.centered u; infer_instance
  tails ε pos := (hx.tails _ (half_pos pos)).imp fun R h u =>
    (dist_truncate_le_of_bounded (((x u).represents_out.truncate R).group_smul g)
      (fun k => (RealFiltration.isBounded_truncate _ R).map _) _).trans (by rw [dist_smul]; linarith [h u])
  height ε pos := (hx.height ε pos).imp fun _ h u => (h u).localPerm_smul g

theorem condProj (hx : IsTame x) (Z : SampleSpace → α) : IsTame fun u => condProj Z (x u) where
  centered u := by have := hx.centered u; infer_instance
  tails ε pos := (hx.tails _ (half_pos pos)).imp fun R h u => by
    have := dist_condProj_coneAdd_truncate_le (DependsOnVar.zero Z).condProj_eq_self (x u) R
    rw [zero_coneAdd] at this
    linarith [h u]
  height ε pos := (hx.height ε pos).imp fun _ h u => (h u).condProj Z

end IsTame

theorem isTame_zero : IsTame fun _ => (0 : X) := by simpa [EuclideanCone.zero_smul] using (isTame_point (X := X) 0).smul 0

theorem isTame_info (Z : SampleSpace → α) : IsTame fun _ => info X Z := (isTame_point _).condProj Z

theorem isTame_opposite {Z : SampleSpace → α} {o : X} (h : IsOppositeInfo Z o) : IsTame fun _ => o := by
  obtain ⟨g, I, -, rfl⟩ := h
  exact (isTame_point _).perm g

omit [Fintype ι] [DecidableEq ι] in
theorem IsTame.foldr {x : ι → ℝ → X} (h : ∀ i, IsTame (x i)) (l : List ι) :
    IsTame fun u => (l.map (x · u)).foldr (· ∔ ·) 0 := by
  induction l with
  | nil => exact isTame_zero
  | cons i l ih => exact (h i).coneAdd ih

omit [Fintype ι] [DecidableEq ι] in
theorem IsTame.coneSum {x : ι → ℝ → X} (h : ∀ i, IsTame (x i)) (s : Finset ι) : IsTame fun u => coneSum s (x · u) := .foldr h _

end FontaineMazurTheory.Window
