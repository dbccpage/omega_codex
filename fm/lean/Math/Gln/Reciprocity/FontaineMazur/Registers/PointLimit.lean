import Gln.Reciprocity.FontaineMazur.Registers.Limit
import Gln.Reciprocity.FontaineMazur.Registers.Model
import Gln.Reciprocity.FontaineMazur.Ground.Limit.Pairing

noncomputable section

open Filter Topology Discrete MetricLattice CatZeroCone EuclideanCone ModP FontaineMazurTheory.Registers
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory

variable {Λ Λ' : DepthSpace} {G : Ground Λ} {G' : Ground Λ'} {Ω A B α : Type} [Finite Ω] [Nonempty Ω] [Finite A]
  [Nonempty A] [Finite B] [Nonempty B]

theorem Registers.exists_norm_point_le (z : PartitionProfile) :
    ∃ C, ∀ {Λ : DepthSpace} (G : Ground Λ) [Registers G], ‖point (G := G) z‖ ≤ C := by
  obtain ⟨g, ξ, rfl⟩ := z.exists_eq
  simp only [← smul_point, norm_group_smul]
  induction ξ using Finsupp.induction_linear with
  | zero => exact ⟨0, fun G _ => by simp [PartitionProfile.ofCoeffs_zero, point_zero]⟩
  | add ξ η h k =>
    obtain ⟨C, h⟩ := h
    obtain ⟨C', k⟩ := k
    exact ⟨C + C', fun G _ => by grw [point_add, norm_coneAdd_le, h, k]⟩
  | single n a =>
    refine ⟨|a| * √(entropy (pattern {n})), fun G _ => ?_⟩
    have key (c : ℝ≥0) : ‖point (G := G) (.ofCoeffs (.single n c))‖ ≤ c * √(entropy (pattern {n})) := by
      grw [← norm_info_le (X := RealFiltration G.Sub) (isLocal_pattern {n})]
      rw [info_pattern, entropyCone_point, ← EuclideanCone.norm_smul, ← point_smul, ← PartitionProfile.ofCoeffs_smul,
        ← Finsupp.single_eq_indicator, Finsupp.smul_single, NNReal.smul_def, smul_eq_mul, mul_one]
    refine le_trans (le_of_eq ?_) (key (Real.nnabs a))
    obtain h | h := abs_choice a <;> rw [Real.coe_nnabs, h]
    rw [Finsupp.single_neg, (isOpposite_ofCoeffs _).norm_eq]

namespace Scales.GroundLimit

variable {ι : Type} {c : Scales ι} {Λs : ι → DepthSpace} {D : c.DepthLimit Λs Λ'} {H : ∀ i, Ground (Λs i)}
  (L : c.GroundLimit D H G') [∀ i, Registers (H i)]

class KeepsRegisters [Registers G'] : Prop extends L.KeepsPerms where
  point : ∀ z, L.FiltLim (fun i => Registers.point (G := H i) z) (Registers.point z)

theorem filtLim_perm [G'.Perms] [keeps : L.KeepsPerms] {x : ∀ i, RealFiltration (H i).Sub} {x'} (h : L.FiltLim x x')
    (g : LocalPerm) : L.FiltLim (fun i => g • x i) (g • x') := (keeps.perm g).filt h

theorem exists_keepsRegisters : ∃ _ : Registers G', L.KeepsRegisters := by
  let _ := L.perms
  have keeps := L.keepsPerms
  have has (z) : L.HasFiltLim fun i => point (G := H i) z := by
    obtain ⟨C, le⟩ := exists_norm_point_le z
    refine .of_steps (.of_tails_le_exp (C := 2 ^ 17 * C ^ 2 + 2) (.of_forall fun i a => (tail_le z a).trans ?_))
      fun a => .of_degGE (a := 0) (.of_forall fun i => by simpa using degGE_step z a)
    gcongr
    exacts [EuclideanCone.norm_nonneg _, le _]
  choose F lim using has
  let R : Registers G' :=
    { point := F
      degGE_step z := htLE_zero_iff_step.1 ((lim z).htLE_zero (.of_forall fun _ => htLE_point z))
      perm_step g z a := congr($((L.filtLim_perm (lim z) g).eq (lim _) (.of_forall fun _ => smul_point g z)).step a)
      rename_step f ξ a := congr($(((L.rename f).filt (lim _)).eq (lim _)
        (.of_forall fun _ => RealFiltration.ext (rename_step f ξ))).step a)
      point_smul a z := (lim _).eq ((lim z).smul a) (.of_forall fun _ => point_smul a z)
      point_add ξ η := (lim _).eq ((lim _).coneAdd (lim _)) (.of_forall fun _ => point_add ξ η)
      mean_point z := (lim z).mean_eq (.of_forall fun _ => mean_point z)
      norm_point_sq := tendsto_nhds_unique ((lim _).tendsto_norm.pow 2)
        (tendsto_nhds_of_eventually_eq (.of_forall fun _ => norm_point_sq))
      tail_le z r := by
        have eq {Λ} (G : Ground Λ) (x : RealFiltration G.Sub) (a) :
            layerCakeIntegrand val x.step a = val (x.step a) - if a ≤ 0 then 1 else 0 := by
          simp [layerCakeIntegrand, apply_ite val]
        have left : Tendsto (layerCakeIntegrand val (F z).step) (𝓝[<] r) (𝓝 (layerCakeIntegrand val (F z).step r)) := by
          simp only [funext (eq G' (F z))]
          refine ((continuous_val.tendsto _).comp ((F z).tendsto_step_nhdsLT r)).sub (tendsto_nhds_of_eventually_eq ?_)
          obtain h | h := le_or_gt r 0
          · exact eventually_nhdsWithin_of_forall fun a ha => by grind
          · exact ((lt_mem_nhds h).filter_mono nhdsWithin_le_nhds).mono fun a ha => by grind
        refine le_of_tendsto_of_tendsto_of_frequently left.abs
          ((show Continuous fun r => Real.exp (2 ^ 17 * ‖F z‖ ^ 2 + 2 - |r|) by fun_prop).continuousWithinAt)
          ((nhdsLT_basis r).frequently_iff.2 fun b lt => ?_)
        obtain ⟨a, h, mem⟩ := (MeasureTheory.Measure.dense_of_ae (lim z).stepLim.ae).exists_between lt
        refine ⟨a, mem, ?_⟩
        rw [eq]
        exact le_of_tendsto_of_tendsto' ((L.tendsto_val h).sub_const _).abs
          (((((lim z).tendsto_norm.pow 2).const_mul _).add_const _).sub_const _).rexp
          fun i => eq (H i) .. ▸ tail_le z a }
  exact ⟨R, { perm := keeps.perm, point := lim }⟩

variable [Registers G'] [keeps : L.KeepsRegisters]

theorem filtLim_info {Z : SampleSpace → α} (hZ : IsLocal Z) :
    L.FiltLim (fun i => info (RealFiltration (H i).Sub) Z) (info _ Z) := by
  let K := {x' | ∃ x, L.FiltLim x x' ∧ ∀ i, entropy Z ≤ ⟪info (RealFiltration (H i).Sub) Z, x i⟫}
  have mem : info _ Z ∈ closure K := by
    refine condProj_mem (fun x hx y hy a b one => ?_) isClosed_closure (fun g hg x hx => ?_)
      (subset_closure ⟨_, keeps.point _, fun i => ?_⟩)
    · refine map_mem_closure₂ (f := fun x y => a • x ∔ b • y)
        ((continuous_fst.const_smul a).coneAdd (continuous_snd.const_smul b)) hx hy
        fun _ ⟨x, hx, le⟩ _ ⟨y, hy, le'⟩ => ⟨_, (hx.smul a).coneAdd (hy.smul b), fun i => ?_⟩
      grw [← inner_add_inner_le, EuclideanCone.inner_smul_right, EuclideanCone.inner_smul_right, ← le, ← le',
        ← add_mul, ← NNReal.coe_add, one, NNReal.coe_one, one_mul]
    · refine map_mem_closure (isometry_smul _ g).continuous hx fun _ ⟨x, hx, le⟩ => ⟨_, L.filtLim_perm hx g, fun i => ?_⟩
      rw [← dependsOnVar_info hZ g hg, inner_group_smul]
      exact le i
    · rw [← norm_info_sq (X := RealFiltration (H i).Sub) hZ, inner_comm]
      exact (inner_condProj_self ..).ge
  refine .of_approx fun ε pos => ?_
  obtain ⟨x', ⟨near, norm⟩, x, hx, le⟩ := mem_closure_iff.1 mem
    ({x | dist (info _ Z) x < ε} ∩ {x | dist x 0 ^ 2 < entropy Z + ε ^ 2})
    ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop)))
    ⟨by simpa using pos, (norm_info_sq hZ).trans_lt (lt_add_of_pos_right _ (by positivity))⟩
  refine ⟨x, x', hx, le_of_lt near, ((hx.tendsto_norm.pow 2).eventually_lt_const norm).mono fun i h => ?_⟩
  refine le_of_sq_le_sq ?_ pos.le
  rw [dist_sq_eq, norm_info_sq hZ]
  linarith [le i]

abbrev PointLim (x : ∀ i, Point (H i) Ω) (x' : Point G' Ω) : Prop := L.FiltLim (fun i => (x i).filt) x'.filt

theorem exists_pointLim {x : ∀ i, Point (H i) Ω} (h : L.HasFiltLim fun i => (x i).filt) : ∃ x', L.PointLim x x' := by
  obtain ⟨x', h⟩ := h
  refine ⟨.mk x' ⟨Ground.onSites_of_eventually fun f => ?_, fun g hg => ?_, h.mean_eq (by simp), ?_⟩, h⟩
  · refine (Placement.eventually_smul_std Ω f 0).mono fun k hk =>
      (L.filtLim_perm h k).eq ((L.rename f).filt h) (.of_forall fun i => ?_)
    rw [Point.rename_filt, ← hk, ← Point.smul_read, Point.read_std]
  · exact (L.filtLim_perm h g).eq h (.of_forall fun i => (x i).isPoint.fixed g hg)
  · exact tendsto_nhds_unique ((h.tendsto_inner (keeps.point _)).add (h.tendsto_inner (keeps.point _)))
      (tendsto_nhds_of_eventually_eq (.of_forall fun i => (x i).isPoint.splits))

theorem pointLim_block (a : ℝ) : L.PointLim (fun i => .block (H i) Ω a) (.block G' Ω a) := keeps.point _

theorem pointLim_info (Z : Ω → α) : L.PointLim (fun i => .info (H i) Z) (.info G' Z) :=
  L.filtLim_info ((Placement.std Ω 0).uniform.isLocal.comp Z)

variable {L} {x : ∀ i, Point (H i) A} {x' : Point G' A} {y : ∀ i, Point (H i) B} {y' : Point G' B}

theorem PointLim.read (h : L.PointLim x x') (P : Placement A) : L.FiltLim (fun i => (x i).read P) (x'.read P) :=
  L.filtLim_perm h _

theorem PointLim.relabel (h : L.PointLim x x') (e : A ≃ B) : L.PointLim (fun i => (x i).relabel e) (x'.relabel e) :=
  h.read _

theorem PointLim.sum (h : L.PointLim x x') (k : L.PointLim y y') : L.PointLim (fun i => (x i).sum (y i)) (x'.sum y') :=
  (h.read _).coneAdd (k.read _)

end Scales.GroundLimit

end FontaineMazurTheory
