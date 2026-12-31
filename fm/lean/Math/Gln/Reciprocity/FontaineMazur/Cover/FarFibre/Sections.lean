import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.Chart
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Operations
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Approximation
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.ThinBumps

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ} {d ε η θ : ℝ} {S : (Pt K → ℝ) → E.Sub} {L D F f ψ : Pt K → ℝ}

theorem IsDivisor.eventually_deg_inf_far_le (hL : IsDivisor L) (hF : IsDivisor F) (pos : 0 < ε) :
    ∀ᶠ u in atTop, deg (L ⊓ Cover.left (.central u) F) ≤ ε := by
  obtain ⟨L', hL', nL⟩ := hL.exists_test_near (half_pos pos)
  obtain ⟨F', hF', nF⟩ := hF.exists_test_near (half_pos pos)
  obtain ⟨R, -, hR⟩ := hL'.isBump.exists_livesNear
  obtain ⟨R', -, hR'⟩ := hF'.isBump.exists_livesNear
  filter_upwards [eventually_gt_atTop (R + R')] with u hu
  have iL : Integrable fun x => |L x - L' x| := (hL.2.sub hL'.isBump.integrable).abs
  have iF := integrable_left (D := fun x => |F x - F' x|) (.central u) (hF.2.sub hF'.isBump.integrable).abs
  refine (Cover.deg_mono (hL.inf (hF.left _)).2 (iL.add iF) fun x => ?_).trans ?_
  · rcases lt_or_ge R x.u with lt | le
    · exact inf_le_left.trans (le_add_of_le_of_nonneg
        (by simp [hR.eq_zero (x := x) (lt_abs.2 (.inl (by simpa))), le_abs_self]) (abs_nonneg _))
    · exact inf_le_right.trans (le_add_of_nonneg_of_le (abs_nonneg _)
        (by simp [hR'.eq_zero (x := (Pt.central u)⁻¹ * x) (lt_abs.2 (.inr (by simp; linarith))), le_abs_self]))
  · rw [Cover.deg_add iL iF, deg_left]; exact (add_le_add nL nF).trans (add_halves ε).le

namespace IsWeakCurve

variable (h : IsWeakCurve V d S) (X : Scales ℕ) [X.IsFar]
include h

theorem subLim_farSections (hF : IsDivisor F) :
    (X.farLimit E).SubLim (fun n => S (Cover.left (X.point n) F)) (X.farSections S F) := by
  refine (Scales.BundleLimit.HasLim.of_approx_degGE fun ε pos => ?_).subLim
  obtain ⟨C, -, hC⟩ := h.approx_left hF pos
  refine ⟨-C, (X.tendsto_log_factor.eventually hC).mono fun n hn => ?_⟩
  obtain ⟨Y, near, ge⟩ := hn 1
  exact ⟨Y, by simpa [exp_log (X.factor_pos n)] using ge, by rwa [dist_comm]⟩

theorem subLim_add_far (hL : IsDivisor L) (hF : IsDivisor F) :
    (X.farLimit E).SubLim (fun n => S (L + Cover.left (X.point n) F)) (X.old (S L) ⊓ X.farSections S F) := by
  refine .of_approx fun ε pos => ⟨_, _, ((X.farLimit E).subLim_constLimit (S L)).inf (h.subLim_farSections X hF),
    by simpa using pos.le, ?_⟩
  filter_upwards [X.tendsto_log_factor.eventually (hL.eventually_deg_inf_far_le hF (mul_pos h.pos pos))] with n hn
  have hX := hF.left (X.point n)
  rw [← h.map_sup hL hX, dist_comm]
  have := h.dist_le_of_le (hL.sup hX) (hL.add hX) (sup_le (le_add_of_nonneg_right hX.1) (le_add_of_nonneg_left hL.1))
  exact le_of_mul_le_mul_left (by linarith [deg_sup_add_deg_inf hL.2 hX.2, hL.deg_add hX]) h.pos

theorem farSections_zero : X.farSections S 0 = ⊤ := by simp [Scales.farSections, h.map_zero]

theorem farSections_sup (hD : IsDivisor D) (hF : IsDivisor F) :
    X.farSections S (D ⊔ F) = X.farSections S D ⊓ X.farSections S F :=
  (h.subLim_farSections X (hD.sup hF)).eq ((h.subLim_farSections X hD).inf (h.subLim_farSections X hF))
    (.of_forall fun _ => h.map_sup (hD.left _) (hF.left _))

theorem farSections_anti (hD : IsDivisor D) (hF : IsDivisor F) (le : D ≤ F) :
    X.farSections S F ≤ X.farSections S D := by
  rw [← sup_eq_right.2 le, h.farSections_sup X hD hF]; exact inf_le_left

theorem dist_farSections_le (hD : IsDivisor D) (hF : IsDivisor F) :
    dist (X.farSections S D) (X.farSections S F) ≤ (∫ x, |D x - F x|) / d :=
  (h.subLim_farSections X hD).dist_le (h.subLim_farSections X hF) <| .of_forall fun n => (le_div_iff₀' h.pos).2 <|
    (h.dist_le (hD.left _) (hF.left _)).trans_eq (deg_left (X.point n) fun x => |D x - F x|)

theorem one_sub_val_farSections_le (hF : IsDivisor F) : 1 - val (X.farSections S F) ≤ deg F / d := by
  refine sub_le_comm.1 <| (h.subLim_farSections X hF).le_val <| .of_forall fun n => sub_le_comm.1 <| (le_div_iff₀' h.pos).2 ?_
  linarith [h.le_val (hF.left (X.point n)), deg_left (X.point n) F]

theorem relVal_farSections_le (hF : IsDivisor F) (U : (X.farBundle E).Sub) :
    relVal U (X.farSections S F) ≤ deg F / d := by
  refine (relVal_mono le_top le_rfl).trans ?_
  rw [relVal_of_ge le_top, Bundle.val_top, X.dim_farBundle, h.dim_eq]
  exact h.one_sub_val_farSections_le X hF

theorem eventually_val_farSections : ∀ᶠ ψ in thin K, val (X.farSections S ψ) = 1 - deg ψ / d := by
  filter_upwards [thin_isBump, thin_admissible h.pos] with ψ hψ adm
  refine (h.subLim_farSections X hψ.isDivisor).val_eq <| .of_forall fun n => mul_left_cancel₀ h.pos.ne' ?_
  rw [h.val_of_admissible (hψ.isDivisor.left _) (adm.left _), deg_left]
  field_simp [h.pos.ne']

theorem farSections_embedding (e : Embedding E T) (hF : IsDivisor F) :
    X.farSections (fun D => e.sub (S D)) F = (X.farEmbedding e).sub (X.farSections S F) :=
  ((X.embeddingLimit_farEmbedding e).sub (h.subLim_farSections X hF)).limSub_eq

theorem farSections_left (t : Tensor E W T) (hF : IsDivisor F) :
    X.farSections (fun D => t.left (S D)) F = (X.farTensor t).left (X.farSections S F) :=
  ((X.tensorLimit_farTensor t).left (h.subLim_farSections X hF)).limSub_eq

theorem farSections_right (t : Tensor W E T) (hF : IsDivisor F) :
    X.farSections (fun D => t.right (S D)) F = (X.farTensor t).right (X.farSections S F) :=
  ((X.tensorLimit_farTensor t).right (h.subLim_farSections X hF)).limSub_eq

end IsWeakCurve

end FontaineMazurTheory.Cover
