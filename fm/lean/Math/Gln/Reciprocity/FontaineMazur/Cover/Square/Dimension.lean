import Gln.Reciprocity.FontaineMazur.Cover.Square.LeadingTerms
import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.Rank
import Gln.Reciprocity.FontaineMazur.Cover.Defect.Basic
import Gln.Reciprocity.FontaineMazur.Cover.Sections.Existence
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.ThinBumps
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Basic

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.IsWeakCurve

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E E' T : Bundle Λ} {d d' ε : ℝ} {S : (Pt K → ℝ) → E.Sub} {S' : (Pt K → ℝ) → E'.Sub}
  {F : Pt K → ℝ} {m H : ℝ} (h : IsWeakCurve V d S) (h' : IsWeakCurve V d' S') (t : Tensor E E' T)
  (X : Scales ℕ) [X.IsFar] [law.Along X] (hF : IsBump F)
include h h' hF

theorem farRank_square : X.farRank d S t (t.square S S' F) (X.farSections S' F) = 0 := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε pos => ?_) (h.farRank_nonneg t _ _)
  obtain ⟨F', hF', le, near, θ, hθ, fits⟩ := hF.exists_fits (mul_pos h'.pos pos)
  have zero : X.farRank d S t (t.square S S' F) (X.farSections S' F') ≤ 0 := (h.farRank_le_iff t).2 fun η hη => by
    filter_upwards [thin_isBump, thin_deg_pos, thin_le hθ, thin_dist_lt hθ] with ψ hψ _ low close
    rw [relVal_eq_zero_iff.2 (h.square_le_sup_farSections h' t X hψ hF' (left_one F' ▸ fits 1 ψ low fun y hy => (close y hy).le))]
    have := h.pos
    positivity
  have : d' * relVal (X.farSections S' F') (X.farSections S' F) ≤ d' * ε := by
    rw [relVal_of_ge (h'.farSections_anti X hF'.isDivisor hF.isDivisor le), mul_sub,
      h'.val_farSections X hF'.isDivisor, h'.val_farSections X hF.isDivisor]
    have := mul_pos h'.pos pos
    grind
  linarith [le_of_mul_le_mul_left this h'.pos,
    h.farRank_le_add t (t.square S S' F) (X.farSections S' F) (X.farSections S' F')]

theorem exists_relVal_square_le_of_farRank (pos : 0 < ε) :
    ∃ η > 0, ∀ U, X.farRank d S t U (X.farSections S' F) ≤ η → relVal U (t.square S S' F) ≤ ε := by
  have := h'.isSpace
  let 𝒦 := {R : T.Sub | ∀ ε > 0, ∃ η > 0, ∀ U, X.farRank d S t U (X.farSections S' F) ≤ η → relVal U R ≤ ε}
  have inf : InfClosed 𝒦 := fun R hR R' hR' ε pos => by
    obtain ⟨η, hη, le⟩ := hR _ (half_pos pos)
    obtain ⟨η', hη', le'⟩ := hR' _ (half_pos pos)
    exact ⟨_, lt_min hη hη', fun U hU => by
      linarith [relVal_inf_le U R R', le U (le_min_iff.1 hU).1, le' U (le_min_iff.1 hU).2]⟩
  have closed : IsClosed 𝒦 := isClosed_of_closure_subset fun R hR ε pos => by
    obtain ⟨R', hR', near⟩ := Metric.mem_closure_iff.1 hR _ (half_pos pos)
    obtain ⟨η, hη, le⟩ := hR' _ (half_pos pos)
    exact ⟨η, hη, fun U hU => by
      linarith [le U hU, relVal_triangle U R' R, dist_eq_relVal_add_relVal R R', relVal_nonneg R R']⟩
  have top : ⊤ ∈ 𝒦 := fun ε pos => ⟨1, one_pos, fun U _ => (relVal_nonpos_iff.2 le_top).trans pos.le⟩
  suffices t.square S S' F ∈ 𝒦 from this ε pos
  refine inf.iInf_mem_of_isClosed closed top fun D => inf.iInf_mem_of_isClosed closed top fun D' =>
    inf.iInf_mem_of_isClosed closed top fun hD => inf.iInf_mem_of_isClosed closed top fun hD' =>
    inf.iInf_mem_of_isClosed closed top fun fits => ?_
  have red := h'.red_farSections_le_image X hD'.isDivisor hF.isDivisor hD.integrable hD.continuous.lowerSemicontinuous
    fun y u a b => by
      refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ (inv_mul_cancel_left y u ▸ fits y (y * u) a b :
        _ ≤ (y * u).freq * F u)) (y * u).frequency_pos₂
      rw [Pt.frequency_mul]; field_simp; ring
  refine Square.induction_admissible hD h.pos (p := fun A => t.left (S A) ⊔ t.right (S' D') ∈ 𝒦)
    (fun A hA le adm ε pos => ⟨ε, pos, fun U hU => ?_⟩) fun A B hA hB a b => ?_
  · obtain ⟨c, hc, below, lt⟩ := adm.exists_divisor hA.nonneg
    have := ((HasJets.mk h hc.nonneg hc.integrable lt).hasDefect_condition X t hA below (S' D')).relVal_le_farRank
      (Z := X.farSections S' F) ((Bundle.Sub.red_anti (X.farDepth_mono V hA.integrable hc.base.integrable below) _).trans
        (Bundle.Sub.red_le_of_depth_le red (X.farDepth_mono V hA.integrable hD.integrable le))) U
    exact le_of_mul_le_mul_left (by linarith [mul_le_mul lt.le hU (h.farRank_nonneg t _ _) h.pos.le]) h.pos
  · rw [h.map_sup hA hB, t.left_inf_sup_right]
    exact inf a b

theorem exists_near_square (fin : (X.farSections S' F).FinDeg) (pos : 0 < ε) :
    ∃ Γ, relVal Γ (t.square S S' F) ≤ ε ∧ d * val (S' F) + (X.farSections S' F).deg - d * ε ≤ d * val Γ ∧
      ((∀ e > 0, ∀ᶠ u in atBot, NearNeutral (S' (left (.central u) F)) e) → NearNeutral Γ ε) := by
  have := h'.isSpace
  obtain ⟨η, hη, le⟩ := h.exists_relVal_square_le_of_farRank h' t X hF pos
  obtain ⟨e, he, lt⟩ := exists_between (lt_min hη (lt_min pos (mul_pos h.pos pos)))
  simp only [lt_min_iff] at lt
  obtain ⟨Γ, rank, dim, low⟩ := h.exists_sections t (h'.isRational X hF) fin he
  rw [mul_left_cancel₀ h'.pos.ne' ((h'.val_farSections X hF.isDivisor).trans (h'.val_eq hF.isDivisor).symm)] at dim
  exact ⟨Γ, le Γ (by linarith), by linarith, fun a => (low a).imp fun _ b => ⟨by linarith [b.1], b.2.1, by linarith [b.2.2]⟩⟩

theorem val_square_of_slopesGE (ge : SlopesGE Bundle.Sub.deg ⊥ (X.farSections S' F) (-d)) :
    d * val (t.square S S' F) = d * val (S' F) + (X.farSections S' F).deg := by
  have := h'.isSpace
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun η pos => ?_)
  · simpa [mul_left_cancel₀ h'.pos.ne' ((h'.val_farSections X hF.isDivisor).trans (h'.val_eq hF.isDivisor).symm)] using
      h.val_le_of_farRank_nonpos t .zero (by simp [h.map_zero]) (by simpa using ge) (h.farRank_square h' t X hF).le
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt pos (2 * d)
  obtain ⟨Γ, le, dim, -⟩ := h.exists_near_square h' t X hF ge.finDeg_right pos
  have : val Γ ≤ val (t.square S S' F) + ε := by
    linarith [val_sub_val Γ (t.square S S' F), relVal_nonneg (t.square S S' F) Γ]
  linarith [mul_le_mul_of_nonneg_left this h.pos.le]

theorem val_square (ge : SlopesGE Bundle.Sub.deg ⊥ (X.farSections S' F) (-d))
    (le : SlopesLE Bundle.Sub.deg (X.farSections S' F) ⊤ m) :
    d * val (t.square S S' F) = d * val (S' F) + (X.farSections S' F).deg := h.val_square_of_slopesGE h' t X hF ge

theorem degGE_square (ge : SlopesGE Bundle.Sub.deg ⊥ (X.farSections S' F) (-d))
    (low : ∀ u, (S' (left (.central u) F)).DegGE (-(H * exp u))) : (t.square S S' F).DegGE 0 := by
  have low (e : ℝ) (pos : 0 < e) : ∀ᶠ u in atBot, NearNeutral (S' (left (.central u) F)) e :=
    ((tendsto_exp_atBot.const_mul H).eventually_le_const (u := e) (by simpa)).mono fun u hu =>
      ⟨_, (dist_self _).trans_le pos.le, (low u).1, by linarith [(low u).2]⟩
  have key (η : ℝ) (hη : 0 < η) : (t.square S S' F).DegGE (-η) := by
    refine (T.isClosed_degGE (-η)).closure_subset (Metric.mem_closure_iff.2 fun r hr => ?_)
    obtain ⟨ε, pos, lt⟩ := exists_between (lt_min hη (show 0 < r / 4 by positivity))
    rw [lt_min_iff] at lt
    obtain ⟨Γ, le, dim, near⟩ := h.exists_near_square h' t X hF ge.finDeg_right pos
    obtain ⟨U, near, hU⟩ := near low
    rw [← h.val_square_of_slopesGE h' t X hF ge, ← mul_sub] at dim
    refine ⟨U, ⟨hU.1, by linarith [hU.2]⟩, ?_⟩
    linarith [le_of_mul_le_mul_left dim h.pos, dist_triangle_right (t.square S S' F) U Γ,
      val_sub_val Γ (t.square S S' F), dist_eq_relVal_add_relVal (t.square S S' F) Γ]
  exact ⟨(key 1 one_pos).1, le_of_forall_pos_le_add fun η hη => by linarith [(key η hη).2]⟩

end FontaineMazurTheory.Cover.IsWeakCurve
