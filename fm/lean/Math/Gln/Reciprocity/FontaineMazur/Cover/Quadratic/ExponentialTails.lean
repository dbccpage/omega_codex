import Gln.Reciprocity.FontaineMazur.Ground.Slope.Convolution
import Gln.Reciprocity.FontaineMazur.Ground.Slope.SubquotientsAndDuals

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

open Bundle

variable {Λ : DepthSpace} {E F P : Bundle Λ} {S' S X : E.Sub} {T' T : F.Sub} {θ a b M : ℝ}

structure SlopeTailLE (θ : ℝ) (S' S : E.Sub) (a : ℝ) : Prop where
  finLE : FinLE S' S
  le : ∀ s, slopeExcess Sub.deg S' S s ≤ (val S - val S') * (exp (θ * (a - s)) / θ)

structure SlopeMomentLE (θ : ℝ) (S' S : E.Sub) (b : ℝ) : Prop where
  finLE : FinLE S' S
  integrable : Integrable (fun x => exp (θ * x)) (slopeLaw Sub.deg S' S)
  le : ∫ x, exp (θ * x) ∂slopeLaw Sub.deg S' S ≤ (val S - val S') * exp (θ * b)

theorem SlopeMomentLE.of_slopesLE (h : SlopesLE Sub.deg S' S b) (pos : 0 < θ) : SlopeMomentLE θ S' S b := by
  have le : ∀ᵐ x ∂slopeLaw Sub.deg S' S, exp (θ * x) ≤ exp (θ * b) :=
    ((slopesLE_iff_ae _ h.finLE).1 h).mono fun x hx => by gcongr
  have int : Integrable (fun x => exp (θ * x)) (slopeLaw Sub.deg S' S) :=
    (integrable_const (exp (θ * b))).mono' (by fun_prop) (by simpa using le)
  exact ⟨h.finLE, int, by simpa [slopeLaw_real_univ Sub.deg h.finLE] using integral_mono_ae int (integrable_const _) le⟩

theorem SlopeMomentLE.of_mean (ge : SlopesGE Sub.deg S' S (-M)) (le : SlopesLE Sub.deg S' S M) (pos : 0 < θ)
    (small : θ * M ≤ 1) (mean : S.deg - S'.deg ≤ b * (val S - val S')) : SlopeMomentLE θ S' S (b + θ * M ^ 2) := by
  have fin := le.finLE
  have int := (SlopeMomentLE.of_slopesLE le pos).integrable
  have int' := (integrable_slopeLaw Sub.deg fin).const_mul θ
  have : ∫ x, exp (θ * x) ∂slopeLaw Sub.deg S' S ≤ ∫ x, θ * x + (1 + (θ * M) ^ 2) ∂slopeLaw Sub.deg S' S := by
    refine integral_mono_ae int (int'.add (integrable_const _)) ?_
    filter_upwards [(slopesLE_iff_ae _ fin).1 le, (slopesGE_iff_ae _ fin).1 ge] with x h₁ h₂
    have h : -(θ * M) ≤ θ * x ∧ θ * x ≤ θ * M := ⟨by nlinarith, by nlinarith⟩
    linarith [(abs_le.1 (abs_exp_sub_one_sub_id_le ((abs_le.2 h).trans small))).2, sq_le_sq' h.1 h.2]
  rw [integral_add int' (integrable_const _), integral_const_mul, integral_slopeLaw _ fin, integral_const,
    slopeLaw_real_univ _ fin, smul_eq_mul] at this
  have nonneg := sub_nonneg.2 (val_mono fin.le)
  exact ⟨fin, int, by linear_combination this + θ * mean + (val S - val S') * add_one_le_exp (θ * (b + θ * M ^ 2))⟩

namespace SlopeTailLE

theorem of_slopesLE (h : SlopesLE Sub.deg S' S a) (pos : 0 < θ) : SlopeTailLE θ S' S a := by
  refine ⟨h.finLE, fun s => slopeExcess_le h.finLE fun X fin h₁ h₂ => ?_⟩
  have le : a - s ≤ exp (θ * (a - s)) / θ := (le_div_iff₀' pos).2 (by linarith [add_one_le_exp (θ * (a - s))])
  have nonneg := sub_nonneg.2 (val_mono h₁)
  linear_combination h.bound fin h₁ h₂ + (val X - val S') * le + exp (θ * (a - s)) / θ * val_mono h₂

theorem mono (h : SlopeTailLE θ S' S a) (pos : 0 < θ) (le : a ≤ b) : SlopeTailLE θ S' S b :=
  have := sub_nonneg.2 (val_mono h.finLE.le)
  ⟨h.finLE, fun s => (h.le s).trans (by gcongr)⟩

theorem trans (h : SlopeTailLE θ S' X a) (h' : SlopeTailLE θ X S a) : SlopeTailLE θ S' S a :=
  ⟨h.finLE.trans h'.finLE, fun s => by linarith [h.le s, h'.le s, slopeExcess_le_add Sub.deg h.finLE h'.finLE s]⟩

theorem of_antitone {A : ℕ → E.Sub} {n : ℕ} (h : ∀ i ≤ n, SlopeTailLE θ (A (i + 1)) (A i) a) :
    SlopeTailLE θ (A (n + 1)) (A 0) a := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => exact (h _ le_rfl).trans (ih fun i hi => h i (by omega))

theorem sub (h : SlopeTailLE θ S' S a) (e : Subquotient E F) : SlopeTailLE θ (e.sub S') (e.sub S) (a + e.shift) := by
  refine ⟨e.finLE_sub h.finLE, fun s => ?_⟩
  obtain ⟨s, rfl⟩ := add_right_surjective e.shift s
  have := e.ratio_pos
  rw [e.slopeExcess_sub h.finLE, e.val_sub S, e.val_sub S', add_sub_add_right_eq_sub]
  linear_combination e.ratio * h.le s

theorem slopesLE (h : ∀ θ > 0, SlopeTailLE θ S' S (a + θ⁻¹)) : SlopesLE Sub.deg S' S a := by
  refine slopesLE_of_slopeExcess_nonpos (h 1 one_pos).finLE (ge_of_tendsto
    ((tendsto_const_nhds (x := (val S - val S') * exp 1)).div_atTop tendsto_id) ?_)
  filter_upwards [eventually_gt_atTop 0] with θ pos
  simpa [pos.ne', mul_div_assoc] using (h θ pos).le a

theorem product (h : SlopeTailLE θ S' S a) (h' : SlopeMomentLE θ T' T b) (pos : 0 < θ) (t : Tensor E F P) :
    SlopeTailLE θ (t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right T') (t.left S ⊓ t.right T) (a + b) := by
  have fin := t.finLE h.finLE h'.finLE
  refine ⟨fin, fun s => ?_⟩
  have int := ((integrable_slopeLaw Sub.deg fin).sub' (integrable_const s)).pos_part
  have nonneg := sub_nonneg.2 (val_mono h.finLE.le)
  rw [slopeExcess_eq_integral_slopeLaw _ fin, t.val_sub_of_finLE h.finLE h'.finLE]
  rw [t.slopeLaw_eq_conv Sub.deg Sub.deg h.finLE h'.finLE, Measure.conv_comm] at int ⊢
  rw [integral_conv int]
  have eq : ∀ y, exp (θ * (a + y - s)) = exp (θ * (a - s)) * exp (θ * y) := fun y => by rw [← exp_add]; ring_nf
  refine (integral_mono_of_nonneg (.of_forall fun y => integral_nonneg fun x => le_max_right _ _)
    (h'.integrable.const_mul ((val S - val S') * (exp (θ * (a - s)) / θ))) (.of_forall fun y => ?_)).trans ?_
  · have := h.le (s - y)
    simp only [slopeExcess_eq_integral_slopeLaw _ h.finLE, sub_sub_eq_add_sub, eq] at this
    simp only [add_comm y]
    linear_combination this
  · rw [integral_const_mul, eq]
    linear_combination (val S - val S') * (exp (θ * (a - s)) / θ) * h'.le

end SlopeTailLE

end FontaineMazurTheory.Cover
