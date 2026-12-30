import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.MatrixInequalities
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.StabilityTheorem
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.BalancingByUnits
import Gln.Reciprocity.RegularWeight.Lattices.GeometryOfNumbers.MinkowskiIntegerVectors
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.HermitianProjector
import Gln.Reciprocity.RegularWeight.Lattices.GeometryOfNumbers.LocalisedLattice
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.SchwarzPick
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.CuspPerpendicularBound
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.ConvexitySublevelSets
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.AdaptedCorrespondence
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.EisensteinNonvanishing
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.SquareZeroMonodromy
import Gln.Reciprocity.RegularWeight.RealGroups.UnitaryDomain.AxisLineCharts
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.StabiliserUnit
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.AdelicToComplexMatrices
section
set_option linter.unusedSectionVars false
open Filter Topology Metric Set
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace BoundaryValueHolomorphy
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def complexLineRestriction (h : E → ℂ) (z x : E) (t : ℂ) : ℂ := h (z + t • x)

theorem line_mem {z x : E} {R : ℝ} (hx : x ≠ 0) {t : ℂ} (ht : t ∈ ball (0 : ℂ) (R / ‖x‖)) :
    z + t • x ∈ ball z R := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [mem_ball_zero_iff, lt_div_iff₀ hn] at ht
  simpa [norm_smul, dist_eq_norm] using ht

theorem line_diff {h : E → ℂ} {z x : E} {R : ℝ} (hx : x ≠ 0) (hd : DifferentiableOn ℂ h (ball z R)) :
    DifferentiableOn ℂ (complexLineRestriction h z x) (ball (0 : ℂ) (R / ‖x‖)) := by
  intro t ht
  have h1 : DifferentiableAt ℂ h (z + t • x) :=
    (hd _ (line_mem hx ht)).differentiableAt (isOpen_ball.mem_nhds (line_mem hx ht))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => z + s • x) t := by fun_prop
  exact (DifferentiableAt.comp t h1 h2).differentiableWithinAt

theorem line_deriv {h : E → ℂ} {z x : E} {R : ℝ} (hR : 0 < R) (hd : DifferentiableOn ℂ h (ball z R)) :
    deriv (complexLineRestriction h z x) 0 = fderiv ℂ h z x := by
  have h1 : HasFDerivAt h (fderiv ℂ h z) (z + (0 : ℂ) • x) := by
    rw [zero_smul, add_zero]
    exact ((hd z (mem_ball_self hR)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℂ => z + s • x) x 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const x).const_add z
  exact (h1.comp_hasDerivAt (0 : ℂ) h2).deriv

theorem slope_bd {h : E → ℂ} {z x : E} {R M : ℝ} (hR : 0 < R) (hx : x ≠ 0)
    (hd : DifferentiableOn ℂ h (ball z R)) (hb : ∀ y ∈ ball z R, ‖h y‖ ≤ M) {t : ℂ}
    (ht : t ∈ ball (0 : ℂ) (R / ‖x‖)) :
    ‖dslope (complexLineRestriction h z x) 0 t‖ ≤ 2 * M / (R / ‖x‖) := by
  refine Complex.norm_dslope_le_div_of_mapsTo_ball (line_diff hx hd) (fun s hs => ?_) ht
  have h1 := hb _ (line_mem hx hs)
  have h0 : ‖complexLineRestriction h z x 0‖ ≤ M := by
    have := hb z (mem_ball_self hR)
    simpa [complexLineRestriction] using this
  rw [mem_closedBall, dist_eq_norm]
  calc ‖complexLineRestriction h z x s - complexLineRestriction h z x 0‖ ≤ ‖complexLineRestriction h z x s‖ + ‖complexLineRestriction h z x 0‖ := norm_sub_le _ _
    _ ≤ 2 * M := by
      have : ‖complexLineRestriction h z x s‖ ≤ M := h1
      linarith

theorem fderiv_bd {h : E → ℂ} {z : E} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hd : DifferentiableOn ℂ h (ball z R)) (hb : ∀ y ∈ ball z R, ‖h y‖ ≤ M) :
    ‖fderiv ℂ h z‖ ≤ 2 * M / R := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (R / ‖x‖) := mem_ball_self (by positivity)
  have := slope_bd hR hx hd hb h0
  rw [dslope_same, line_deriv hR hd] at this
  calc _ ≤ _ := this
    _ = 2 * M / R * ‖x‖ := by field_simp

theorem taylor2 {h : E → ℂ} {z x : E} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hd : DifferentiableOn ℂ h (ball z R)) (hb : ∀ y ∈ ball z R, ‖h y‖ ≤ M) (hxR : ‖x‖ < R) :
    ‖h (z + x) - h z - fderiv ℂ h z x‖ ≤ 4 * M / R ^ 2 * ‖x‖ ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  set ρ := R / ‖x‖ with hρ
  have hρ0 : 0 < ρ := by positivity
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, norm_one, hρ, lt_div_iff₀ hn]
    linarith
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ0
  have hψ : DifferentiableOn ℂ (dslope (complexLineRestriction h z x) 0) (ball (0 : ℂ) ρ) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).2 (line_diff hx hd)
  have key := Complex.norm_dslope_le_div_of_mapsTo_ball (R₂ := 4 * M / ρ) hψ (fun s hs => ?_) h1
  · have e1 : dslope (dslope (complexLineRestriction h z x) 0) 0 1 = h (z + x) - h z - fderiv ℂ h z x := by
      have s1 : dslope (dslope (complexLineRestriction h z x) 0) 0 1 = dslope (complexLineRestriction h z x) 0 1 - dslope (complexLineRestriction h z x) 0 0 := by
        rw [dslope_of_ne _ one_ne_zero]
        simp [slope]
      rw [s1, dslope_of_ne _ one_ne_zero, dslope_same, line_deriv hR hd]
      simp [slope, complexLineRestriction]
    rw [e1] at key
    calc _ ≤ _ := key
      _ = 4 * M / R ^ 2 * ‖x‖ ^ 2 := by rw [hρ]; field_simp
  · rw [mem_closedBall, dist_eq_norm]
    have b1 := slope_bd hR hx hd hb hs
    have b0 := slope_bd hR hx hd hb h0
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ 2 * M / ρ + 2 * M / ρ := add_le_add b1 b0
      _ = 4 * M / ρ := by ring

theorem hol_lim [FiniteDimensional ℂ E] (f : ℕ → E → ℂ) (v : E → ℂ) (U : Set E)
    (hf : ∀ m, DifferentiableOn ℂ (f m) U)
    (hlim : ∀ z ∈ U, Tendsto (fun m => f m z) atTop (𝓝 (v z)))
    (hloc : ∀ z ∈ U, ∃ R > 0, ball z R ⊆ U ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ m, ∀ y ∈ ball z R, ‖f m y‖ ≤ M) :
    DifferentiableOn ℂ v U := by
  intro z hz
  obtain ⟨R, hR, hU, M, hM, hb⟩ := hloc z hz
  have hd : ∀ m, DifferentiableOn ℂ (f m) (ball z R) := fun m => (hf m).mono hU
  have : ProperSpace (E →L[ℂ] ℂ) := FiniteDimensional.proper ℂ _
  obtain ⟨A, -, φ, hφ, hA⟩ := (isCompact_closedBall (0 : E →L[ℂ] ℂ) (2 * M / R)).tendsto_subseq
    (x := fun m => fderiv ℂ (f m) z) (fun m => by
      simpa using fderiv_bd hR hM (hd m) (hb m))
  have hK : ∀ x : E, ‖x‖ < R → ‖v (z + x) - v z - A x‖ ≤ 4 * M / R ^ 2 * ‖x‖ ^ 2 := by
    intro x hx
    have hzx : z + x ∈ U := hU (by simpa [dist_eq_norm] using hx)
    have l1 := (hlim _ hzx).comp hφ.tendsto_atTop
    have l2 := (hlim _ hz).comp hφ.tendsto_atTop
    have l3 : Tendsto (fun m => fderiv ℂ (f (φ m)) z x) atTop (𝓝 (A x)) :=
      ((ContinuousLinearMap.apply ℂ ℂ x).continuous.tendsto A).comp hA
    refine le_of_tendsto ((l1.sub l2).sub l3).norm (Eventually.of_forall fun m => ?_)
    exact taylor2 hR hM (hd _) (hb _) hx
  have hder : HasFDerivAt v A z := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    set K := 4 * M / R ^ 2 with hKd
    have hK0 : 0 ≤ K := by positivity
    have hpos : 0 < min R (c / (K + 1)) := lt_min hR (by positivity)
    filter_upwards [ball_mem_nhds (0 : E) hpos] with x hx
    have hx' : ‖x‖ < min R (c / (K + 1)) := by simpa using hx
    have hx1 := hx'.trans_le (min_le_left _ _)
    have hx2 := hx'.trans_le (min_le_right _ _)
    have e : ‖x‖ * (K + 1) ≤ c := by
      rw [lt_div_iff₀ (by positivity)] at hx2
      exact hx2.le
    calc ‖v (z + x) - v z - A x‖ ≤ K * ‖x‖ ^ 2 := hK x hx1
      _ ≤ ‖x‖ * (K + 1) * ‖x‖ := by nlinarith [norm_nonneg x, sq_nonneg ‖x‖]
      _ ≤ c * ‖x‖ := mul_le_mul_of_nonneg_right e (norm_nonneg x)
  exact hder.differentiableAt.differentiableWithinAt

end BoundaryValueHolomorphy
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace BoundaryValueHolomorphy
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def InSiegelRegion (c C : ℝ) (ζ : PlacewiseMatrix F) : Prop :=
  ∀ w, (-(ζ w + (ζ w)ᴴ) - (c : ℂ) • 1).PosSemidef ∧ ∀ i j, ‖(ζ w - (ζ w)ᴴ) i j‖ ≤ C

def incl (c : Fin IwahoriModel.Rank.r) : Matrix (BIx c) (Fin IwahoriModel.Rank.r) ℂ :=
  Matrix.of fun i j => if i.1 = j then 1 else 0

def extB (c : Fin IwahoriModel.Rank.r) (a : Matrix (BIx c) (BIx c) ℂ) : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ :=
  (incl c)ᴴ * a * incl c

variable {c : Fin IwahoriModel.Rank.r}

theorem mul_incl {κ : Type} (a : Matrix κ (BIx c) ℂ) (k : κ) (j : BIx c) : (a * incl c) k j.1 = a k j := by
  simp [Matrix.mul_apply, incl, Subtype.val_inj]

theorem mul_incl_not {κ : Type} (a : Matrix κ (BIx c) ℂ) (k : κ) {j : Fin IwahoriModel.Rank.r} (h : ¬ c < j) :
    (a * incl c) k j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  have : l.1 ≠ j := fun e => h (e ▸ l.2)
  simp [incl, this]

theorem incl_mul {κ : Type} (b : Matrix (BIx c) κ ℂ) (i : BIx c) (j : κ) : ((incl c)ᴴ * b) i.1 j = b i j := by
  simp [Matrix.mul_apply, incl, conjTranspose_apply, Subtype.val_inj]

theorem incl_mul_not {κ : Type} (b : Matrix (BIx c) κ ℂ) {i : Fin IwahoriModel.Rank.r} (h : ¬ c < i) (j : κ) :
    ((incl c)ᴴ * b) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  have : l.1 ≠ i := fun e => h (e ▸ l.2)
  simp [incl, conjTranspose_apply, this]

theorem blockExtension_apply (a : Matrix (BIx c) (BIx c) ℂ) (i j : BIx c) : extB c a i.1 j.1 = a i j := by
  rw [extB, mul_incl, incl_mul]

theorem blockExtension_eq_zero_left (a : Matrix (BIx c) (BIx c) ℂ) {i : Fin IwahoriModel.Rank.r} (h : ¬ c < i) (j) : extB c a i j = 0 := by
  rw [extB, Matrix.mul_assoc, incl_mul_not _ h]

theorem blockExtension_eq_zero_right (a : Matrix (BIx c) (BIx c) ℂ) (i) {j : Fin IwahoriModel.Rank.r} (h : ¬ c < j) : extB c a i j = 0 := by
  rw [extB, mul_incl_not _ _ h]

theorem blockExtension_conjTranspose (a : Matrix (BIx c) (BIx c) ℂ) : (extB c a)ᴴ = extB c aᴴ := by
  simp [extB, conjTranspose_mul, Matrix.mul_assoc]

theorem blockExtension_add (a b : Matrix (BIx c) (BIx c) ℂ) : extB c (a + b) = extB c a + extB c b := by
  simp [extB, Matrix.mul_add, Matrix.add_mul]

theorem blockExtension_sub (a b : Matrix (BIx c) (BIx c) ℂ) : extB c (a - b) = extB c a - extB c b := by
  simp [extB, Matrix.mul_sub, Matrix.sub_mul]

theorem blockExtension_neg (a : Matrix (BIx c) (BIx c) ℂ) : extB c (-a) = -extB c a := by
  simp [extB, Matrix.mul_neg, Matrix.neg_mul]

theorem blockExtension_smul (t : ℂ) (a : Matrix (BIx c) (BIx c) ℂ) : extB c (t • a) = t • extB c a := by
  simp [extB, Matrix.mul_smul, Matrix.smul_mul]

theorem proj_left {i : Fin IwahoriModel.Rank.r} (h : c < i) (j) : initialProjector c i j = 0 := by
  by_cases e : i = j
  · simp [initialProjector, e]; exact e ▸ h
  · simp [initialProjector, e]

theorem proj_right (i) {j : Fin IwahoriModel.Rank.r} (h : c < j) : initialProjector c i j = 0 := by
  by_cases e : i = j
  · simp [initialProjector, e]; exact h
  · simp [initialProjector, e]

theorem blockExtension_one : extB c 1 = 1 - initialProjector c := by
  ext i j
  by_cases hi : c < i
  · by_cases hj : c < j
    · have e := blockExtension_apply (c := c) 1 ⟨i, hi⟩ ⟨j, hj⟩
      simp only at e
      rw [e, Matrix.sub_apply, proj_left hi, sub_zero]
      by_cases h : i = j <;> simp [Matrix.one_apply, h, Subtype.ext_iff]
    · have hne : i ≠ j := fun e => hj (e ▸ hi)
      rw [blockExtension_eq_zero_right _ _ hj, Matrix.sub_apply, proj_left hi]
      simp [hne]
  · rw [blockExtension_eq_zero_left _ hi, Matrix.sub_apply]
    have hi' : i ≤ c := not_lt.1 hi
    by_cases h : i = j
    · subst h; simp [initialProjector, hi']
    · simp [initialProjector, h]

theorem proj_conj : (initialProjector c)ᴴ = initialProjector c := by
  simp only [initialProjector, diagonal_conjTranspose]
  congr 1
  funext i
  by_cases h : i ≤ c <;> simp [h]

theorem proj_semi {s : ℝ} (hs : 0 ≤ s) : ((s : ℂ) • initialProjector c).PosSemidef := by
  refine PosSemidef.smul ?_ (Complex.zero_le_real.2 hs)
  refine posSemidef_diagonal_iff.2 fun i => ?_
  by_cases h : i ≤ c <;> simp [h]

theorem blockExtension_posSemidef {a : Matrix (BIx c) (BIx c) ℂ} (h : a.PosSemidef) : (extB c a).PosSemidef :=
  h.conjTranspose_mul_mul_same _

theorem norm_blockExtension_le {a : Matrix (BIx c) (BIx c) ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i j, ‖a i j‖ ≤ C) (i j) :
    ‖extB c a i j‖ ≤ C := by
  by_cases hi : c < i
  · by_cases hj : c < j
    · have e := blockExtension_apply a ⟨i, hi⟩ ⟨j, hj⟩
      simp only at e
      rw [e]; exact h _ _
    · rw [blockExtension_eq_zero_right _ _ hj]; simpa using hC
  · rw [blockExtension_eq_zero_left _ hi]; simpa using hC

def slM (c : Fin IwahoriModel.Rank.r) (s : ℝ) (a : Matrix (BIx c) (BIx c) ℂ) : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ :=
  (-(s : ℂ)) • initialProjector c + extB c a

theorem sl_conj (s : ℝ) (a : Matrix (BIx c) (BIx c) ℂ) : (slM c s a)ᴴ = (-(s : ℂ)) • initialProjector c + extB c aᴴ := by
  simp [slM, conjTranspose_add, conjTranspose_smul, proj_conj, blockExtension_conjTranspose]

theorem sl_form (s e : ℝ) (a : Matrix (BIx c) (BIx c) ℂ) :
    -(slM c s a + (slM c s a)ᴴ) - (e : ℂ) • 1 =
      ((2 * s - e : ℝ) : ℂ) • initialProjector c + extB c (-(a + aᴴ) - (e : ℂ) • 1) := by
  rw [sl_conj, slM, blockExtension_sub, blockExtension_neg, blockExtension_add, blockExtension_smul, blockExtension_one]
  push_cast
  module

theorem sl_shift (s R : ℝ) (a : Matrix (BIx c) (BIx c) ℂ) :
    -(slM c s a + (slM c s a)ᴴ) - (R : ℂ) • initialProjector c = -(slM c (s - R / 2) a + (slM c (s - R / 2) a)ᴴ) := by
  rw [sl_conj, sl_conj, slM, slM]
  push_cast
  module

theorem sl_skew (s : ℝ) (a : Matrix (BIx c) (BIx c) ℂ) : slM c s a - (slM c s a)ᴴ = extB c (a - aᴴ) := by
  rw [sl_conj, slM, blockExtension_sub]
  abel

theorem sl_semi {s e : ℝ} {a : Matrix (BIx c) (BIx c) ℂ} (he : e ≤ 2 * s)
    (h : (-(a + aᴴ) - (e : ℂ) • 1).PosSemidef) : (-(slM c s a + (slM c s a)ᴴ) - (e : ℂ) • 1).PosSemidef := by
  rw [sl_form]
  exact (proj_semi (by linarith)).add (blockExtension_posSemidef h)

theorem pos_of_semi {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {e : ℝ} (he : 0 < e)
    (h : (A - (e : ℂ) • 1).PosSemidef) : A.PosDef := by
  have := (ComplexMatrixInequalities.smul_one_posDef (ι := ι) he).add_posSemidef h
  simpa using this

theorem sl_def {s e : ℝ} {a : Matrix (BIx c) (BIx c) ℂ} (he0 : 0 < e) (he : e ≤ 2 * s)
    (h : (-(a + aᴴ) - (e : ℂ) • 1).PosSemidef) : (-(slM c s a + (slM c s a)ᴴ)).PosDef :=
  pos_of_semi he0 (sl_semi he h)

def boundarySliceAtHeight (c : Fin IwahoriModel.Rank.r) (m : ℕ) (z : BoundaryCoordinates F c) : PlacewiseMatrix F := fun w => slM c ((m : ℝ) + 1) (z w)

theorem zeta_reg {z : BoundaryCoordinates F c} {e C : ℝ} (he : e ≤ 2) (hC : 0 ≤ C)
    (h : ∀ w, (-(z w + (z w)ᴴ) - (e : ℂ) • 1).PosSemidef ∧ ∀ i j, ‖z w i j‖ ≤ C) (m : ℕ) :
    InSiegelRegion e (2 * C) (boundarySliceAtHeight c m z) := by
  intro w
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨sl_semi (by linarith) (h w).1, fun i j => ?_⟩
  show ‖(slM c _ (z w) - (slM c _ (z w))ᴴ) i j‖ ≤ _
  rw [sl_skew]
  refine norm_blockExtension_le (by positivity) (fun i j => ?_) i j
  have h1 := (h w).2 i j
  have h2 := (h w).2 j i
  rw [Matrix.sub_apply, conjTranspose_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_star]
  linarith

theorem low_dom {z : BoundaryCoordinates F c} {e : ℝ} (he : 0 < e) (h : ∀ w, (-(z w + (z w)ᴴ) - (e : ℂ) • 1).PosSemidef) :
    InBoundaryDomain z := fun w => pos_of_semi he (h w)

theorem exists_low_semi {z : BoundaryCoordinates F c} (hz : InBoundaryDomain z) (w : InfinitePlace F) : ∃ e : ℝ, 0 < e ∧
    (-(z w + (z w)ᴴ) - (e : ℂ) • 1).PosSemidef := by
  obtain ⟨e, he, h⟩ := ComplexMatrixInequalities.exists_low (hz w)
  exact ⟨e, he, h.posSemidef⟩

theorem zeta_dom {z : BoundaryCoordinates F c} (hz : InBoundaryDomain z) (m : ℕ) : InDom (boundarySliceAtHeight c m z) := by
  intro w
  obtain ⟨e, he, h⟩ := exists_low_semi hz w
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h' : (-(z w + (z w)ᴴ) - ((min e 2 : ℝ) : ℂ) • 1).PosSemidef := by
    have e1 : -(z w + (z w)ᴴ) - ((min e 2 : ℝ) : ℂ) • 1 =
        (-(z w + (z w)ᴴ) - (e : ℂ) • 1) + ((e - min e 2 : ℝ) : ℂ) • 1 := by
      push_cast; module
    rw [e1]
    exact h.add (ComplexMatrixInequalities.smul_one_posSemidef (by linarith [min_le_left e 2]))
  exact sl_def (lt_min he two_pos) (by linarith [min_le_right e 2]) h'

theorem zeta_std {z : BoundaryCoordinates F c} (hz : InBoundaryDomain z) :
    IsStandardBoundarySequence (fun m => boundarySliceAtHeight c m z) (⟨c, z⟩ : CuspBoundaryDatum F) where
  dom := zeta_dom hz
  neg := hz
  lim := fun w i j => by
    have : ∀ m, boundarySliceAtHeight c m z w i.1 j.1 = z w i j := fun m => by
      have hi : c < i.1 := i.2
      simp only [boundarySliceAtHeight, slM, Matrix.add_apply, Matrix.smul_apply, proj_left hi, smul_zero, zero_add]
      exact blockExtension_apply _ i j
    simp only [this]
    exact tendsto_const_nhds
  bdd := by
    obtain ⟨M, hM⟩ := Finite.exists_le
      (fun x : InfinitePlace F × BIx c × BIx c => ‖z x.1 x.2.1 x.2.2‖)
    have hb : ∀ w i j, ‖z w i j‖ ≤ |M| := fun w i j => (hM (w, i, j)).trans (le_abs_self _)
    refine ⟨2 * |M|, fun m w i j => ⟨?_, fun h => ?_⟩⟩
    · show ‖(slM c _ (z w) - (slM c _ (z w))ᴴ) i j‖ ≤ _
      rw [sl_skew]
      refine norm_blockExtension_le (by positivity) (fun i j => ?_) i j
      rw [Matrix.sub_apply, conjTranspose_apply]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_star]
      linarith [hb w i j, hb w j i]
    · have e0 : initialProjector c i j = 0 := h.elim (fun h => proj_left h j) (fun h => proj_right i h)
      simp only [boundarySliceAtHeight, slM, Matrix.add_apply, Matrix.smul_apply, e0, smul_zero, zero_add]
      have := norm_blockExtension_le (abs_nonneg M) (hb w) i j
      linarith [abs_nonneg M]
  top := fun w R => by
    obtain ⟨e, he, h⟩ := exists_low_semi hz w
    obtain ⟨N, hN⟩ := exists_nat_ge ((e + R) / 2)
    filter_upwards [eventually_ge_atTop N] with m hm
    have hm' : (N : ℝ) ≤ m := by exact_mod_cast hm
    show (-(slM c _ (z w) + (slM c _ (z w))ᴴ) - (R : ℂ) • initialProjector c).PosDef
    rw [sl_shift]
    exact sl_def he (by show e ≤ 2 * ((m : ℝ) + 1 - R / 2); linarith) h

theorem reg_near {z : BoundaryCoordinates F c} (hz : InBoundaryDomain z) : ∃ e C : ℝ, 0 < e ∧ e ≤ 2 ∧ 0 ≤ C ∧ ∀ᶠ x : BoundaryCoordinates F c in 𝓝 z,
    ∀ w, (-(x w + (x w)ᴴ) - (e : ℂ) • 1).PosSemidef ∧ ∀ i j, ‖x w i j‖ ≤ C := by
  have hc : ∀ w i j, Continuous fun x : BoundaryCoordinates F c => x w i j := fun w i j =>
    Continuous.matrix_elem (continuous_apply w) i j
  have hlow : ∀ w, ∃ e : ℝ, 0 < e ∧ ∀ᶠ x : BoundaryCoordinates F c in 𝓝 z, (-(x w + (x w)ᴴ) - (e : ℂ) • 1).PosDef := by
    intro w
    refine ComplexMatrixInequalities.eventually_low (hz w) (fun x => (isHermitian_add_transpose_self _).neg) fun i j => ?_
    have : Continuous fun x : BoundaryCoordinates F c => (-(x w + (x w)ᴴ)) i j := by
      simp only [Matrix.neg_apply, Matrix.add_apply, conjTranspose_apply]
      exact ((hc w i j).add (hc w j i).star).neg
    exact this.tendsto z
  choose e he hev using hlow
  obtain ⟨w₀, hw₀⟩ := Finite.exists_min e
  obtain ⟨M, hM⟩ := Finite.exists_le
    (fun x : InfinitePlace F × BIx c × BIx c => ‖z x.1 x.2.1 x.2.2‖ + 1)
  refine ⟨min (e w₀) 2, |M|, lt_min (he w₀) two_pos, min_le_right _ _, abs_nonneg _, ?_⟩
  have hb : ∀ᶠ x : BoundaryCoordinates F c in 𝓝 z, ∀ w i j, ‖x w i j‖ ≤ |M| := by
    refine eventually_all.2 fun w => eventually_all.2 fun i => eventually_all.2 fun j => ?_
    have h1 : ∀ᶠ x : BoundaryCoordinates F c in 𝓝 z, ‖x w i j‖ < ‖z w i j‖ + 1 :=
      ((hc w i j).norm.tendsto z).eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [h1] with x hx
    exact hx.le.trans ((hM (w, i, j)).trans (le_abs_self _))
  filter_upwards [eventually_all.2 hev, hb] with x h1 h2 w
  refine ⟨?_, h2 w⟩
  have e1 : -(x w + (x w)ᴴ) - ((min (e w₀) 2 : ℝ) : ℂ) • 1 =
      (-(x w + (x w)ᴴ) - (e w : ℂ) • 1) + ((e w - min (e w₀) 2 : ℝ) : ℂ) • 1 := by
    push_cast; module
  rw [e1]
  exact (h1 w).posSemidef.add (ComplexMatrixInequalities.smul_one_posSemidef (by linarith [min_le_left (e w₀) 2, hw₀ w]))

end BoundaryValueHolomorphy
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology Metric
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace BoundaryValueHolomorphy
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open SeriesBoundaryLimits FrameStability

theorem region_dom (h1 : TermGramDeterminantBound F) (h2 : EpsteinOrbitSummability F) (h4 : TermDominationOnRegion F) {Γ : Subgroup (GL BlockIndex₅ F)} {Λ n}
    (hA : Arith Γ Λ n) {L} (hL : IsSemi L) {k} (hk : IsWt k) {g : GL BlockIndex₅ F} (hg : IsUni g)
    {c : ℝ} (C : ℝ) (hc : 0 < c) : ∃ b : Γ ⧸ subspaceStabiliser Γ (spanL L) → ℝ, Summable b ∧
      ∀ ζ : PlacewiseMatrix F, InDom ζ → InSiegelRegion c C ζ → ∀ q,
        planeFramePairing (q.out.1.val * L) (actF g.val (standardFrame ζ)) ≠ 0 ∧
          ‖seriesTerm₂ Γ L k q (actF g.val (standardFrame ζ))‖ ≤ b q := by
  obtain ⟨κ, hκ, hκb⟩ := h4 c C hc
  have hdom1 : InDom (fun _ => (-1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) : PlacewiseMatrix F) := by
    intro w
    show (-((-1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) + (-1)ᴴ)).PosDef
    have e : -((-1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) + (-1)ᴴ) = 1 + 1 := by
      rw [conjTranspose_neg, conjTranspose_one, neg_add, neg_neg]
    rw [e]
    exact Matrix.PosDef.one.add Matrix.PosDef.one
  have hZ₀ : IsNeg (actF g.val (standardFrame fun _ => (-1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ))) :=
    act_neg hg (std_neg hdom1)
  obtain ⟨hq, hsum⟩ := sum_at h1 h2 hA hL hk hZ₀
  refine ⟨fun q => (κ ^ k)⁻¹ * ‖seriesTerm₂ Γ L k q (actF g.val (standardFrame fun _ => -1))‖, hsum.mul_left _, ?_⟩
  intro ζ hζ hR q
  have hγ := hA.uni _ q.out.2
  have hM : IsSemi (g⁻¹.val * (q.out.1.val * L)) := semi_act (semi_act hL hγ) (uni_inverse hg)
  have e : ∀ Z, planeFramePairing (q.out.1.val * L) (actF g.val Z) =
      StabiliserUnitReal.embeddingProduct g.val.det * planeFramePairing (g⁻¹.val * (q.out.1.val * L)) Z := by
    intro Z
    rw [← StabiliserUnitReal.planeFramePairing_act, ← Matrix.mul_assoc, val_mul_inv, Matrix.one_mul]
  have hb := hκb ζ hζ hR _ hM
  have hq0 := hq q
  rw [e, norm_mul] at hq0
  set d := ‖StabiliserUnitReal.embeddingProduct g.val.det‖ with hdd
  set p₀ := ‖planeFramePairing (g⁻¹.val * (q.out.1.val * L)) (standardFrame fun _ => -1)‖ with hp₀
  have hd : 0 < d := by
    by_contra h
    have h0 : d = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [h0, zero_mul] at hq0
    exact lt_irrefl 0 hq0
  have hp0 : 0 < p₀ := by
    by_contra h
    have h0 : p₀ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [h0, mul_zero] at hq0
    exact lt_irrefl 0 hq0
  have hpos : 0 < ‖planeFramePairing (g⁻¹.val * (q.out.1.val * L)) (standardFrame ζ)‖ := (mul_pos hκ hp0).trans_le hb
  refine ⟨?_, ?_⟩
  · rw [e]
    refine mul_ne_zero (norm_pos_iff.1 hd) (norm_pos_iff.1 hpos)
  · unfold seriesTerm₂
    beta_reduce
    rw [e, e, norm_inv, norm_inv, norm_pow, norm_pow, norm_mul, norm_mul, ← hdd, ← hp₀]
    calc ((d * ‖planeFramePairing (g⁻¹.val * (q.out.1.val * L)) (standardFrame ζ)‖) ^ k)⁻¹ ≤ ((d * (κ * p₀)) ^ k)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hb hd.le) k)
      _ = (κ ^ k)⁻¹ * ((d * p₀) ^ k)⁻¹ := by rw [mul_left_comm, mul_pow, mul_inv]

end BoundaryValueHolomorphy
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology Metric
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace BoundaryValueHolomorphy
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open SeriesBoundaryLimits FrameStability

section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem loc_bd (h1 : TermGramDeterminantBound F) (h2 : EpsteinOrbitSummability F) (h4 : TermDominationOnRegion F) {Γ : Subgroup (GL BlockIndex₅ F)} {Λ n}
    (hA : Arith Γ Λ n) {L} (hL : IsSemi L) {k} (hk : IsWt k) {g : GL BlockIndex₅ F} (hg : IsUni g)
    {c : Fin IwahoriModel.Rank.r} {z : BoundaryCoordinates F c} (hz : InBoundaryDomain z) : ∃ ρ > 0, ball z ρ ⊆ {x : BoundaryCoordinates F c | InBoundaryDomain x} ∧
      ∃ u : Γ ⧸ subspaceStabiliser Γ (spanL L) → ℝ, Summable u ∧ ∀ m q, ∀ x ∈ ball z ρ,
        planeFramePairing (q.out.1.val * L) (actF g.val (standardFrame (boundarySliceAtHeight c m x))) ≠ 0 ∧
          ‖seriesTerm₂ Γ L k q (actF g.val (standardFrame (boundarySliceAtHeight c m x)))‖ ≤ u q := by
  obtain ⟨e, C, he, he2, hC, hev⟩ := reg_near hz
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨u, hu, hub⟩ := region_dom h1 h2 h4 hA hL hk hg (2 * C) he
  have hsub : ball z ρ ⊆ {x : BoundaryCoordinates F c | InBoundaryDomain x} := fun x h => low_dom he fun w => (hb x h w).1
  refine ⟨ρ, hρ, hsub, u, hu, fun m q x h => ?_⟩
  exact hub _ (zeta_dom (hsub h) m) (zeta_reg he2 hC (hb x h) m) q

theorem entry_diff {c : Fin IwahoriModel.Rank.r} (w : InfinitePlace F) (i j : BIx c) :
    Differentiable ℂ fun x : BoundaryCoordinates F c => x w i j := by
  have h0 : Differentiable ℂ fun x : BoundaryCoordinates F c => (x w : BIx c → BIx c → ℂ) := differentiable_apply w
  exact differentiable_pi.1 (differentiable_pi.1 h0 i) j

theorem slice_diff {c : Fin IwahoriModel.Rank.r} (m : ℕ) (w : InfinitePlace F) (l j : Fin IwahoriModel.Rank.r) :
    Differentiable ℂ fun x : BoundaryCoordinates F c => boundarySliceAtHeight c m x w l j := by
  simp only [boundarySliceAtHeight, slM, Matrix.add_apply]
  refine (differentiable_const _).add ?_
  by_cases hl : c < l
  · by_cases hj : c < j
    · have e : ∀ x : BoundaryCoordinates F c, extB c (x w) l j = x w ⟨l, hl⟩ ⟨j, hj⟩ := fun x =>
        blockExtension_apply (x w) ⟨l, hl⟩ ⟨j, hj⟩
      simp only [e]
      exact entry_diff w _ _
    · simp only [blockExtension_eq_zero_right _ _ hj]
      exact differentiable_const _
  · simp only [blockExtension_eq_zero_left _ hl]
    exact differentiable_const _

theorem path_diff {c : Fin IwahoriModel.Rank.r} (m : ℕ) (g : GL BlockIndex₅ F) :
    Differentiable ℂ fun x : BoundaryCoordinates F c => actF g.val (standardFrame (boundarySliceAtHeight c m x)) := by
  refine differentiable_pi.2 fun w => ?_
  have key : Differentiable ℂ fun x : BoundaryCoordinates F c =>
      (actF g.val (standardFrame (boundarySliceAtHeight c m x)) w : BlockIndex₅ → Fin IwahoriModel.Rank.r → ℂ) := by
    refine differentiable_pi.2 fun i => differentiable_pi.2 fun j => ?_
    simp only [actF, standardFrame, Matrix.mul_apply]
    refine Differentiable.fun_sum fun l _ => (differentiable_const _).mul ?_
    rcases l with l | l
    · simp only [fromRows_apply_inl]
      exact slice_diff m w l j
    · simp only [fromRows_apply_inr]
      exact differentiable_const _
  exact key

theorem term_diff {c : Fin IwahoriModel.Rank.r} (M : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (k m : ℕ) (g : GL BlockIndex₅ F)
    {x : BoundaryCoordinates F c} (h : planeFramePairing M (actF g.val (standardFrame (boundarySliceAtHeight c m x))) ≠ 0) :
    DifferentiableAt ℂ (fun y : BoundaryCoordinates F c => ((planeFramePairing M (actF g.val (standardFrame (boundarySliceAtHeight c m y)))) ^ k)⁻¹) x :=
  (((StabiliserUnitReal.differentiable_planeFramePairing M).comp (path_diff m g)).differentiableAt.pow k).inv (pow_ne_zero _ h)

theorem hol_comp (h1 : TermGramDeterminantBound F) (h2 : EpsteinOrbitSummability F) (h4 : TermDominationOnRegion F) {Γ : Subgroup (GL BlockIndex₅ F)} {Λ n}
    (hA : Arith Γ Λ n) {L} (hL : IsSemi L) {k} (hk : IsWt k) {g : GL BlockIndex₅ F} (hg : IsUni g)
    {v : CuspBoundaryDatum F → ℂ}
    (hv : ∀ ζ δ, IsStandardBoundarySequence ζ δ → Tendsto (fun m => poincareEisensteinSeries Γ L k (actF g.val (standardFrame (ζ m)))) atTop (𝓝 (v δ)))
    (c : Fin IwahoriModel.Rank.r) : DifferentiableOn ℂ (fun z : BoundaryCoordinates F c => v ⟨c, z⟩) {z | InBoundaryDomain z} := by
  refine hol_lim (fun m z => poincareEisensteinSeries Γ L k (actF g.val (standardFrame (boundarySliceAtHeight c m z)))) (fun z => v ⟨c, z⟩)
    {z | InBoundaryDomain z} (fun m => ?_) (fun z hz => hv _ ⟨c, z⟩ (zeta_std hz)) (fun z hz => ?_)
  · refine UniformisedCompactification.EisensteinHermitianForm.hol_tsum' (fun (q : Γ ⧸ subspaceStabiliser Γ (spanL L)) x =>
      ((planeFramePairing (q.out.1.val * L) (actF g.val (standardFrame (boundarySliceAtHeight c m x)))) ^ k)⁻¹) {z | InBoundaryDomain z} fun z hz => ?_
    obtain ⟨ρ, hρ, -, u, hu, hb⟩ := loc_bd h1 h2 h4 hA hL hk hg hz
    exact ⟨ρ, hρ, u, hu, fun q x hx => ⟨term_diff _ k m g (hb m q x hx).1, (hb m q x hx).2⟩⟩
  · obtain ⟨ρ, hρ, hsub, u, hu, hb⟩ := loc_bd h1 h2 h4 hA hL hk hg hz
    refine ⟨ρ, hρ, hsub, |∑' q, u q|, abs_nonneg _, fun m y hy => ?_⟩
    exact (tsum_of_norm_bounded hu.hasSum fun q => (hb m q y hy).2).trans (le_abs_self _)

end

end BoundaryValueHolomorphy

variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open BoundaryValueHolomorphy in
theorem boundaryValueHolomorphic_of (h1 : TermGramDeterminantBound F) (h2 : EpsteinOrbitSummability F) (h4 : TermDominationOnRegion F) : BoundaryValueHolomorphic F := by
  intro Γ Λ n hA L hL k hk g hg v hv c
  exact hol_comp h1 h2 h4 hA hL hk hg hv c

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem klingen_boundaryValue_holomorphic : BoundaryValueHolomorphic F := boundaryValueHolomorphic_of termGramDeterminantBound_holds epsteinOrbitSummability_holds term_domination

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.InteriorPlaneRigidity
variable [IwahoriModel.Rank]
open UnitaryCusps.SeriesNonvanishing UnitaryCusps.MajorantFreeAction
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem majorantMatrix_eq_of_normalised {z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} (h : zᴴ * Sfm ℂ * z = -1) :
    majorantMatrix z = Sfm ℂ + (2 : ℂ) • (Sfm ℂ * z * (zᴴ * Sfm ℂ)) := by
  have e : (-1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)⁻¹ = -1 := Matrix.inv_eq_left_inv (by simp)
  unfold majorantMatrix
  rw [h, e]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, smul_neg, sub_neg_eq_add, Matrix.mul_assoc]

theorem rigid_plane {g : Matrix BlockIndex₅ BlockIndex₅ ℂ} (hg : gᴴ * Sfm ℂ * g = Sfm ℂ) {z' z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ}
    (h' : z'ᴴ * Sfm ℂ * z' = -1) (h : zᴴ * Sfm ℂ * z = -1) (e : gᴴ * majorantMatrix z * g = majorantMatrix z') :
    ∃ u : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ, u.det ≠ 0 ∧ g * z' = z * u := by
  rw [majorantMatrix_eq_of_normalised h, majorantMatrix_eq_of_normalised h', Matrix.mul_add, Matrix.add_mul, hg, Matrix.mul_smul, Matrix.smul_mul] at e
  have e1 := smul_right_injective _ (two_ne_zero (α := ℂ)) (add_left_cancel e)
  have ss : Sfm ℂ * Sfm ℂ = 1 := by
    ext (i | i) (j | j) <;> simp [Sfm, mul_apply, Fintype.sum_sum_type, one_apply]
  set u₀ := zᴴ * Sfm ℂ * (g * z') with hu₀
  have e2 : gᴴ * Sfm ℂ * (z * u₀) = -(Sfm ℂ * z') := by
    have := congrArg (· * z') e1
    simp only [Matrix.mul_assoc] at this h' ⊢
    rw [hu₀]
    simp only [Matrix.mul_assoc]
    rw [this, h']
    simp
  have e3 : gᴴ * Sfm ℂ * (g * z') = Sfm ℂ * z' := by rw [← Matrix.mul_assoc, hg]
  have e4 : (gᴴ * Sfm ℂ) * (g * Sfm ℂ) = 1 := by
    rw [← Matrix.mul_assoc, hg, ss]
  have e5 : (g * Sfm ℂ) * (gᴴ * Sfm ℂ) = 1 := mul_eq_one_comm.mp e4
  have e6 : z * u₀ + g * z' = 0 := by
    have : (gᴴ * Sfm ℂ) * (z * u₀ + g * z') = 0 := by rw [Matrix.mul_add, e2, e3]; simp
    have h2 := congrArg (fun x => (g * Sfm ℂ) * x) this
    simpa [← Matrix.mul_assoc, e5] using h2
  have e7 : g * z' = z * (-u₀) := by
    rw [Matrix.mul_neg]; exact eq_neg_of_add_eq_zero_right e6
  refine ⟨-u₀, fun h0 => ?_, e7⟩
  have e8 : (g * z')ᴴ * Sfm ℂ * (g * z') = -1 := by
    have : (g * z')ᴴ * Sfm ℂ * (g * z') = z'ᴴ * (gᴴ * Sfm ℂ * g) * z' := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [this, hg]
    simpa [Matrix.mul_assoc] using h'
  have e9 : (z * (-u₀))ᴴ * Sfm ℂ * (z * (-u₀)) = (-u₀)ᴴ * (zᴴ * Sfm ℂ * z) * (-u₀) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e7, e9, h] at e8
  have e10 := congrArg det e8
  rw [det_mul, h0, mul_zero] at e10
  simp [det_neg] at e10
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) e10.symm

theorem equiv_of {Γ : Subgroup (GL BlockIndex₅ F)} {Z Z' : InfiniteFrame F} {k k' : PlacewiseMatrix F} (hk : placeDetProduct k ≠ 0)
    (hk' : placeDetProduct k' ≠ 0) {γ : GL BlockIndex₅ F} (hγ : γ ∈ Γ) {u : PlacewiseMatrix F} (hu : ∀ w, (u w).det ≠ 0)
    (hE : ∀ w : InfinitePlace F, γ.val.map w.embedding * changeFrame₂ Z' k' w = changeFrame₂ Z k w * u w) :
    ∃ γ' ∈ Γ, ∃ h, placeDetProduct h ≠ 0 ∧ Z' = changeFrame₂ (actF γ'.val Z) h := by
  have d1 := fun w => Finset.prod_ne_zero_iff.mp hk w (Finset.mem_univ w)
  have d2 := fun w => Finset.prod_ne_zero_iff.mp hk' w (Finset.mem_univ w)
  refine ⟨γ⁻¹, Γ.inv_mem hγ, fun w => k w * u w * (k' w)⁻¹, ?_, ?_⟩
  · refine Finset.prod_ne_zero_iff.mpr fun w _ => ?_
    rw [det_mul, det_mul]
    exact mul_ne_zero (mul_ne_zero (d1 w) (hu w)) (by simpa [Matrix.det_nonsing_inv] using d2 w)
  funext w
  have e1 : (γ⁻¹).val.map w.embedding * γ.val.map w.embedding = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul]
    simp
  have e2 := congrArg (fun x => (γ⁻¹).val.map w.embedding * x * (k' w)⁻¹) (hE w)
  simp only [changeFrame₂, actF] at e2 ⊢
  rw [← Matrix.mul_assoc, e1, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (d2 w)), Matrix.mul_one] at e2
  rw [e2]
  simp only [Matrix.mul_assoc]

theorem pdS : PdS F := by
  intro Γ Λ n hA Z Z' hZ hZ' hne
  obtain ⟨P, k, hk, hAd⟩ := norm_frame hZ
  obtain ⟨P', k', hk', hAd'⟩ := norm_frame hZ'
  have hZ₁ : IsNeg (changeFrame₂ Z k) := fun w => (hAd w).neg
  have hZ₂ : IsNeg (changeFrame₂ Z' k') := fun w => (hAd' w).neg
  obtain ⟨c, C, hc, hC, hev⟩ := frame_bound hZ₁
  obtain ⟨c', C', hc', hC', hev'⟩ := frame_bound hZ₂
  set B : ℝ := 1 + ∑ w, C' w / c w with hBd
  have hsum : ∀ w, C' w / c w ≤ ∑ w, C' w / c w := fun w =>
    Finset.single_le_sum (f := fun w => C' w / c w) (fun w _ => (div_pos (hC' w) (hc w)).le) (Finset.mem_univ w)
  have hB : 0 ≤ B := by
    have : 0 ≤ ∑ w, C' w / c w := Finset.sum_nonneg fun w _ => (div_pos (hC' w) (hc w)).le
    linarith
  have hS := bdd_fin hA B hB
  set S := {γ : GL BlockIndex₅ F | γ ∈ Γ ∧ ∀ (w : InfinitePlace F) i j, ‖γ.val.map w.embedding i j‖ ≤ B}
  have hsep : ∀ᶠ q : InfiniteFrame F × InfiniteFrame F in 𝓝 (changeFrame₂ Z' k', changeFrame₂ Z k), ∀ γ ∈ S, ¬ ∀ w : InfinitePlace F,
      (γ.val.map w.embedding)ᴴ * majorantMatrix (q.2 w) * γ.val.map w.embedding = majorantMatrix (q.1 w) := by
    refine (Filter.eventually_all_finite hS).mpr fun γ hγ => ?_
    have h0 : ¬ ∀ w : InfinitePlace F, (γ.val.map w.embedding)ᴴ * majorantMatrix (changeFrame₂ Z k w) * γ.val.map w.embedding =
        majorantMatrix (changeFrame₂ Z' k' w) := fun hall => by
      choose u hu hE using fun w => rigid_plane (FrameStability.uni_place (hA.uni γ hγ.1) w) (hAd' w).normEqNegOne (hAd w).normEqNegOne (hall w)
      exact hne (equiv_of hk hk' hγ.1 hu hE)
    push Not at h0
    obtain ⟨w, hw⟩ := h0
    have c1 : ContinuousAt (fun q : InfiniteFrame F × InfiniteFrame F => majorantMatrix (q.1 w)) (changeFrame₂ Z' k', changeFrame₂ Z k) :=
      ContinuousAt.comp (f := Prod.fst) (g := fun Z : InfiniteFrame F => majorantMatrix (Z w)) (continuousAt_majorantMatrix_frame hZ₂ w) continuousAt_fst
    have c2 : ContinuousAt (fun q : InfiniteFrame F × InfiniteFrame F => majorantMatrix (q.2 w)) (changeFrame₂ Z' k', changeFrame₂ Z k) :=
      ContinuousAt.comp (f := Prod.snd) (g := fun Z : InfiniteFrame F => majorantMatrix (Z w)) (continuousAt_majorantMatrix_frame hZ₁ w) continuousAt_snd
    have c3 : ContinuousAt (fun q : InfiniteFrame F × InfiniteFrame F => (γ.val.map w.embedding)ᴴ * majorantMatrix (q.2 w) *
        γ.val.map w.embedding - majorantMatrix (q.1 w)) (changeFrame₂ Z' k', changeFrame₂ Z k) :=
      ((continuous_mul_const _).continuousAt.comp ((continuous_const_mul _).continuousAt.comp c2)).sub c1
    filter_upwards [c3.eventually_ne (sub_ne_zero.mpr hw)] with q hq hall
    exact hq (sub_eq_zero.mpr (hall w))
  rw [nhds_prod_eq] at hsep
  obtain ⟨t₁, ht₁, t₂, ht₂, hsub⟩ := Filter.mem_prod_iff.mp hsep
  obtain ⟨ρ₁, hρ₁, hn₁⟩ := near P' (changeFrame₂ Z' k') (Filter.inter_mem ht₁ hev')
  obtain ⟨ρ₂, hρ₂, hn₂⟩ := near P (changeFrame₂ Z k) (Filter.inter_mem ht₂ hev)
  have hρ : 0 < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
  refine ⟨min ρ₁ ρ₂ ^ 2 / 4, by positivity, fun L hL hd h1 γ hγ => ?_⟩
  by_contra h2
  rw [not_le] at h2
  rw [← nu_frame L Z' hk'] at h1
  rw [← nu_frame _ Z hk] at h2
  have hu := hA.uni γ hγ
  have hL' := semi_act hL hu
  have hd' : 0 < dhL (γ.val * L) := by rw [planeDet_unitary_mul L hu]; exact hd
  obtain ⟨E₁, b₁, o₁, n₁⟩ := perp_frame hAd' hL hd
  obtain ⟨E₂, b₂, o₂, n₂⟩ := perp_frame hAd hL' hd'
  obtain ⟨h, hh⟩ := act_planes hu (fun w => place_pos hL' hd' w) n₂ o₁ o₂
  have m₁ := hn₁ E₁ fun w i j => lt_of_lt_of_le (small_of hρ h1 b₁ w i j) (min_le_left _ _)
  have m₂ := hn₂ E₂ fun w i j => lt_of_lt_of_le (small_of hρ h2 b₂ w i j) (min_le_right _ _)
  have hrel := act_rel hu n₁ hh
  have hmem : γ ∈ S := by
    refine ⟨hγ, fun w i j => ?_⟩
    have e1 := entry_bound (hc w) _ _ _ (hrel w) (fun x => (m₂.2 w x).1) (fun x => (m₁.2 w x).2) i j
    have e2 := hsum w
    have e3 := norm_nonneg (γ.val.map w.embedding i j)
    rw [hBd]
    nlinarith [sq_nonneg (‖γ.val.map w.embedding i j‖ - 1)]
  exact hsub (Set.mk_mem_prod m₁.1 m₂.1) γ hmem hrel

theorem interiorGeometry_holds (F : Type) [Field F] [NumberField F] [IsCMField F] : InteriorGeometry F :=
  geoI_of nuGe HermitianWeakApproximation.weak_approximation pdI pdS

end UnitaryCusps.InteriorPlaneRigidity
end
end
section
set_option linter.unusedSectionVars false
open Complex Set
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MonodromyPairingSign

theorem mean_const (g : ℂ → ℂ) (c : ℝ) (hg : DifferentiableOn ℂ g {u | c < u.im})
    (hp : ∀ u : ℂ, c < u.im → g (u + 1) = g u) {y₁ y₂ : ℝ} (h₁ : c < y₁) (h₂ : c < y₂) :
    (∫ x in (0:ℝ)..1, g (x + y₁ * I)) = ∫ x in (0:ℝ)..1, g (x + y₂ * I) := by
  set z : ℂ := (y₁ : ℂ) * I with hz
  set w : ℂ := 1 + (y₂ : ℂ) * I with hw
  have hzre : z.re = 0 := by simp [hz]
  have hzim : z.im = y₁ := by simp [hz]
  have hwre : w.re = 1 := by simp [hw]
  have hwim : w.im = y₂ := by simp [hw]
  have hd : DifferentiableOn ℂ g (uIcc z.re w.re ×ℂ uIcc z.im w.im) := by
    refine hg.mono fun u hu => ?_
    rw [Complex.mem_reProdIm] at hu
    have := hu.2
    rw [hzim, hwim] at this
    show c < u.im
    exact lt_of_lt_of_le (lt_min h₁ h₂) this.1
  have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z w hd
  rw [hzre, hzim, hwre, hwim] at H
  have hv : (∫ y in y₁..y₂, g (((1:ℝ):ℂ) + y * I)) = ∫ y in y₁..y₂, g (((0:ℝ):ℂ) + y * I) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    have hy' : c < y := lt_of_lt_of_le (lt_min h₁ h₂) hy.1
    have := hp (((0:ℝ):ℂ) + y * I) (by simpa using hy')
    simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_add] at this ⊢
    rw [← this]; ring_nf
  rw [hv] at H
  simp only [smul_eq_mul] at H
  linear_combination H

theorem no_bound (g : ℂ → ℂ) (c C : ℝ) (hg : DifferentiableOn ℂ g {u | c < u.im})
    (hp : ∀ u : ℂ, c < u.im → g (u + 1) = g u) (hb : ∀ u : ℂ, c < u.im → (g u).im + u.im ≤ C) : False := by
  set K : ℂ := ∫ x in (0:ℝ)..1, g (x + ((c + 1 : ℝ) : ℂ) * I) with hK
  set y : ℝ := max (c + 1) (C - K.im + 1) with hy
  have hyc : c < y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hyK : C - K.im + 1 ≤ y := le_max_right _ _
  have hKy := mean_const g c hg hp (show c < c + 1 by linarith) hyc
  have hcont : Continuous fun x : ℝ => g (x + y * I) :=
    hg.continuousOn.comp_continuous (by fun_prop) (fun x => by simpa using hyc)
  have hint : IntervalIntegrable (fun x : ℝ => g (x + y * I)) MeasureTheory.volume 0 1 :=
    hcont.intervalIntegrable _ _
  have him : (∫ x in (0:ℝ)..1, g (x + y * I)).im = ∫ x in (0:ℝ)..1, (g (x + y * I)).im :=
    (Complex.imCLM.intervalIntegral_comp_comm hint).symm
  have hle : (∫ x in (0:ℝ)..1, (g (x + y * I)).im) ≤ ∫ x in (0:ℝ)..1, (C - y) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((Complex.continuous_im.comp hcont).intervalIntegrable _ _) intervalIntegrable_const fun x _ => ?_
    have := hb (x + y * I) (by simpa using hyc)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, zero_add] at this
    linarith
  rw [← him, ← hKy, ← hK] at hle
  simp at hle
  linarith

end MonodromyPairingSign
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MonodromyPairingSign
open MonodromySchwarzBound

def prS (y y' : BlockIndex₅ → ℂ) : ℂ := star y ⬝ᵥ (Sfm ℂ *ᵥ y')

def splitFormRow (y : BlockIndex₅ → ℂ) (Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) : Fin IwahoriModel.Rank.r → ℂ := (star y ᵥ* Sfm ℂ) ᵥ* Z

theorem splitPairing_swap (y y' : BlockIndex₅ → ℂ) : prS y' y = star (prS y y') := by
  rw [prS, prS, pair_mv, hermitian_conjTranspose_splitForm, Matrix.star_dotProduct]

theorem splitPairing_add_left (y y' z : BlockIndex₅ → ℂ) : prS (y + y') z = prS y z + prS y' z := by
  simp [prS, star_add, add_dotProduct]

theorem splitPairing_add_right (y z z' : BlockIndex₅ → ℂ) : prS y (z + z') = prS y z + prS y z' := by
  simp [prS, mulVec_add, dotProduct_add]

theorem splitPairing_smul_left (α : ℂ) (y z : BlockIndex₅ → ℂ) : prS (α • y) z = star α * prS y z := by
  simp [prS, star_smul, smul_dotProduct, smul_eq_mul]

theorem splitPairing_smul_right (α : ℂ) (y z : BlockIndex₅ → ℂ) : prS y (α • z) = α * prS y z := by
  simp [prS, mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem splitPairing_zero_right (y : BlockIndex₅ → ℂ) : prS y 0 = 0 := by simp [prS]

theorem splitPairing_zero_left (y : BlockIndex₅ → ℂ) : prS 0 y = 0 := by simp [prS]

theorem e_skew (E : Matrix BlockIndex₅ BlockIndex₅ ℂ) (hU : (1 + E)ᴴ * Sfm ℂ * (1 + E) = Sfm ℂ) (hsq : E * E = 0) :
    Eᴴ * Sfm ℂ = -(Sfm ℂ * E) := by
  set S := Sfm ℂ
  have h1 : Eᴴ * S + S * E + Eᴴ * S * E = 0 := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one] at hU
    have e : Eᴴ * S + S * E + Eᴴ * S * E = (1 + Eᴴ) * S * (1 + E) - S := by noncomm_ring
    rw [e, hU, sub_self]
  have h2 : Eᴴ * S * E = 0 := by
    have e : Eᴴ * S * E = (Eᴴ * S + S * E + Eᴴ * S * E) * E - S * (E * E) - Eᴴ * S * (E * E) := by
      noncomm_ring
    rw [e, h1, hsq]; simp
  have e : Eᴴ * S = (Eᴴ * S + S * E + Eᴴ * S * E) - S * E - Eᴴ * S * E := by abel
  rw [e, h1, h2]; abel

theorem prS_E {E : Matrix BlockIndex₅ BlockIndex₅ ℂ} (h3 : Eᴴ * Sfm ℂ = -(Sfm ℂ * E)) (y z : BlockIndex₅ → ℂ) :
    prS (E *ᵥ y) z = -prS y (E *ᵥ z) := by
  have : star y ⬝ᵥ (Eᴴ *ᵥ (Sfm ℂ *ᵥ z)) = star (E *ᵥ y) ⬝ᵥ (Sfm ℂ *ᵥ z) := by
    rw [pair_mv, Matrix.conjTranspose_conjTranspose]
  rw [prS, ← this, Matrix.mulVec_mulVec, h3, Matrix.neg_mulVec, dotProduct_neg, prS,
    Matrix.mulVec_mulVec]

theorem splitPairing_mulVec_eq_zero_of_sq_zero {E : Matrix BlockIndex₅ BlockIndex₅ ℂ} (h3 : Eᴴ * Sfm ℂ = -(Sfm ℂ * E)) (hsq : E * E = 0) (y z : BlockIndex₅ → ℂ) :
    prS (E *ᵥ y) (E *ᵥ z) = 0 := by
  rw [prS_E h3, Matrix.mulVec_mulVec, hsq, Matrix.zero_mulVec, splitPairing_zero_right, neg_zero]

theorem splitPairing_mulVec_left {n : Type} [Fintype n] (A : Matrix BlockIndex₅ n ℂ) (v : n → ℂ) (z : BlockIndex₅ → ℂ) :
    prS (A *ᵥ v) z = star v ⬝ᵥ ((Aᴴ * Sfm ℂ) *ᵥ z) := by
  rw [prS, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

theorem mulVec_eq_star_splitFormRow (y : BlockIndex₅ → ℂ) (Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) : (Zᴴ * Sfm ℂ) *ᵥ y = star (splitFormRow y Z) := by
  rw [splitFormRow, Matrix.vecMul_vecMul, Matrix.star_vecMul, star_star, Matrix.conjTranspose_mul, hermitian_conjTranspose_splitForm]

theorem splitFormRow_add (y y' : BlockIndex₅ → ℂ) (Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) : splitFormRow (y + y') Z = splitFormRow y Z + splitFormRow y' Z := by
  simp [splitFormRow, star_add, Matrix.add_vecMul]

theorem splitFormRow_sub (y y' : BlockIndex₅ → ℂ) (Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) : splitFormRow (y - y') Z = splitFormRow y Z - splitFormRow y' Z := by
  simp [splitFormRow, star_sub, Matrix.sub_vecMul]

theorem splitFormRow_smul (α : ℂ) (y : BlockIndex₅ → ℂ) (Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) : splitFormRow (α • y) Z = star α • splitFormRow y Z := by
  simp [splitFormRow, star_smul, Matrix.smul_vecMul]

end MonodromyPairingSign
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MonodromyPairingSign

section Hol
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p] {s : Set ℂ}

theorem differentiableOn_matrix_mul_entry {A : ℂ → Matrix m n ℂ} {B : ℂ → Matrix n p ℂ}
    (hA : ∀ i j, DifferentiableOn ℂ (fun u => A u i j) s) (hB : ∀ i j, DifferentiableOn ℂ (fun u => B u i j) s) :
    ∀ i j, DifferentiableOn ℂ (fun u => (A u * B u) i j) s := by
  intro i j
  simp only [Matrix.mul_apply]
  exact DifferentiableOn.fun_sum fun k _ => (hA i k).mul (hB k j)

theorem constD (C : Matrix m n ℂ) : ∀ i j, DifferentiableOn ℂ (fun _ : ℂ => C i j) s :=
  fun _ _ => differentiableOn_const _

theorem differentiableOn_matrix_det [DecidableEq n] {A : ℂ → Matrix n n ℂ} (hA : ∀ i j, DifferentiableOn ℂ (fun u => A u i j) s) :
    DifferentiableOn ℂ (fun u => (A u).det) s := by
  simp only [Matrix.det_apply']
  exact DifferentiableOn.fun_sum fun σ _ =>
    (differentiableOn_const _).mul (DifferentiableOn.fun_finsetProd fun i _ => hA (σ i) i)

theorem differentiableOn_adjugate_entry [DecidableEq n] {A : ℂ → Matrix n n ℂ} (hA : ∀ i j, DifferentiableOn ℂ (fun u => A u i j) s) :
    ∀ i j, DifferentiableOn ℂ (fun u => (A u).adjugate i j) s := by
  intro i j
  simp only [Matrix.adjugate_apply]
  refine differentiableOn_matrix_det fun k l => ?_
  by_cases h : k = j
  · subst h; simp only [Matrix.updateRow_self]; exact differentiableOn_const _
  · simp only [Matrix.updateRow_ne h]; exact hA k l

theorem differentiableOn_matrix_inv_entry [DecidableEq n] {A : ℂ → Matrix n n ℂ} (hA : ∀ i j, DifferentiableOn ℂ (fun u => A u i j) s)
    (hdet : ∀ u ∈ s, (A u).det ≠ 0) : ∀ i j, DifferentiableOn ℂ (fun u => (A u)⁻¹ i j) s := by
  intro i j
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact ((differentiableOn_matrix_det hA).inv hdet).mul (differentiableOn_adjugate_entry hA i j)

end Hol

theorem differentiableOn_pairing_mulVec {s : Set ℂ} {W : ℂ → Matrix BlockIndex₅ BlockIndex₅ ℂ} (hW : ∀ i j, DifferentiableOn ℂ (fun u => W u i j) s)
    (x : BlockIndex₅ → ℂ) : DifferentiableOn ℂ (fun u => prS x (W u *ᵥ x)) s := by
  simp only [prS, Matrix.mulVec_mulVec]
  simp only [dotProduct, Matrix.mulVec]
  exact DifferentiableOn.fun_sum fun k _ => (differentiableOn_const _).mul
    (DifferentiableOn.fun_sum fun l _ => (differentiableOn_matrix_mul_entry (constD (Sfm ℂ)) hW k l).mul (differentiableOn_const _))

end MonodromyPairingSign
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MonodromyPairingSign
open MonodromySchwarzBound

theorem splitPairing_sub_left (y y' z : BlockIndex₅ → ℂ) : prS (y - y') z = prS y z - prS y' z := by
  simp [prS, star_sub, sub_dotProduct]

theorem splitPairing_sub_right (y z z' : BlockIndex₅ → ℂ) : prS y (z - z') = prS y z - prS y z' := by
  simp [prS, mulVec_sub, dotProduct_sub]

def frameProjectionAlong (Lm Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) : Matrix BlockIndex₅ BlockIndex₅ ℂ :=
  Z * (Lmᴴ * Sfm ℂ * Z)⁻¹ * (Lmᴴ * Sfm ℂ)

theorem conjTranspose_frame_splitForm (Lm Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) : (Lmᴴ * Sfm ℂ * Z)ᴴ = Zᴴ * Sfm ℂ * Lm := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hermitian_conjTranspose_splitForm, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem det_ne {Lm Dm Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} (hiso : Lmᴴ * Sfm ℂ * Lm = 0)
    (hdual : Dmᴴ * Sfm ℂ * Lm = 1) (hZ : (-(Zᴴ * Sfm ℂ * Z)).PosDef) : (Lmᴴ * Sfm ℂ * Z).det ≠ 0 := by
  intro hd
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  have h1 : (Zᴴ * Sfm ℂ) *ᵥ (Lm *ᵥ star v) = 0 := by
    rw [Matrix.mulVec_mulVec, ← conjTranspose_frame_splitForm, ← Matrix.star_vecMul, hv, star_zero]
  have h2 : star (Lm *ᵥ star v) ⬝ᵥ (Sfm ℂ *ᵥ (Lm *ᵥ star v)) = 0 := by
    have := splitPairing_mulVec_left Lm (star v) (Lm *ᵥ star v)
    rw [prS] at this
    rw [this, Matrix.mulVec_mulVec, hiso, Matrix.zero_mulVec, dotProduct_zero]
  have hw0 : Lm *ᵥ star v = 0 := by
    by_contra hne
    have := orth_pos Z hZ _ h1 hne
    rw [h2] at this
    simp at this
  apply hv0
  have : (Dmᴴ * Sfm ℂ * Lm) *ᵥ star v = 0 := by rw [← Matrix.mulVec_mulVec, hw0, Matrix.mulVec_zero]
  rw [hdual, Matrix.one_mulVec] at this
  simpa using congrArg star this

theorem bound {Lm Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} (hiso : Lmᴴ * Sfm ℂ * Lm = 0)
    (hZ : (-(Zᴴ * Sfm ℂ * Z)).PosDef) (hdet : (Lmᴴ * Sfm ℂ * Z).det ≠ 0) (x : BlockIndex₅ → ℂ) :
    2 * (prS x (frameProjectionAlong Lm Z *ᵥ x)).re ≤ (prS x x).re := by
  set A := Lmᴴ * Sfm ℂ * Z with hA
  have hinv : Aᴴ * (A⁻¹)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.conjTranspose_one]
  set c := (A⁻¹)ᴴ *ᵥ ((Zᴴ * Sfm ℂ) *ᵥ x) with hc
  set w := Lm *ᵥ c with hw
  have h1 : (Zᴴ * Sfm ℂ) *ᵥ (x - w) = 0 := by
    rw [Matrix.mulVec_sub, hw, Matrix.mulVec_mulVec, ← conjTranspose_frame_splitForm, ← hA, hc, Matrix.mulVec_mulVec, hinv,
      Matrix.one_mulVec, sub_self]
  have hww : prS w w = 0 := by
    rw [hw, splitPairing_mulVec_left, Matrix.mulVec_mulVec, hiso, Matrix.zero_mulVec, dotProduct_zero]
  have hwx : prS w x = prS x (frameProjectionAlong Lm Z *ᵥ x) := by
    rw [hw, splitPairing_mulVec_left, hc, frameProjectionAlong, ← hA]
    simp only [prS, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, hermitian_conjTranspose_splitForm,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]
  have hpos : 0 ≤ (prS (x - w) (x - w)).re := by
    by_cases h0 : x - w = 0
    · rw [h0, splitPairing_zero_left]; simp
    · exact (orth_pos Z hZ _ h1 h0).le
  rw [splitPairing_sub_left, splitPairing_sub_right, splitPairing_sub_right, hww, hwx, splitPairing_swap w x, hwx] at hpos
  simp only [Complex.sub_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hpos
  linarith

theorem prj_mon {Lm Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} {E : Matrix BlockIndex₅ BlockIndex₅ ℂ} (hKE : Lmᴴ * Sfm ℂ * E = 0)
    (h : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (hh : h.det ≠ 0) :
    frameProjectionAlong Lm ((1 + E) * Z * h) = (1 + E) * frameProjectionAlong Lm Z := by
  have hK : Lmᴴ * Sfm ℂ * (1 + E) = Lmᴴ * Sfm ℂ := by rw [Matrix.mul_add, Matrix.mul_one, hKE, add_zero]
  have hK2 : Lmᴴ * Sfm ℂ * ((1 + E) * Z * h) = Lmᴴ * Sfm ℂ * Z * h := by
    simp only [← Matrix.mul_assoc]; rw [hK]
  have hh' : h * h⁻¹ = 1 := Matrix.mul_nonsing_inv h (isUnit_iff_ne_zero.mpr hh)
  rw [frameProjectionAlong, frameProjectionAlong, hK2, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc h h⁻¹, hh', Matrix.one_mul]

theorem val_step {Lm Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} {E : Matrix BlockIndex₅ BlockIndex₅ ℂ} {B : Matrix (Fin IwahoriModel.Rank.r) BlockIndex₅ ℂ}
    (h3 : Eᴴ * Sfm ℂ = -(Sfm ℂ * E)) (hEB : E = Lm * B) (hdet : (Lmᴴ * Sfm ℂ * Z).det ≠ 0) (x : BlockIndex₅ → ℂ) :
    prS x (((1 + E) * frameProjectionAlong Lm Z) *ᵥ x) = prS x (frameProjectionAlong Lm Z *ᵥ x) - star (prS x (E *ᵥ x)) := by
  rw [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, splitPairing_add_right]
  have e1 : prS x (E *ᵥ (frameProjectionAlong Lm Z *ᵥ x)) = -prS (E *ᵥ x) (frameProjectionAlong Lm Z *ᵥ x) := by rw [prS_E h3]; ring
  have e2 : prS (E *ᵥ x) (frameProjectionAlong Lm Z *ᵥ x) = prS (E *ᵥ x) x := by
    rw [hEB, ← Matrix.mulVec_mulVec, splitPairing_mulVec_left, splitPairing_mulVec_left, Matrix.mulVec_mulVec, frameProjectionAlong]
    congr 2
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
  rw [e1, e2, splitPairing_swap x (E *ᵥ x)]
  ring

end MonodromyPairingSign
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MonodromyPairingSign
open MonodromySchwarzBound LocalisedAdaptedBasis
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def matrixOfColumns₂ (a : Fin IwahoriModel.Rank.r → BlockIndex₅ → F) : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F := Matrix.of fun k i => a i k

theorem gram_matrixOfColumns (a b : Fin IwahoriModel.Rank.r → BlockIndex₅ → F) :
    ((matrixOfColumns₂ a).map (cmConjugation F))ᵀ * Sfm F * matrixOfColumns₂ b = Matrix.of fun i j => hermitianProduct (a i) (b j) := by
  ext i j
  rw [Matrix.mul_assoc]
  simp [matrixOfColumns₂, Matrix.mul_apply, hermitianProduct, dotProduct, Matrix.mulVec]

theorem conjTranspose_map_embedding₂ (X : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (w : InfinitePlace F) :
    (X.map w.embedding)ᴴ = ((X.map (cmConjugation F))ᵀ).map w.embedding := by
  ext i j
  simp [Matrix.conjTranspose_apply, cmConjugation, IsCMField.complexEmbedding_complexConj]

theorem gram_map (a b : Fin IwahoriModel.Rank.r → BlockIndex₅ → F) (w : InfinitePlace F) :
    ((matrixOfColumns₂ a).map w.embedding)ᴴ * Sfm ℂ * (matrixOfColumns₂ b).map w.embedding =
      (Matrix.of fun i j => hermitianProduct (a i) (b j)).map w.embedding := by
  rw [conjTranspose_map_embedding₂, ← splitForm_map_embedding w, ← Matrix.map_mul, ← Matrix.map_mul, gram_matrixOfColumns]

theorem iso_nil {T : Matrix BlockIndex₅ BlockIndex₅ F} (hU : IsUniM T) (hnil : (T - 1) * (T - 1) = 0) :
    ((T - 1).map (cmConjugation F))ᵀ * Sfm F * (T - 1) = 0 := by
  set N := T - 1 with hN
  have hT : T = 1 + N := by rw [hN]; abel
  have hU' := hU
  unfold IsUniM at hU'
  rw [hT, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_add,
    Matrix.transpose_one] at hU'
  set Nc := (N.map (cmConjugation F))ᵀ
  have h1 : Nc * Sfm F + Sfm F * N + Nc * Sfm F * N = 0 := by
    have e : Nc * Sfm F + Sfm F * N + Nc * Sfm F * N = (1 + Nc) * Sfm F * (1 + N) - Sfm F := by noncomm_ring
    rw [e, hU', sub_self]
  have e : Nc * Sfm F * N =
      (Nc * Sfm F + Sfm F * N + Nc * Sfm F * N) * N - Sfm F * (N * N) - Nc * Sfm F * (N * N) := by
    noncomm_ring
  rw [e, h1, hnil]
  simp

theorem exists_isotropic_factorisation_sub_one {T : Matrix BlockIndex₅ BlockIndex₅ F} (hU : IsUniM T) (hnil : (T - 1) * (T - 1) = 0) (w : InfinitePlace F) :
    ∃ (Lm Dm : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (B : Matrix (Fin IwahoriModel.Rank.r) BlockIndex₅ ℂ),
      Lmᴴ * Sfm ℂ * Lm = 0 ∧ Lmᴴ * Sfm ℂ * Dm = 1 ∧ (T - 1).map w.embedding = Lm * B := by
  have hiN := iso_nil hU hnil
  set N := T - 1 with hN
  let W : Submodule F (BlockIndex₅ → F) := LinearMap.range N.mulVecLin
  have hW : ∀ v ∈ W, ∀ v' ∈ W, hermitianProduct v v' = 0 := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    simp only [Matrix.mulVecLin_apply]
    rw [hermitianProduct_mulVec, hiN, Matrix.zero_mulVec, dotProduct_zero]
  obtain ⟨M, hWM, hM, hr⟩ := UnitaryDualFamily.exists_lagrangian_ge W hW
  have hpos := IwahoriModel.Rank.pos
  obtain ⟨wv, hi, hw, hs⟩ := UnitaryDualFamily.exists_family ⟨IwahoriModel.Rank.r - 1, by omega⟩ M (by rw [hr]; simp; omega) hM
  have hset : {v | ∃ i, i ≤ (⟨IwahoriModel.Rank.r - 1, by omega⟩ : Fin IwahoriModel.Rank.r) ∧ v = wv i} = Set.range wv := by
    ext v
    constructor
    · rintro ⟨i, -, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, by rw [Fin.le_def]; have := i.isLt; simp only; omega, rfl⟩
  rw [hset] at hs
  choose z hz using fun j => UnitaryDualFamily.exists_dual wv hi (Pi.single j 1)
  have hcol : ∀ k, ∃ β : Fin IwahoriModel.Rank.r → F, ∑ i, β i • wv i = N *ᵥ Pi.single k 1 := by
    intro k
    have : N *ᵥ Pi.single k 1 ∈ M := hWM ⟨Pi.single k 1, rfl⟩
    rw [← hs] at this
    exact (Submodule.mem_span_range_iff_exists_fun F).mp this
  choose β hβ using hcol
  have hNB : N = matrixOfColumns₂ wv * Matrix.of fun i k => β k i := by
    ext j k
    have h1 := congrFun (hβ k) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    simp only [matrixOfColumns₂, Matrix.mul_apply, Matrix.of_apply]
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨(matrixOfColumns₂ wv).map w.embedding, (matrixOfColumns₂ z).map w.embedding, (Matrix.of fun i k => β k i).map w.embedding,
    ?_, ?_, ?_⟩
  · rw [gram_map]
    ext i j
    simp [hw i j]
  · rw [gram_map]
    ext i j
    simp [hz, Pi.single_apply, Matrix.one_apply]
  · rw [← Matrix.map_mul, ← hNB]

end MonodromyPairingSign
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MonodromyPairingSign
open MonodromySchwarzBound

theorem re_zero {E : Matrix BlockIndex₅ BlockIndex₅ ℂ} (h3 : Eᴴ * Sfm ℂ = -(Sfm ℂ * E)) (x : BlockIndex₅ → ℂ) :
    (prS x (E *ᵥ x)).re = 0 := by
  have e1 := splitPairing_swap x (E *ᵥ x)
  have e2 := prS_E h3 x x
  have := congrArg Complex.re (e1.symm.trans e2)
  simp at this
  linarith

theorem sign_abs (Z : ℂ → Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (c : ℝ) {E : Matrix BlockIndex₅ BlockIndex₅ ℂ}
    {Lm Dm : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} {B : Matrix (Fin IwahoriModel.Rank.r) BlockIndex₅ ℂ}
    (h3 : Eᴴ * Sfm ℂ = -(Sfm ℂ * E)) (hiso : Lmᴴ * Sfm ℂ * Lm = 0) (hdual : Lmᴴ * Sfm ℂ * Dm = 1)
    (hEB : E = Lm * B) (hZd : ∀ i j, DifferentiableOn ℂ (fun u => Z u i j) {u | c < u.im})
    (hneg : ∀ u : ℂ, c < u.im → (-((Z u)ᴴ * Sfm ℂ * Z u)).PosDef)
    (hmon : ∀ u : ℂ, c < u.im → ∃ h : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ, h.det ≠ 0 ∧ Z (u + 1) = (1 + E) * Z u * h)
    (x : BlockIndex₅ → ℂ) : 0 ≤ (prS x (E *ᵥ x)).im := by
  by_contra hlt
  push Not at hlt
  have hre := re_zero h3 x
  set σ := prS x (E *ᵥ x) with hσ
  have hdual' : Dmᴴ * Sfm ℂ * Lm = 1 := by rw [← conjTranspose_frame_splitForm, hdual, Matrix.conjTranspose_one]
  have hdet : ∀ u, c < u.im → (Lmᴴ * Sfm ℂ * Z u).det ≠ 0 := fun u hu => det_ne hiso hdual' (hneg u hu)
  have hKE : Lmᴴ * Sfm ℂ * E = 0 := by rw [hEB, ← Matrix.mul_assoc, hiso, Matrix.zero_mul]
  set g : ℂ → ℂ := fun u => prS x (frameProjectionAlong Lm (Z u) *ᵥ x) with hg
  have hstep : ∀ u, c < u.im → g (u + 1) = g u - star σ := by
    intro u hu
    obtain ⟨h, hh, hz⟩ := hmon u hu
    simp only [hg]
    rw [hz, prj_mon hKE h hh, val_step h3 hEB (hdet u hu)]
  have hgd : DifferentiableOn ℂ g {u | c < u.im} := by
    apply differentiableOn_pairing_mulVec
    intro i j
    exact differentiableOn_matrix_mul_entry (differentiableOn_matrix_mul_entry hZd (differentiableOn_matrix_inv_entry (differentiableOn_matrix_mul_entry (constD _) hZd) fun u hu => hdet u hu)) (constD _) i j
  have hb : ∀ u, c < u.im → 2 * (g u).re ≤ (prS x x).re := fun u hu => bound hiso (hneg u hu) (hdet u hu) x
  set τ := σ.im with hτd
  have hk : 0 < -τ := by linarith
  have hs : star σ = -(Complex.I * τ) := by
    apply Complex.ext <;> simp [hre, hτd]
  refine no_bound (fun u => Complex.I * (g u - Complex.I * τ * u) / ((-τ : ℝ) : ℂ)) c
    ((prS x x).re / (2 * -τ)) ?_ ?_ ?_
  · exact ((differentiableOn_const _).mul (hgd.sub ((differentiableOn_const _).mul differentiableOn_id))).div_const _
  · intro u hu
    rw [hstep u hu, hs]
    ring
  · intro u hu
    have him : (Complex.I * (g u - Complex.I * τ * u) / ((-τ : ℝ) : ℂ)).im + u.im = (g u).re / (-τ) := by
      rw [Complex.div_ofReal_im]
      simp [Complex.mul_re, Complex.mul_im]
      have h0 : τ ≠ 0 := ne_of_lt hlt
      field_simp
      ring
    rw [him, div_le_div_iff₀ hk (by positivity)]
    nlinarith [hb u hu]

end MonodromyPairingSign

open MonodromyPairingSign MonodromySchwarzBound in
theorem monodromy_sign_posSemidef (F : Type) [Field F] [NumberField F] [IsCMField F] : MonodromySignPosSemidef F := by
  intro Zf c T hU harc _ hnil w
  obtain ⟨Lm, Dm, B, hiso, hdual, hEB⟩ := exists_isotropic_factorisation_sub_one hU hnil w
  set E := (T - 1).map w.embedding with hE
  have hT' : T.map w.embedding = 1 + E := by
    ext i j; by_cases h : i = j <;> simp [hE, h]
  have hU' := uni_map hU w
  rw [hT'] at hU'
  have hsq : E * E = 0 := by rw [hE, ← Matrix.map_mul, hnil]; simp
  have h3 := e_skew E hU' hsq
  have hsign := sign_abs (fun u => Zf u w) c h3 hiso hdual hEB (fun i j => DiscMajorantBound.differentiableOn_frame_entry harc.hol w i j)
    (fun u hu => harc.neg u hu w) (fun u hu => by
      obtain ⟨h, hd, hz⟩ := harc.mon u hu
      refine ⟨h w, Finset.prod_ne_zero_iff.mp hd w (Finset.mem_univ w), ?_⟩
      have := congrFun hz w
      simp only [changeFrame₂, actF] at this
      rw [this, hT'])
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · show ((-Complex.I) • (Sfm ℂ * E))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hermitian_conjTranspose_splitForm, h3]
    simp [smul_neg, neg_smul]
  · have e : star x ⬝ᵥ (((-Complex.I) • (Sfm ℂ * E)) *ᵥ x) = -Complex.I * prS x (E *ᵥ x) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, prS, Matrix.mulVec_mulVec]
    have h1 := hsign x
    have h2 := re_zero h3 x
    rw [e, Complex.le_def]
    simp [h2, h1]

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantArcScaling
open FrameStability MajorantFreeAction
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem majorantNormSq_smul (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (c : ℂ) (x : BlockIndex₅ → ℂ) : majorantNormSq z (c • x) = ‖c‖ ^ 2 * majorantNormSq z x := by
  unfold majorantNormSq
  rw [mulVec_smul, star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.star_def,
    Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

theorem nrm_scale (d : F) (hd : d ≠ 0) : ∃ D : ℝ, 0 < D ∧ ∀ (Z : InfiniteFrame F) (v : BlockIndex₅ → F), nrmF Z (d • v) = D * nrmF Z v := by
  refine ⟨∏ w : InfinitePlace F, ‖w.embedding d‖ ^ 2, Finset.prod_pos fun w _ => ?_, fun Z v => ?_⟩
  · have : w.embedding d ≠ 0 := by simpa using hd
    have := norm_pos_iff.mpr this
    positivity
  · unfold nrmF
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    have : (fun i => w.embedding ((d • v) i)) = w.embedding d • fun i => w.embedding (v i) := by
      funext i; simp
    rw [this, majorantNormSq_smul]

theorem lat_into {Λ Λ₁ : Submodule (𝓞 F) (BlockIndex₅ → F)} (hs : Submodule.span F (Λ : Set (BlockIndex₅ → F)) = ⊤) (hf : Λ₁.FG) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ ∀ v ∈ Λ₁, d • v ∈ Λ := by
  classical
  obtain ⟨S, rfl⟩ := hf
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun v hv => by simp at hv; simp [hv]⟩
  | insert a S ha ih =>
    obtain ⟨d, hd, hS⟩ := ih
    obtain ⟨d', hd', hda⟩ := den_span hs a
    refine ⟨d * d', mul_ne_zero hd hd', fun v hv => ?_⟩
    rw [Finset.coe_insert, Submodule.mem_span_insert] at hv
    obtain ⟨c, z, hz, rfl⟩ := hv
    rw [smul_add]
    refine Λ.add_mem ?_ ?_
    · have : (d * d') • c • a = (d * c) • d' • a := by
        simp only [smul_smul]; congr 1; ring
      rw [this]
      exact Λ.smul_mem _ hda
    · have : (d * d') • z = d' • d • z := by
        simp only [smul_smul]; congr 1; ring
      rw [this]
      exact Λ.smul_mem _ (hS z hz)

theorem nrm_nonneg {Z : InfiniteFrame F} (hZ : IsNeg Z) (v : BlockIndex₅ → F) : 0 ≤ nrmF Z v :=
  Finset.prod_nonneg fun w _ => MajorantFreeAction.majorantNormSq_nonneg_of_negative_frame _ (hZ w) _

theorem fam_growth {Λ₁ : Submodule (𝓞 F) (BlockIndex₅ → F)} {k M : ℕ} {s : Fin M → InfiniteFrame F → ℂ} (h : ∀ i, HasLatticeModerateGrowth Λ₁ k (s i)) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ Z, IsNeg Z → ∀ H : ℝ, 1 ≤ H → (∀ v ∈ Λ₁, v ≠ 0 → 1 ≤ H * nrmF Z v) →
      ∀ i, ‖s i Z‖ ^ 2 * petF Z ^ k ≤ C * H ^ c := by
  choose C c hb using h
  refine ⟨∑ i, max (C i) 0, ∑ i, max (c i) 0, Finset.sum_nonneg fun i _ => le_max_right _ _,
    Finset.sum_nonneg fun i _ => le_max_right _ _, fun Z hZ H hH hv i => (hb i Z hZ H hH hv).trans ?_⟩
  have h1 : C i ≤ ∑ i, max (C i) 0 := (le_max_left _ _).trans
    (Finset.single_le_sum (f := fun i => max (C i) 0) (fun j _ => le_max_right _ _) (Finset.mem_univ i))
  have h2 : c i ≤ ∑ i, max (c i) 0 := (le_max_left _ _).trans
    (Finset.single_le_sum (f := fun i => max (c i) 0) (fun j _ => le_max_right _ _) (Finset.mem_univ i))
  have h3 : H ^ c i ≤ H ^ ∑ i, max (c i) 0 := Real.rpow_le_rpow_of_exponent_le hH h2
  have h4 : 0 < H ^ c i := Real.rpow_pos_of_pos (by linarith) _
  have h5 : 0 ≤ ∑ i, max (C i) 0 := Finset.sum_nonneg fun i _ => le_max_right _ _
  calc C i * H ^ c i ≤ (∑ i, max (C i) 0) * H ^ c i := mul_le_mul_of_nonneg_right h1 h4.le
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 h5

theorem hasLatticeModerateGrowth_of_bound {Γ : Subgroup (GL BlockIndex₅ F)} {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} (hsp : Submodule.span F (Λ : Set (BlockIndex₅ → F)) = ⊤)
    {k e M : ℕ} {s : Fin M → InfiniteFrame F → ℂ} (hs : NonvanishingFormFamily Γ k s) {f : InfiniteFrame F → ℂ}
    (hb : ∃ C : ℝ, ∀ Z, IsNeg Z → ‖f Z‖ ≤ C * formFamilySup s Z ^ e) : HasLatticeModerateGrowth Λ (k * e) f := by
  obtain ⟨Λ₁, hfg, -, hmod⟩ := hs.mod
  obtain ⟨Cf, hCf⟩ := hb
  obtain ⟨C, c, hC, hc, hG⟩ := fam_growth hmod
  obtain ⟨d, hd, hdΛ⟩ := lat_into hsp hfg
  have hdF : (d : F) ≠ 0 := by simpa using hd
  obtain ⟨D, hD, hDn⟩ := nrm_scale (d : F) hdF
  set D' := max D 1 with hD'
  have hD1 : 1 ≤ D' := le_max_right _ _
  refine ⟨Cf ^ 2 * (C * D' ^ c) ^ e, c * e, fun Z hZ H hH hv => ?_⟩
  have hH0 : 0 < H := by linarith
  have hv1 : ∀ v ∈ Λ₁, v ≠ 0 → 1 ≤ (H * D') * nrmF Z v := by
    intro v hv' h0
    have h1 : d • v ≠ 0 := by
      intro h2
      have : (d : F) • v = 0 := h2
      rcases smul_eq_zero.mp this with h3 | h3
      · exact hdF h3
      · exact h0 h3
    have h2 := hv _ (hdΛ v hv') h1
    have h3 : nrmF Z (d • v) = D * nrmF Z v := hDn Z v
    rw [h3] at h2
    have h4 := nrm_nonneg hZ v
    have h5 : H * (D * nrmF Z v) ≤ H * D' * nrmF Z v := by
      have : D * nrmF Z v ≤ D' * nrmF Z v := mul_le_mul_of_nonneg_right (le_max_left _ _) h4
      calc _ ≤ H * (D' * nrmF Z v) := mul_le_mul_of_nonneg_left this hH0.le
        _ = _ := by ring
    linarith
  have hH1 : 1 ≤ H * D' := by nlinarith
  have hall := hG Z hZ (H * D') hH1 hv1
  obtain ⟨i₀⟩ : Nonempty (Fin M) := by
    obtain ⟨i, -⟩ := hs.int Z hZ
    exact ⟨i⟩
  have : Nonempty (Fin M) := ⟨i₀⟩
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun i => ‖s i Z‖)
  have hsup : formFamilySup s Z = ‖s j Z‖ := hj.symm
  have hp := (ArcDecayEstimates.peterssonFactor_pos hZ).le
  have h1 : ‖f Z‖ ^ 2 ≤ Cf ^ 2 * ‖s j Z‖ ^ (2 * e) := by
    have := pow_le_pow_left₀ (norm_nonneg _) (hCf Z hZ) 2
    rw [hsup] at this
    calc _ ≤ (Cf * ‖s j Z‖ ^ e) ^ 2 := this
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm e 2]
  have h2 : (‖s j Z‖ ^ 2 * petF Z ^ k) ^ e ≤ (C * (H * D') ^ c) ^ e :=
    pow_le_pow_left₀ (by positivity) (hall j) e
  have e1 : (H * D') ^ c = H ^ c * D' ^ c := Real.mul_rpow hH0.le (by linarith)
  have e2 : H ^ (c * (e : ℝ)) = (H ^ c) ^ e := by rw [Real.rpow_mul hH0.le, Real.rpow_natCast]
  calc ‖f Z‖ ^ 2 * petF Z ^ (k * e) ≤ Cf ^ 2 * ‖s j Z‖ ^ (2 * e) * petF Z ^ (k * e) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = Cf ^ 2 * (‖s j Z‖ ^ 2 * petF Z ^ k) ^ e := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
    _ ≤ Cf ^ 2 * (C * (H * D') ^ c) ^ e := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [e1, e2, mul_pow C, mul_pow (H ^ c), mul_pow C]; ring

end MajorantArcScaling
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantArcScaling
open FrameStability MajorantFreeAction
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem peterssonFactor_act_unitary {g : GL BlockIndex₅ F} (hg : IsUni g) (Z : InfiniteFrame F) : petF (actF g.val Z) = petF Z := by
  unfold petF
  refine Finset.prod_congr rfl fun w _ => ?_
  simp only [actF]
  rw [form_act _ (FrameStability.uni_place hg w)]

theorem act_mul (A B : Matrix BlockIndex₅ BlockIndex₅ F) (Z : InfiniteFrame F) : actF (A * B) Z = actF A (actF B Z) := by
  funext w
  simp only [actF]
  rw [Matrix.map_mul, Matrix.mul_assoc]

theorem act_chg (A : Matrix BlockIndex₅ BlockIndex₅ F) (Z : InfiniteFrame F) (h : PlacewiseMatrix F) : actF A (changeFrame₂ Z h) = changeFrame₂ (actF A Z) h := by
  funext w
  simp only [actF, changeFrame₂]
  rw [Matrix.mul_assoc]

theorem act_diff (g : Matrix BlockIndex₅ BlockIndex₅ F) {Zf : ℂ → InfiniteFrame F} {s : Set ℂ} (h : DifferentiableOn ℂ Zf s) :
    DifferentiableOn ℂ (fun u => actF g (Zf u)) s := by
  let _ : NormedAddCommGroup (Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) := Matrix.normedSpace
  let L : InfiniteFrame F →ₗ[ℂ] InfiniteFrame F :=
    { toFun := actF g
      map_add' := fun a b => by funext w; simp [actF, Matrix.mul_add]
      map_smul' := fun c a => by funext w; simp [actF] }
  exact (LinearMap.toContinuousLinearMap L).differentiable.comp_differentiableOn h

theorem aff_comp {Zf : ℂ → InfiniteFrame F} {t s : Set ℂ} (hZ : DifferentiableOn ℂ Zf t) (a b : ℂ) (hm : ∀ u ∈ s, a * u + b ∈ t) :
    DifferentiableOn ℂ (fun u => Zf (a * u + b)) s := by
  let _ : NormedAddCommGroup (Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) := Matrix.normedSpace
  have hL : Differentiable ℂ fun u : ℂ => a * u + b := by fun_prop
  intro u hu
  exact DifferentiableWithinAt.comp (t := t) u (hZ _ (hm u hu)) (hL u).differentiableWithinAt hm

theorem scaled_arc {Z : ℂ → InfiniteFrame F} {γ : GL BlockIndex₅ F} {p : ℝ} (hp : 0 < p) (hZ : DifferentiableOn ℂ Z {v | 0 < v.im})
    (hn : ∀ v : ℂ, 0 < v.im → IsNeg (Z v))
    (hm : ∀ v : ℂ, 0 < v.im → ∃ h, placeDetProduct h ≠ 0 ∧ Z (v + p) = changeFrame₂ (actF γ.val (Z v)) h) :
    IsArc (fun u => Z ((p : ℂ) * u)) 0 γ.val := by
  have him : ∀ u : ℂ, ((p : ℂ) * u).im = p * u.im := fun u => by simp
  refine ⟨?_, fun u hu => hn _ ?_, fun u hu => ?_⟩
  · refine (aff_comp hZ (p : ℂ) 0 fun u hu => ?_).congr fun u _ => by simp
    have hu' : 0 < u.im := hu
    show 0 < ((p : ℂ) * u + 0).im
    rw [add_zero, him]; positivity
  · rw [him]; positivity
  · obtain ⟨h, hh, e⟩ := hm ((p : ℂ) * u) (by rw [him]; positivity)
    refine ⟨h, hh, ?_⟩
    have e1 : (p : ℂ) * (u + 1) = (p : ℂ) * u + p := by ring
    show Z ((p : ℂ) * (u + 1)) = _
    rw [e1]; exact e

theorem moved_arc {Zf : ℂ → InfiniteFrame F} {γ δ₁ : GL BlockIndex₅ F} (ha : IsArc Zf 0 γ.val) (hδ : IsUni δ₁) (j : ℤ) :
    IsArc (fun u => actF δ₁.val (Zf (u + j))) 0 (δ₁ * γ * δ₁⁻¹).val := by
  have him : ∀ u : ℂ, (u + (j : ℂ)).im = u.im := fun u => by simp
  refine ⟨?_, fun u hu => act_neg hδ (ha.neg _ (by rw [him]; exact hu)), fun u hu => ?_⟩
  · refine act_diff _ ((aff_comp ha.hol 1 (j : ℂ) fun u hu => ?_).congr fun u _ => by simp)
    show 0 < (1 * u + (j : ℂ)).im
    simpa using hu
  · obtain ⟨h, hh, e⟩ := ha.mon (u + j) (by rw [him]; exact hu)
    refine ⟨h, hh, ?_⟩
    have e1 : u + 1 + (j : ℂ) = u + j + 1 := by ring
    have e2 : (δ₁ * γ * δ₁⁻¹).val * δ₁.val = δ₁.val * γ.val := by
      rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc, val_inv_mul, Matrix.mul_one]
    show actF δ₁.val (Zf (u + 1 + j)) = changeFrame₂ (actF (δ₁ * γ * δ₁⁻¹).val (actF δ₁.val (Zf (u + j)))) h
    rw [e1, e, act_chg, ← act_mul, ← act_mul, e2]

theorem sq_mul_pow_le_of_lower_bound {k e : ℕ} {R P S c₂ Q : ℝ} (hS : 0 ≤ S) (hc : 0 < c₂)
    (hlow : c₂ ≤ S ^ 2 * P ^ k) (hq : R ^ 2 * P ^ (k * e) ≤ Q) : R ^ 2 * c₂ ^ e ≤ Q * S ^ (2 * e) := by
  have h1 : c₂ ^ e ≤ (S ^ 2 * P ^ k) ^ e := pow_le_pow_left₀ hc.le hlow e
  calc R ^ 2 * c₂ ^ e ≤ R ^ 2 * (S ^ 2 * P ^ k) ^ e := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = R ^ 2 * P ^ (k * e) * S ^ (2 * e) := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hq (by positivity)

theorem decay_bound {a b C c' c₂ : ℝ} (hκ : 0 < a - 2 * b) (hc : 0 < c₂) (e : ℕ) :
    ∃ A Y : ℝ, 0 ≤ A ∧ 1 ≤ Y ∧ ∀ y : ℝ, Y ≤ y → ∀ R S : ℝ, 0 ≤ R → 0 ≤ S →
      R ^ 2 * c₂ ^ e ≤ C * y ^ c' * Real.exp (-a * y) * S ^ (2 * e) → R ≤ A * Real.exp (-b * y) * S ^ e := by
  have hT := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero c' (a - 2 * b) hκ
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.1 (hT.eventually_le_const one_pos)
  set A := Real.sqrt (max C 0 / c₂ ^ e) with hA
  have hc2 : 0 < c₂ ^ e := pow_pos hc e
  have hA2 : A ^ 2 = max C 0 / c₂ ^ e := Real.sq_sqrt (div_nonneg (le_max_right _ _) hc2.le)
  refine ⟨A, max Y₀ 1, Real.sqrt_nonneg _, le_max_right _ _, fun y hy R S hR hS h => ?_⟩
  have hy1 : 1 ≤ y := (le_max_right _ _).trans hy
  have hb := hY₀ y ((le_max_left _ _).trans hy)
  have hy0 : 0 < y := by linarith
  have hr : 0 ≤ y ^ c' := Real.rpow_nonneg hy0.le _
  have e1 : Real.exp (-a * y) = Real.exp (-(a - 2 * b) * y) * Real.exp (-b * y) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hE := Real.exp_pos (-b * y)
  have hE2 := Real.exp_pos (-(a - 2 * b) * y)
  have h1 : C * y ^ c' * Real.exp (-a * y) ≤ max C 0 * Real.exp (-b * y) ^ 2 := by
    rw [e1]
    have h2 : y ^ c' * Real.exp (-(a - 2 * b) * y) ≤ 1 := hb
    have h3 : C * (y ^ c' * Real.exp (-(a - 2 * b) * y)) ≤ max C 0 * 1 :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left h2 (le_max_right _ _))
    calc _ = (C * (y ^ c' * Real.exp (-(a - 2 * b) * y))) * Real.exp (-b * y) ^ 2 := by ring
      _ ≤ (max C 0 * 1) * Real.exp (-b * y) ^ 2 := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by ring
  have h4 : R ^ 2 * c₂ ^ e ≤ max C 0 * Real.exp (-b * y) ^ 2 * S ^ (2 * e) :=
    h.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
  have h5 : R ^ 2 ≤ (A * Real.exp (-b * y) * S ^ e) ^ 2 := by
    rw [mul_pow, mul_pow, hA2, ← pow_mul, mul_comm e 2]
    rw [show max C 0 / c₂ ^ e * Real.exp (-b * y) ^ 2 * S ^ (2 * e) =
      max C 0 * Real.exp (-b * y) ^ 2 * S ^ (2 * e) / c₂ ^ e by ring, le_div_iff₀ hc2]
    exact h4
  exact (pow_le_pow_iff_left₀ hR (by positivity) (by norm_num)).1 h5

end MajorantArcScaling
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantArcScaling
open FrameStability MajorantFreeAction
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem fin_comb {p B N : ℝ} (hp : 0 < p) {e : ℕ} (G Sp : ℂ → ℝ) (x : ℕ → ℂ) (hS : ∀ i, 0 < Sp (x i))
    (hx : ∀ i, |(x i).re| ≤ B) (hxi : Tendsto (fun i => (x i).im) atTop atTop)
    (hj : ∀ j : ℤ, ∃ A Y : ℝ, 0 ≤ A ∧ ∀ x' : ℂ, Y ≤ x'.im → |x'.re / p - j| ≤ 1 →
      G x' ≤ A * Real.exp (-N * x'.im) * Sp x' ^ e) :
    ∃ C : ℝ, ∀ i, G (x i) ≤ C * Real.exp (-N * (x i).im) * Sp (x i) ^ e := by
  choose A Y hA hY using hj
  set J : ℤ := ⌈B / p⌉ + 1 with hJ
  set S := Finset.Icc (-J) J with hSd
  set A₀ := ∑ j ∈ S, A j with hA₀
  set Y₀ := ∑ j ∈ S, |Y j| with hY₀
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (hxi.eventually_ge_atTop Y₀)
  set den : ℕ → ℝ := fun i => Real.exp (-N * (x i).im) * Sp (x i) ^ e with hden
  have hd : ∀ i, 0 < den i := fun i => mul_pos (Real.exp_pos _) (pow_pos (hS i) e)
  set C₁ := ∑ i ∈ Finset.range i₀, |G (x i)| / den i with hC₁
  have hC₁0 : 0 ≤ C₁ := Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (hd i).le
  have hA₀0 : 0 ≤ A₀ := Finset.sum_nonneg fun j _ => hA j
  refine ⟨A₀ + C₁, fun i => ?_⟩
  rw [mul_assoc]
  by_cases hi : i < i₀
  · have h1 : |G (x i)| / den i ≤ C₁ :=
      Finset.single_le_sum (f := fun i => |G (x i)| / den i) (fun a _ => div_nonneg (abs_nonneg _) (hd a).le)
        (Finset.mem_range.2 hi)
    have h2 : |G (x i)| ≤ C₁ * den i := (div_le_iff₀ (hd i)).1 h1
    calc G (x i) ≤ |G (x i)| := le_abs_self _
      _ ≤ C₁ * den i := h2
      _ ≤ (A₀ + C₁) * den i := mul_le_mul_of_nonneg_right (by linarith) (hd i).le
  · have hge := hi₀ i (not_lt.1 hi)
    set r := (x i).re / p with hr
    set j := round r with hjd
    have hr1 : |r - j| ≤ 1 / 2 := abs_sub_round r
    have hrB : |r| ≤ B / p := by
      rw [hr, abs_div, abs_of_pos hp]
      exact div_le_div_of_nonneg_right (hx i) hp.le
    have hc := Int.le_ceil (B / p)
    have hb := abs_le.1 hrB
    have hb1 := abs_le.1 hr1
    have hjS : j ∈ S := by
      rw [hSd, Finset.mem_Icc]
      constructor
      · have : ((-J : ℤ) : ℝ) ≤ (j : ℝ) := by
          rw [hJ]; push_cast; linarith
        exact_mod_cast this
      · have : (j : ℝ) ≤ ((J : ℤ) : ℝ) := by
          rw [hJ]; push_cast; linarith
        exact_mod_cast this
    have hYj : Y j ≤ Y₀ := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |Y j|) (fun _ _ => abs_nonneg _) hjS)
    have hAj : A j ≤ A₀ := Finset.single_le_sum (f := A) (fun a _ => hA a) hjS
    have := hY j (x i) (hYj.trans hge) (hr1.trans (by norm_num))
    rw [mul_assoc] at this
    calc G (x i) ≤ A j * den i := this
      _ ≤ (A₀ + C₁) * den i := mul_le_mul_of_nonneg_right (by linarith) (hd i).le

theorem small_rho (C₀ p : ℝ) (hp : 0 < p) (x : ℕ → ℂ) (hxi : Tendsto (fun i => (x i).im) atTop atTop) {d : ℕ} (hd : d ≠ 0) :
    Tendsto (fun i => ((C₀ / ((x i).im / p - 0)) ^ 2) ^ d) atTop (𝓝 0) := by
  have h1 : Tendsto (fun i => (x i).im / p - 0) atTop atTop := by
    simpa using hxi.atTop_div_const hp
  have h2 := h1.const_div_atTop C₀
  have h3 := (h2.pow 2).pow d
  simpa [hd] using h3

end MajorantArcScaling
open MajorantArcScaling FrameStability MajorantFreeAction

theorem arc_of_monodromy_of_boundaryValues_of_eisenstein (F : Type) [Field F] [NumberField F] [IsCMField F] (hU : TDecArcU F) (hMon : DiscMonodromyDichotomy F) (hSS : TStdShort F)
    (hBV : SeriesBoundaryValues F) (hEis : EisensteinModerateGrowth F) : TArc F := by
  intro hSieg
  obtain ⟨c₁, hc₁, hDU⟩ := hU
  obtain ⟨C₀, hC₀, hMo⟩ := hMon
  refine ⟨c₁ / 2, by positivity, ?_⟩
  intro Γ Γ' Λ n Λ' n' hA hA' hle g one T p N hg hT hp hN k e m M s f L hs hf hcusp hbd hinv hL hrad hw Z γ x ε B hZ hneg
    hγ hmon hx hxi hnl hε hlow
  set Zf : ℂ → InfiniteFrame F := fun u => Z ((p : ℂ) * u) with hZf
  have harc : IsArc Zf 0 γ.val := scaled_arc hp hZ hneg hmon
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hxp : ∀ i, Zf (x i / p) = Z (x i) := fun i => by
    simp only [hZf]; rw [mul_div_cancel₀ _ hpC]
  have him : ∀ y : ℂ, (y / p).im = y.im / p := fun y => by simp
  have hre : ∀ y : ℂ, (y / p).re = y.re / p := fun y => by simp
  have hT0 := hMo Γ Λ n hA Zf 0 ⟨γ, hγ⟩ harc
  have hxneg : ∀ i, IsNeg (Z (x i)) := fun i => hneg _ (hx i).1
  by_cases h1 : (⟨γ, hγ⟩ : Γ) = 1
  · exfalso
    obtain ⟨Z₀, hh, hZ₀, hdet, hlim⟩ := hT0.1 h1
    refine hnl Z₀ id (fun _ => 1) (fun i => hh (x i / p)) hZ₀ strictMono_id (fun _ => Γ.one_mem) (fun i => hdet _) ?_
    have ht : Tendsto (fun i => x i / (p : ℂ)) atTop (comap Complex.im atTop) := by
      rw [tendsto_comap_iff]
      have := hxi.atTop_div_const hp
      simpa [Function.comp_def, him] using this
    have := hlim.comp ht
    refine this.congr fun i => ?_
    simp only [Function.comp, id]
    rw [hxp]
    congr 1
    funext w
    simp [actF]
  obtain ⟨hIM, hb⟩ := hT0.2 h1
  have hM : IsUnitaryMonodromy (γ.val - 1) := isUnitaryMonodromy_of_unitary hIM (hA.uni γ hγ) (by simp)
  obtain ⟨wt⟩ := exists_place (F := F)
  set d := Fintype.card (InfinitePlace F) with hdd
  have hd0 : d ≠ 0 := Fintype.card_ne_zero
  have hop : ∀ᶠ i in atTop, ∀ v, nrmF (Z (x i)) ((γ.val - 1) *ᵥ v) ≤
      ((C₀ / ((x i).im / p - 0)) ^ 2) ^ d * nrmF (Z (x i)) v := by
    filter_upwards [hxi.eventually_ge_atTop p] with i hi v
    have hu : 0 + 1 ≤ (x i / p).im := by
      rw [him, zero_add, le_div_iff₀ hp]; linarith
    rw [nrm_eq, nrm_eq, ← hxp i]
    calc _ ≤ ∏ w : InfinitePlace F, ((C₀ / ((x i).im / p - 0)) ^ 2 * majorantNormSq (Zf (x i / p) w) (vectorAtPlace w v)) := by
          refine Finset.prod_le_prod₀ (fun w _ => MajorantFreeAction.majorantNormSq_nonneg_of_negative_frame _ (harc.neg _ (by linarith) w) _) fun w _ => ?_
          have := hb (x i / p) hu w (vectorAtPlace w v)
          rw [him] at this
          rw [vectorAtPlace_mulVec]
          exact this
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]; rfl
  obtain ⟨δ₁, hδ₁, hcu⟩ := cusp_found hSS hSieg hEis hBV hA hA' hle hs hL hw (fun i => Z (x i)) hxneg hnl hε hlow hγ hM _
    (small_rho C₀ p hp x hxi hd0) (fun i => by positivity) hop
  have hδu : IsUni δ₁ := hA'.uni _ hδ₁
  have hδΓ := hle hδ₁
  have hγ₁ : δ₁ * γ * δ₁⁻¹ ∈ Γ := Γ.mul_mem (Γ.mul_mem hδΓ hγ) (Γ.inv_mem hδΓ)
  have hne : (⟨δ₁ * γ * δ₁⁻¹, hγ₁⟩ : Γ) ≠ 1 := fun e0 => h1 (Subtype.ext (conj_eq_one_iff.1 (congrArg Subtype.val e0)))
  have hE : ∀ v, ((⟨δ₁ * γ * δ₁⁻¹, hγ₁⟩ : Γ).1.val - 1) *ᵥ v ∈ cuspSubspace g one := by
    intro v
    have e1 : (δ₁ * γ * δ₁⁻¹).val - 1 = δ₁.val * (γ.val - 1) * δ₁⁻¹.val := by
      rw [Units.val_mul, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, val_mul_inv]
    rw [← hrad]
    show ((δ₁ * γ * δ₁⁻¹).val - 1) *ᵥ v ∈ _
    rw [e1]
    exact hcu v
  have hMod := hasLatticeModerateGrowth_of_bound (Γ := Γ) hA.span hs hbd
  have hVan := vanishesAlongUnipotents_of_cusp decayA wittIsotropicSubspaceIsCusp_holds hA.uni hf hcusp
  obtain ⟨c₂, hc₂, hlowS⟩ := hs.low
  have hκ : 0 < c₁ * (T : ℝ) ^ 2 - 2 * (N * p) := by linarith
  have hj : ∀ j : ℤ, ∃ A Y : ℝ, 0 ≤ A ∧ ∀ x' : ℂ, Y ≤ x'.im → |x'.re / p - j| ≤ 1 →
      ‖f (actF (cuspLeviMatrix g one T) (Z x'))‖ ≤ A * Real.exp (-N * x'.im) * formFamilySup s (Z x') ^ e := by
    intro j
    obtain ⟨C, c', y₀, hbd'⟩ := hDU Γ Λ n hA (k * e) f hf hMod hVan _ 0 ⟨δ₁ * γ * δ₁⁻¹, hγ₁⟩ (moved_arc harc hδu j) hne
      g one T hg hT hE
    obtain ⟨A, Y, hA0, hY1, hAY⟩ := decay_bound (C := C) (c' := c') hκ hc₂ e
    refine ⟨A, p * max y₀ Y, hA0, fun x' hx1 hx2 => ?_⟩
    set u : ℂ := x' / p - j with hu
    have hUim : u.im = x'.im / p := by simp [hu]
    have hUre : u.re = x'.re / p - j := by simp [hu]
    have hy : max y₀ Y ≤ u.im := by
      rw [hUim, le_div_iff₀ hp]; linarith
    have hYu : Y ≤ u.im := (le_max_right _ _).trans hy
    have hxpos : 0 < x'.im := by
      have : 0 < u.im := by linarith
      rw [hUim] at this
      exact (div_pos_iff_of_pos_right hp).1 this
    have hnegX := hneg x' hxpos
    have huj : Zf (u + j) = Z x' := by
      simp only [hZf, hu, sub_add_cancel]; rw [mul_div_cancel₀ _ hpC]
    have hb' := hbd' u ((le_max_left _ _).trans hy) (by rw [hUre]; exact hx2)
    simp only [huj] at hb'
    rw [peterssonFactor_act_unitary hδu, hinv δ₁ hδ₁ (Z x') hnegX] at hb'
    obtain ⟨i, hi⟩ := hlowS (Z x') hnegX
    have hS0 : 0 ≤ formFamilySup s (Z x') := (norm_nonneg _).trans (norm_le_formFamilySup s _ i)
    have hlow2 : c₂ ≤ formFamilySup s (Z x') ^ 2 * petF (Z x') ^ k := hi.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_le_formFamilySup s _ i) 2)
        (pow_nonneg (ArcDecayEstimates.peterssonFactor_pos hnegX).le k))
    have h2 := sq_mul_pow_le_of_lower_bound hS0 hc₂ hlow2 hb'
    have e2 : -c₁ * (T : ℝ) ^ 2 * u.im = -(c₁ * (T : ℝ) ^ 2) * u.im := by ring
    rw [e2] at h2
    have h3 := hAY u.im hYu _ _ (norm_nonneg _) hS0 h2
    have e3 : -(N * p) * u.im = -N * x'.im := by rw [hUim]; field_simp
    rwa [e3] at h3
  have hSp : ∀ i, 0 < formFamilySup s (Z (x i)) := by
    intro i
    obtain ⟨a, ha⟩ := hlowS _ (hxneg i)
    have h0 : 0 < ‖s a (Z (x i))‖ := by
      by_contra h0
      have : ‖s a (Z (x i))‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
      rw [this] at ha
      simp at ha
      linarith
    exact h0.trans_le (norm_le_formFamilySup s _ a)
  exact fin_comb hp (fun x' => ‖f (actF (cuspLeviMatrix g one T) (Z x'))‖) (fun x' => formFamilySup s (Z x')) x hSp (fun i => (hx i).2) hxi hj

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace SeriesAnalysisAssembly
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem eisensteinModerateGrowth_of_growth (hPG : StabiliserUnitReal.PGrowth F) : EisensteinModerateGrowth F := eisensteinModerateGrowth_of_epstein epsteinOrbitSummability_holds hPG
theorem bvF (hBH : BoundaryValueHolomorphic F) : SeriesBoundaryValues F := seriesBoundaryValues_of_holomorphic termGramDeterminantBound_holds epsteinOrbitSummability_holds term_domination hBH
theorem nzF (hGK : SeriesNonvanishing.KlingenUniqueLargestTerm F) : TNz F := series_nonvanishing_of_klingen termGramDeterminantBound_holds epsteinOrbitSummability_holds term_domination seriesTermInvariance_holds bvTerm hGK
theorem interior_nonvanishing_of_geometry (hGI : SeriesNonvanishing.InteriorGeometry F) : InteriorNonvanishingSeparation F := interior_nonvanishing_of_estimates termGramDeterminantBound_holds epsteinOrbitSummability_holds hGI
theorem discMonodromyDichotomy_of_schwarz (hO : MonodromySchwarzBound.SchwarzOffDiagonal F) (hD : TDiscS F) (hS : MonodromySchwarzBound.MonodromySignPosSemidef F) : DiscMonodromyDichotomy F :=
  disc_monodromy_of_schwarzOffDiagonal F hO (squareZeroLogMonodromy_of_sharp_disc hD) hS (trivial_monodromy_limit_frame F)
end SeriesAnalysisAssembly
open SeriesAnalysisAssembly
structure Leaves (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop where
  gi : SeriesNonvanishing.InteriorGeometry F
theorem series_analysis_of_hypotheses (h : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], Leaves F) :
    EisensteinSeriesBoundaryValues ∧ ExistsAdaptedSeries ∧ CuspFormArcDecay ∧ SeriesFamilyNoCommonZero := by
  refine ⟨eisensteinSeriesBoundaryValues_of_forall (fun F _ _ _ => eisensteinModerateGrowth_of_growth stabiliserUnit_growth) (fun F _ _ _ => bvF klingen_boundaryValue_holomorphic),
    existsAdaptedSeries_of_forall (fun F _ _ _ => nzF (SeriesNonvanishing.klingenUniqueLargestTerm_holds F)), cuspFormArcDecay_of_forall (fun F _ _ _ hS => ?_), seriesFamilyNoCommonZero_of_forall (fun F _ _ _ => ?_)⟩
  · have hM := discMonodromyDichotomy_of_schwarz (schwarzOffDiagonal_holds F) (majorant_disc_sharp_bound F) (monodromy_sign_posSemidef F)
    exact arc_of_monodromy_of_boundaryValues_of_eisenstein F (uniformArcDecay_of_bound_growth (majorant_polynomial_growth_along_disc F) hM wittIsotropicSubspaceIsCusp_holds (htInfA F) hS (exists_stripBound_of_monodromy hM) (growth_of_monodromy hM)) hM (stdShortA F)
      (bvF klingen_boundaryValue_holomorphic) (eisensteinModerateGrowth_of_growth stabiliserUnit_growth) hS
  · exact exists_family_products_of_series F (eisensteinModerateGrowth_of_growth stabiliserUnit_growth) (bvF klingen_boundaryValue_holomorphic) (nzF (SeriesNonvanishing.klingenUniqueLargestTerm_holds F)) (interior_nonvanishing_of_geometry (h F).gi) (stdA F (htInfA F) wittIsotropicSubspaceIsCusp_holds) wittIsotropicSubspaceIsCusp_holds
      (free_and_properly_discontinuous F)
end UnitaryCusps
end
section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
theorem eisensteinSeriesBoundaryValues_holds : EisensteinSeriesBoundaryValues := eisensteinSeriesBoundaryValues_of_forall (fun _ _ _ _ => SeriesAnalysisAssembly.eisensteinModerateGrowth_of_growth stabiliserUnit_growth) (fun _ _ _ _ => SeriesAnalysisAssembly.bvF klingen_boundaryValue_holomorphic)
end UnitaryCusps
end
section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
theorem monAll (F : Type) [Field F] [NumberField F] [NumberField.IsCMField F] : DiscMonodromyDichotomy F :=
  SeriesAnalysisAssembly.discMonodromyDichotomy_of_schwarz (schwarzOffDiagonal_holds F) (majorant_disc_sharp_bound F) (monodromy_sign_posSemidef F)
theorem cuspFormArcDecay_holds : CuspFormArcDecay := cuspFormArcDecay_of_forall fun F _ _ _ hS =>
  arc_of_monodromy_of_boundaryValues_of_eisenstein F (uniformArcDecay_of_bound_growth (majorant_polynomial_growth_along_disc F) (monAll F) wittIsotropicSubspaceIsCusp_holds (htInfA F) hS (exists_stripBound_of_monodromy (monAll F)) (growth_of_monodromy (monAll F))) (monAll F)
    (stdShortA F) (SeriesAnalysisAssembly.bvF klingen_boundaryValue_holomorphic) (SeriesAnalysisAssembly.eisensteinModerateGrowth_of_growth stabiliserUnit_growth) hS
end UnitaryCusps
end
section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
theorem existsAdaptedSeries_holds : ExistsAdaptedSeries := existsAdaptedSeries_of_forall fun F _ _ _ => SeriesAnalysisAssembly.nzF (SeriesNonvanishing.klingenUniqueLargestTerm_holds F)
end UnitaryCusps
end
section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
theorem nzIAll (F : Type) [Field F] [NumberField F] [NumberField.IsCMField F] : InteriorNonvanishingSeparation F :=
  SeriesAnalysisAssembly.interior_nonvanishing_of_geometry (InteriorPlaneRigidity.interiorGeometry_holds F)
theorem seriesFamilyNoCommonZero_holds : SeriesFamilyNoCommonZero := seriesFamilyNoCommonZero_of_forall fun F _ _ _ =>
  exists_family_products_of_series F (SeriesAnalysisAssembly.eisensteinModerateGrowth_of_growth stabiliserUnit_growth) (SeriesAnalysisAssembly.bvF klingen_boundaryValue_holomorphic) (SeriesAnalysisAssembly.nzF (SeriesNonvanishing.klingenUniqueLargestTerm_holds F)) (nzIAll F)
    (stdA F (htInfA F) wittIsotropicSubspaceIsCusp_holds) wittIsotropicSubspaceIsCusp_holds (free_and_properly_discontinuous F)
theorem series_analysis_holds : EisensteinSeriesBoundaryValues ∧ ExistsAdaptedSeries ∧ StandardSequenceProperties ∧ CuspFormArcDecay ∧ SeriesFamilyNoCommonZero := ⟨eisensteinSeriesBoundaryValues_holds, existsAdaptedSeries_holds, standardSequenceProperties_holds, cuspFormArcDecay_holds, seriesFamilyNoCommonZero_holds⟩
end UnitaryCusps
end
