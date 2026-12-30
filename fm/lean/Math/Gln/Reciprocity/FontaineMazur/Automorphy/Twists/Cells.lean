import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.PoincareTerms
import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.RaisingLowering

noncomputable section

open NumberField Matrix MeasureTheory Filter Topology Real
open UnitaryLift (GG OddUnitaryBorelRadical UQ mG uG uX mat whittakerArgument rationalPointsToAdelic₂)
open UnitaryWhittaker (ht)
open UnitaryWhittaker.AdelicUnitaryHeight (one_le_ht)
open LocalHarmonicAnalysis.FlathNumberField (LogIdeleNorm φK)
open AutomorphicRepresentationsGL (dK)
open FontaineMazurTheory.Automorphy.Geometry
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Twists

variable {E : Type} [Field E] [NumberField E] {M n r : ℕ} {W F F' : G E r → ℂ} {y k : G E r} {a : Place E → Fin n → ℂ}

theorem isIntegral_outerPart (h : IsIntegral y.val) : IsIntegral (outerPart M y).val := fun v i j => by
  rw [outerPart_entry]; split_ifs
  exacts [norm_one_entry .., h v i j]

theorem outerPart_upper (x : Fin r → Fin r → Adele E) : outerPart M (upper x) = upper fun i j => outerOne E M * x i j := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [outerPart, part_apply, upper_entry, upper_entry, Matrix.one_apply]
  split_ifs <;> first | omega | ring

theorem outerPart_eq_self (h : innerPart M y = 1) : outerPart M y = y := by
  conv_rhs => rw [← inner_mul_outer (M := M) y, h, one_mul]

theorem innerPart_dual (y : G E r) : innerPart M (dual y) = dual (innerPart M y) := by
  refine Units.ext ?_
  rw [val_dual, ← map_inv, innerPart, part_val, part_val, val_dual, transpose_add, transpose_smul, transpose_smul, transpose_one]

theorem innerPart_of_away (h : y ∈ Hecke.away E r M) : innerPart M y = 1 := IsOuter.inner_eq ⟨h.1, h.2.1⟩

namespace IsUnitCell

theorem outer (h : IsUnitCell M W) (y) : W (outerPart M y) = W y := by
  rw [← h.inner _ _ (isInner_innerPart y), outer_mul_inner]

theorem upper_mul (h : IsUnitCell M W) (x y) : W (upper x * y) = psi E (outerOne E M * superSum x) * W y := by
  rw [← h.outer, map_mul, outerPart_upper, h.whittaker _ _ (outerPart_upper (M := M) x ▸ isOuter_outerPart _), h.outer]
  simp only [superSum, Finset.mul_sum, mul_ite, mul_zero]

theorem exists_level (h : IsUnitCell M W) (ne : W y ≠ 0) : ∃ x, HasLevel 1 (outerPart M (upper x * y)) := by
  obtain ⟨x, hx⟩ := h.support _ (isOuter_outerPart y) (by rwa [h.outer])
  refine ⟨x, ?_⟩
  rw [map_mul, ← outer_outer y, ← map_mul, hasLevel_one_iff, ← map_inv]
  exact ⟨isIntegral_outerPart hx.integral, isIntegral_outerPart hx.inv⟩

theorem onCells (h : IsUnitCell M W) : OnCells M W := fun _ ne =>
  let ⟨x, hx⟩ := h.exists_level ne
  ⟨_, unitriangular_upper x, hx.integral⟩

theorem norm_le (h : IsUnitCell M W) (y) : ‖W y‖ ≤ 1 := by
  by_cases ne : W y = 0
  · simp [ne]
  obtain ⟨x, hx⟩ := h.exists_level ne
  have := congrArg norm (h.spherical 1 _ hx)
  rw [one_mul, h.outer, h.upper_mul, h.one, norm_mul, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK.nrm, one_mul, norm_one] at this
  exact this.le

theorem degree_eq (h : IsUnitCell M W) (ne : W y ≠ 0) : degree (outerPart M y) = 0 := by
  obtain ⟨x, hx⟩ := h.exists_level ne
  rw [← degree_outerPart_unitriangular_mul (unitriangular_upper x)]
  refine hx.degree_eq (le_antisymm ((archNorm_le_mul le_rfl fun i j => ?_).trans (mul_zero _).le) (displacement_nonneg _))
  rw [Matrix.sub_apply, Prod.fst_sub, outerPart_entry_fst]
  rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

end IsUnitCell

theorem away_of_cosetWeight {b : Place E → ℂ} (hb : ∀ v, Divides v M → b v = 0) (hk : k ∈ cosets E r)
    (ne : cosetWeight b k ≠ 0) : innerPart M k = 1 := by
  obtain ⟨e, he⟩ := Hecke.mem_cosets.1 hk
  have shell := Hecke.shell_of_mem_cosetsOf he
  have ord (v) : (detOrder v k).toNat = e v := by simp [Hecke.detOrder_eq, (shell.2 v).1.2]
  refine innerPart_of_away (Hecke.away_of_mem_shell shell fun v hv => by_contra fun h => ne (mul_eq_zero_of_right _ ?_))
  simp only [ord]
  exact finprod_eq_zero _ v (by simp [hb v hv, h]) (e.hasFiniteSupport.subset fun u hu zero => hu (by simp [zero]))

theorem lower_congr_outer (ha : Hecke.Omits M a) {y'} (h : ∀ k, innerPart M k = 1 → F (y * k) = F' (y' * k)) :
    lower a F y = lower a F' y' := by
  induction n generalizing y y' with
  | zero => simpa [lower] using h 1 (map_one _)
  | succ n ih =>
    simp only [lower, List.ofFn_succ, List.foldr_cons]
    refine finsum_mem_congr rfl fun k hk => mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun ne => ?_)
    refine ih (ha.comp Fin.succ) fun l hl => ?_
    rw [mul_assoc, mul_assoc, h]
    rw [map_mul, hl, innerPart_dual, away_of_cosetWeight (fun v hv => congrFun (ha v hv) 0) hk ne, map_one, mul_one]

theorem lower_inner_mul (ha : Hecke.Omits M a) (β W : G E r → ℂ) :
    lower a (fun y => β (innerPart M y) * W y) = fun y => β (innerPart M y) * lower a W y := funext fun y => by
  rw [← Hecke.lower_const_mul]
  exact lower_congr_outer ha fun k hk => by rw [map_mul, hk, mul_one]

structure IsCellSum (M w : ℕ) (W : G E r → ℂ) : Prop where
  outer : ∀ y, W (outerPart M y) = W y
  onCells : OnCells M W
  le : ∀ y, ‖W y‖ ≤ exp (w * (degree (outerPart M y) + 1))

theorem IsCellSum.congr {w} (h : IsCellSum M w W) (e : outerPart M y = outerPart M k) : W y = W k := by
  rw [← h.outer, e, h.outer]

theorem IsUnitCell.isCellSum (h : IsUnitCell M W) (ha : Hecke.Omits M a) (le : ∀ v i, ‖a v i‖ ≤ 1) :
    ∃ w, IsCellSum M w (lower a W) := by
  obtain ⟨w, hw⟩ := Hecke.exists_hasMass_weighted E r n
  let F (y : G E r) := if 0 ≤ degree y then W y else 0
  have eq (y) : lower a W y = lower a F (outerPart M y) := lower_congr_outer ha fun k hk => by
    conv_rhs => rw [← outerPart_eq_self hk, ← map_mul]
    simp only [F, h.outer]
    exact (ite_eq_left_iff.2 fun neg => by_contra fun ne => neg (h.degree_eq (Ne.symm ne)).ge).symm
  have act (y : G E r) := Hecke.lower_eq_act (F := F) (D := 0) (fun _ ne => (ite_ne_right_iff.1 ne).1) a
    (x := |degree y|) (g := y) (by simp [le_abs_self])
  have mass (x : ℝ) := (hw M a 1 1 |x| ha le (by simp) (abs_nonneg x)).push dual (u := {k | IsIntegral (k⁻¹).val})
    fun k hk => by simpa only [Set.mem_setOf_eq, ← map_inv, val_dual, inv_inv] using hk.2.1.transpose
  have cells : OnCells M (lower a W) := fun y ne => by
    rw [eq, act] at ne
    obtain ⟨k, hk, ne⟩ := (mass _).exists_ne_zero ne
    obtain ⟨ν, hν, int⟩ := h.onCells _ (ite_ne_right_iff.1 ne).2
    have := int.mul (isIntegral_outerPart (M := M) hk)
    rw [← Units.val_mul, ← map_mul, mul_assoc, mul_inv_cancel_right, map_mul, outer_outer, ← map_mul] at this
    exact ⟨ν, hν, this⟩
  refine ⟨w, fun y => by rw [eq, eq, outer_outer], cells, fun y => ?_⟩
  by_cases ne : lower a W y = 0
  · rw [ne, norm_zero]; positivity
  rw [eq, act]
  refine ((mass _).norm_act_le zero_le_one fun k _ => ?_).trans (by simp [abs_of_nonneg (cells.degree_nonneg ne)])
  simp only [F]; split_ifs
  exacts [h.norm_le _, by simp]

end FontaineMazurTheory.Automorphy.Twists
