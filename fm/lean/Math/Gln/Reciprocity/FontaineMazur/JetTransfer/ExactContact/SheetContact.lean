import Gln.Reciprocity.FontaineMazur.JetTransfer.Curve.Defs

open Filter Topology MetricLattice CompleteMetricLattice MeasureTheory Real Set
open scoped NNReal
noncomputable section
namespace FontaineMazurTheory.Transfer
open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Cover.Places P law} {Q : Form K} {E W B : Bundle Λ} {d : ℝ} {S : (Pt K → ℝ) → E.Sub}

open DeRham Bundle

section Joint
variable {ι : Type} [Fintype ι] [Nonempty ι] {δ η : Λ} {U U' : ι → B.Sub} {Z Z' : B.Sub}

def meetRed (δ : Λ) (U : ι → B.Sub) : B.Lat := Finset.univ.inf' Finset.univ_nonempty fun i => (U i).red δ

theorem joint_eq : jointContact δ U = val (meetRed δ U) - val ((Finset.univ.inf U).red δ) := rfl

theorem le_meetRed {Y : B.Lat} : Y ≤ meetRed δ U ↔ ∀ i, Y ≤ (U i).red δ := by simp [meetRed]

theorem meetRed_le (i : ι) : meetRed δ U ≤ (U i).red δ := le_meetRed.1 le_rfl i

theorem meetRed_le_o (hδ : 0 ≤ δ) : meetRed δ U ≤ B.o := (meetRed_le (Classical.arbitrary ι)).trans (Sub.red_le_o hδ _)

theorem red_le_meetRed (le : ∀ i, Z ≤ U i) : Z.red δ ≤ meetRed δ U := le_meetRed.2 fun i => Sub.red_mono (le i) δ

theorem joint_nonneg : 0 ≤ jointContact δ U :=
  sub_nonneg.2 (val_mono (red_le_meetRed fun i => Finset.inf_le (Finset.mem_univ i)))

theorem joint_le (hδ : 0 ≤ δ) (le : ∀ i, Z ≤ U i) : jointContact δ U ≤ size δ * (B.dim - val Z) :=
  (sub_le_sub (val_mono (meetRed_le_o hδ)) (val_mono (Sub.red_mono (Finset.le_inf fun i _ => le i) δ))).trans_eq
    (by rw [Sub.val_red hδ, val_o]; ring)

theorem joint_const : jointContact δ (fun _ : ι => Z) = 0 := by simp [jointContact, Finset.inf_const]

theorem joint_zero : jointContact 0 U = 0 := by simp [jointContact]

theorem meetRed_inf : meetRed δ U ⊓ meetRed η U' = Finset.univ.inf' Finset.univ_nonempty fun i => (U i).red δ ⊓ (U' i).red η :=
  eq_of_forall_le_iff fun _ => by simp [le_meetRed, forall_and]

theorem joint_add (apart : δ ⊓ η = 0) : jointContact (δ + η) U = jointContact δ U + jointContact η U := by
  have hδ : 0 ≤ δ := apart ▸ inf_le_left
  have hη : 0 ≤ η := apart ▸ inf_le_right
  have eq : meetRed δ U ⊓ meetRed η U = meetRed (δ + η) U := by
    simp only [meetRed_inf, ← Sub.red_depth_sup, ← inf_add_sup δ η, apart, zero_add]; rfl
  have top : meetRed δ U ⊔ meetRed η U = B.o := (sup_le (meetRed_le_o hδ) (meetRed_le_o hη)).antisymm <| by
    rw [← Sub.red_zero ⊥, ← apart, Sub.red_depth_inf]
    exact sup_le_sup (red_le_meetRed fun _ => bot_le) (red_le_meetRed fun _ => bot_le)
  have := val_sup_add_val_inf (meetRed δ U) (meetRed η U)
  rw [eq, top, val_o] at this
  simp only [joint_eq, Sub.val_red hδ, Sub.val_red hη, Sub.val_red (add_nonneg hδ hη), size_add]
  linarith

theorem abs_joint_inf_sub_le (hδ : 0 ≤ δ) (le : ∀ i, Z ≤ U i) (le' : ∀ i, Z' ≤ U' i) (span : Z ⊔ Z' = ⊤) :
    |jointContact δ (U ⊓ U') - (jointContact δ U + jointContact δ U')| ≤ Fintype.card ι * contact δ Z Z' := by
  have top {X X' : B.Sub} (h : Z ≤ X) (h' : Z' ≤ X') : X ⊔ X' = ⊤ := top_unique (span ▸ sup_le_sup h h')
  have h1 : val (meetRed δ (U ⊓ U')) ≤ val (meetRed δ U ⊓ meetRed δ U') := val_mono <| le_inf
    (le_meetRed.2 fun i => (meetRed_le i).trans (Sub.red_mono inf_le_left δ))
    (le_meetRed.2 fun i => (meetRed_le i).trans (Sub.red_mono inf_le_right δ))
  have each (i) : relVal (meetRed δ U ⊓ meetRed δ U') ((U i ⊓ U' i).red δ) ≤ contact δ Z Z' := by
    refine (relVal_mono (inf_le_inf (meetRed_le i) (meetRed_le i)) le_rfl).trans ?_
    rw [relVal_red_inf hδ]
    simpa [span, top (le i) (le' i)] using contact_le_of_ge hδ (le i) (le' i)
  have h2 (s : Finset ι) (hs : s.Nonempty) :
      relVal (meetRed δ U ⊓ meetRed δ U') (s.inf' hs fun i => (U i ⊓ U' i).red δ) ≤ s.card * contact δ Z Z' := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i => simpa using each i
    | cons i s _ hs ih =>
      rw [Finset.inf'_cons hs, Finset.card_cons, Nat.cast_succ]
      exact (relVal_inf_le ..).trans (by linarith [each i])
  replace h2 : val (meetRed δ U ⊓ meetRed δ U') - val (meetRed δ (U ⊓ U')) ≤ Fintype.card ι * contact δ Z Z' :=
    (sub_le_sub_left (val_mono inf_le_right) _).trans (h2 _ Finset.univ_nonempty)
  have h3 := val_sup_add_val_inf (meetRed δ U) (meetRed δ U')
  have h4 := val_mono (sup_le (meetRed_le_o (U := U) hδ) (meetRed_le_o (U := U') hδ))
  have h5 := val_mono (sup_le_sup (red_le_meetRed (δ := δ) le) (red_le_meetRed (δ := δ) le'))
  have h6 := contact_eq_sup hδ Z Z'
  have h7 := congr(size δ * $(val_sup_add_val_inf (Finset.univ.inf U) (Finset.univ.inf U')))
  have h8 := le_mul_of_one_le_left (contact_nonneg hδ Z Z') (Nat.one_le_cast.2 (Fintype.card_pos (α := ι)))
  rw [top (Finset.le_inf fun i _ => le i) (Finset.le_inf fun i _ => le' i), Bundle.val_top] at h7
  rw [span, Sub.red_top hδ] at h6
  simp only [joint_eq, Finset.inf_inf, Sub.val_red hδ, abs_le]
  constructor <;> linarith [B.val_o]

theorem joint_eq_con {G : Ground Λ} (hδ : 0 < δ) (U : ι → G.Sub) : jointContact δ U = con δ .univ U := by
  have : meetRed δ U = (Finset.univ.inf fun i => G.reduce hδ (U i)).lat := by
    rw [← Finset.inf'_eq_inf Finset.univ_nonempty, Finset.apply_inf'_eq_inf'_comp _ Red.lat Red.lat_inf]; rfl
  rw [con, dif_pos hδ, joint_eq, this, Red.val_lat, Sub.val_red hδ.le]
  ring

end Joint

section Obeying
variable (t : Tensor E W B) {A A' : ℝ → E.Sub} (y : RealFiltration W.Sub)

theorem obeying_along (A : ℝ → E.Sub) : obeying t A y = t.along y fun b => A (max (-b) 0) := by
  refine le_antisymm (iSup₂_le fun s h => le_iSup_of_le (-s) (by simp [h])) (iSup_le fun b => ?_)
  exact le_iSup₂_of_le _ (le_max_right (-b) 0) (inf_le_inf_left _ (t.right_mono (y.antitone_step (neg_le.1 (le_max_left ..)))))

theorem monotone_chain (h : IsPrecurve V d S) {D} (hD : IsDivisor D) : Monotone fun b : ℝ => S (max (-b) 0 • D) := fun _ _ le =>
  h.anti (hD.smul (le_max_right ..)) (hD.smul (le_max_right ..)) (smul_le_smul_of_nonneg_right (by gcongr) hD.1)

def intervalStepFunction (a u v : ℝ) : ℝ → ℝ := (Ico u v).indicator fun _ => a

variable {a u v w : ℝ} {y}

theorem isDivisor_intervalStepFunction (ha : 0 ≤ a) : BaseCurve.IsDivisor (intervalStepFunction a u v) :=
  ⟨indicator_nonneg fun _ _ => ha, (integrableOn_const measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico⟩

theorem deg_intervalStepFunction (le : u ≤ v) : Weil.deg (intervalStepFunction a u v) = a * (v - u) := by simp [Weil.deg, intervalStepFunction, le, mul_comm]

omit [Group K] [SheetGroup K] in
open Classical in
theorem smul_cell_apply (κ : K) (x : Pt K) : (a • cell (Ico u v) κ) x = if (u ≤ x.u ∧ x.u < v) ∧ x.sheet = κ then a else 0 := by
  simp [cell, indicator_apply]

omit [Group K] [SheetGroup K] in
theorem cell_le_intervalStepFunction (ha : 0 ≤ a) (κ : K) : a • cell (Ico u v) κ ≤ base (intervalStepFunction a u v) := fun x => by
  simp only [smul_cell_apply, base_apply, intervalStepFunction, indicator_apply, mem_Ico]
  grind

theorem isDivisor_sheet (κ : K) : IsDivisor (cell (Ico u v) κ) :=
  isDivisor_indicator ((Pt.continuous_u.measurable measurableSet_Ico).inter (Pt.continuous_sheet.measurable (.singleton κ)))
    ((Pt.isCompact_preimage_u isCompact_Icc).isBounded.subset fun _ h => Ico_subset_Icc_self h.1)

theorem intervalStepFunction_le_condition (h : IsPrecurve V d S) (ha : 0 ≤ a) (top : y.step (-a) = ⊤) (κ : K) :
    t.left (S (base (intervalStepFunction a u v))) ≤ condition t S (cell (Ico u v) κ) y := le_iSup₂_of_le a ha <| by
  simpa [top] using t.left_mono (h.anti ((isDivisor_sheet κ).smul ha) (isDivisor_intervalStepFunction ha).base (cell_le_intervalStepFunction ha κ))

theorem sup_base_eq_top (h : IsPrecurve V d S) {c c'} (hc : BaseCurve.IsDivisor c) (hc' : BaseCurve.IsDivisor c')
    (apart : ∀ u, c u = 0 ∨ c' u = 0) (lt : Weil.deg c + Weil.deg c' < d) : S (base c) ⊔ S (base c') = ⊤ := by
  rw [← h.map_inf_of_admissible hc.base hc'.base ⟨c + c', hc.2.add hc'.2, fun x => max_le_add_of_nonneg (hc.1 _) (hc'.1 _),
    (integral_add hc.2 hc'.2).trans_lt lt⟩, ← h.map_zero]
  exact congrArg S (funext fun x => le_antisymm (min_le_iff.2 ((apart x.u).imp le_of_eq le_of_eq)) (le_min (hc.1 _) (hc'.1 _)))

variable [Fintype K] {y : K → RealFiltration W.Sub} {δ : Λ}

theorem sheetContact_split (h : IsPrecurve V d S) (ha : 0 ≤ a) (top : ∀ κ, (y κ).step (-a) = ⊤) {p : ℕ} {b : ℝ} (hp : p.Prime)
    (hδ : 0 ≤ δ) (le : δ ≤ b • P p) (uv : u ≤ v) (vw : v ≤ w) (short : w - u ≤ log p) (room : a * (w - u) < d) :
    sheetContact t S δ (Ico u w) y = sheetContact t S δ (Ico u v) y + sheetContact t S δ (Ico v w) y := by
  have apart : BaseCurve.Apart p (intervalStepFunction a u v) (intervalStepFunction a v w) := fun x j => by
    by_contra! ne
    obtain ⟨h1, h2⟩ := mem_of_indicator_ne_zero ne.1
    obtain ⟨h3, h4⟩ := mem_of_indicator_ne_zero ne.2
    obtain hj | hj : (j : ℝ) ≤ 0 ∨ (1 : ℝ) ≤ j := mod_cast (by omega : j ≤ 0 ∨ 1 ≤ j)
    all_goals nlinarith
  have zero := h.unramified_base (L := 0) hp ⟨le_rfl, integrable_zero ..⟩ (isDivisor_intervalStepFunction ha) (isDivisor_intervalStepFunction ha) one_pos apart
  simp only [one_smul, zero_add] at zero
  have := abs_joint_inf_sub_le hδ (fun κ => intervalStepFunction_le_condition (u := u) (v := v) t h ha (top κ) κ)
    (fun κ => intervalStepFunction_le_condition (u := v) (v := w) t h ha (top κ) κ) (by
      rw [← SupHomClass.map_sup, sup_base_eq_top h (isDivisor_intervalStepFunction ha) (isDivisor_intervalStepFunction ha) (fun x => by simpa using apart x 0)
        (by rw [deg_intervalStepFunction uv, deg_intervalStepFunction vw]; linarith), TopHomClass.map_top])
  rw [t.contact_left, contact_eq_zero_of_le_smul (P.nonneg p) hδ le zero] at this
  simp only [mul_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] at this
  refine (congrArg (jointContact δ) (funext fun κ => ?_)).trans this
  simp only [Pi.inf_apply, condition, obeying_along]
  rw [← t.along_inf _ (monotone_chain h (isDivisor_sheet κ)) (monotone_chain h (isDivisor_sheet κ))]
  refine congrArg _ (funext fun s => ?_)
  rw [← h.map_sup ((isDivisor_sheet κ).smul (le_max_right ..)) ((isDivisor_sheet κ).smul (le_max_right ..))]
  refine congrArg S (funext fun x => ?_)
  simp only [Pi.sup_apply, smul_cell_apply]
  grind

omit [SheetGroup K] in
theorem sheetContact_rightTranslate (η : ℝ) :
    sheetContact t (fun D => S (right (.central v)⁻¹ D)) δ (Ico 0 η) ((exp v).toNNReal • y) =
      sheetContact t S δ (Ico v (v + η)) y := by
  refine congrArg (jointContact δ) (funext fun κ => ?_)
  refine ((Equiv.mulLeft₀ _ (exp_ne_zero v)).iSup_congr fun s => iSup_congr_Prop (by simp [exp_pos]) fun _ => ?_).symm
  congr 2
  · refine congrArg S (funext fun x => ?_)
    simp only [right_apply, smul_cell_apply]
    classical simp [Pt.central, add_comm v]
  · simp [RealFiltration.step_smul, exp_pos, exp_nonneg, neg_div]

end Obeying

end FontaineMazurTheory.Transfer
