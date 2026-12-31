import Gln.GaussianModel.RankTwo.Lattices.LatticeVectorCount

noncomputable section
namespace RankTwoForms.Lattices.Overgroups
open Matrix Filter Topology Set NumberField
open scoped MatrixGroups
variable {S : Submonoid G} {g h : G} {ε : ℝ}

def Slope (h : G) : Prop := ∃ s p q, (h 0 1).1 = s * toArch p ∧ (h 1 1).1 = s * toArch q

theorem exists_small_row (n : ∀ a ≠ 0, (vec h a 0).1 ≠ 0) (e : 0 < ε) : ∃ γ, ∀ j v, ‖((h * ofInt γ) 0 j).1 v‖ ≤ ε := by
  obtain ⟨C, c, s⟩ := exists_shortest
  have t : ∀ᶠ T in atTop, ∀ a ∈ grid h 0 (max 1 (C / ε)), a ≠ 0 → ∃ v, C / ε < T * ‖(vec h a 0).1 v‖ :=
    (finite_grid ..).eventually_all.2 fun a _ => eventually_imp_distrib_left.2 fun z =>
      have ⟨v, k⟩ := DFunLike.ne_iff.1 (n a z)
      ((tendsto_id.atTop_mul_const (norm_pos_iff.2 k)).eventually_gt_atTop _).mono fun _ l => ⟨v, l⟩
  obtain ⟨r, o, l⟩ := (tendsto_fldRoot.eventually ((eventually_ge_atTop 1).and t)).exists
  have x v : ‖(Leg.real r).root.1 v‖ = fldRoot r := by rw [Leg.root_real, Complex.norm_of_nonneg (by positivity)]
  have y v : ‖(Leg.real r)⁻¹.root.1 v‖ = (fldRoot r)⁻¹ := by
    rw [← Leg.real_inv, Leg.root_real, Complex.norm_of_nonneg (by positivity), fldRoot_inv]
  generalize fldRoot r = T at *
  generalize Leg.real r = w at *
  have : altitude (dil w * h : G) ≤ T * ε := by
    by_contra! k
    obtain ⟨a, z, b⟩ := s (dil w * h)
    have u v : T * ‖(vec h a 0).1 v‖ ≤ T⁻¹ * (C / ε) ∧ T⁻¹ * ‖(vec h a 1).1 v‖ ≤ T⁻¹ * (C / ε) := by
      have : markAt ((dil w).1 *ᵥ vec h a) v ≤ T⁻¹ * (C / ε) := by
        rw [vec, mulVec_mulVec]; refine (b v).trans ?_; grw [← k]; apply le_of_eq; ring
      simpa [markAt, coe_dil, x, y, vecHead, vecTail] using this
    have f v := (u v).1.trans (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ o))
    obtain ⟨v, j⟩ := l a (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonempty _).2 fun i => (Adele.norm_le_iff (le_max_left ..)).2 fun v =>
      le_max_of_le_right (by fin_cases i; exacts [(le_mul_of_one_le_left (norm_nonneg _) o).trans (f v), le_of_mul_le_mul_left (u v).2 (by positivity)]))) z
    exact (f v).not_gt j
  obtain ⟨γ, k⟩ := mk_eq_mk.1 (mk_basis (dil w * h : G)).symm
  refine ⟨γ, fun j v => le_of_mul_le_mul_left (le_trans ?_ (((Adele.norm_apply_le _ v).trans (abs_le_size _ 0 j)).trans this)) (by positivity)⟩
  rw [← k, mul_assoc, mul_entry (dil w)]; generalize h * ofInt γ = g
  simp [coe_dil, x]

theorem exists_remainder {b : Arch} (n : ∀ v, b v ≠ 0) (x : Arch) : ∃ k : FldInt, ∀ v, ‖toArch k v * b v + x v‖ ≤ Adele.cellSize * ‖b v‖ := by
  refine ⟨-Adele.floor (x * b⁻¹, 0), fun v => ?_⟩
  grw [← Adele.norm_sub_floor (x * b⁻¹, 0), ← Adele.norm_apply_le _ v, ← norm_mul]
  simp [sub_mul, n v, neg_add_eq_sub]

variable (i : ∀ γ, ofInt γ ∈ S) (m : h ∈ S) (n : ¬Slope h)
include i m n

theorem exists_small_mark (e : 0 < ε) : ∃ g ∈ S, ∀ v, ‖(g 0 1).1 v‖ ≤ ε ∧ ‖(g 1 1).1 v‖ ≤ ε := by
  obtain ⟨γ, l⟩ := exists_small_row (h := h⁻¹) (fun a z k => n <| by
    have k v : (h 1 1).1 v * toArch (a 0) v = (h 0 1).1 v * toArch (a 1) v := by
      simpa [vec, adjugate_fin_two, mulVec, dotProduct, add_neg_eq_zero] using congr($k v)
    have d (x y : Fld) v : toArch (x / y) v = toArch x v / toArch y v := map_div₀ v.embedding x y
    have u {x : FldInt} (z : x ≠ 0) v : toArch x v ≠ 0 := (map_ne_zero v.embedding).2 (by simpa)
    obtain z | z := Fin.exists_fin_two.1 (Function.ne_iff.1 z)
    · exact ⟨(h 0 1).1, 1, a 1 / a 0, by simp, ArchOf.ext fun v => by rw [ArchOf.mul_apply, d, ← mul_div_assoc, ← k, mul_div_cancel_right₀ _ (u z v)]⟩
    · exact ⟨(h 1 1).1, a 0 / a 1, 1, ArchOf.ext fun v => by rw [ArchOf.mul_apply, d, ← mul_div_assoc, k, mul_div_cancel_right₀ _ (u z v)], by simp⟩) e
  refine ⟨(h⁻¹ * ofInt γ)⁻¹, by simpa using mul_mem (i γ⁻¹) m, fun v => ?_⟩
  generalize h⁻¹ * ofInt γ = g at l
  simp [adjugate_fin_two, l]

theorem exists_small_unit (e : 0 < ε) : ∃ g ∈ S, ∀ v, (g 0 1).1 v ≠ 0 ∧ ‖(g 0 1).1 v‖ ≤ ε ∧ ‖(g 1 1).1 v‖ ≤ ε := by
  set M := Fintype.card (InfinitePlace Fld)
  obtain ⟨δ, d, rfl⟩ : ∃ δ > 0, (M + 1) * δ = ε := ⟨ε / (M + 1), by positivity, by field_simp⟩
  obtain ⟨g, s, l⟩ := exists_small_mark i m n d
  obtain ⟨k, z⟩ : ∃ k : Fin (M + 1), ∀ v, (g 0 1).1 v + k.1 * (g 1 1).1 v ≠ 0 := by
    by_contra! z
    choose v z using z
    obtain ⟨j, k, u, e⟩ := Fintype.exists_ne_map_eq_of_card_lt v (by simp [M])
    have u : (j.1 : ℂ) ≠ k.1 := mod_cast Fin.val_ne_of_ne u
    have x := e ▸ z j
    have y := z k
    have t := det_eq (atPlace (v k) g)
    simp only [atPlace_apply] at t
    have : (g 1 1).1 (v k) = 0 := mul_left_cancel₀ (sub_ne_zero.2 u) (by linear_combination x - y)
    simp [this] at x; simp [this, x] at t
  refine ⟨ofInt (.upper k.1) * g, mul_mem (i _) s, fun v => ?_⟩
  simp only [mul_entry, ofInt_upper, map_natCast]
  refine ⟨by simpa using z v, ?_, by simpa using (l v).2.trans (le_mul_of_one_le_left d.le (by simp))⟩
  have : ‖(g 0 1).1 v + k.1 * (g 1 1).1 v‖ ≤ (M + 1) * δ := by grw [norm_add_le, norm_mul, (l v).1, (l v).2, Complex.norm_natCast, k.is_le]; linarith
  simpa

theorem exists_near_mark (z : Arch) (e : 0 < ε) : ∃ g ∈ S, ∀ v, ‖(g 0 1).1 v‖ ≤ ε ∧ ‖(g 1 1).1 v - z v‖ ≤ ε := by
  have o := one_le_mul_of_one_le_of_one_le Adele.one_le_cellSize one_le_norm_mu
  have c := one_pos.trans_le o
  obtain ⟨g, s, l⟩ := exists_small_unit i m n (div_pos e c)
  obtain ⟨k, b⟩ := exists_remainder (b := toArch auxMu * (g 0 1).1) (fun v => by simpa [toArch_apply] using (l v).1) ((g 1 1).1 - z)
  refine ⟨ofInt (.slide k) * g, mul_mem (i _) s, fun v => ?_⟩
  replace b := (b v).trans (mul_le_mul_of_nonneg_left (norm_mul_le_of_le ((toAdele auxMu).norm_apply_le v) (l v).2.1) Adele.cellSize_pos.le)
  rw [← mul_assoc Adele.cellSize, mul_div_cancel₀ _ c.ne'] at b
  simp only [mul_entry, ofInt_slide]
  exact ⟨by simpa using (l v).2.1.trans (div_le_self e.le o), by simpa [add_sub_assoc, mul_assoc, mul_left_comm] using b⟩

variable (c : IsClosed (S : Set G)) {z : Arch} (o : ∀ v, 2 ≤ ‖z v‖)
include c o

theorem exists_triangular : ∃ g ∈ S, (g 0 1).1 = 0 ∧ (g 1 1).1 = z := by
  have k := (((isCompact_size_le (2 * (1 + (‖z‖ + 1) * (‖toAdele auxMu‖ * Adele.cellSize + 1)))).inter_left c).image (f := fun g : G => ((g 0 1).1, (g 1 1).1)) (by fun_prop)).isClosed
  obtain ⟨g, s, e⟩ := k.closure_subset (a := (0, z)) <| (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε e => by
    obtain ⟨g, s, l⟩ := exists_near_mark i m n z (lt_min e one_pos)
    simp only [le_min_iff] at l
    refine ⟨_, ⟨g * slide (toAdele (-Adele.floor (angle g))), ⟨mul_mem s (ofInt_slide _ ▸ i _), (size_le_mark _).trans ?_⟩, rfl⟩, ?_⟩
    · have a : ‖mark g‖ ≤ ‖z‖ + 1 := (pi_norm_le_iff_of_nonempty _).2 fun j => (Adele.norm_le_iff (by simp)).2 fun v => by
        fin_cases j
        exacts [(l v).1.2.trans (by simp), (norm_le_insert' _ (z v)).trans (add_le_add (z.norm_apply_le v) (l v).2.2)]
      have b := norm_coMark_le (y := mark g) one_pos fun v => le_trans (show _ ≤ ‖(g 1 1).1 v‖ by
        linarith [norm_le_insert ((g 1 1).1 v) (z v), o v, (l v).2.2]) (le_markAt (mark g) 1 v)
      grw [mark_mul_slide, angle_mul_slide, map_neg, ← sub_eq_add_neg, a, b, norm_mul_le, Adele.norm_sub_floor]; simp
    · simp only [mul_entry]
      simp [Prod.dist_eq, dist_eq_norm, ArchOf.norm_le_iff, (l _).1.1, (l _).2.1]
  exact ⟨g, s.1, Prod.ext_iff.1 e⟩

theorem exists_diagonal (r : z ^ 2 ∉ range toArch) : ∃ g ∈ S, ∀ j k, (g j k).1 = !![z⁻¹, 0; 0, z] j k := by
  obtain ⟨g, s, b, d⟩ := exists_triangular i m n c o
  have t : (g 0 0).1 * z = 1 := by simpa [b, d] using congrArg Prod.fst (det_eq g)
  have e := Angle.denseRange_smul (z := Angle.ofArch (natLevel * z ^ 2)) fun a e => by
    obtain ⟨k, -, e⟩ := Angle.ofArch_eq_zero.1 ((Angle.ofArch_mul ..).trans e)
    by_contra u
    refine r ⟨(a * natLevel : Fld)⁻¹ * k, ?_⟩
    rw [map_mul, e, ← mul_assoc (toArch a), ← map_natCast toArch, ← map_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (by simp [u, natLevel_pos.ne'])]; simp
  have all (x) : slide x * g ∈ S := by
    refine (c.preimage (continuous_slide.mul_const g)).closure_subset_iff.2 ?_ (e.preimage Angle.isOpenQuotientMap_coe.isOpenMap x)
    rintro x ⟨a, e⟩
    obtain ⟨k, rfl⟩ := Angle.coe_eq_coe_iff.1 ((Angle.ofArch_mul ..).trans e)
    convert mul_mem (mul_mem (i (.slide k)) s) (i (.slide (a * natLevel))) using 0
    refine Iff.of_eq (congrArg (· ∈ S) ?_)
    beta_reduce
    rw [add_comm, slide_add, ofInt_slide, ofInt_slide, mul_assoc, mul_assoc]; congr 1
    apply ext_entries <;> simp only [mul_entry] <;> refine Prod.ext ?_ ?_ <;> simp [b, d]
    linear_combination toArch auxMu * toArch a * natLevel * z * t
  refine ⟨lower (.inf (-(g 1 0).1 * z) : Adele) * g, lower_eq_slide _ ▸ all _, ?_⟩
  simp only [Fin.forall_fin_two, mul_entry]
  simp [b, d]
  exact ⟨ArchOf.ext fun v => eq_inv_of_mul_eq_one_left (congr($t v)), by linear_combination -(g 1 0).1 * t⟩

end RankTwoForms.Lattices.Overgroups
