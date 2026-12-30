import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.MarkingSections
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive.Cover.Sheaves
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Set Filter
open AbelianMotives (Z kappa logPrime QGroup)

section Near
variable {G₀ : QGroup} {Γ : Type} [Group Γ] {L : CompositumGroupData G₀ Γ} {r r' : ℝ} {x y z : Z L.G}
  {U : Set (Z L.G)}

theorem near_refl (h : 0 < r) (z : Z L.G) : L.Near r z z := by simp [CompositumGroupData.Near, h]

theorem near_symm (h : L.Near r y z) : L.Near r z y := ⟨abs_sub_comm y.t _ ▸ h.1, dist_comm (L.φ y.g) _ ▸ h.2.1, h.2.2.symm⟩

theorem near_mono (h : L.Near r y z) (l : r ≤ r') : L.Near r' y z := ⟨h.1.trans_le l, h.2.1.trans_le l, h.2.2⟩

theorem near_trans (h : L.Near r x y) (k : L.Near r' y z) : L.Near (r + r') x z :=
  ⟨(abs_sub_le _ _ _).trans_lt (add_lt_add h.1 k.1), (dist_triangle _ _ _).trans_lt (add_lt_add h.2.1 k.2.1), h.2.2.trans k.2.2⟩

theorem near_mul (h : L.Near r y z) (x : Z L.G) : L.Near r (y * x) (z * x) := by
  simpa [CompositumGroupData.Near] using h

theorem isOpen_colour (L : CompositumGroupData G₀ Γ) (σ : Γ) : IsOpen {g | L.κ g = σ} :=
  isOpen_iff_forall_mem_open.2 fun g (h : _ = _) => ⟨_, fun a (k : a * g⁻¹ ∈ L.κ.ker) => by
    simpa [mul_inv_eq_one, h] using k, L.isOpen_ker.preimage (continuous_mul_const g⁻¹), show g * g⁻¹ ∈ L.κ.ker by simp⟩

theorem isOpen_thick (r : ℝ) (U : Set (Z L.G)) : IsOpen (L.thick r U) := by
  have := L.continuous
  refine isOpen_iff_forall_mem_open.2 fun z ⟨y, hy, h⟩ => ⟨{z | L.Near r z y}, fun _ k => ⟨y, hy, k⟩, ?_, h⟩
  exact (isOpen_lt (by fun_prop) continuous_const).and ((isOpen_lt (by fun_prop) continuous_const).and
    ((isOpen_colour L _).preimage AbelianMotives.Z.continuous_g))

theorem subset_thick (h : 0 < r) : U ⊆ L.thick r U := fun z k => ⟨z, k, near_refl h z⟩

theorem thick_thick {s : ℝ} (h : r + r' ≤ s) : L.thick r (L.thick r' U) ⊆ L.thick s U :=
  fun _ ⟨_, ⟨z, m, b⟩, a⟩ => ⟨z, m, near_mono (near_trans a b) h⟩

theorem closure_subset_thick (h : 0 < r) : closure U ⊆ L.thick r U := fun z k => by
  obtain ⟨y, ⟨_, rfl, a⟩, b⟩ := mem_closure_iff.1 k _ (isOpen_thick r {z}) (subset_thick h rfl)
  exact ⟨y, b, near_symm a⟩

theorem card_mul_unit [Finite Γ] (L : CompositumGroupData G₀ Γ) : Nat.card L.κ.range * L.unit = 1 := by
  have := congrArg ENNReal.toReal (L.κ.ker.index_mul_measure L.isOpen_ker.measurableSet L.G.haar)
  rw [Subgroup.index_ker] at this
  simpa [CompositumGroupData.unit, Measure.real] using this

end Near

theorem exists_offset {α ι : Type*} [MeasurableSpace α] [Fintype ι] (m : Measure α) [IsFiniteMeasure m] {f : ι → α → ℤ}
    (h : ∀ l, Measurable (f l)) {n : ℕ} (hn : 0 < n) :
    ∃ o ∈ Finset.Ico (0 : ℤ) n, n * m.real (⋃ l, {z | f l z % n = o}) ≤ Fintype.card ι * m.real univ := by
  refine Finset.exists_le_of_sum_le ⟨0, by simpa⟩ ?_
  simp only [← Finset.mul_sum, Finset.sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast, nsmul_eq_mul]
  rw [mul_left_comm]
  gcongr
  refine (Finset.sum_le_sum fun o _ => measureReal_iUnion_fintype_le _).trans ?_
  rw [Finset.sum_comm, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun l _ => sum_measureReal_le_measureReal_univ
    (fun o _ => h l (.of_discrete (s := {j | j % (n : ℤ) = o})))
    fun a _ b _ ne => Set.disjoint_left.2 fun z (x : _ = _) (y : _ = _) => ne (x.symm.trans y)

theorem grid_near {n o : ℤ} (hn : 0 < n) {x y : ℝ} (h : (⌊x⌋ - o) / n = (⌊y⌋ - o) / n) : x - y < n := by
  have a := Int.lt_ediv_add_one_mul_self (⌊x⌋ - o) hn
  have b := Int.ediv_mul_le (⌊y⌋ - o) hn.ne'
  have : (⌊x⌋ + 1 : ℝ) ≤ ⌊y⌋ + n := mod_cast (by rw [h] at a; linarith : ⌊x⌋ + 1 ≤ ⌊y⌋ + n)
  linarith [Int.lt_floor_add_one x, Int.floor_le y]

theorem grid_apart {n o : ℤ} (ho : o ∈ Finset.Ico 0 n) {x y : ℝ} (h : x - y < 1) (k : ⌊x⌋ % n ≠ o) :
    (⌊x⌋ - o) / n ≤ (⌊y⌋ - o) / n := by
  rw [Finset.mem_Ico] at ho
  have a : ⌊x⌋ ≤ ⌊y⌋ + 1 := Int.floor_add_one y ▸ Int.floor_mono (by linarith)
  have b := Int.ediv_mul_le (⌊x⌋ - o) (b := n) (by omega)
  refine Int.le_ediv_of_mul_le (by omega) (not_lt.1 fun l => k ?_)
  rw [show ⌊x⌋ = o + (⌊x⌋ - o) / n * n by omega, Int.add_mul_emod_self_right, Int.emod_eq_of_lt ho.1 ho.2]

set_option maxHeartbeats 1000000 in
theorem hasCells {G₀ : QGroup} (h : HasCoords G₀) : HasCells G₀ := by
  classical
  obtain ⟨d, co, C, lip, anti⟩ := h
  refine ⟨d + 1, fun ε hε B => ?_⟩
  obtain ⟨B₀, B0, hB⟩ := (isCompact_range lip.continuous).isBounded.exists_pos_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt ((d + 1) / ε)
  have n0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  have n1 : (0 : ℤ) < n := mod_cast n0
  set Q : ℝ := n * (C + 1) with hQ
  have Q0 : 0 < Q := by positivity
  set c' : ℝ := 2 * Q * (C + 1) + (2 * (Q * (B₀ + |B|) + n + 2) + 1) with hc
  have c0 : 0 < c' := by positivity
  have p1 : 0 ≤ 2 * Q * (C + 1) := by positivity
  have p2 : 0 ≤ Q * (B₀ + |B|) := by positivity
  refine ⟨c'⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩, ?_⟩
  intro Γ _ _ L m J a r mJ sub fin ⟨r0, r1⟩
  let F (l : Option (Fin d)) (y : ℝ × G₀) : ℝ := Q / r * l.elim (y.1 - a) (co y.2)
  have mF (l) : Measurable fun y => ⌊F l y⌋ := by
    have := lip.continuous
    refine Measurable.floor (Continuous.measurable ?_)
    cases l <;> simp only [F, Option.elim] <;> fun_prop
  let ψ (z : Z L.G) : ℝ × G₀ := (z.t, L.φ z.g)
  have mψ : Measurable ψ := by have := L.continuous; exact Continuous.measurable (by fun_prop)
  have mD : MeasurableSet {z : Z L.G | z.t ∈ J} := AbelianMotives.Z.measurable_t mJ
  have := isFiniteMeasure_restrict.2 fin
  obtain ⟨o, ho, small⟩ := exists_offset (m.restrict {z | z.t ∈ J}) (fun l => (mF l).comp mψ) (n := n) (mod_cast n0)
  let A' (v : Option (Fin d) → ℤ) : Set (ℝ × G₀) := {y | y.1 ∈ J ∧ ∀ l, ⌊F l y⌋ % n ≠ o ∧ (⌊F l y⌋ - o) / n = v l}
  have mA' (v) : MeasurableSet (A' v) := measurableSet_setOfPred.2 <| (measurable_fst mJ).mem.and <| .forall fun l =>
    (Measurable.of_discrete (f := fun j : ℤ => j % n ≠ o ∧ (j - o) / n = v l)).comp (mF l)
  let A (i : (Option (Fin d) → ℤ) × Γ) : Set (Z L.G) := {z | ψ z ∈ A' i.1 ∧ L.κ z.g = i.2}
  set b : ℕ := ⌈Q / r * (B₀ + |B|)⌉₊ + n with hb
  let T₀ := Fintype.piFinset (fun _ : Option (Fin d) => Finset.Icc (-b : ℤ) b) ×ˢ (toFinite (L.κ.range : Set Γ)).toFinset
  let T := T₀.filter fun i => m (A i) ≠ 0
  have q0 : 0 < Q / r := by positivity
  have dF (l y y') : |F l y - F l y'| = Q / r * l.elim |y.1 - y'.1| fun l => dist (co y.2 l) (co y'.2 l) := by
    simp only [F, ← mul_sub, abs_mul, abs_of_pos q0]
    cases l <;> simp [Real.dist_eq]
  refine ⟨T.card, fun i => A (T.equivFin.symm i), ?_, fun i => ⟨_, _, mA' _, fun _ h => h.1, rfl⟩, fun i => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · have u : (T.card : ℝ) ≤ (2 * b + 1) ^ (d + 1) * Nat.card L.κ.range := by
      norm_cast
      refine (Finset.card_filter_le _ _).trans_eq ?_
      rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, ← Nat.card_eq_card_finite_toFinset, Int.card_Icc]
      congr 2
      · omega
      · simp
    have v : (2 * b + 1) * (c'⁻¹ * r) ≤ 1 := by
      rw [mul_left_comm, inv_mul_le_one₀ c0, hb]
      have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (a := Q / r * (B₀ + |B|)) (by positivity)).le r0.le
      rw [add_mul, mul_right_comm, div_mul_cancel₀ _ r0.ne'] at this
      push_cast
      nlinarith only [this, hc, p1, r1, n0]
    have : 0 ≤ L.unit := measureReal_nonneg
    grw [u, mul_assoc _ _ L.unit, card_mul_unit, mul_one, ← mul_pow, v, one_pow]
  · exact (mψ (mA' _)).inter ((isOpen_colour L _).preimage AbelianMotives.Z.continuous_g).measurableSet
  · exact (Finset.mem_filter.1 (T.equivFin.symm i).2).2
  · refine fun z hz => ⟨hz.1.1, fun y hy => ?_⟩
    have k (l) : |F l (ψ y) - F l (ψ z)| < Q / r * (r / (C + 1)) := by
      have e := (hy.1.2 l).2.trans (hz.1.2 l).2.symm
      refine (abs_sub_lt_iff.2 ⟨grid_near n1 e, grid_near n1 e.symm⟩).trans_eq ?_
      rw [hQ]; push_cast; field_simp
    simp only [dF, mul_lt_mul_iff_right₀ q0] at k
    refine ⟨(k none).trans_le (div_le_self r0.le (by simp)), (anti.le_mul_dist _ _).trans_lt ?_, hy.2.trans hz.2.symm⟩
    have := (lt_div_iff₀' (by positivity)).1 ((dist_pi_lt_iff (by positivity)).2 fun l => k (some l))
    exact lt_of_le_of_lt (by gcongr; simp) this
  · refine fun i j ne => Set.disjoint_left.2 fun x ⟨y, hy, a⟩ ⟨z, hz, b⟩ => ne (T.equivFin.symm.injective (Subtype.ext ?_))
    have e := near_trans (near_symm a) b
    refine Prod.ext (funext fun l => ?_) (hy.2.symm.trans (e.2.2.trans hz.2))
    have k : |F l (ψ y) - F l (ψ z)| < 1 := by
      rw [dF]
      refine lt_of_le_of_lt (b := Q / r * ((C + 1) * (c'⁻¹ * r + c'⁻¹ * r))) (mul_le_mul_of_nonneg_left ?_ q0.le) ?_
      · cases l
        · exact e.1.le.trans (le_mul_of_one_le_left (by positivity) (by simp))
        · exact (dist_le_pi_dist ..).trans ((lip.dist_le_mul ..).trans (mul_le_mul (by simp) e.2.1.le dist_nonneg (by positivity)))
      · field_simp; linarith
    rw [abs_sub_lt_iff] at k
    rw [← (hy.1.2 l).2, ← (hz.1.2 l).2]
    exact (grid_apart ho k.1 (hy.1.2 l).1).antisymm (grid_apart ho k.2 (hz.1.2 l).1)
  · rw [measureReal_restrict_apply' mD, measureReal_restrict_apply_univ] at small
    refine le_of_mul_le_mul_left (le_trans ?_ (small.trans ?_)) n0
    · refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top_of_subset inter_subset_right fin) (measure_mono_ae ?_)) n0.le
      have : ∀ᵐ z ∂m, ∀ i ∈ T₀, m (A i) = 0 → z ∉ A i :=
        (eventually_all_finset _).2 fun i _ => eventually_imp_distrib_left.2 measure_eq_zero_iff_ae_notMem.1
      filter_upwards [this] with z h ⟨hz, out⟩
      refine ⟨by_contra fun good => out ?_, hz⟩
      have mem : z ∈ A (fun l => (⌊F l (ψ z)⌋ - o) / n, L.κ z.g) := ⟨⟨hz, fun l => ⟨fun e => good (mem_iUnion.2 ⟨l, e⟩), rfl⟩⟩, rfl⟩
      have t : (fun l => (⌊F l (ψ z)⌋ - o) / n, L.κ z.g) ∈ T₀ := by
        refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun l => Finset.mem_Icc.2 (abs_le.1 ((Int.abs_ediv_le_abs _ _).trans ?_)), by simp⟩
        have : |F l (ψ z)| ≤ ⌈Q / r * (B₀ + |B|)⌉₊ := by
          refine le_trans ?_ (Nat.le_ceil _)
          simp only [F, abs_mul, abs_of_pos q0]
          gcongr
          cases l with
          | none => exact abs_le.2 ⟨by dsimp [ψ]; linarith [(sub hz).1, abs_nonneg B], by dsimp [ψ]; linarith [(sub hz).2, le_abs_self B]⟩
          | some l => exact (norm_le_pi_norm (co _) l).trans ((hB _ ⟨_, rfl⟩).trans (by simp))
        rw [abs_le] at this ⊢
        have u : (-⌈Q / r * (B₀ + |B|)⌉₊ : ℤ) ≤ ⌊F l (ψ z)⌋ := Int.le_floor.2 (mod_cast this.1)
        have v : ⌊F l (ψ z)⌋ ≤ (⌈Q / r * (B₀ + |B|)⌉₊ : ℤ) := (Int.floor_mono this.2).trans_eq (Int.floor_natCast _)
        rw [Finset.mem_Ico] at ho
        omega
      exact mem_iUnion.2 ⟨T.equivFin ⟨_, Finset.mem_filter.2 ⟨t, fun e => h _ t e mem⟩⟩, by rwa [Equiv.symm_apply_apply]⟩
    · rw [← mul_assoc]
      gcongr
      simpa using ((div_lt_iff₀ hε).1 hn).le

end ShtukaTheory.Positive.Cover.Sheaves
