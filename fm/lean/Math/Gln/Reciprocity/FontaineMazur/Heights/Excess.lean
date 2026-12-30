import Gln.Reciprocity.FontaineMazur.Heights.ProfileSlices
import Gln.Reciprocity.FontaineMazur.Heights.Sizes
import Gln.Reciprocity.FontaineMazur.Heights.ProfileLevelSets

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

variable {a b : ℝ → ℝ} {C q q' : ℝ}

theorem excessLE_zero : ExcessLE X 0 0 := fun ε pos => .of_forall fun L => .of_forall fun N => by
  have zero : read L N 0 = 0 := funext fun μ => by simp [read]
  rw [excess, zero, digits_zero, ← Pi.zero_def, cost_penalisedHeight_box_zero (by positivity)]
  simp [wt]; positivity
theorem ExcessLE.mono (h : ExcessLE X a q) (le : q ≤ q') : ExcessLE X a q' := fun ε pos =>
  (h ε pos).mono fun _ h => h.mono fun _ h => h.trans (by gcongr)

theorem excessLE_of_near (ha : IsDivisor C a)
    (h : ∀ ε > 0, ∃ b, IsDivisor C b ∧ deg (fun μ => |a μ - b μ|) ≤ ε ∧ ExcessLE X b (q + ε)) :
    ExcessLE X a q := by
  refine excessLE_of_lists (C := max C (C ^ 2)) ha fun ε pos => Eventually.frequently ?_
  obtain ⟨b, hb, close, h⟩ := h _ (half_pos pos)
  filter_upwards [h _ (half_pos pos), hb.eventually_read' (half_pos pos)] with L h near
  filter_upwards [h, near] with N h near
  refine ⟨Unit, inferInstance, inferInstance, fun _ => read L N b,
    (hb.weaken (le_max_left ..)).isList_read (fun μ => le_max_of_le_right (hb.le_sq μ)) L N, ?_,
    h.trans (by simp [add_assoc])⟩
  have t1 := ((hb.tame_read L N).sub (hb.tame.mul N)).abs
  have t2 := (ha.tame.sub hb.tame).abs.mul N
  have := ((hb.tame_read L N).sub (ha.tame.mul N)).abs.deg_mono (t1.add t2) fun μ _ =>
    (abs_sub_le _ (N * b μ) _).trans (by rw [← mul_sub, abs_mul, Nat.abs_cast, abs_sub_comm (a μ)])
  rw [t1.deg_add t2, Tame.deg_mul] at this
  simp only [Fintype.sum_unique, Fintype.card_unique, Nat.cast_one]
  linear_combination this + near + (N : ℝ) * close

theorem excessLE_of_penalty (ha : IsDivisor C a) (h : ∀ ε > 0, ∀ᶠ L : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    excess X (Real.exp (L / 4) * N) (fun _ : Unit => read L N a) (fun _ => L ^ 2 * N) ≤ (q + ε) * N ^ 2) :
    ExcessLE X a q := by
  obtain ⟨C, ⟨ha, le⟩, hC⟩ := (ha.eventually.and (eventually_ge_atTop 1)).exists
  intro ε pos
  filter_upwards [eventually_comp_ten_mul (h _ (half_pos pos)), eventually_compare X hC, eventually_trunc C,
    eventually_div_le (7 / 20) (half_pos pos)] with L h compare cheap small
  filter_upwards [h, compare] with N h compare
  have h1 := compare (10 * L) ⟨by omega, le_rfl⟩ ((10 * L : ℕ) / 4) (by push_cast; linarith [L.cast_nonneg (α := ℝ)])
    Unit _ _ (fun _ => ha.count_read le _ N) fun _ => ha.count_read le _ N
  have h2 := cheap _ N Unit _ (ha.isList_read le (10 * L) N)
  rw [trunc_read (by omega)] at h2
  simp only [listExcess, Fintype.card_unique, Nat.cast_one] at h1 h2
  linear_combination h + h1 + h2 + (N ^ 2 : ℝ) * small

theorem IsCount.exists_fits {v : ℝ → ℕ} {D lo S : ℝ} (h : IsCount D lo C v) (low : 0 < lo) (hC : 0 < C) (hS : 0 ≤ S)
    (le : ∀ μ > 0, (v μ : ℝ) ≤ S * μ) : ∃ m : ℕ, m ≤ 2 * S * C ∧ Fits m (digits v) := by
  have key (w : ℕ) : ∀ T > 0, T ≤ 2 ^ w * lo →
      ∃ (m : ℕ) (g : ℝ → ℕ), m ≤ 2 * S * T ∧ IsIndicatorSum 2 m g ∧ ∀ μ ≤ T, v μ ≤ g μ := by
    induction w with
    | zero => exact fun T pos top => ⟨0, 0, by simp; positivity, .zero, fun μ l => (h.eq_zero_below μ (by linarith)).le⟩
    | succ w ih =>
      intro T pos top
      obtain ⟨m, g, few, stack, under⟩ := ih _ (half_pos pos) (by rw [pow_succ] at top; linarith)
      refine ⟨_, _, ?_, stack.add ((IsIndicatorSum.indicator one_le_two (half_pos pos) 1).nsmul ⌊S * T⌋₊), fun μ l => ?_⟩
      · push_cast; linarith [Nat.floor_le (mul_nonneg hS pos.le)]
      rcases le_or_gt μ (T / 2) with l' | lt
      · exact le_add_right (under μ l')
      refine le_add_left ?_
      rw [Pi.smul_apply, Set.indicator_of_mem (by exact ⟨lt, by linarith⟩), Pi.one_apply, smul_eq_mul, mul_one]
      exact Nat.le_floor ((le μ (by linarith)).trans (by gcongr))
  obtain ⟨w, hw⟩ := pow_unbounded_of_one_lt (C / lo) one_lt_two
  obtain ⟨m, g, few, stack, under⟩ := key w C hC ((div_le_iff₀ low).1 hw.le)
  exact ⟨m, few, fits_iff.2 ⟨g, stack, fun j μ ne =>
    ((digits_ne_zero h.measurable).1 ne).trans_le (under μ (h.isSupportedIn ne).2.2)⟩⟩

private theorem cost_penalisedHeight_coneAdd_le_add {Λ Λ' : ℝ} (h : 0 ≤ Λ) (le : 2 * Λ ≤ Λ') (x y : CenteredFamily X Γ) :
    cost Λ (x ∔ y) ≤ cost Λ' x + cost Λ' y := by
  have := cost_penalisedHeight_convex_combination_le (x := (2 : ℝ≥0) • x) (y := (2 : ℝ≥0) • y) (s := 2⁻¹) (t := 2⁻¹) h (by norm_num)
  simp only [inv_smul_smul₀ (two_ne_zero (α := ℝ≥0)), cost_penalisedHeight_smul h, NNReal.coe_inv, NNReal.coe_ofNat] at this
  linarith [cost_penalisedHeight_mono (x := x) (by positivity) le, cost_penalisedHeight_mono (x := y) (by positivity) le]

private theorem isLevel_sup_inf {u v : ℝ → ℕ} (hu : Measurable u) (hv : Measurable v) {B : ℕ} (t : Fin B) :
    IsLevel B (digits u + digits v) t (u ⊔ v) ∧ IsLevel B (digits u + digits v) (B + t) (u ⊓ v) := by
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have t1 : (t : ℝ) ≤ B := Nat.cast_le.2 t.2.le
  have value (j μ) : ((digits u + digits v) j μ : ℝ) = digits u j μ + digits v j μ := rfl
  refine ⟨fun j μ => ?_, fun j μ => ?_⟩ <;>
    simp only [value, digits_apply hu, digits_apply hv, Pi.sup_apply, Pi.inf_apply] <;>
    split_ifs <;> push_cast <;> constructor <;> intro h <;> first | omega | linarith

theorem ExcessLE.sup_inf {u v : ℝ → ℝ} {T : ℝ} (h : ExcessLE X a q) (h' : ExcessLE X b q') (hC : 1 ≤ C) (hT : 0 ≤ T)
    (ha : IsDivisor C a ∧ (∀ μ, a μ ≤ C) ∧ ∀ μ > 0, a μ ≤ T * μ)
    (hb : IsDivisor C b ∧ (∀ μ, b μ ≤ C) ∧ ∀ μ > 0, b μ ≤ T * μ)
    (which : u = a ⊔ b ∧ v = a ⊓ b ∨ u = a ⊓ b ∧ v = a ⊔ b) :
    ExcessLE X u (q + q' + (1 + 2 * Real.log 2) * C ^ 3 * T ^ 2) := by
  have sorted (μ) : u μ = a μ ∧ v μ = b μ ∨ u μ = b μ ∧ v μ = a μ := by
    rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases le_total (a μ) (b μ) with l | l <;> simp [l]
  have meas : Measurable u ∧ Measurable v := by
    have := ha.1.measurable
    have := hb.1.measurable
    rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> fun_prop
  have mix {u : ℝ → ℝ} (meas : Measurable u) (h : ∀ μ, u μ = a μ ∨ u μ = b μ) :
      IsDivisor C u ∧ (∀ μ, u μ ≤ C) ∧ ∀ (L N : ℕ), ∀ μ > 0, (read L N u μ : ℝ) ≤ T * N * μ := by
    have either {P : ℝ → ℝ → Prop} (ha : ∀ μ, P μ (a μ)) (hb : ∀ μ, P μ (b μ)) (μ) : P μ (u μ) :=
      (h μ).elim (· ▸ ha μ) (· ▸ hb μ)
    have hu : IsDivisor C u := ⟨meas, either (P := fun _ x => 0 ≤ x) ha.1.2 hb.1.2,
      either (P := fun μ x => μ > 0 → x ≤ C * μ) ha.1.3 hb.1.3,
      either (P := fun μ x => x ≠ 0 → μ ∈ Set.Ioc 0 C) ha.1.4 hb.1.4⟩
    refine ⟨hu, either (P := fun _ x => x ≤ C) ha.2.1 hb.2.1, fun L N μ pos => ?_⟩
    have : u μ ≤ T * μ := either (P := fun μ x => μ > 0 → x ≤ T * μ) ha.2.2 hb.2.2 μ pos
    linear_combination hu.read_le L N μ + (N : ℝ) * this
  have hu := mix meas.1 fun μ => (sorted μ).imp (·.1) (·.1)
  have hv := mix meas.2 fun μ => (sorted μ).symm.imp (·.2) (·.2)
  intro ε pos
  have pos' : 0 < ε / 3 := by positivity
  filter_upwards [eventually_comp_ten_mul (h _ pos'), eventually_comp_ten_mul (h' _ pos'), eventually_cut X hC,
    eventually_le_cast (22 * C), eventually_div_le 1 pos',
    eventually_comp_ten_mul (eventually_mul_pow_le_exp 2 0 four_pos)] with L h h' cut big small two
  filter_upwards [h, h', cut] with N h h' cut
  have ca := ha.1.count_read ha.2.1 (10 * L) N
  have cb := hb.1.count_read hb.2.1 (10 * L) N
  have cu := hu.1.count_read hu.2.1 (10 * L) N
  have cv := hv.1.count_read hv.2.1 (10 * L) N
  obtain ⟨m, few, fits⟩ := cv.exists_fits (Real.exp_pos _) (by positivity) (by positivity) (hv.2.2 _ N)
  obtain ⟨e, level⟩ : ∃ e : (Unit × Fin (levels L)) ⊕ (Unit × Fin (levels L)) ≃ Unit × Fin (levels L + levels L),
      ∀ s, IsLevel (levels L) (digits (read (10 * L) N a) + digits (read (10 * L) N b)) (e s).2
        (Sum.elim (fun _ => read (10 * L) N u) (fun _ => read (10 * L) N v) s) := by
    have mono (μ : ℝ) : Monotone fun x : ℝ => read (10 * L) N (fun _ => x) μ := fun _ _ _ => by
      simp only [read]; split_ifs <;> gcongr
    have sup : read (10 * L) N (a ⊔ b) = read (10 * L) N a ⊔ read (10 * L) N b := funext fun μ => (mono μ).map_max
    have inf : read (10 * L) N (a ⊓ b) = read (10 * L) N a ⊓ read (10 * L) N b := funext fun μ => (mono μ).map_min
    have l (s : Unit × Fin (levels L)) := isLevel_sup_inf ca.measurable cb.measurable s.2
    rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [sup, inf]
    · exact ⟨halves (.refl _) (.refl _), Sum.forall.2 ⟨fun s => (l s).1, fun s => (l s).2⟩⟩
    · exact ⟨(Equiv.sumComm ..).trans (halves (.refl _) (.refl _)), Sum.forall.2 ⟨fun s => (l s).2, fun s => (l s).1⟩⟩
  have inside := ca.isSupportedIn.add cb.isSupportedIn
  have size : L ^ 2 * N ≤ (10 * L) ^ 2 * N := by gcongr; omega
  have h1 := cut Unit _ ((fun _ => digits (read (10 * L) N a)) + fun _ => digits (read (10 * L) N b))
    (fun _ => (10 * L) ^ 2 * N) e _ _ (fun _ => m)
    (fun _ j μ => by
      have value (α β : DigitProfile) : ((α + β) j μ : ℝ) = α j μ + β j μ := rfl
      rw [Pi.add_apply, value, digits_apply ca.measurable, digits_apply cb.measurable]
      split_ifs <;> norm_num)
    (fun _ => inside) (fun _ => ⟨size, le_rfl⟩) (hu.1.isList_read hu.2.1 _ N) (fun _ => ⟨cv, fits⟩) level
  rw [trunc_read (by omega), listExcess_const X (fits_of_large hC big le_rfl _
      ((hu.1.count_read hu.2.1 L N).deeper (by omega)).isSupportedIn), sum_const, card_univ, nsmul_eq_mul, ← mul_add,
    Fintype.card_prod, Fintype.card_unit, one_mul, Fintype.card_fin, Nat.cast_one, boxPoint,
    Full.zeta_add (full_box fun _ => by exact fits_of_large hC big size _ inside)] at h1
  replace h1 := (le_of_mul_le_mul_left h1 (Nat.cast_pos.2 (levels_pos L))).trans (add_le_add
    (cost_penalisedHeight_coneAdd_le_add (Λ' := Real.exp ((10 * L : ℕ) / 2) * N) (by positivity) (by
      rw [show ((10 * L : ℕ) / 2 : ℝ) = (10 * L : ℕ) / 4 + (10 * L : ℕ) / 4 by ring, Real.exp_add]
      linear_combination Real.exp ((10 * L : ℕ) / 4) * N * two) _ _) le_rfl)
  have h2 : wt (read (10 * L) N a ·) + wt (read (10 * L) N b ·) = wt (read (10 * L) N u ·) + wt (read (10 * L) N v ·) := by
    rw [← ca.tame.wt_add cb.tame, ← cu.tame.wt_add cv.tame]
    congr 1; ext μ
    rcases sorted μ with s | s <;> simp only [read, s, add_comm]
  have bound {w : ℝ → ℕ} (c : Count C (10 * L) N w) (le : ∀ μ > 0, (w μ : ℝ) ≤ T * N * μ) :
      deg (w ·) ≤ C * (T * N) ∧ wt (w ·) ≤ C * (C * (T * N)) := by
    have high (μ) (lt : μ > C) : (w μ : ℝ) = 0 := by simp [c.eq_zero_above μ lt]
    have := c.tame.deg_le_mul (δ := C) (by positivity) le fun μ lt => (high μ lt).le
    exact ⟨this, (c.tame.wt_le_mul_deg (fun _ => Nat.cast_nonneg _) high).trans (by gcongr)⟩
  have w0 (w : ℝ → ℕ) : 0 ≤ wt (w ·) := Tame.wt_nonneg fun _ => Nat.cast_nonneg _
  have h3 (w : ℝ → ℕ) : 0 ≤ deg (w ·) * wt (w ·) := mul_nonneg (Tame.deg_nonneg fun _ => Nat.cast_nonneg _) (w0 w)
  have h4 := mul_le_mul (bound cu (hu.2.2 _ N)).1 (bound cu (hu.2.2 _ N)).2 (w0 _) (by positivity)
  have h5 := mul_le_mul few (bound cv (hv.2.2 _ N)).2 (w0 _) (by positivity)
  simp only [excess, boxPoint, Fintype.sum_unique] at h h'
  rw [← listExcess]
  linear_combination h1 + h + h' + ((10 * L) ^ 2 * N : ℕ) * Real.log 2 * h2 + h3 (read (10 * L) N a) +
    h3 (read (10 * L) N b) + h4 + Real.log 2 * h5 + (N ^ 2 : ℝ) * small

variable (X) in
theorem excessLE_sup_inf (ha : IsDivisor C a) (hb : IsDivisor C b) : ∃ c : ℝ, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ q q',
    ExcessLE X (t • a) q → ExcessLE X (t • b) q' →
    ExcessLE X (t • (a ⊔ b)) (q + q' + c * t ^ 2) ∧ ExcessLE X (t • (a ⊓ b)) (q + q' + c * t ^ 2) := by
  obtain ⟨D, ha, hb, hD⟩ := (ha.eventually.and (hb.eventually.and (eventually_ge_atTop 1))).exists
  refine ⟨(1 + 2 * Real.log 2) * D ^ 5, fun t ⟨pos, le⟩ q q' h h' => ?_⟩
  have small {a : ℝ → ℝ} (h : IsDivisor D a ∧ ∀ μ, a μ ≤ D) :
      IsDivisor D (t • a) ∧ (∀ μ, t * a μ ≤ D) ∧ ∀ μ > 0, t * a μ ≤ t * D * μ :=
    ⟨h.1.smul pos.le le, fun μ => (mul_le_of_le_one_left (h.1.nonneg μ) le).trans (h.2 μ),
      fun μ hμ => by linear_combination t * h.1.le μ hμ⟩
  have sup : t • (a ⊔ b) = t • a ⊔ t • b := funext fun _ => mul_max_of_nonneg _ _ pos.le
  have inf : t • (a ⊓ b) = t • a ⊓ t • b := funext fun _ => mul_min_of_nonneg _ _ pos.le
  exact ⟨(h.sup_inf h' hD (by positivity) (small ha) (small hb) (.inl ⟨sup, inf⟩)).mono (by linarith),
    (h.sup_inf h' hD (by positivity) (small ha) (small hb) (.inr ⟨inf, sup⟩)).mono (by linarith)⟩

theorem ExcessLE.cost_penalisedHeight_divisor_le (h : ExcessLE X a q) (ha : IsDivisor C a) {lo : ℝ} (low : 0 < lo)
    (zero : ∀ μ ≤ lo, a μ = 0) : ∀ᶠ z : ℕ in atTop, (∀ N : ℕ, Fits (z * N) (digits (⌊N * a ·⌋₊))) ∧
    ∀ Λ ≥ 0, ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
      cost (Λ * N) (boxPoint X (fun _ : Unit => digits (⌊N * a ·⌋₊)) fun _ => z * N) ≤
        N ^ 2 * ((z * Real.log 2 - deg a) * wt a + q + ε) := by
  obtain ⟨C, ⟨ha, le⟩, hC⟩ := (ha.eventually.and (eventually_ge_atTop 1)).exists
  have whole : ∀ᶠ L : ℕ in atTop, ∀ N : ℕ, (⌊N * a ·⌋₊) = read L N a := by
    filter_upwards [(Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually_le_const low]
      with L small N
    exact funext fun μ => (ite_eq_left_iff.2 fun l => by simp [zero μ ((not_lt.1 l).trans small)]).symm
  obtain ⟨L₀, e₀, big⟩ := ((eventually_comp_ten_mul whole).and (eventually_le_cast (22 * C))).exists
  filter_upwards [eventually_ge_atTop (L₀ ^ 2), eventually_le_cast (deg a / Real.log 2)] with z large room
  rw [div_le_iff₀ (by positivity), ← sub_nonneg] at room
  have fits (N : ℕ) : Fits (z * N) (digits (⌊N * a ·⌋₊)) :=
    e₀ N ▸ fits_of_large hC big (by gcongr) _ (ha.count_read le _ N).isSupportedIn
  refine ⟨fits, fun Λ hΛ ε pos => ?_⟩
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt pos (2 + wt a)
  refine (eventually_const (f := atTop (α := ℕ))).1 ?_
  filter_upwards [h η hη, whole, eventually_excess_le X C, ha.eventually_read' hη, eventually_div_le 1 hη,
    eventually_ge_atTop z, eventually_mul_pow_le_exp Λ 0 three_pos] with L h whole lower near err size penalty
  filter_upwards [h, lower, near] with N h lower near
  have c := ha.count_read le L N
  have h1 := (excess_le_excess (Λ := Λ * N) (by positivity) (by gcongr; simpa using penalty) _ _).trans
    (lower Unit (fun _ => read L N a) (z * N) (fun _ => ⟨c, whole N ▸ fits N⟩) (by gcongr; nlinarith))
  have d := (abs_sub_le_iff.1 ((c.tame.deg_sub_le (ha.tame.mul N)).trans near)).2
  have w := c.tame.wt_mono (ha.tame.mul N) fun μ _ => ha.read_le L N μ
  have w0 : 0 ≤ wt (read L N a ·) := Tame.wt_nonneg fun _ => Nat.cast_nonneg _
  rw [Tame.deg_mul] at d
  rw [Tame.wt_mul] at w
  rw [excess, listExcess, Fintype.sum_unique, Fintype.card_unit, Nat.cast_one, Nat.cast_mul] at h1
  rw [whole]
  linear_combination h1 + h + wt (read L N a ·) * d + N * (z * Real.log 2 - deg a + η) * w +
    (N ^ 2 : ℝ) * (err + small.le)

theorem ExcessLE.nearHeightLE (h : ExcessLE X a q) (ha : IsDivisor C a) {lo : ℝ} (low : 0 < lo)
    (zero : ∀ μ ≤ lo, a μ = 0) : ∀ᶠ z : ℕ in atTop, ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∃ M > 0, ∀ m, M ∣ m →
    ∀ V : SampleSpace → Fin m → ZMod (2 ^ (z * N)), Uniform V →
      NearHeightLE (ε * √(m * N)) (X.digitPoint (fun _ => digits (⌊N * a ·⌋₊)) fun o i => (V o i).val)
        (m * N ^ 2 * ((z * Real.log 2 - deg a) * wt a + q + ε)) := by
  filter_upwards [h.cost_penalisedHeight_divisor_le ha low zero] with z ⟨fits, h⟩ ε pos
  generalize (z * Real.log 2 - deg a) * wt a + q = c at h ⊢
  obtain ⟨Λ, hΛ, large⟩ := exists_pos_lt_mul (pow_pos pos 2) (c + ε)
  filter_upwards [h Λ hΛ.le _ (half_pos pos), eventually_gt_atTop 0] with N h Npos
  obtain ⟨M, hM, h⟩ := exists_penalisedHeightLE_pi (c := N ^ 2 * (c + ε)) (h.trans_lt (by gcongr; linarith))
  refine ⟨M, hM, fun m dvd V hV => ?_⟩
  obtain ⟨y, D, hy, le⟩ := h m dvd
  have hE : Uniform fun o i => (fun _ => V o i : Box fun _ : Unit => z * N) :=
    hV.comp (.of_bijective (Equiv.piCongrRight fun _ => (Equiv.funUnique Unit _).symm).bijective)
  have eq := (Full.pi fun _ : Fin m => full_box (X := X) fun _ : Unit => fits N).2
  rw [← zeta_equiv (Equiv.prodPUnit (Fin m)).symm] at eq
  rw [boxPoint, ← eq, ← CenteredFamily.dist_apply _ _ fun o i _ => V o i, zeta_apply _ _ hE] at le
  simp only [Function.comp_def, Box.val, Int.cast_natCast] at le
  refine ((hy fun o i _ => V o i).of_dist_le (le_of_sq_le_sq ?_ (by positivity))).mono (zero_add _).le
    ((le_add_of_nonneg_right (by positivity)).trans (le.trans (mul_assoc ..).ge))
  refine le_of_mul_le_mul_left (a := Λ * N) ((le_add_of_nonneg_left hy.nonneg).trans (le.trans ?_)) (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linear_combination (m * N ^ 2 : ℝ) * large.le

end FontaineMazurTheory.Heights
