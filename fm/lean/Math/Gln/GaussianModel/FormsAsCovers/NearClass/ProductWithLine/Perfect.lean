import Gln.GaussianModel.AllRanks.Variety.Product

noncomputable section

namespace FormsAsCovers.Near.Line
open Grand Grand.Variety GaussianFoundations.Laurent QuaternionForms Set Filter Topology
open Toric (lin)
open scoped Pointwise
variable {K F : Type} [OpField K] [OpField F] [Consts K F] {Λ : ℝ} {a b : ℚ}

variable (K F) in
structure Variable where
  x : AddChar ℚ F
  fixed (g : 𝔖) (φ) : g • x φ = x φ
  free (S : Finset ℚ) (y : F) : .ofReal S.card ≤ Rk (.span Kᵐᵒᵖ (x '' S)) (ideal K y) + S.card * .ofReal ‖y‖

theorem val_rat (G : Val ℚ) (q : ℚ) : G q = q * G 1 := by simpa using Val.map_rat G q 1

def order : Val ℚ := (Rat.castHom ℝ).toAddMonoidHom

@[simp] theorem order_apply : order a = a := rfl

theorem le_interval (l : a ≤ b) {φ : ℚ} : (∀ G : Val ℚ, G φ ≤ (lin a ⊔ lin b) G) ↔ φ ∈ Icc a b := by
  refine ⟨fun h => ⟨by simpa [l] using h (-order), by simpa [l] using h order⟩, fun ⟨x, y⟩ G => ?_⟩
  rw [Pi.sup_apply, Toric.lin_apply, Toric.lin_apply, val_rat G φ, val_rat G a, val_rat G b]
  exact le_max_iff.2 ((le_total (G 1) 0).imp (mul_le_mul_of_nonpos_right (mod_cast x)) (mul_le_mul_of_nonneg_right (mod_cast y)))

theorem exists_interval {D : Val ℚ → ℝ} (p : IsPolytope D) : ∃ a b, a ≤ b ∧ D = lin a ⊔ lin b := by
  obtain ⟨s, n, rfl⟩ := p
  have l := s.min'_le_max' n
  exact ⟨_, _, l, funext fun G => (Finset.sup'_le _ _ fun φ m => (le_interval l).2 ⟨s.min'_le φ m, s.le_max' φ m⟩ G).antisymm
    (max_le (Finset.le_sup' G (s.min'_mem n)) (Finset.le_sup' G (s.max'_mem n)))⟩

theorem interval_add (l : a ≤ b) {t : ℚ} (p : 0 ≤ t) : lin a ⊔ lin b + (t : ℝ) • (fun G : Val ℚ => |G 1|) = lin (a - t) ⊔ lin (b + t) := funext fun G => by
  simp only [Pi.add_apply, Pi.sup_apply, Pi.smul_apply, Toric.lin_apply, smul_eq_mul]
  rw [val_rat G a, val_rat G b, val_rat G (a - t), val_rat G (b + t)]
  have x : (a : ℝ) ≤ b := mod_cast l
  have y : ((a - t : ℚ) : ℝ) ≤ (b + t : ℚ) := Rat.cast_le.2 (by linarith)
  obtain z | z := le_total 0 (G 1)
  · rw [max_eq_right (by gcongr), max_eq_right (mul_le_mul_of_nonneg_right y z), abs_of_nonneg z]; push_cast; ring
  · rw [max_eq_left (mul_le_mul_of_nonpos_right x z), max_eq_left (mul_le_mul_of_nonpos_right y z), abs_of_nonpos z]; push_cast; ring

def steps (n : ℕ) (m k : ℤ) : Finset ℚ := (Finset.Icc m k).image fun j : ℤ => (j / n : ℚ)

theorem mem_steps {n m k} : a ∈ (steps n m k : Set ℚ) ↔ ∃ j : ℤ, (m ≤ j ∧ j ≤ k) ∧ j / n = a := by simp [steps]

theorem eventually_grid (φ : ℚ) : ∀ᶠ i : ℕ in late, ∃ j : ℤ, j / i.factorial = φ := Nat.hyperfilter_le_atTop <| (eventually_ge_atTop φ.den).mono fun i l =>
  let ⟨c, e⟩ := Nat.dvd_factorial φ.den_pos l
  ⟨φ.num * c, (div_eq_iff (by positivity)).2 (by simp [e, ← mul_assoc])⟩

namespace Variable
variable (V : Variable K F)

theorem excess_eq (S : Finset ℚ) (p : 0 < Λ) : excess K Λ (V.x '' S) ∅ = min 1 (S.card / Λ) := by
  refine le_antisymm (le_min excess_le_one ((excess_le (y := 0) (r := S.card / Λ) (by positivity) ?_).trans (by simp))) (le_excess fun y r z l => ?_)
  · rw [mul_div_cancel₀ _ p.ne', ENNReal.ofReal_natCast]
    generalize _ ⊔ ideal K (0 : F) = Y
    induction S using Finset.induction with
    | empty => simp
    | insert a S n ih =>
      rw [Finset.coe_insert, image_insert_eq, Submodule.span_insert, Finset.card_insert_of_notMem n, Nat.cast_succ, add_comm]
      exact (Rk.sup_le_add ..).trans (add_le_add ((Rk_span_le_norm (a := (1 : K)) (by simp)).trans (ENNReal.ofReal_le_one.2 (rank_le_one _))) ih)
  have := (V.free S y).trans (add_le_add (le_of_eq_of_le (by simp) l) le_rfl)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  have o := rank_le_one y
  have n := norm_nonneg y
  obtain k | k := le_total Λ S.card
  · exact min_le_of_left_le (le_of_mul_le_mul_left (by nlinarith) p)
  · exact min_le_of_right_le ((div_le_iff₀ p).2 (by nlinarith))

theorem excess_steps {n m k} (z : 0 < n) (l : m ≤ k) (p : 0 < Λ) : excess K Λ (V.x '' steps n m k) ∅ = min 1 ((k + 1 - m) / Λ) := by
  rw [V.excess_eq _ p, steps, Finset.card_image_of_injective _ fun _ _ => by simp [z.ne']]
  congr 2; exact_mod_cast Int.card_Icc_of_le m k (by omega)

theorem move_x (J φ) : move J (V.x φ) = V.x φ := let ⟨_, e⟩ := exists_move_eq J (V.x φ); e.trans (V.fixed ..)

theorem tens_x (S T) : tens (V.x '' S) (V.x '' T) ⊆ V.x '' (S + T) := tens_subset.2 <| by
  rintro _ ⟨a, m, rfl⟩ _ ⟨b, n, rfl⟩
  exact ⟨_, add_mem_add m n, (V.x.map_add_eq_mul ..).trans (congrArg₂ _ (V.move_x ..).symm (V.move_x ..).symm)⟩

theorem exists_ray {n m : ℕ} (z : 0 < n) (pos : 0 < m) {δ : ℝ} (p : 0 < δ) : ∃ R : Ray K F 2 m δ, R.prod ⊆ V.x '' steps n 0 (2 * m) := by
  let b (q : ℕ × ℕ) : ℕ := if q.2 < 2 ^ q.1 then m / 4 ^ q.1 else 0
  refine ⟨⟨fun q => V.x '' steps n 0 (b q), fun q => ⟨0, mem_steps.2 ⟨0, by simp⟩, by simp⟩, fun _ => toFinite _, ((finite_Iic m).prod (finite_Iic m)).subset fun q h => ?_,
    ?_, fun {l k} h => ?_⟩, ?_⟩
  · have : b q ≠ 0 := fun e => h (by simp [e, steps, ← singleton_one])
    have x := q.1.lt_two_pow_self
    have y : 2 ^ q.1 ≤ 4 ^ q.1 := by gcongr; simp
    simp [b] at this
    exact ⟨show q.1 ≤ m by omega, show q.2 ≤ m by omega⟩
  · rintro _ _ - _ ⟨a, -, rfl⟩ _ -; exact .of_fixed (V.fixed · a)
  · rw [V.excess_steps z (by positivity) (by positivity), min_eq_left]
    · exact sub_le_self _ (by positivity)
    rw [one_le_div (by positivity), div_le_iff₀' (by positivity), pow_mul, show b (l, k) = m / 4 ^ l by simp [b, h], Int.cast_natCast]
    norm_num; exact_mod_cast (Nat.lt_mul_div_succ m (by positivity)).le
  rintro s ⟨L, nodup, h⟩
  obtain ⟨j, l, rfl⟩ : ∃ j : ℤ, (0 ≤ j ∧ j ≤ ((L.map b).sum : ℕ)) ∧ V.x (j / n) = s := by
    clear nodup
    induction L generalizing s with
    | nil => exact ⟨0, by simpa [eq_comm] using h⟩
    | cons q L ih =>
      rw [List.map_cons, List.prod_cons] at h
      obtain ⟨_, ⟨_, k, rfl⟩, s, h, rfl⟩ := h
      obtain ⟨⟨i, x, rfl⟩, j, y, rfl⟩ := And.intro (mem_steps.1 k) (ih h)
      exact ⟨i + j, by rw [List.map_cons, List.sum_cons]; omega, by simp [add_div, AddChar.map_add_eq_mul]⟩
  suffices ((L.map b).sum : ℕ) ≤ (2 * m : ℝ) from ⟨_, mem_steps.2 ⟨j, ⟨l.1, l.2.trans (mod_cast this)⟩, rfl⟩, rfl⟩
  grw [← List.sum_toFinset b nodup, Finset.sum_le_sum_of_subset Finset.subset_product, Finset.sum_product, Nat.cast_sum]
  refine (Finset.sum_le_sum fun l _ => ?_).trans (sum_le_hasSum _ (fun _ _ => by positivity) (hasSum_geometric_two.mul_right (m : ℝ)))
  dsimp only [b]
  grw [← Finset.sum_filter, Finset.sum_le_sum_of_subset (t := .range (2 ^ l)) fun _ m => Finset.mem_range.2 (Finset.mem_filter.1 m).2,
    Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.cast_mul, Nat.cast_div_le]
  push_cast
  rw [mul_div_left_comm, ← div_pow, mul_comm]; norm_num

variable [HasPoints K F]

abbrev pads : Pads K ℚ where
  F := F
  finite := inferInstance
  x := V.x
  smul_x := V.fixed
  H G := |G 1|
  polytope := isPolytope_abs _
  absorbs φ := ⟨|(φ : ℝ)| + 1, by positivity, fun G => by rw [val_rat G φ]; exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; simp)⟩
  grid i := .zmultiples (i.factorial : ℚ)⁻¹
  mem_grid φ := (eventually_grid φ).mono fun _ ⟨j, e⟩ => ⟨j, by simpa [div_eq_mul_inv] using e⟩
  finite_grid i D := (steps i.factorial ⌈-D (-order) * i.factorial⌉ ⌊D order * i.factorial⌋).finite_toSet.subset <| by
    rintro _ ⟨⟨j, rfl⟩, h⟩
    refine mem_steps.2 ⟨j, ⟨Int.ceil_le.2 ((le_div_iff₀ (by positivity)).1 (neg_le.1 ?_)), Int.le_floor.2 ((div_le_iff₀ (by positivity)).1 ?_)⟩, by simp [div_eq_mul_inv]⟩
    exacts [by simpa [div_eq_mul_inv] using h (-order), by simpa [div_eq_mul_inv] using h order]
  base _ := 1
  finite_base _ := finite_one
  κ := Nat.factorial
  κ_pos := Nat.factorial_pos
  κ_top := (tendsto_atTop_mono Nat.self_le_factorial tendsto_id).mono_left Nat.hyperfilter_le_atTop

theorem pad_eq {i} {m k : ℤ} (l : a ≤ b) (x : m / i.factorial = a) (y : k / i.factorial = b) : V.pads.pad (lin a ⊔ lin b) i = V.x '' steps i.factorial m k := by
  refine (mul_one _).trans (congrArg _ (Set.ext fun φ => ?_))
  have p : (0 : ℚ) < i.factorial := by positivity
  rw [mem_steps, mem_ofPred_eq, le_interval l, ← x, ← y]
  simp only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, ← div_eq_mul_inv, ← exists_and_right]
  exact exists_congr fun j => and_comm.trans (and_congr_left fun e => by simp [← e, div_le_div_iff_of_pos_right p])

theorem isStable (l : a ≤ b) : IsStable K late V.pads.κ (V.pads.pad (lin a ⊔ lin b)) (b - a) := fun Λ p => by
  have := (tendsto_const_nhds (x := (1 : ℝ))).min ((((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp V.pads.κ_top).const_add (b - a : ℝ)).div_const Λ)
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_grid a, eventually_grid b] with i ⟨m, x⟩ ⟨k, y⟩
  have z : (0 : ℚ) < i.factorial := by positivity
  rw [V.pad_eq l x y, V.excess_steps i.factorial_pos (by simpa [← x, ← y, div_le_div_iff_of_pos_right z] using l) (by positivity), ← x, ← y]
  congr 1; dsimp; push_cast; field_simp; ring

theorem smul_H {t : ℚ} (p : 0 ≤ t) : (t : ℝ) • V.pads.H = lin (-t) ⊔ lin t := by simpa using interval_add (le_refl 0) p

theorem axioms : V.pads.Axioms := by
  refine ⟨fun t p => ⟨_, by simpa using p, V.smul_H p.le ▸ V.isStable (neg_le_self p.le)⟩, fun U m => mem_map.2 (univ_mem' fun _ => V.pads.one_mem_sections m), fun {U} m n δ p => ?_⟩
  obtain ⟨t, pt, ε, pε, h⟩ := V.pads.exists_basis m
  obtain ⟨q, lt⟩ := exists_nat_gt (2 / t)
  have pq : 0 < q := Nat.cast_pos.1 (lt_trans (by positivity) lt)
  refine ⟨2, (2 * n * q + 3) / δ, .of_forall fun i => ?_⟩
  have one : (1 : ℝ) ≤ i.factorial := mod_cast i.factorial_pos
  obtain ⟨R, sub⟩ := V.exists_ray (mul_pos pq i.factorial_pos) i.factorial_pos p
  refine ⟨_, one, R, h _ ((toFinite _).subset sub) ?_, ?_⟩
  · filter_upwards [(steps (q * i.factorial) 0 (2 * i.factorial)).eventually_all.2 fun φ _ => V.pads.mem_grid φ] with k grid
    refine (excess_eq_zero (.trans ?_ Submodule.subset_span)).trans_le pε.le
    refine (tens_mono sub (mul_one _).le).trans ((V.tens_x ..).trans ?_)
    rintro _ ⟨_, ⟨φ, m, ψ, ⟨g, l⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, ⟨φ + ψ, ⟨add_mem (grid φ m) g, fun G => ?_⟩, rfl⟩, 1, rfl, mul_one _⟩, V.move_x ..⟩
    suffices G φ ≤ t * |G 1| by have := l G; dsimp at this ⊢; rw [map_add]; linarith
    obtain ⟨j, ⟨x, y⟩, rfl⟩ := mem_steps.1 m
    replace y : (j : ℝ) ≤ 2 * i.factorial := mod_cast y
    rw [val_rat]; push_cast
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).2 ?_) (abs_nonneg _))
    nlinarith [(div_lt_iff₀ pt).1 lt]
  rw [← Rat.cast_natCast (α := ℝ) n, V.smul_H n.cast_nonneg, V.pad_eq (m := -(n * i.factorial)) (k := n * i.factorial) (by simp) (by push_cast; field_simp) (by push_cast; field_simp)]
  refine (excess_mono le_rfl ((tens_mono le_rfl sub).trans ((V.tens_x ..).trans (image_mono ?_))) le_rfl).trans
    ((V.excess_steps (m := -(n * i.factorial) * q) (k := n * i.factorial * q + 2 * i.factorial) (mul_pos pq i.factorial_pos)
      (by rw [neg_mul]; exact (neg_nonpos.2 (by positivity)).trans (by positivity)) (by positivity)).trans_le (min_le_of_right_le ?_))
  · rintro _ ⟨φ, a, ψ, b, rfl⟩
    obtain ⟨⟨j, x, rfl⟩, k, y, rfl⟩ := And.intro (mem_steps.1 a) (mem_steps.1 b)
    exact mem_steps.2 ⟨j * q + k, by constructor <;> nlinarith only [x, y, Int.natCast_nonneg q], by push_cast; field_simp⟩
  · rw [div_le_iff₀ (by positivity), ← mul_assoc, mul_div_cancel₀ _ p.ne']; push_cast; linarith

theorem vol_eq (l : a ≤ b) : V.pads.vol (lin a ⊔ lin b) = b - a := by
  have := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add (b - a : ℝ)
  rw [add_zero] at this
  refine tendsto_nhds_unique ((V.axioms.tendsto_dim _).comp tendsto_inv_nat) (this.congr fun n => ?_)
  have p : (0 : ℚ) ≤ (n : ℚ)⁻¹ := by positivity
  have k : a - (n : ℚ)⁻¹ ≤ b + (n : ℚ)⁻¹ := by linarith
  have e := interval_add l p
  push_cast at e
  rw [Function.comp, e, Pads.dim, Pads.Rk_space (V.isStable k), ENNReal.toReal_ofReal (sub_nonneg.2 (Rat.cast_le.2 k))]; push_cast; ring

end Variable

variable (K) in
theorem exists_line [Algebra ℚ K] : ∃ X : Variety K ℚ 1, excess K 1 (1 : Set X.F) ∅ = 1 ∧ ∀ a b : ℚ, a ≤ b → X.vol (lin a ⊔ lin b) = b - a := by
  obtain ⟨F, _, _, _, ⟨V⟩⟩ : ∃ (F : Type) (_ : OpField F) (_ : Consts K F), HasPoints K F ∧ Nonempty (Variable K F) := by
    let : Consts K K := ⟨.id K⟩
    have : HasPoints K K :=
      { out := fun g T x c f => OpField.swaps g T x c f
        points := ⟨Unit, pure (), fun _ => id, fun a => by simp [show emb K K a = a from rfl], by simp, by simp, by simp, fun s => lies_pi.2 fun _ => Nominal.lies _⟩ }
    obtain ⟨F, _, ⟨c⟩, ⟨c'⟩, x, h, e, f, l⟩ := exists_variables K K ℚ
    obtain rfl : c' = c := DFunLike.ext _ _ e
    let : Consts K F := ⟨c'⟩
    exact ⟨F, _, _, h, ⟨x, f, fun S y => by simpa using l S 1 y⟩⟩
  obtain ⟨Y, e⟩ := Toric.IsValuation.exists_numbers (d := 1) (v := fun D => D order + D (-order)) ⟨fun _ _ => by simp; ring, fun _ _ _ => by simp only [Pi.add_apply]; ring⟩
    (fun _ _ _ _ l => add_le_add (l _) (l _)) fun D _ => ⟨|D order + D (-order)|, fun t p => by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]; rw [abs_mul, abs_of_pos (mod_cast p), pow_one, mul_comm]⟩
  refine ⟨⟨V.pads, V.axioms, Y, fun p => ?_⟩, by simpa [← singleton_one] using V.excess_eq {0} one_pos, fun _ _ => V.vol_eq⟩
  obtain ⟨a, b, l, rfl⟩ := exists_interval p
  rw [e _ p, V.vol_eq l]; simp [l, sub_eq_add_neg]

end FormsAsCovers.Near.Line
