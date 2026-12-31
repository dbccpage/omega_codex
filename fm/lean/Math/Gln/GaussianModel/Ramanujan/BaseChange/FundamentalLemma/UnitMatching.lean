import Gln.GaussianModel.Ramanujan.BaseChange.FundamentalLemma.JacquetInversion

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Lemma
open NumberField MeasureTheory GaussianFoundations.Ideles Matrix Filter Topology Metric Quadratic
attribute [-simp] Valued.toNormedField.norm_le_iff Valued.toNormedField.norm_lt_iff Valued.toNormedField.norm_le_one_iff
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {ψ : AddChar (Loc v) ℂ} {c : Loc v} {Φ Φ' : Mat n (Loc v) → ℂ}
  {t : Fin n → (Loc v)ˣ} {X Y : Mat n (Loc v)} {d : ℤ}

theorem orbital_eq : orbital ψ c Φ (fun i => t i) = orb ψ c Φ t := by
  let e : (Above n ⊕ Above n → Loc v) ≃ₜ+ (Above n → Quad c) :=
    { toEquiv := Compare.pairs c
      map_add' _ _ := by ext : 2 <;> simp [Compare.pairs_apply, pair]; ring
      continuous_toFun := by simp only [Compare.pairs]; fun_prop
      continuous_invFun := continuous_pi (by rintro (p | p) <;> simp only [Compare.pairs, Sum.elim_inl, Sum.elim_inr] <;> fun_prop) }
  have k (y) : e y = fun p => pair c (y (.inl p)) (y (.inr p)) := rfl
  have : e ⁻¹' closedBall 0 1 = closedBall 0 1 := Set.ext fun y => by simp [pi_norm_le_iff_of_nonneg, norm_first_le, k, forall_and]
  have a (F : (Above n → Quad c) → ℂ) : ∫ y, F y = ∫ y, F (e y) := by
    rw [integral_equiv e volume_one]; simp [this, Measure.real, volume_pi_closedBall, volume_ball]
  rw [orb, a, orbital]
  simp only [k, simple, map_sum]; congr! 6; simp [QuadraticAlgebra.trace_def, pair]; ring

theorem coe_minors : (minors t).1 = minors fun i => (t i).1 := by simp [minors]

theorem disc_orbit (y : Above n → Quad c) : disc c (move (upper y).1 (unitDiagonal t)) = (∏ i, t i).1 := by simp [disc_move, disc_diagonal]

theorem orb_congr {z : ℂ} (e : ∀ X, disc c X = (∏ i, t i).1 → Φ X = z * Φ' X) : orb ψ c Φ t = z * orb ψ c Φ' t := by
  simp only [orb, e _ (disc_orbit _), mul_assoc, integral_const_mul]

theorem exists_of_orb (ne : orb ψ c Φ t ≠ 0) : ∃ y : Above n → Quad c, Φ (move (upper y).1 (unitDiagonal t)) ≠ 0 := by contrapose! ne; simp [orb, ne]

theorem orb_sum (s : SelfDual ψ) {ι : Type} {Φ : ι → Mat n (Loc v) → ℂ} (h : ∀ i, Step (Φ i)) (S : Finset ι) (k : ι → ℂ) :
    orb ψ c (fun X => ∑ i ∈ S, k i * Φ i X) t = ∑ i ∈ S, k i * orb ψ c (Φ i) t := by
  simp only [orb, Finset.sum_mul, mul_assoc, ← integral_const_mul]
  exact integral_finsetSum _ fun i _ => (((h i).comp (proper_orb t)).mul (constant_char s (g := fun y : Above n → Quad c => -(simple y).trace))).integrable.const_mul _

open Classical in
def whole (X : Mat n (Loc v)) : ℂ := if Whole X then 1 else 0

@[simp] theorem whole_eq_zero : whole X = 0 ↔ ¬Whole X := by simp [whole]

theorem Whole.period (w : Whole Y) : whole (X + Y) = whole X := by
  classical
  exact if_congr ⟨fun h i j => by simpa using norm_sub_le_of (h i j) (w i j), fun h i j => norm_add_le_of (h i j) (w i j)⟩ rfl rfl

theorem step_whole : Step (whole (n := n) (v := v)) := by
  have : IsOpen {X : Mat n (Loc v) | Whole X} := by rw [whole_eq]; exact IsUltrametricDist.isOpen_closedBall (0 : Fin n → Fin n → Loc v) one_ne_zero
  exact ⟨(LocallyConstant.charFn ℂ ⟨isCompact_whole.isClosed, this⟩).2, .intro isCompact_whole fun _ => whole_eq_zero.2⟩

theorem basic_eq : basic c X = (if ‖disc c X‖ = 1 then 1 else 0) * whole X := by simp [basic, whole, Whole, ite_and]

theorem step_basic : Step (basic (n := n) c) := by
  simp only [funext fun X => basic_eq (n := n) (c := c) (X := X), mul_comm _ (whole _)]
  refine step_whole.mul ?_
  convert (LocallyConstant.charFn ℂ (IsUltrametricDist.isClopen_sphere (0 : Loc v) one_ne_zero)).2.comp_continuous (f := disc (n := n) c) (by unfold disc; fun_prop)
  classical simp [LocallyConstant.coe_charFn, Set.indicator_apply]

theorem step_move (h : Step Φ) (g : GL (Fin n) (Quad c)) : Step fun X => Φ (move g.1 X) :=
  h.comp (proper_of_leftInverse (move g⁻¹.1) (by fun_prop) (by fun_prop) fun _ => Compare.move_inv_move g)

def quadraticIntegers₂ (l : ‖c‖ ≤ 1) : Subring (Quad c) where
  carrier := {z | ‖z‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp [norm_quad_le, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  neg_mem' := by simp
  add_mem' p q := (IsUltrametricDist.norm_add_le_max ..).trans (max_le p q)
  mul_mem' p q := by
    obtain ⟨⟨a, b⟩, x, y⟩ := And.intro (norm_quad_le.1 p) (norm_quad_le.1 q)
    simp only [Set.mem_ofPred, norm_quad_le, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, one_mul]
    exact ⟨norm_add_le_of (norm_mul_le_of a x) (norm_mul_le_of (norm_mul_le_of l b) y),
      norm_add_le_of (norm_add_le_of (norm_mul_le_of a y) (norm_mul_le_of b x)) (norm_mul_le_of b y)⟩

theorem whole_herm : Whole X ↔ ∀ i j, ‖herm c X i j‖ ≤ 1 := by simp +contextual [Whole, herm, norm_first_le, iff_def]

theorem Whole.disc (w : Whole X) (l : ‖c‖ ≤ 1) : ‖disc c X‖ ≤ 1 := (norm_quad_le.1 (show _ ∈ quadraticIntegers₂ l by
  rw [det_apply']; exact sum_mem fun _ _ => mul_mem (intCast_mem ..) (prod_mem fun _ _ => whole_herm.1 w ..))).1

theorem Whole.move (w : Whole X) (l : ‖c‖ ≤ 1) {g : Mat n (Quad c)} (m : ∀ i j, ‖g i j‖ ≤ 1) : Whole (move g X) := (whole_herm (c := c)).2 fun i j => by
  rw [herm_move]
  exact (quadraticIntegers₂ l).sum_mem fun _ _ => mul_mem ((quadraticIntegers₂ l).sum_mem fun k _ => mul_mem
    (norm_first_le.2 (by simpa [first] using (norm_first_le.1 (m k i)).symm)) (whole_herm.1 w ..)) (m ..)

theorem part_eq {k} (l : k ≤ n) (f : Fin n → ℤ) : part f k = ∑ i, f (Fin.castLE l i) :=
  (Finset.sum_bij (fun i _ => Fin.castLE l i) (by simp) (by simp) (fun i m => ⟨⟨i, by simpa using m⟩, by simp⟩) fun _ _ => rfl).symm

theorem norm_minor {k} (l : k ≤ n) (y : Above n → Quad c) :
    ‖disc c ((move (upper y).1 (unitDiagonal t)).submatrix (Fin.castLE l) (Fin.castLE l))‖ = (pnorm v : ℝ) ^ (-part (val ∘ t) k) := by
  rw [Compare.minor_move, submatrix_diagonal _ _ (Fin.castLE_injective l), disc_diagonal, part_eq l]
  simpa using norm_val (∏ i, t (Fin.castLE l i))

theorem pnorm_le {a b : ℤ} : (pnorm v : ℝ) ^ a ≤ (pnorm v : ℝ) ^ b ↔ a ≤ b := zpow_le_zpow_iff_right₀ (one_lt_pnorm' v)

variable (ψ c) in
structure Sharp (d : ℤ) (Φ : Mat n (Loc v) → ℂ) : Prop where
  step : Step Φ
  le : ∀ X, Φ X ≠ 0 → Whole X ∧ ‖disc c X‖ ≤ (pnorm v : ℝ) ^ (-d)
  dual : ∀ Y, four ψ c Φ Y ≠ 0 → ‖disc c Y‖ ≤ (pnorm v : ℝ) ^ d

theorem Sharp.le_sum (h : Sharp ψ c d Φ) (ne : orb ψ c Φ t ≠ 0) : d ≤ ∑ i, val (t i) := (exists_of_orb ne).elim fun y k => by
  simpa only [disc_orbit, norm_val, pnorm_le, val_prod, neg_le_neg_iff] using (h.le _ k).2

variable (u : Unramified ψ c)
include u

theorem Sharp.sum {ι : Type} {Φ : ι → Mat n (Loc v) → ℂ} {S : Finset ι} (h : ∀ i ∈ S, Sharp ψ c d (Φ i)) (k : ι → ℂ) :
    Sharp ψ c d fun X => ∑ i ∈ S, k i * Φ i X := by
  refine ⟨?_, fun X ne => ?_, fun Y ne => ?_⟩
  · rw [← Finset.sum_fn]; exact (steps _).sum_mem fun i m => (steps _).smul_mem (k i) (h i m).1
  · obtain ⟨i, m, ne⟩ := S.exists_ne_zero_of_sum_ne_zero ne
    exact (h i m).le X (right_ne_zero_of_mul ne)
  simp only [four, Finset.sum_mul, mul_assoc] at ne
  rw [integral_finsetSum _ fun i m => ((h i m).1.mul (constant_char u.1)).integrable.const_mul _] at ne
  obtain ⟨i, m, ne⟩ := S.exists_ne_zero_of_sum_ne_zero ne
  rw [integral_const_mul] at ne
  exact (h i m).dual Y (right_ne_zero_of_mul ne)

theorem sharp_move (g : GL (Fin n) (Quad c)) (m : ∀ i j, ‖g.1 i j‖ ≤ 1) (e : ‖g.1.det.norm‖ = (pnorm v : ℝ) ^ (-d)) :
    Sharp ψ c d fun X => whole (move g⁻¹.1 X) := by
  have pos := zpow_pos (pnorm_pos v)
  refine ⟨step_move step_whole _, fun X ne => ?_, fun Y ne => ?_⟩
  · have w := not_not.1 (whole_eq_zero.not.1 ne)
    rw [← Compare.move_inv_move (X := X) g⁻¹, inv_inv, disc_move, norm_mul, e]
    exact ⟨w.move u.2 m, mul_le_of_le_one_right (pos _).le (w.disc u.2)⟩
  have := (whole_of_dot u (Y := move g.1ᴴ Y) fun X w => by
    rw [← dot_move, four_period ne fun _ => by rw [move_add, Compare.move_inv_move, w.period]]).disc u.2
  rwa [disc_move, det_conjTranspose, QuadraticAlgebra.norm_star, norm_mul, e, _root_.zpow_neg, inv_mul_le_one₀ (pos _)] at this

omit u in
theorem Sharp.le_dual (h : Sharp ψ c d Φ) (ne : oppositeOrbitalIntegral ψ c (four ψ c Φ) t ≠ 0) : -d ≤ ∑ i, val (t i) := by
  obtain ⟨y, k⟩ : ∃ y : Above n → Quad c, four ψ c Φ (move (upper y).1ᴴ (unitDiagonal t)) ≠ 0 := by contrapose! ne; simp [oppositeOrbitalIntegral, ne]
  rw [neg_le, ← pnorm_le (v := v), ← val_prod, ← norm_val]
  simpa [disc_move, disc_diagonal] using h.dual _ k

theorem Sharp.part_nonneg (h : Sharp ψ c d Φ) (ne : orb ψ c Φ t ≠ 0) (k) (l : k ≤ n) : 0 ≤ part (val ∘ t) k := (exists_of_orb ne).elim fun y m => by
  rw [← neg_nonpos, ← pnorm_le (v := v), ← norm_minor l y, zpow_zero]
  exact Whole.disc (fun _ _ => (h.le _ m).1 ..) u.2

variable (ψ c) in
def Match (Φ Φ' : Mat n (Loc v) → ℂ) (t : Fin n → (Loc v)ˣ) : Prop := orb ψ c Φ t = sign c (minors t).1 * orb ψ 0 Φ' t

theorem Sharp.matches (h : Sharp ψ c d Φ) (h' : Sharp ψ 0 d Φ')
    (z : ∀ l : Fin n → ℤ, Monotone l → 0 ≤ l → ∑ i, l i = d → ∃ t, val ∘ t = l ∧ Match ψ c Φ Φ' t) (t) : Match ψ c Φ Φ' t := by
  have e (t) : Match ψ c Φ Φ' t ↔ 1 * chi c (minors t) * orb ψ c Φ t - 1 * chi 0 (minors t) * orb ψ 0 Φ' t = 0 := by
    rw [Match, sub_eq_zero, one_mul, one_mul, ← mul_right_inj' (chi_ne_zero (c := c) (minors t)), ← mul_assoc]
    congr! 2
    rw [chi_apply, chi_apply, mul_right_comm, ← sq, sign_sq, sign_split ⟨0, by simp⟩]
  have or {a b x y : ℂ} (ne : a * x - b * y ≠ 0) : x ≠ 0 ∨ y ≠ 0 := by contrapose! ne; simp [ne]
  simp only [e] at z ⊢
  exact ((pair_four u h.1 1).sub u.1 (pair_four u.zero h'.1 1)).vanish u.1 (fun _ ne => (or ne).elim h.le_sum h'.le_sum)
    (fun _ ne => (or ne).elim h.le_dual h'.le_dual) (fun _ ne => (or ne).elim (h.part_nonneg u) (h'.part_nonneg u.zero)) z t

theorem orb_one : orb ψ c (whole (n := n)) 1 = 1 := by
  induction n with
  | zero => simp [orb, whole, Whole, simple, Measure.real, volume_pi]
  | succ n ih =>
    rw [show (1 : Fin (n + 1) → (Loc v)ˣ) = Fin.cons 1 1 from (Fin.cons_self_tail _).symm, orb_cons u step_whole]
    refine (congrArg (orb ψ c · 1) (funext fun Y : Mat n (Loc v) => ?_)).trans ih
    have (z : Fin n → Quad c) : whole (block 1 z (Y + outer z)) * ψ (-(head z).trace) = (closedBall 0 1).indicator (fun _ => whole Y) z := by
      have b (Y) : Whole (block 1 z Y) ↔ ‖z‖ ≤ 1 ∧ Whole Y := by
        simp [Whole, block, Fin.forall_fin_succ, pi_norm_le_iff_of_nonneg, norm_first_le, forall_and, and_assoc, and_left_comm]
      by_cases l : ‖z‖ ≤ 1
      swap; · simp [b, l]
      have k (i) := norm_first_le.1 ((norm_le_pi_norm z i).trans l)
      have w : Whole (outer z) := (whole_herm (c := c)).2 fun i j => herm_outer z i j ▸
        (quadraticIntegers₂ u.2).mul_mem (norm_first_le.2 (by simpa [first] using (k i).symm)) (norm_first_le.2 (k j))
      rw [u.1.eq_one, ← w.period (X := Y)]
      · by_cases a : Whole (Y + outer z) <;> simp [whole, b, l, a]
      obtain _ | n := n
      · simp [head]
      rw [norm_neg]; convert norm_add_le_of (k 0).1 (k 0).2 using 2; simp [head, first, QuadraticAlgebra.trace_def]; ring
    simp [reduce, this, integral_indicator_const _ measurableSet_closedBall, Measure.real, volume_one]

theorem match_whole (t) : Match ψ c (whole (n := n)) whole t := by
  have s {c} (u : Unramified ψ c) : Sharp ψ c 0 (whole (n := n)) := by
    simpa using sharp_move (d := 0) u (1 : GL (Fin n) _) (fun i j => show (if i = j then 1 else 0) ∈ quadraticIntegers₂ u.2 by split <;> simp) (by simp)
  refine (s u).matches u (s u.zero) (fun l _ pos z => ⟨1, ?_, by simp [Match, orb_one u, orb_one u.zero, minors, sign_unit]⟩) t
  ext; simp [(Fintype.sum_eq_zero_iff_of_nonneg pos).1 z]

theorem match_basic (t) : Match ψ c (basic (n := n) c) (basic 0) t := by
  have (c : Loc v) : orb ψ c (basic c) t = _ := orb_congr (z := if ‖(∏ i, t i).1‖ = 1 then 1 else 0) (Φ' := whole) fun X e => e ▸ basic_eq
  rw [Match, this, this, match_whole u t, mul_left_comm]

end RamanujanBound.Change.Lemma
