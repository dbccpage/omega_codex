import Gln.GaussianModel.Ramanujan.BaseChange.LocalHaarMeasure

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Quadratic
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology Metric
attribute [-simp] Valued.toNormedField.norm_le_one_iff Valued.toNormedField.norm_lt_one_iff Valued.toNormedField.norm_le_iff
variable {E : Type} [Field E] [NumberField E] {v : Place E}

section
variable {R S : Type} [CommRing R] [CommRing S] (c : R) (y z : Fin 2 → R)

def form : R := z 0 ^ 2 + z 0 * z 1 - c * z 1 ^ 2

def times : Matrix (Fin 2) (Fin 2) R := !![y 0, y 1; c * y 1, y 0 + y 1]

theorem det_times : (times c y).det = form c y := by simp [times, form]; ring

theorem form_times : form c (z ᵥ* times c y) = form c y * form c z := by simp [times, form, vecMul, dotProduct]; ring

theorem form_smul (t : R) : form c (t • z) = t ^ 2 * form c z := by simp [form]; ring

theorem map_form (f : R →+* S) : f (form c z) = form (f c) fun i => f (z i) := by simp [form]

@[fun_prop] theorem continuous_form [TopologicalSpace R] [IsTopologicalRing R] : Continuous (form c) := by unfold form; fun_prop

theorem form_surjective {k : Type} [Field k] [Finite k] {c : k} (u : 1 + 4 * c ≠ 0) (a) : ∃ z, form c z = a := by
  have := Fintype.ofFinite k
  by_cases two : ringChar k = 2
  · obtain ⟨x, rfl⟩ := FiniteField.isSquare_of_char_two two a
    exact ⟨![x, 0], by simp [form, sq]⟩
  obtain ⟨x, y, e⟩ := FiniteField.exists_root_sum_quadratic (Polynomial.degree_X_pow_sub_C two_pos a)
    (Polynomial.degree_C_mul_X_pow 2 (neg_ne_zero.2 u)) (FiniteField.odd_card_of_char_ne_two two)
  exact ⟨![x - y, 2 * y], by simp [form] at e ⊢; linear_combination e⟩

end

variable {c x y : Loc v}

theorem norm_add_le_of {r : ℝ} (p : ‖x‖ ≤ r) (q : ‖y‖ ≤ r) : ‖x + y‖ ≤ r := (IsUltrametricDist.norm_add_le_max ..).trans (max_le p q)

theorem norm_sub_le_of {r : ℝ} (p : ‖x‖ ≤ r) (q : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := (norm_sub_le_max ..).trans (max_le p q)

theorem norm_mul_le_of {r : ℝ} (p : ‖x‖ ≤ 1) (q : ‖y‖ ≤ r) : ‖x * y‖ ≤ r := (norm_mul_le_of_le p q).trans (one_mul r).le

theorem norm_eq_of_near (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  rw [← sub_add_cancel x y, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne, max_eq_right h.le]

theorem norm_root_le (l : ‖c‖ ≤ 1) (e : x * x = c + x) : ‖x‖ ≤ 1 := not_lt.1 fun h => by
  have := norm_add_le_of (l.trans h.le) (le_refl ‖x‖)
  rw [← e, norm_mul] at this; nlinarith

variable (v) in
theorem exists_residue : ∃ (O k : Type) (_ : CommRing O) (_ : Field k) (_ : Finite k) (_ : Nat.card k = v.asIdeal.absNorm) (ι : O →+* Loc v) (π : O →+* k),
    Function.Surjective π ∧ (∀ x, ‖x‖ ≤ 1 ↔ ∃ y, ι y = x) ∧ ∀ x, π x = 0 ↔ ‖ι x‖ < 1 :=
  ⟨_, _, _, inferInstance, inferInstance, residues_eq v, (v.adicCompletionIntegers E).subtype, IsLocalRing.residue (v.adicCompletionIntegers E), IsLocalRing.residue_surjective,
    fun x => ⟨fun l => ⟨⟨x, mem_integers.2 l⟩, rfl⟩, fun ⟨y, e⟩ => e ▸ mem_integers.1 y.2⟩, fun x => (IsLocalRing.residue_eq_zero_iff x).trans (isUnit_iff_norm v)⟩

theorem hensel (l : ‖c‖ ≤ 1) (h : ‖x‖ < 1) : ∃ s, s = x + c * s ^ 2 := by
  obtain ⟨s, m, least⟩ := (isCompact_closedBall (0 : Loc v) ‖x‖).exists_isMinOn ⟨0, by simp⟩ (f := fun s => ‖s - (x + c * s ^ 2)‖) (by fun_prop)
  rw [mem_closedBall_zero_iff] at m
  have m' : ‖x + c * s ^ 2‖ ≤ ‖x‖ := norm_add_le_of le_rfl (norm_mul_le_of l (sq s ▸ norm_mul_le_of (m.trans h.le) m))
  have a := isMinOn_iff.1 least _ (mem_closedBall_zero_iff.2 m')
  rw [show x + c * s ^ 2 - (x + c * (x + c * s ^ 2) ^ 2) = c * (s + (x + c * s ^ 2)) * (s - (x + c * s ^ 2)) by ring, norm_mul] at a
  refine ⟨s, by_contra fun ne => a.not_gt (mul_lt_of_lt_one_left (norm_sub_pos_iff.2 ne) ((norm_mul_le_of l (norm_add_le_of m m')).trans_lt h))⟩

theorem split_of_small (h : ‖c‖ < 1) : ∃ r, r * r = c + r :=
  (hensel (c := -1) (by simp) h).elim fun s e => ⟨-s, by linear_combination e⟩

theorem isSquare_of_near (odd : ‖(4 : Loc v)‖ = 1) (h : ‖x - 1‖ < 1) : IsSquare x := by
  obtain ⟨r, e⟩ := split_of_small (c := (x - 1) / 4) (by rwa [norm_div, odd, div_one])
  exact ⟨1 - 2 * r, by linear_combination -4 * e⟩

theorem exists_form_eq (l : ‖c‖ ≤ 1) (u : ‖1 + 4 * c‖ = 1) (e : ‖x‖ = 1) : ∃ z, form c z = x := by
  obtain ⟨y, near⟩ : ∃ y, ‖form c y - x‖ < 1 := by
    obtain ⟨O, k, _, _, _, -, ι, π, onto, lift, zero⟩ := exists_residue v
    obtain ⟨c, rfl⟩ := (lift c).1 l
    obtain ⟨x, rfl⟩ := (lift x).1 e.le
    obtain ⟨z, h⟩ := form_surjective (c := π c) (by simpa [map_ofNat, u] using zero (1 + 4 * c)) (π x)
    obtain ⟨z, rfl⟩ := onto.comp_left z
    exact ⟨fun i => ι (z i), by rwa [← map_form, ← map_sub, ← zero, map_sub, map_form, sub_eq_zero]⟩
  have one := (norm_eq_of_near (e ▸ near)).trans e
  have ne : form c y ≠ 0 := norm_pos_iff.1 (one ▸ one_pos)
  obtain ⟨s, k⟩ := hensel l (x := (x - form c y) / form c y) (by rwa [norm_div, one, div_one, norm_sub_rev])
  refine ⟨![1, s] ᵥ* times c y, ?_⟩
  rw [form_times, show form c ![1, s] = 1 + (x - form c y) / form c y by rw [form]; simp; linear_combination k]
  field_simp; ring

section
variable (l : ‖c‖ ≤ 1) (u : ‖1 + 4 * c‖ = 1) (no : ∀ r, r * r ≠ c + r)
include l u no

theorem norm_value (h : ‖x‖ ≤ 1) : ‖x * x - (c + x)‖ = 1 := by
  refine (norm_sub_le_of (norm_mul_le_of h h) (norm_add_le_of l h)).eq_of_not_lt fun lt => ?_
  have one : ‖(2 * x - 1) ^ 2‖ = 1 := u ▸ norm_eq_of_near (by
    rw [u, show (2 * x - 1) ^ 2 - (1 + 4 * c) = 4 * (x * x - (c + x)) by ring]
    exact (norm_mul_le_of (mod_cast norm_nat_le v 4) le_rfl).trans_lt lt)
  obtain ⟨r, e⟩ := split_of_small (c := -(x * x - (c + x)) / (2 * x - 1) ^ 2) (by rwa [norm_div, one, div_one, norm_neg])
  rw [← sub_eq_iff_eq_add, eq_div_iff (norm_pos_iff.1 (one ▸ one_pos))] at e
  exact no (x - (2 * x - 1) * r) (by linear_combination e)

theorem norm_form (z : Fin 2 → Loc v) : ‖form c z‖ = max ‖z 0‖ ‖z 1‖ ^ 2 := by
  rcases eq_or_ne (z 1) 0 with e | ne
  · simp [form, e]
  obtain ⟨x, e⟩ : ∃ x, z 0 = -x * z 1 := ⟨-(z 0 / z 1), by simp [ne]⟩
  rw [show form c z = (x * x - (c + x)) * z 1 ^ 2 by rw [form, e]; ring, e, norm_mul, norm_mul, norm_neg, norm_pow]
  rcases le_or_gt ‖x‖ 1 with h | h
  · rw [norm_value l u no h, one_mul, max_eq_right (mul_le_of_le_one_left (norm_nonneg _) h)]
  rw [max_eq_left (le_mul_of_one_le_left (norm_nonneg _) h.le), norm_eq_of_near (y := x * x), norm_mul]
  · ring
  rw [sub_sub_cancel_left, norm_neg, norm_mul]
  exact (norm_add_le_of (l.trans h.le) le_rfl).trans_lt (by nlinarith)

end

theorem sign_split (h : ∃ r, r * r = c + r) : sign c x = 1 := ite_eq_left (.inl h)

theorem sign_inert (no : ∀ r, r * r ≠ c + r) {k : ℤ} (e : ‖x‖ = (pnorm v : ℝ) ^ k) : sign c x = (-1) ^ k := by
  by_cases h : Even k
  · rw [h.neg_one_zpow]
    obtain ⟨j, rfl⟩ := h
    exact ite_eq_left (.inr ⟨(algebraMap E _ (uniformiser v))⁻¹ ^ j, by rw [e, norm_zpow, norm_inv, norm_uniformiser, inv_inv, sq, zpow_add₀ (pnorm_pos v).ne']⟩)
  rw [(Int.not_even_iff_odd.1 h).neg_one_zpow]
  refine ite_eq_right (not_or.2 ⟨not_exists.2 no, fun ⟨y, s⟩ => ?_⟩)
  obtain ⟨j, f⟩ := exists_norm_eq_zpow (y := y) (by rintro rfl; exact (zpow_pos (pnorm_pos v) k).ne' (by simpa [e] using s))
  rw [e, f, sq, ← zpow_add₀ (pnorm_pos v).ne'] at s
  exact h ⟨j, zpow_right_injective₀ (pnorm_pos v) (one_lt_pnorm' v).ne' s⟩

theorem sign_unit (e : ‖x‖ = 1) : sign c x = 1 := ite_eq_left (.inr ⟨1, by simpa⟩)

theorem sign_sq : sign c x ^ 2 = 1 := by unfold sign; split <;> simp

theorem sign_mul (p : x ≠ 0) (q : y ≠ 0) : sign c (x * y) = sign c x * sign c y := by
  by_cases h : ∃ r, r * r = c + r
  · simp [sign_split h]
  rw [not_exists] at h
  obtain ⟨j, a⟩ := exists_norm_eq_zpow p
  obtain ⟨k, b⟩ := exists_norm_eq_zpow q
  rw [sign_inert h a, sign_inert h b, ← zpow_add₀ (by simp), sign_inert h]
  rw [norm_mul, a, b, zpow_add₀ (pnorm_pos v).ne']

theorem sign_eq_of_mul (e : ‖x * y‖ = 1) : sign c x = sign c y := by
  have ne : x * y ≠ 0 := norm_pos_iff.1 (e ▸ one_pos)
  have a := (sign_mul (c := c) (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne)).symm.trans (sign_unit e)
  linear_combination sign c y * a - sign c x * sign_sq (c := c) (x := y)

end RamanujanBound.Change.Quadratic
