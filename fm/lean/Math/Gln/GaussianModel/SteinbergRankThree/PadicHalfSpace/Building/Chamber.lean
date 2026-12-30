import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Building.CanonicalWeight
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Building.GeneralPoints
import Mathlib.Data.Fin.Tuple.Sort

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal MatrixGroups Matrix
open Function Set Filter

variable [Datum] {x y z : Hs} {γ : GL (Fin 3) ℚ_[ℓ]} {K : ℝ≥0}

open Hs

namespace Hs

theorem mul_ell_le {a b : ℚ_[ℓ]} (h : ‖a‖₊ < ‖b‖₊) : ‖a‖₊ * ℓ ≤ ‖b‖₊ := by
  have p : 0 < ‖b‖ := h.pos
  have l := (Padic.norm_le_pow_iff_norm_lt_pow_add_one (a / b) (-1)).2 (by simpa using (div_lt_one p).2 h)
  rwa [norm_div, zpow_neg_one, div_le_iff₀ p, le_inv_mul_iff₀' (mod_cast ell_pos)] at l

theorem exists_form_le (z : Hs) (a) : ∃ i, ‖z.form a‖₊ ≤ ‖a i‖₊ * ‖z.vec i‖₊ :=
  (Finite.exists_max fun i => ‖a i‖₊ * ‖z.vec i‖₊).imp fun _ => nnnorm_form_le

theorem exists_orth (p : Polynomial (Polynomial Cl)) {r s : Cl} (m : r ≠ 0) (n : s ≠ 0) : ∃ z : Hs, z.Orth ∧ ‖z.vec 0‖₊ = ‖r‖₊ ∧ ‖z.vec 1‖₊ = ‖s‖₊ ∧
    ∀ i j, ‖(p.coeff j).coeff i‖₊ * ‖r‖₊ ^ i * ‖s‖₊ ^ j ≤ ‖p.evalEval (z.vec 0) (z.vec 1)‖₊ := by
  obtain ⟨x, y, a, b, o, h⟩ := exists_general_pair p r s
  refine ⟨⟨![x, y, 1], rfl, Fintype.linearIndependent_iff.2 fun c e i => ?_⟩, o, a, b, h⟩
  have l := o c i
  rw [e] at l; fin_cases i <;> simpa [a, b, m, n] using l

theorem Orth.spread_le (p : y.Orth) (q : z.Orth) (h : ∀ i j, ‖y.vec i‖₊ * ‖z.vec j‖₊ ≤ K * (‖z.vec i‖₊ * ‖y.vec j‖₊)) : spread y z ≤ K := by
  refine spread_le_iff.2 fun a b => ?_
  obtain ⟨⟨i, k⟩, j, l⟩ := And.intro (y.exists_form_le a) (z.exists_form_le b)
  grw [k, l, ← q a i, ← p b j, mul_mul_mul_comm, h]; exact le_of_eq (by ring)

theorem Orth.height_le (p : z.Orth) (h : ∀ i, ‖z.vec i‖₊ ≤ K) (k : ∀ i, 1 ≤ K * ‖z.vec i‖₊) : height z ≤ K :=
  height_le_iff.2 ⟨h, fun a => pi_nnnorm_le_iff.2 fun i => by grw [← p a i, mul_left_comm, ← k, mul_one]⟩

theorem Orth.spread_smul_eq_one (p : z.Orth) :
    spread (γ • z) z = 1 ↔ ∃ c, ‖γ.1.det‖₊ = c ^ 3 ∧ ∀ i j, ‖γ i j‖₊ * ‖z.vec j‖₊ ≤ c * ‖z.vec i‖₊ := by
  refine ⟨fun h => ⟨‖z.factor γ‖₊, ?_, fun i j => ?_⟩, fun ⟨c, d, h⟩ => ?_⟩
  · exact (eq_of_div_eq_one (by simpa [canon_smul] using canon_congr h)).symm
  · grw [p (γ i) j, ← z.form_single i, ← spread_eq_one.1 h (Pi.single i 1), form_single, nnnorm_vec_smul, mul_div_cancel₀ _ (factor_pos ..).ne']
  have l (i) := nnnorm_form_le (h i)
  have q : canon z * ∏ i, c * ‖z.vec i‖₊ = ‖γ.1.det‖₊ := by
    have := z.vec_pos 0; have := z.vec_pos 1
    simp [d, p.canon_eq, Fin.prod_univ_three]; field_simp
  have e (i) : ‖z.form (γ i)‖₊ = c * ‖z.vec i‖₊ := (l i).eq_of_not_lt fun k => (det_le_canon γ.1 z).not_gt <| q ▸
    mul_lt_mul_of_pos_left (Finset.prod_lt_prod₀ (fun i _ => row_pos γ z i) (fun i _ => l i) ⟨i, by simp, k⟩) (canon_pos z)
  have o : (γ • z).Orth := by rw [orth_smul, nnnorm_logForm, div_eq_iff (prod_row_pos ..).ne', ← q]; simp only [e]
  have n : c ≠ 0 := left_ne_zero_of_mul (e 0 ▸ (row_pos γ z 0).ne')
  exact (o.spread_le p (by simp [nnnorm_vec_smul, factor, e, n])).antisymm (one_le_spread ..)

end Hs

theorem mem_chamber : z ∈ chamber ↔ z.Orth ∧ (ℓ : ℝ≥0)⁻¹ ≤ ‖z.vec 0‖₊ ∧ ‖z.vec 0‖₊ ≤ ‖z.vec 1‖₊ ∧ ‖z.vec 1‖₊ ≤ 1 := by
  simp only [chamber, nnnorm_smul]; rfl

theorem Hs.orth_of_mem (h : z ∈ chamber) : z.Orth := (mem_chamber.1 h).1

theorem mem_region_zero_iff_orth : z ∈ region Hs 0 ↔ z.Orth ∧ ‖z.vec 0‖₊ = 1 ∧ ‖z.vec 1‖₊ = 1 := by
  refine ⟨fun h => by simp [Orth, nnnorm_vec_eq_one h, mem_region_zero.1 h, nnnorm_le_pi_nnnorm], fun ⟨o, a, b⟩ => ?_⟩
  refine mem_region_iff_height.2 (o.height_le ?_ ?_) <;> intro i <;> fin_cases i <;> simp [a, b]

theorem exists_vertex : (region Hs 0).Nonempty :=
  (exists_orth 0 one_ne_zero one_ne_zero).imp fun _ ⟨o, a, b, _⟩ => mem_region_zero_iff_orth.2 ⟨o, by simp [a, b]⟩

instance : Nonempty Hs := exists_vertex.to_type

theorem region_zero_subset : region Hs 0 ⊆ chamber := fun _ h => by
  simp [mem_chamber, mem_region_zero_iff_orth.1 h, inv_le_one_of_one_le₀ one_lt_ell.le]

theorem canon_of_mem_chamber (h : z ∈ chamber) : canon z = (‖z.vec 0‖₊ * ‖z.vec 1‖₊)⁻¹ := (orth_of_mem h).canon_eq
theorem canon_of_mem_region (h : z ∈ region Hs 0) : canon z = 1 := by simp [canon_of_mem_chamber (region_zero_subset h), nnnorm_vec_eq_one h]

theorem Hs.vec_mono (h : z ∈ chamber) : Monotone (‖z.vec ·‖₊) :=
  Fin.monotone_iff_le_succ.2 (Fin.forall_fin_two.2 ⟨h.2.2.1, by simpa using h.2.2.2⟩)

theorem Hs.vec_le_ell_mul (h : z ∈ chamber) (i j) : ‖z.vec i‖₊ ≤ ℓ * ‖z.vec j‖₊ :=
  (vec_mono h i.le_last).trans (by simpa using (inv_le_iff_one_le_mul₀' ell_pos).1 (h.2.1.trans (vec_mono h j.zero_le)))

theorem chamber_subset : chamber ⊆ region Hs 1 := fun _ h => mem_region_iff_height.2 <|
  (orth_of_mem h).height_le (fun i => by simpa using vec_le_ell_mul h i 2) fun i => by simpa using vec_le_ell_mul h 2 i

theorem spread_le_of_mem_chamber (p : y ∈ chamber) (q : z ∈ chamber) : spread y z ≤ ℓ := by
  refine (orth_of_mem p).spread_le (orth_of_mem q) fun i j => ?_
  obtain l | l := le_total i j
  · exact (mul_le_mul' (vec_mono p l) (vec_le_ell_mul q j i)).trans_eq (by ring)
  · exact (mul_le_mul' (vec_le_ell_mul p i j) (vec_mono q l)).trans_eq (by ring)

theorem mem_chamber_congr (h : spread y z = 1) : y ∈ chamber ↔ z ∈ chamber := by simp only [mem_chamber, Orth, ← form_single, spread_eq_one.1 h]
theorem mem_region_congr (h : spread y z = 1) {R} : y ∈ region Hs R ↔ z ∈ region Hs R := by simp only [mem_region_iff_height, height_congr h]

theorem exists_form_eq_term (a : Fin 3 → ℚ_[ℓ]) : ∃ i, ∀ z ∈ chamber, ‖z.form a‖₊ = ‖a i‖₊ * ‖z.vec i‖₊ := by
  refine (Finite.exists_max fun i => toLex (‖a i‖₊, i)).imp fun i h z m => (nnnorm_form_le fun j => ?_).antisymm (orth_of_mem m a i)
  obtain l | ⟨e, l⟩ := Prod.Lex.toLex_le_toLex.1 (h j)
  · grw [vec_le_ell_mul m j i, ← mul_assoc, mul_ell_le l]
  · exact mul_le_mul' e.le (vec_mono m l)

def Hs.rot : GL (Fin 3) ℚ_[ℓ] := .mkOfDetNeZero !![0, 0, ℓ; 1, 0, 0; 0, 1, 0] (by simp [Matrix.det_fin_three, NeZero.ne ℓ])

theorem Hs.val_rot : rot.1 = !![0, 0, (ℓ : ℚ_[ℓ]); 1, 0, 0; 0, 1, 0] := rfl
@[simp] theorem Hs.det_rot : rot.1.det = (ℓ : ℚ_[ℓ]) := by simp [val_rot, Matrix.det_fin_three]
theorem Hs.form_rot (z : Hs) (i) : z.form (rot i) = ![(ℓ : Cl), z.vec 0, z.vec 1] i := by
  fin_cases i <;> simp [val_rot, form_apply, Fin.sum_univ_three, Algebra.smul_def]

@[simp] theorem Hs.rot_vec_zero : ‖(rot • z).vec 0‖₊ = (ℓ : ℝ≥0)⁻¹ / ‖z.vec 1‖₊ := by simp [nnnorm_vec_smul, factor, form_rot]
@[simp] theorem Hs.rot_vec_one : ‖(rot • z).vec 1‖₊ = ‖z.vec 0‖₊ / ‖z.vec 1‖₊ := by simp [nnnorm_vec_smul, factor, form_rot]

@[simp] theorem Hs.orth_rot : (rot • z).Orth ↔ z.Orth := by
  have : (ℓ : Cl) ≠ 0 := mod_cast NeZero.ne ℓ
  rw [orth_smul, orth_iff, show logForm rot z = logForm 1 z by simp [logForm, form_rot, Fin.prod_univ_three]; field_simp]

@[simp] theorem rot_smul_mem_chamber : rot • z ∈ chamber ↔ z ∈ chamber := by
  simp only [mem_chamber, orth_rot, rot_vec_zero, rot_vec_one, div_le_div_iff_of_pos_right (z.vec_pos 1), div_le_one (z.vec_pos 1),
    le_div_iff₀ (z.vec_pos 1), mul_le_iff_le_one_right (inv_pos.2 ell_pos), div_mul_cancel₀ _ (z.vec_pos 1).ne']
  tauto

@[simp] theorem rot_pow_smul_mem_chamber {k : ℕ} : rot ^ k • z ∈ chamber ↔ z ∈ chamber := by induction k <;> simp [pow_succ', mul_smul, *]

theorem exists_sl_of_mem_chamber (h : γ • z ∈ chamber) : ∃ (δ : SL(3, ℚ_[ℓ])) (k : Fin 3), spread (δ • z) (rot ^ k.1 • γ • z) = 1 := by
  obtain ⟨k, m, e⟩ : ∃ (k : Fin 3) (m : ℤ), γ.1.det.valuation = -(k + m * 3) :=
    ⟨⟨(-γ.1.det.valuation % 3).toNat, by omega⟩, -γ.1.det.valuation / 3, by dsimp only; omega⟩
  obtain ⟨c, e⟩ : ∃ c : ℚ_[ℓ], ‖c ^ 3 * (rot ^ k.1 * γ).1.det‖₊ = 1 := by
    have : (ℓ : ℝ) ≠ 0 := mod_cast NeZero.ne ℓ
    refine ⟨ℓ ^ m, NNReal.eq ?_⟩
    simp [Padic.norm_eq_zpow_neg_valuation γ.det_ne_zero, e, zpow_add₀ this, zpow_mul]; field_simp
  generalize d : c ^ 3 * _ = u at e
  have n : u ≠ 0 := by rintro rfl; simp at e
  have p : c ≠ 0 := by rintro rfl; simp [← d] at n
  let g : GL (Fin 3) ℚ_[ℓ] := .mkOfDetNeZero (.diagonal ![c / u, c, c]) (by simp [Fin.prod_univ_three, n, p])
  have v : g.1 = .diagonal ![c / u, c, c] := rfl
  have w : g.1.det = c ^ 3 / u := by simp [v, Fin.prod_univ_three]; ring
  let δ : SL(3, ℚ_[ℓ]) := ⟨(g * (rot ^ k.1 * γ)).1, by rw [Units.val_mul, Matrix.det_mul, w, div_mul_eq_mul_div, d, div_self n]⟩
  refine ⟨δ, k, ?_⟩
  rw [sl_smul, show δ.toGL = g * (rot ^ k.1 * γ) from Units.ext rfl, mul_smul, mul_smul]
  refine (orth_of_mem (rot_pow_smul_mem_chamber.2 h)).spread_smul_eq_one.2 ⟨‖c‖₊, by simp [w, e], fun i j => ?_⟩
  obtain rfl | n := eq_or_ne i j
  · fin_cases i <;> simp [v, e]
  · simp [v, n]

theorem exists_smul_mem_chamber (z : Hs) : ∃ γ : SL(3, ℚ_[ℓ]), γ • z ∈ chamber := by
  obtain ⟨γ, o⟩ := exists_logForm_eq z
  have s (i) : ∃ c : ℚ_[ℓ], c ≠ 0 ∧ 1 ≤ ‖z.form (c • γ i)‖ ∧ ‖z.form (c • γ i)‖ ≤ ℓ := by
    have p : (0 : ℝ) < ℓ := mod_cast ell_pos
    obtain ⟨n, a, b⟩ := exists_mem_Ico_zpow (x := ‖z.form (γ i)‖) (y := ℓ) (row_pos γ z i) (mod_cast one_lt_ell)
    refine ⟨ℓ ^ n, zpow_ne_zero _ (mod_cast NeZero.ne ℓ), ?_⟩
    rw [map_smul, norm_smul, Padic.norm_p_zpow, zpow_neg, one_le_inv_mul₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← zpow_add_one₀ p.ne']
    exact ⟨a, b.le⟩
  choose c n a b using s
  replace a (i) : 1 ≤ ‖z.form (c i • γ i)‖₊ := NNReal.coe_le_coe.1 (a i)
  replace b (i) : ‖z.form (c i • γ i)‖₊ ≤ ℓ := NNReal.coe_le_coe.1 (b i)
  obtain ⟨σ, m⟩ : ∃ σ : Equiv.Perm (Fin 3), Monotone fun i => ‖z.form (c (σ i) • γ (σ i))‖₊ := ⟨_, Tuple.monotone_sort fun i => ‖z.form (c i • γ i)‖₊⟩
  obtain ⟨δ, r, e⟩ := exists_rows γ σ fun i => n (σ i)
  have h : δ • z ∈ chamber := by
    rw [mem_chamber, orth_smul, e, nnnorm_vec_smul, nnnorm_vec_smul, div_le_div_iff_of_pos_right (factor_pos ..), div_le_one (factor_pos ..),
      le_div_iff₀ (factor_pos ..), factor, r, r, r]
    exact ⟨o, by grw [b (σ 2), ← a (σ 0), inv_mul_cancel₀ ell_pos.ne'], @m 0 1 (by decide), @m 1 2 (by decide)⟩
  obtain ⟨g, k, e⟩ := exists_sl_of_mem_chamber h
  exact ⟨g, by simpa [mem_chamber_congr e]⟩

end SteinbergRankThree.Half
