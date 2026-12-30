import Gln.GaussianModel.SteinbergForms.HalfSpace.Building.OrthogonalBases
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Building.GeneralPoints
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section
namespace SteinbergForms.Lam
open SteinbergRankThree.Half SteinbergForms.Hs Function Set Filter
open scoped NNReal MatrixGroups Matrix
variable [SteinbergRankThree.Datum] {m : ℕ} {x y z : Hs m} {γ : GL (Fin (m + 1)) ℚ_[ℓ]} {K : ℝ≥0}

theorem _root_.SteinbergForms.Hs.mul_ell_le {a b : ℚ_[ℓ]} (h : ‖a‖₊ < ‖b‖₊) : ‖a‖₊ * ℓ ≤ ‖b‖₊ := by
  have p : 0 < ‖b‖ := h.pos
  have l := (Padic.norm_le_pow_iff_norm_lt_pow_add_one (a / b) (-1)).2 (by simpa using (div_lt_one p).2 h)
  rwa [norm_div, zpow_neg_one, div_le_iff₀ p, le_inv_mul_iff₀' (mod_cast ell_pos)] at l

theorem _root_.SteinbergForms.Hs.nnnorm_ell_padic : ‖(ℓ : ℚ_[ℓ])‖₊ = (ℓ : ℝ≥0)⁻¹ := NNReal.eq (by simp)

theorem _root_.SteinbergForms.Hs.exists_form_le (z : Hs m) (a) : ∃ i, ‖z.form a‖₊ ≤ ‖a i‖₊ * ‖z.vec i‖₊ :=
  (Finite.exists_max fun i => ‖a i‖₊ * ‖z.vec i‖₊).imp fun _ => nnnorm_form_le

theorem _root_.SteinbergForms.Hs.exists_orth (p : MvPolynomial (Fin m) Cl) (d : Fin m →₀ ℕ) {r : Fin m → Cl} (n : ∀ i, r i ≠ 0) : ∃ z : Hs m, z.Orth ∧
    (∀ i, ‖z.vec i.castSucc‖₊ = ‖r i‖₊) ∧ ‖p.coeff d‖₊ * ∏ i, ‖r i‖₊ ^ d i ≤ ‖p.eval fun i => z.vec i.castSucc‖₊ := by
  suffices ∃ v : Fin (m + 1) → Cl, v (.last m) = 1 ∧ (∀ (a : Fin (m + 1) → ℚ_[ℓ]) i, ‖a i‖₊ * ‖v i‖₊ ≤ ‖∑ i, a i • v i‖₊) ∧
      (∀ i, ‖v i.castSucc‖₊ = ‖r i‖₊) ∧ ‖p.coeff d‖₊ * ∏ i, ‖r i‖₊ ^ d i ≤ ‖p.eval fun i => v i.castSucc‖₊ by
    obtain ⟨v, l, o, a, h⟩ := this
    refine ⟨⟨v, l, Fintype.linearIndependent_iff.2 fun c e i => ?_⟩, o, a, h⟩
    have k := o c i
    rw [e] at k; induction i using Fin.lastCases <;> simpa [a, l, n] using k
  clear n
  induction m with
  | zero =>
    obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) p
    exact ⟨1, rfl, by simp [nnnorm_smul], by simp, by simp [Subsingleton.elim d 0]⟩
  | succ m ih =>
    obtain ⟨v, l, o, a, h⟩ := @ih ((MvPolynomial.finSuccEquiv _ _ p).coeff (d 0)) d.tail (r ·.succ)
    obtain ⟨𝕜, ⟨b, c⟩, k⟩ := (((Coef.eventually_mem (r 0)).and (eventually_all.2 fun i => Coef.eventually_mem (v i))).and
      (Coef.eventually_coeff_le ((MvPolynomial.finSuccEquiv _ _ p).map (MvPolynomial.eval fun i => v i.castSucc)) (r 0))).exists
    obtain ⟨t, g⟩ := 𝕜.exists_general
    refine ⟨Fin.cons (r 0 * t) v, by simpa, fun u i => ?_, fun i => i.cases (by simp [g.nnnorm]) (by simpa), ?_⟩
    · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← smul_mul_assoc, g _ (𝕜.field.smul_mem b) _ (sum_mem fun i _ => 𝕜.field.smul_mem (c i))]
      exact i.cases (by simp [nnnorm_smul, g.nnnorm]) fun i => le_sup_of_le_right (o (u ·.succ) i)
    · rw [show (fun i : Fin (m + 1) => (Fin.cons (r 0 * t) v : _ → Cl) i.castSucc) = Fin.cons (r 0 * t) fun i => v i.castSucc from
        funext fun i => i.cases rfl fun _ => rfl, MvPolynomial.eval_eq_eval_mv_eval']
      grw [← k t g (d 0), Polynomial.coeff_map, ← h, MvPolynomial.finSuccEquiv_coeff_coeff, Finsupp.cons_tail, Fin.prod_univ_succ]
      exact le_of_eq (by simp only [Finsupp.tail_apply]; ring)

theorem _root_.SteinbergForms.Hs.Orth.spread_le (p : y.Orth) (q : z.Orth) (h : ∀ i j, ‖y.vec i‖₊ * ‖z.vec j‖₊ ≤ K * (‖z.vec i‖₊ * ‖y.vec j‖₊)) : spread y z ≤ K := by
  refine spread_le_iff.2 fun a b => ?_
  obtain ⟨⟨i, k⟩, j, l⟩ := And.intro (y.exists_form_le a) (z.exists_form_le b)
  grw [k, l, ← q a i, ← p b j, mul_mul_mul_comm, h]; exact le_of_eq (by ring)

theorem _root_.SteinbergForms.Hs.Orth.height_le (p : z.Orth) (h : ∀ i, ‖z.vec i‖₊ ≤ K) (k : ∀ i, 1 ≤ K * ‖z.vec i‖₊) : height z ≤ K :=
  height_le_iff.2 ⟨h, fun a => pi_nnnorm_le_iff.2 fun i => by grw [← p a i, mul_left_comm, ← k, mul_one]⟩

theorem _root_.SteinbergForms.Hs.Orth.spread_smul_eq_one (p : z.Orth) :
    spread (γ • z) z = 1 ↔ ∃ c, ‖γ.1.det‖₊ = c ^ (m + 1) ∧ ∀ i j, ‖γ i j‖₊ * ‖z.vec j‖₊ ≤ c * ‖z.vec i‖₊ := by
  refine ⟨fun h => ⟨‖z.factor γ‖₊, ?_, fun i j => ?_⟩, fun ⟨c, d, h⟩ => ?_⟩
  · exact (eq_of_div_eq_one (by simpa [canon_smul] using canon_congr h)).symm
  · grw [p (γ i) j, ← z.form_single i, ← spread_eq_one.1 h (Pi.single i 1), form_single, nnnorm_vec_smul, mul_div_cancel₀ _ (factor_pos ..).ne']
  have l (i) := nnnorm_form_le (h i)
  have q : canon z * ∏ i, c * ‖z.vec i‖₊ = ‖γ.1.det‖₊ := by
    have := Finset.prod_pos (s := .univ) fun i _ => z.vec_pos i
    rw [d, p.canon_eq, Finset.prod_mul_distrib, Fin.prod_const]; field_simp
  have e (i) : ‖z.form (γ i)‖₊ = c * ‖z.vec i‖₊ := (l i).eq_of_not_lt fun k => (det_le_canon γ.1 z).not_gt <| q ▸
    mul_lt_mul_of_pos_left (Finset.prod_lt_prod₀ (fun i _ => row_pos γ z i) (fun i _ => l i) ⟨i, by simp, k⟩) (canon_pos z)
  have o : (γ • z).Orth := by rw [orth_smul, nnnorm_logForm, div_eq_iff (prod_row_pos ..).ne', ← q]; simp only [e]
  have n : c ≠ 0 := left_ne_zero_of_mul (e 0 ▸ (row_pos γ z 0).ne')
  exact (o.spread_le p (by simp [nnnorm_vec_smul, factor, e, n])).antisymm (one_le_spread ..)

def chamber : Set (Hs m) := {z | z.Orth ∧ (ℓ : ℝ≥0)⁻¹ ≤ ‖z.vec 0‖₊ ∧ Monotone (‖z.vec ·‖₊)}

theorem mem_chamber : z ∈ chamber ↔ z.Orth ∧ (ℓ : ℝ≥0)⁻¹ ≤ ‖z.vec 0‖₊ ∧ Monotone (‖z.vec ·‖₊) := .rfl
theorem _root_.SteinbergForms.Hs.orth_of_mem (h : z ∈ chamber) : z.Orth := h.1
theorem _root_.SteinbergForms.Hs.vec_mono (h : z ∈ chamber) : Monotone (‖z.vec ·‖₊) := h.2.2
theorem _root_.SteinbergForms.Hs.vec_le_one (h : z ∈ chamber) (i) : ‖z.vec i‖₊ ≤ 1 := by simpa using vec_mono h i.le_last
theorem _root_.SteinbergForms.Hs.inv_le_vec (h : z ∈ chamber) (i) : (ℓ : ℝ≥0)⁻¹ ≤ ‖z.vec i‖₊ := h.2.1.trans (vec_mono h i.zero_le)
theorem _root_.SteinbergForms.Hs.vec_le_ell_mul (h : z ∈ chamber) (i j) : ‖z.vec i‖₊ ≤ ℓ * ‖z.vec j‖₊ :=
  (vec_le_one h i).trans ((inv_le_iff_one_le_mul₀' ell_pos).1 (inv_le_vec h j))

theorem mem_region_zero_iff_orth : z ∈ region (Hs m) 0 ↔ z.Orth ∧ ∀ i, ‖z.vec i‖₊ = 1 :=
  ⟨fun h => by simp [Orth, nnnorm_vec_eq_one h, mem_region_zero.1 h, nnnorm_le_pi_nnnorm],
    fun ⟨o, a⟩ => mem_region_iff_height.2 (o.height_le (by simp [a]) (by simp [a]))⟩

theorem exists_vertex : (region (Hs m) 0).Nonempty :=
  (exists_orth 0 0 fun _ => one_ne_zero).imp fun _ ⟨o, a, _⟩ => mem_region_zero_iff_orth.2 ⟨o, by simp [Fin.forall_fin_succ', a]⟩
instance : Nonempty (Hs m) := exists_vertex.to_type

theorem region_zero_subset : region (Hs m) 0 ⊆ chamber := fun _ h => by
  simp [mem_chamber, mem_region_zero_iff_orth.1 h, inv_le_one_of_one_le₀ one_lt_ell.le, monotone_const]
theorem canon_of_mem_chamber (h : z ∈ chamber) : canon z = (∏ i, ‖z.vec i‖₊)⁻¹ := h.1.canon_eq
theorem canon_of_mem_region (h : z ∈ region (Hs m) 0) : canon z = 1 := by simp [canon_of_mem_chamber (region_zero_subset h), nnnorm_vec_eq_one h]

theorem chamber_subset : chamber ⊆ region (Hs m) 1 := fun _ h => mem_region_iff_height.2 <|
  h.1.height_le (fun i => by simpa using vec_le_ell_mul h i (.last m)) fun i => by simpa using vec_le_ell_mul h (.last m) i

theorem spread_le_of_mem_chamber (p : y ∈ chamber) (q : z ∈ chamber) : spread y z ≤ ℓ := by
  refine p.1.spread_le q.1 fun i j => ?_
  obtain l | l := le_total i j
  · exact (mul_le_mul' (vec_mono p l) (vec_le_ell_mul q j i)).trans_eq (by ring)
  · exact (mul_le_mul' (vec_le_ell_mul p i j) (vec_mono q l)).trans_eq (by ring)

theorem mem_chamber_congr (h : spread y z = 1) : y ∈ chamber ↔ z ∈ chamber := by simp only [mem_chamber, Orth, ← form_single, spread_eq_one.1 h]
theorem mem_region_congr (h : spread y z = 1) {R} : y ∈ region (Hs m) R ↔ z ∈ region (Hs m) R := by simp only [mem_region_iff_height, height_congr h]

theorem exists_form_eq_term (a : Fin (m + 1) → ℚ_[ℓ]) : ∃ i, ∀ z ∈ chamber, ‖z.form a‖₊ = ‖a i‖₊ * ‖z.vec i‖₊ := by
  refine (Finite.exists_max fun i => toLex (‖a i‖₊, i)).imp fun i h z c => (nnnorm_form_le fun j => ?_).antisymm (c.1 a i)
  obtain l | ⟨e, l⟩ := Prod.Lex.toLex_le_toLex.1 (h j)
  · grw [vec_le_ell_mul c j i, ← mul_assoc, mul_ell_le l]
  · exact mul_le_mul' e.le (vec_mono c l)

omit [SteinbergRankThree.Datum] in
theorem exists_balanced (t : Fin (m + 1) → ℝ) (D : ℤ) : ∃ e : Fin (m + 1) → ℤ, ∑ i, e i = D ∧ ∀ i j, t i - e i ≤ 1 + (t j - e j) := by
  refine D.inductionOn' (∑ i, ⌊t i⌋) ⟨_, rfl, fun i j => by linarith [Int.floor_le (t j), Int.lt_floor_add_one (t i)]⟩ ?_ ?_ <;> rintro _ - ⟨e, rfl, h⟩
  · obtain ⟨k, l⟩ := Finite.exists_max fun i => t i - e i
    refine ⟨e + Pi.single k 1, by simp [Finset.sum_add_distrib], fun i j => ?_⟩
    have := h i j; have := l i
    simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> subst_vars <;> push_cast <;> linarith
  · obtain ⟨k, l⟩ := Finite.exists_min fun i => t i - e i
    refine ⟨e - Pi.single k 1, by simp, fun i j => ?_⟩
    have := h i j; have := l j
    simp only [Pi.sub_apply, Pi.single_apply]; split_ifs <;> subst_vars <;> push_cast <;> linarith

theorem exists_smul_mem_chamber (z : Hs m) : ∃ γ : SL(m + 1, ℚ_[ℓ]), γ • z ∈ chamber := by
  obtain ⟨γ, o⟩ := exists_logForm_eq z
  have l : (1 : ℝ) < ℓ := mod_cast one_lt_ell
  have p := one_pos.trans l
  obtain ⟨c, d, b⟩ : ∃ c : Fin (m + 1) → ℚ_[ℓ], ‖(∏ i, c i) * γ.1.det‖ = 1 ∧ ∀ i j, ‖z.form (c i • γ i)‖ ≤ ℓ * ‖z.form (c j • γ j)‖ := by
    obtain ⟨e, s, h⟩ := exists_balanced (fun i => Real.logb ℓ ‖z.form (γ i)‖) (-γ.1.det.valuation)
    refine ⟨fun i => ℓ ^ e i, ?_, fun i j => ?_⟩
    · simp only [norm_mul, norm_prod, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation γ.det_ne_zero, ← s, ← Real.rpow_intCast,
        ← Real.rpow_sum_of_pos p, ← Real.rpow_add p]
      simp
    · have k (i) : ‖z.form ((ℓ : ℚ_[ℓ]) ^ e i • γ i)‖ = ℓ ^ (Real.logb ℓ ‖z.form (γ i)‖ - e i) := by
        rw [Real.rpow_sub p, Real.rpow_logb p l.ne' (by simp)]; simp [norm_smul, div_eq_inv_mul]
      grw [k, k, Real.rpow_le_rpow_of_exponent_le l.le (h i j), Real.rpow_add p, Real.rpow_one]
  obtain ⟨σ, s⟩ : ∃ σ : Equiv.Perm (Fin (m + 1)), Monotone fun i => ‖z.form (c (σ i) • γ (σ i))‖₊ := ⟨_, Tuple.monotone_sort fun i => ‖z.form (c i • γ i)‖₊⟩
  obtain ⟨u, n, w⟩ : ∃ u : Fin (m + 1) → ℚ_[ℓ], (∀ i, ‖u i‖₊ = 1) ∧ (∏ i, u i * c (σ i)) * (σ.sign * γ.1.det) = 1 := by
    refine ⟨Pi.mulSingle 0 (σ.sign * ((∏ i, c i) * γ.1.det)⁻¹), fun i => NNReal.eq ?_, ?_⟩
    · generalize (∏ i, c i) * γ.1.det = v at d
      obtain e | e := Int.units_eq_one_or σ.sign <;> by_cases q : i = 0 <;> simp [e, q, d]
    · rw [Finset.prod_mul_distrib, Equiv.prod_comp σ c, mul_mul_mul_comm]
      generalize (∏ i, c i) * γ.1.det = v at d
      obtain e | e := Int.units_eq_one_or σ.sign <;> simp [e, show v ≠ 0 by rintro rfl; simp at d]
  obtain ⟨δ, r, e⟩ := exists_rows γ σ fun i => Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul_eq_one w) i (by simp)
  suffices δ • z ∈ chamber by
    obtain ⟨g, rfl⟩ : ∃ g : SL(m + 1, ℚ_[ℓ]), g.toGL = δ :=
      ⟨⟨δ, by rw [← w, ← Matrix.det_permute, ← Matrix.det_mul_column]; exact congrArg _ (funext r)⟩, Units.ext rfl⟩
    exact ⟨g, this⟩
  have k (i) : ‖z.form (δ i)‖₊ = ‖z.form (c (σ i) • γ (σ i))‖₊ := by rw [r, mul_smul, map_smul, nnnorm_smul, n, one_mul]
  refine ⟨by rwa [orth_smul, e], ?_, fun i j h => ?_⟩
  · rw [nnnorm_vec_smul, le_div_iff₀ (factor_pos ..), factor, k, k, inv_mul_le_iff₀ ell_pos]; exact b _ _
  · simp only [nnnorm_vec_smul, k]; exact div_le_div_of_nonneg_right (s h) zero_le

end SteinbergForms.Lam
