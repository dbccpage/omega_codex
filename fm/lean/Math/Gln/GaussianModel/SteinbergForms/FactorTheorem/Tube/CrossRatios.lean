import Gln.GaussianModel.SteinbergForms.HalfSpace.CanonicalWeight
import Gln.GaussianModel.SteinbergForms.HalfSpace.Ideals.DiagonalWeight
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Rees

namespace SteinbergForms.Lam.Tube

open SteinbergRankThree.Half SteinbergForms.Lam SteinbergForms.Hs Set
open scoped NNReal Matrix

noncomputable section

variable [SteinbergRankThree.Datum] {m : ℕ} {P : Type} [Leaf P] {𝕜 : Coef} (γ : GL (Fin (m + 1)) ℚ_[ℓ]) (y z : Hs m) {f g : P → Hs m} {c : Fin m → Cl}

def back : ℝ≥0 := ⨆ a, ‖y.form a / z.form a‖₊

def slope : ℝ≥0 := ⨆ a, ‖(y.form a - z.form a) / y.form a‖₊

def cross : ℝ≥0 := slope y z * back y z

def avoid (c : Fin m → Cl) (y z : Hs m) : ℝ≥0 :=
  ‖fun i : Fin m => (y.vec i.castSucc - c i) * ((y.vec i.castSucc - z.vec i.castSucc) / (y.vec i.castSucc * (y.vec i.castSucc + 1)))‖₊ * back y z

theorem le_back (a) : ‖y.form a / z.form a‖₊ ≤ back y z := le_ciSup ⟨_, forall_mem_range.2 (y.form_div_le z)⟩ a

theorem one_le_back : 1 ≤ back y z := by simpa [vec_last] using le_back y z (Pi.single (.last m) 1)

theorem form_sub_div_le (a) : ‖(y.form a - z.form a) / y.form a‖₊ ≤ height y * ‖y.vec - z.vec‖₊ := by
  rw [nnnorm_div]; exact div_le_of_le_mul₀ (by simp) (by simp) (y.form_sub_le z a)

theorem le_slope (a) : ‖(y.form a - z.form a) / y.form a‖₊ ≤ slope y z := le_ciSup ⟨_, forall_mem_range.2 (form_sub_div_le y z)⟩ a

theorem cross_smul : cross (γ • y) (γ • z) = cross y z := by
  suffices ∀ (γ : GL (Fin (m + 1)) ℚ_[ℓ]) (y z : Hs m), cross (γ • y) (γ • z) ≤ cross y z from
    (this ..).antisymm (by simpa using this γ⁻¹ (γ • y) (γ • z))
  intro γ y z
  have a : back (γ • y) (γ • z) ≤ ‖z.factor γ / y.factor γ‖₊ * back y z := ciSup_le fun a => by
    grw [← le_back y z (a ᵥ* γ.1), ← nnnorm_mul, form_smul, form_smul]; exact (congrArg _ (by simp [div_eq_mul_inv]; ring)).le
  have b : slope (γ • y) (γ • z) ≤ slope y z * ‖y.factor γ / z.factor γ‖₊ := ciSup_le fun a => by
    rw [form_smul, form_smul]; generalize a ᵥ* γ.1 = b
    obtain rfl | n := eq_or_ne b 0; · simp
    have := (IsUltrametricDist.nnnorm_add_le_max _ _).trans (sup_le (le_slope y z b) ((nnnorm_neg _).trans_le (le_slope y z (γ (.last m)))))
    grw [← this, ← nnnorm_mul]; refine (congrArg _ ?_).le
    have := y.factor_ne_zero γ; have := z.factor_ne_zero γ; have := mt y.form_eq_zero.1 n
    unfold factor at *; field_simp; ring
  grw [cross, a, b, mul_assoc, ← mul_assoc ‖_‖₊, ← nnnorm_mul]; simp [cross]

theorem cross_le_spread : cross y z ≤ spread y z := (mul_comm ..).trans_le <| mul_le_mul_right (ciSup_le fun a => by
  rw [sub_div, sub_eq_add_neg]
  exact (IsUltrametricDist.nnnorm_add_le_max _ _).trans
    (sup_le ((nnnorm_div ..).trans_le ((div_self_le_one _).trans (one_le_back z y))) ((nnnorm_neg _).trans_le (le_back z y a)))) _

theorem vec_sub_le_cross : ‖y.vec - z.vec‖₊ ≤ height y * cross y z := pi_nnnorm_le_iff.2 fun i => by
  grw [cross, ← one_le_back, ← le_slope y z (Pi.single i 1), ← y.vec_le_height i]; simp [mul_div_cancel₀]

theorem vec_add_one (i) : y.vec i + 1 = y.form (Pi.single i 1 + Pi.single (.last m) 1) := by simp [vec_last]

theorem vec_add_one_ne (i : Fin m) : y.vec i.castSucc + 1 ≠ 0 := by
  rw [vec_add_one, Ne, form_eq_zero]; exact fun e => by simpa using congrFun e i.castSucc

theorem avoid_le (h : ∀ i, ‖c i‖₊ ≤ 1) : avoid c y z ≤ cross y z := mul_le_mul_left (pi_nnnorm_le_iff.2 fun i => by
  have a := le_slope y z (Pi.single i.castSucc 1)
  have b := le_slope y z (Pi.single i.castSucc 1 + Pi.single (.last m) 1)
  simp only [form_single, ← vec_add_one] at a b
  convert (IsUltrametricDist.nnnorm_add_le_max _ _).trans (sup_le ((nnnorm_mul (-c i) _).trans_le (mul_le_of_le_one_of_le (by simp [h]) a))
    ((nnnorm_mul (1 + c i) _).trans_le (mul_le_of_le_one_of_le ((IsUltrametricDist.nnnorm_add_le_max _ _).trans (by simp [h])) b))) using 2
  have := vec_add_one_ne y i; have := y.vec_ne_zero i.castSucc
  field_simp; ring) _

theorem cross_le : cross y z ≤ height y ^ 2 * avoid 0 y z := by
  rw [avoid, ← mul_assoc, sq, mul_assoc (height y)]
  refine mul_le_mul_left ((ciSup_le (form_sub_div_le y z)).trans (mul_le_mul_right (pi_nnnorm_le_iff.2 (Fin.lastCases (by simp [vec_last])
    fun i => ?_)) _)) _
  have : ‖y.vec i.castSucc + 1‖₊ ≤ height y := (IsUltrametricDist.nnnorm_add_le_max _ _).trans (by simp [y.vec_le_height])
  grw [← nnnorm_le_pi_nnnorm _ i, ← this, ← nnnorm_mul]; refine (congrArg _ ?_).le
  have := vec_add_one_ne y i; have := y.vec_ne_zero i.castSucc
  simp only [Pi.sub_apply, Pi.zero_apply, sub_zero]; field_simp

theorem avoid_le_mul {c'} {k : ℝ≥0} (h : ∀ i : Fin m, ‖y.vec i.castSucc - c i‖₊ ≤ k * ‖y.vec i.castSucc - (c' : Fin m → Cl) i‖₊) :
    avoid c y z ≤ k * avoid c' y z := by
  rw [avoid, avoid, ← mul_assoc]
  refine mul_le_mul_left (pi_nnnorm_le_iff.2 fun i => ?_) _
  grw [← nnnorm_le_pi_nnnorm _ i, nnnorm_mul, nnnorm_mul, h, mul_assoc]

theorem nef_nnnorm {ι : Type} [Fintype ι] {f : P → ι → Cl} (h : ∀ i, IsFn 𝕜 (f · i)) : Nef 𝕜 (‖f ·‖₊) := by
  convert Nef.finsetSup (s := .univ) fun i _ => (h i).nef; simp [Pi.nnnorm_def, Finset.sup_apply]

variable (a : IsFn 𝕜 f) (b : IsFn 𝕜 g)
include a b

theorem nef_vec_sub : Nef 𝕜 fun p => ‖(f p).vec - (g p).vec‖₊ := nef_nnnorm fun i => ((isFn_vec i).comp a).sub ((isFn_vec i).comp b)

theorem nef_back : Nef 𝕜 fun p => back (f p) (g p) := by
  suffices Nef 𝕜 fun p : Hs m × Hs m => back p.1 p.2 from (this.comp (a.prodMk b) :)
  intro R
  obtain ⟨S, fin, h⟩ := exists_finite_rows (m := m) R
  refine (NefOn.finsetSup (s := fin.toFinset) fun a _ =>
    IsFn.nefOn (f := fun p : Hs m × Hs m => p.1.form a / p.2.form a) (by simp only [div_eq_mul_inv]; is_fn)).congr fun p r => ?_
  rw [Finset.sup_apply]; rw [mem_region_prod] at r
  refine le_antisymm (Finset.sup_le fun a _ => le_back _ _ a) (ciSup_le fun a => ?_)
  obtain rfl | n := eq_or_ne a 0; · simp
  obtain ⟨c, n, o⟩ := exists_norm_smul n
  obtain ⟨d, s, e⟩ := h _ o
  exact Finset.le_sup_of_le (fin.mem_toFinset.2 s) (by simp [← e _ r.1, ← e _ r.2, nnnorm_smul, mul_div_mul_left, n])

theorem nef_spread : Nef 𝕜 fun p => spread (f p) (g p) := (nef_back a b).mul (nef_back b a)

theorem nef_avoid (h : ∀ i, c i ∈ 𝕜) : Nef 𝕜 fun p => avoid c (f p) (g p) := .mul (nef_nnnorm fun i => by
  have v := (isFn_vec i.castSucc).comp a
  simp only [div_eq_mul_inv, mul_inv, vec_add_one]
  exact (v.sub (isFn_const (h i))).mul ((v.sub ((isFn_vec _).comp b)).mul
    (.mul (by simpa using isFn_form_inv a (Pi.single i.castSucc 1)) (isFn_form_inv a _)))) (nef_back a b)

end

end SteinbergForms.Lam.Tube
