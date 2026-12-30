import Gln.GaussianModel.RankTwo.Automorphic.Shimura.Local.Digits
import Gln.GaussianModel.RankTwo.Automorphic.Shimura.Defs

noncomputable section
namespace Automorphic.Shimura
open NumberField GaussianFoundations.Ideles RankTwoForms.Statement Tate ComplexConjugate
open scoped Classical Matrix
variable {F : Type} [Field F] [NumberField F] {v : Place F} {x x' a b ε ε' : v.adicCompletion F} {t t' : (v.adicCompletion F)ˣ}
  {E E' : (Fin 2 → Adele F) → ℂ} {Φ Ψ : Adele F → ℂ}
namespace Local
attribute [-simp] Valued.toNormedField.norm_le_iff Valued.toNormedField.norm_le_one_iff Valued.toNormedField.norm_lt_iff
  Valued.toNormedField.one_lt_norm_iff IdeleGroup.val_ofAdicCompletion_apply

theorem psi_split {z : Adele F} (c z') (h : z = adeleAt v c + z') : (psi z : ℂ) = char v c * psi z' := by
  simp [h, char_apply, AddChar.map_add_eq_mul]

def Lat (x : v.adicCompletion F) (t : (v.adicCompletion F)ˣ) (a b : v.adicCompletion F) : Prop := ‖a * t‖ ≤ 1 ∧ ‖a * x + b‖ ≤ ‖t.1‖

def shift (y : Fin 2 → Adele F) (a b : v.adicCompletion F) : Fin 2 → Adele F := ![y 0 + adeleAt v a, y 1 + adeleAt v b]

def Slides (ε x : v.adicCompletion F) (t : (v.adicCompletion F)ˣ) (E : (Fin 2 → Adele F) → ℂ) : Prop :=
  ∀ y a b, Lat x t a b → E (shift y a b) = char v (ε * (ev v (y 0) * b - ev v (y 1) * a)) * E y

theorem Slides.unique (u : ‖ev v (different F).1‖ = 1) (o : ‖ε - ε'‖ = 1) (A : Slides ε x t E) (B : Slides ε' x' t' E)
    (A' : Slides ε x t E') (B' : Slides ε' x' t' E') (z : ∀ y, (∀ i, ev v (y i) = 0) → E y = E' y) (y) : E y = E' y := by
  wlog l : ‖t.1‖ ≤ ‖t'.1‖ generalizing ε ε' x x' t t'
  · exact this (by rwa [norm_sub_rev]) B A B' A' (le_of_not_ge l)
  by_contra ne
  set p := ev v (y 0) with hp
  set q := ev v (y 1) with hq
  have perp (a b) (m : Lat x t a b) (m' : Lat x' t' a b) : ‖p * b - q * a‖ ≤ 1 := by
    rw [← one_mul ‖_‖]; nth_rw 1 [← o]; rw [← norm_mul]
    refine le_of_char u fun c i => by_contra fun n => ne ?_
    have mul {x t} (m : Lat x t a b) : Lat x t (c * a) (c * b) := by
      constructor
      · grw [mul_assoc, norm_mul, i, m.1, one_mul]
      · grw [mul_assoc, ← mul_add, norm_mul, i, m.2, one_mul]
    have {E} (A : Slides ε x t E) (B : Slides ε' x' t' E) : E y = 0 := by
      refine (mul_eq_mul_right_iff.1 ((A y _ _ (mul m)).symm.trans (B y _ _ (mul m')))).resolve_left fun e => n ?_
      rw [← div_eq_one_iff_eq (by simp [char_apply]), ← AddChar.map_sub_eq_div] at e
      rw [← e]; congr 1; ring
    rw [this A B, this A' B']
  suffices ∃ a b, Lat x' t' a b ∧ Lat x t (p - a) (q - b) by
    obtain ⟨a, b, m, m'⟩ := this
    have : y = shift (shift (shift y (-p) (-q)) a b) (p - a) (q - b) := by
      ext1 i; fin_cases i <;> simp [shift, add_assoc, ← adeleAt_add]
    apply ne
    rw [this, A _ _ _ m', A' _ _ _ m', B _ _ _ m, B' _ _ _ m, z _ (by simp [shift, p, q])]
  have i : ‖p * t‖ ≤ 1 := by simpa only [mul_zero, sub_zero] using perp 0 t (by simp [Lat]) (by simpa [Lat])
  have j (a) (b : ‖a * t'.1‖ ≤ 1) : ‖a * t.1‖ ≤ 1 := by grw [← b, norm_mul, norm_mul, l]
  have k (a) (b : ‖a * t'.1‖ ≤ 1) (c : ‖a * (x' - x)‖ ≤ ‖t'.1‖) : ‖a * (p * x + q)‖ ≤ 1 := by
    rw [← norm_neg]
    convert perp a (-(a * x)) ⟨j a b, by simp⟩ ⟨b, by convert c using 2; ring⟩ using 2; ring
  have pos := t'.norm_pos
  obtain c | c := le_or_gt ‖x' - x‖ (‖t'.1‖ * ‖t'.1‖)
  · have := k t'.1⁻¹ (by simp) (by rwa [norm_mul, norm_inv, inv_mul_le_iff₀ pos])
    rw [norm_mul, norm_inv, inv_mul_le_one₀ pos] at this
    exact ⟨0, p * x + q, by simpa [Lat], by rwa [sub_zero], by simp⟩
  have d : x' - x ≠ 0 := norm_pos_iff.1 ((mul_pos pos pos).trans c)
  have : ‖-(p * x + q) / (x' - x) * t'‖ ≤ 1 := by
    rw [← norm_neg]
    convert k (t' / (x' - x)) (by rw [div_mul_eq_mul_div, norm_div, norm_mul]; exact div_le_one_of_le₀ c.le (norm_nonneg _))
      (by rw [div_mul_cancel₀ _ d]) using 2
    ring
  refine ⟨_, -(-(p * x + q) / (x' - x) * x'), ⟨this, by simp⟩, by rw [sub_mul]; exact sub_le i (j _ this), ?_⟩
  refine (norm_eq_zero.2 ?_).trans_le (norm_nonneg _)
  field_simp; ring

structure Moves (h : GAt v) (x : v.adicCompletion F) (t : (v.adicCompletion F)ˣ) (x' : v.adicCompletion F) (t' : (v.adicCompletion F)ˣ) : Prop where
  eq : x' * (h.1 1 0 * x + h.1 1 1) = h.1 0 0 * x + h.1 0 1
  unit : ‖t' * (h.1 1 0 * x + h.1 1 1)‖ = ‖t.1‖
  le : ‖t' * h.1 1 0 * t‖ ≤ 1

theorem mem_of_det {k : GAt v} (d : k.det = 1) (h : ∀ i j, ‖k.1 i j‖ ≤ 1) : k ∈ localLevel v ⊤ := by
  have : k.1.det = 1 := congr($d.1)
  exact mem_localLevel_top.2 ⟨h, by simp [Matrix.inv_def, this, Matrix.adjugate_fin_two, h]⟩

theorem Moves.exists {h : GAt v} (m : Moves h x t x' t') (d : h.det = 1) : ∃ k ∈ localLevel v ⊤, h * borelGL x t = borelGL x' t' * k := by
  have n : t' * (h.1 1 0 * x + h.1 1 1) ≠ 0 := norm_pos_iff.1 (m.unit ▸ t.norm_pos)
  refine ⟨diagonalGL (t / .mk0 _ n) (.mk0 _ n / t) * lowerGL (t' * h.1 1 0 * t * (t / (t' * (h.1 1 0 * x + h.1 1 1)))),
    mul_mem (mem_of_det (by simp) ?_) (mem_of_det (by simp) ?_), ?_⟩
  · simp [-norm_mul, m.unit]
  · have := m.unit; simp only [norm_mul] at this; simpa [this] using m.le
  have e := m.eq
  have := coe_det_two h
  have a := t.ne_zero
  rw [d, Units.val_one] at this
  ext1; rw [Units.val_mul]; conv_lhs => rw [Matrix.eta_fin_two h.1]
  simp; grind

theorem lat_iff : Lat x t a b ↔ ∀ i, ‖(![a, b] ᵥ* (borelGL x t).1) i‖ ≤ 1 := by
  simp [Lat, ← mul_assoc, ← add_mul, mul_inv_le_iff₀ t.norm_pos]

theorem Slides.comp (A : Slides ε x t E) {h : GA F} (m : Moves (.map (ev v) h) x t x' t') (d : (Matrix.GeneralLinearGroup.map (ev v) h).det = 1) :
    Slides ε x' t' fun y => E (y ᵥ* h.1) := fun y a b l => by
  obtain ⟨k, i, e⟩ := m.exists d
  set w := ![a, b] ᵥ* (Matrix.GeneralLinearGroup.map (ev v) h).1 with hw
  have : Lat x t (w 0) (w 1) := by
    rw [lat_iff] at l ⊢
    rw [show ![w 0, w 1] = w from FinVec.etaExpand_eq w, hw, Matrix.vecMul_vecMul, ← Units.val_mul, e, Units.val_mul, ← Matrix.vecMul_vecMul]
    exact fun j => norm_entry_mul (A := fun _ => ![a, b] ᵥ* (borelGL x' t').1) (fun _ => l) (mem_localLevel_top.1 i).1 0 j
  have D := coe_det_two (.map (ev v) h)
  simp only [d, Units.val_one, Matrix.GeneralLinearGroup.map_apply] at D
  beta_reduce
  convert A (y ᵥ* h.1) _ _ this using 2
  · ext1 i; fin_cases i <;> apply adele_ext_at v <;> simp +contextual [shift, w, Matrix.vecMul, dotProduct] <;> ring
  · congr 2; simp [w, Matrix.vecMul, dotProduct]; grind

def Fixes (x : v.adicCompletion F) (t : (v.adicCompletion F)ˣ) (Φ : Adele F → ℂ) : Prop :=
  ∀ ξ a b, Lat x t a b → Φ (ξ + adeleAt v (2 * a)) = char v (4 * b * (ev v ξ + a)) * Φ ξ

theorem Fixes.left (f : Fixes x t Φ) (Ψ) : Slides 4 x t (wigner Φ Ψ) := fun y a b l => by
  rw [wigner, wigner, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add_right_eq_self _ (adeleAt v a)]
  congr 1 with ξ
  simp only [shift, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_add_right_eq_sub]
  rw [add_add_add_comm, ← adeleAt_add, ← two_mul, f _ _ _ l,
    psi_split (v := v) (4 * (ev v (y 0) * b - ev v (y 1) * a) - 4 * b * (ev v (ξ + y 0) + a)) (-(4 * y 1 * ξ))
      (by apply adele_ext_at v <;> simp +contextual [map_ofNat]; ring), AddChar.map_sub_eq_div]
  simp only [char_apply]; field_simp [Circle.coe_ne_zero]

theorem Fixes.right (f : Fixes x t Ψ) (Φ) : Slides (-4) x t (wigner Φ Ψ) := fun y a b l => by
  have e (y) : wigner Φ Ψ y = conj (wigner Ψ Φ (-y)) := by
    rw [wigner, wigner, ← integral_conj]; congr 1 with ξ
    simp [← sub_eq_add_neg, AddChar.map_neg_eq_inv, ← Circle.coe_inv_eq_conj, mul_comm]
  have : -shift y a b = shift (-y) (-a) (-b) := by
    ext1 i; fin_cases i <;> apply adele_ext_at v <;> simp +contextual [shift, add_comm]
  rw [e, e, this, f.left _ _ _ _ (by simpa only [Lat, neg_mul, ← neg_add, norm_neg] using l), map_mul]
  simp only [Pi.neg_apply, map_neg, mul_neg, neg_mul, neg_neg, AddChar.map_neg_eq_inv]
  simp [char_apply, ← Circle.coe_inv_eq_conj]

theorem fixes_chirp {X : Tensor F} (h : Fit v X) (x t) : Fixes x t (chirp (adeleAt v x) (atFin v t) X.Φ) := fun ξ a b l => by
  rw [chirp, chirp, mul_add _ ξ, mul_adeleAt, h.periodic _ _ (by simpa [h.odd, mul_comm] using l.1)]
  obtain s | s := lt_or_ge 1 ‖ev v ((atFin v t).1 * ξ)‖
  · simp [h.support _ s]
  rw [psi_split (v := v) (-4 * x * a * (ev v ξ + a)) (-(adeleAt v x * ξ ^ 2)) (by apply adele_ext_at v <;> simp +contextual; ring), ← mul_assoc]
  congr 2
  refine (char_congr ?_).symm
  rw [show 4 * b * (ev v ξ + a) - -4 * x * a * (ev v ξ + a) = 2 * 2 * (a * x + b) * (ev v ξ + a) by ring]
  simp only [norm_mul, h.odd, one_mul]
  grw [l.2, ← norm_mul, mul_add]
  exact add_le (by simpa using s) (mul_comm a _ ▸ l.1)

end Automorphic.Shimura.Local
