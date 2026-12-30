import Gln.GaussianModel.Ramanujan.Stability.Basic
import Gln.GaussianModel.Ramanujan.Stability.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section
namespace RamanujanBound.Straightening
open CategoryTheory Limits Real Slicing ZeroObject

def re (θ : ℝ) (z : ℂ) : ℝ := cos θ * z.re + sin θ * z.im

section
variable {θ : ℝ} {z z' : ℂ}

@[simp] theorem re_zero : re θ 0 = 0 := by simp [re]

theorem re_add : re θ (z + z') = re θ z + re θ z' := by simp [re]; ring

@[simp] theorem re_neg : re θ (-z) = -re θ z := by simp [re]; ring

theorem re_add_pi : re (θ + π) z = -re θ z := by simp [re]; ring

theorem re_mul (m t : ℝ) : re θ (m * Complex.exp (t * Complex.I) * z) = m * re (θ - t) z := by
  simp [re, cos_sub, sin_sub]; ring

theorem re_polar (m t : ℝ) : re θ (m * Complex.exp (t * Complex.I)) = m * cos (t - θ) := by simp [re, cos_sub]; ring

theorem re_angle (s : ℝ) : re (θ + s) z = cos s * re θ z + sin s * re (θ + π / 2) z := by simp [re, cos_add, sin_add]; ring

theorem abs_re_le : |re θ z| ≤ ‖z‖ := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z, re_polar, abs_mul, abs_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)

end

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

variable (D) in
structure Sketch where
  ρ : Slicing D
  μ : D → ℝ
  Z : D → ℂ
  φ : ℝ
  complete : ρ.Complete μ
  additive : TriAdditive Z
  nonneg : 0 ≤ φ
  lt : φ < π / 2
  norm_le (E) : ‖Z E‖ ≤ μ E
  le_re {θ w E} : ρ.Between (θ - w) (θ + w) E → w + φ ≤ π / 2 → μ E * cos (w + φ) ≤ re θ (Z E)

namespace Sketch
variable (S : Sketch D) {θ a b β δ : ℝ} {A B E F : D}

theorem isNorm : IsNorm S.μ := S.complete.toIsNorm

def I (θ : ℝ) (E : D) : ℝ := re (θ + π / 2) (S.Z E)

theorem I_add (θ : ℝ) : TriAdditive (S.I θ) := fun _ _ _ t => by rw [I, S.additive t, re_add]; rfl

theorem I_shift : S.I θ (E⟦(1 : ℤ)⟧) = S.I (θ + π) E := by rw [I, I, S.additive.shift_one, add_right_comm, re_add_pi, re_neg]

theorem I_near (θ : ℝ) {f : A ⟶ B} : ConeLE S.μ f δ → |S.I θ B - S.I θ A| ≤ δ := fun ⟨C, _, t, h⟩ => by
  rw [S.I_add θ t.isExt, add_sub_cancel_left]; exact abs_re_le.trans ((S.norm_le C).trans h)

theorem re_pos (h : S.ρ.Between a b E) (n : ¬ IsZero E) (l : θ - π / 2 + S.φ < a) (l' : b < θ + π / 2 - S.φ) : 0 < re θ (S.Z E) := by
  have : a < b := not_le.1 fun k => n (h.isZero k)
  obtain ⟨w, x, y, z⟩ : ∃ w, θ - a ≤ w ∧ b - θ ≤ w ∧ w < π / 2 - S.φ := ⟨_, le_max_left .., le_max_right .., max_lt (by angles) (by angles)⟩
  have := S.nonneg
  exact (mul_pos (S.isNorm.pos n) (cos_pos_of_mem_Ioo ⟨by angles, by angles⟩)).trans_le (S.le_re (w := w) h.mono (by angles))

theorem I_pos (h : S.ρ.Between a (θ + π / 2) E) (l : θ + S.φ < a) (n : ¬ IsZero E) : 0 < S.I θ E :=
  S.re_pos h n (by angles) (by linarith [S.lt])

theorem I_neg (h : S.ρ.Between (θ - π / 2) b E) (l : b < θ - S.φ) (n : ¬ IsZero E) : S.I θ E < 0 := by
  rw [I, show θ + π / 2 = θ - π / 2 + π by ring, re_add_pi, neg_lt_zero]
  exact S.re_pos h n (by linarith [S.lt]) (by angles)

structure Wide (θ : ℝ) (A E B : D) : Prop where
  isExt : IsExt A E B
  below : S.ρ.below (θ + π / 2) A
  above : S.ρ.above (θ - π / 2) B

structure Low (θ : ℝ) (E : D) : Prop where
  wide : S.ρ.below (θ + π / 2) E
  quot {A B : D} : S.Wide θ A E B → S.I θ B ≤ 0

structure High (θ : ℝ) (E : D) : Prop where
  wide : S.ρ.above (θ - π / 2) E
  sub {A B : D} : S.Wide θ A E B → S.I θ A ≤ 0 → IsZero A

variable {S}

theorem High.nonneg (h : S.High θ E) (t : S.Wide θ A E B) : 0 ≤ S.I θ A :=
  (le_total ..).elim id fun k => ((S.I_add θ).zero (h.sub t k)).ge

theorem Low.below (h : S.Low θ E) (l : θ + S.φ < b) : S.ρ.below b E := by
  have := S.nonneg
  refine isZero_hi.1 (by_contra fun n => (S.I_pos (h.wide.between_hi b) l n).not_ge ?_)
  exact h.quot ⟨S.ρ.isExt b E, h.wide.lo b, (S.ρ.above_hi b E).mono⟩

theorem High.above (h : S.High θ E) (l : a < θ - S.φ) : S.ρ.above a E := by
  have := S.nonneg
  refine isZero_lo.1 (by_contra fun n => (S.I_neg (h.wide.between_lo a) l n).not_ge ?_)
  exact h.nonneg ⟨S.ρ.isExt a E, (S.ρ.below_lo a E).mono, h.wide.hi a⟩

theorem Low.of_iso (h : S.Low θ E) (e : E ≅ F) : S.Low θ F := ⟨h.wide.of_iso e, fun t => h.quot ⟨t.1.iso₂ e.symm, t.2, t.3⟩⟩

theorem High.of_iso (h : S.High θ E) (e : E ≅ F) : S.High θ F := ⟨h.wide.of_iso e, fun t => h.sub ⟨t.1.iso₂ e.symm, t.2, t.3⟩⟩

theorem low_shift : S.Low θ (E⟦(1 : ℤ)⟧) ↔ S.Low (θ + π) E := by
  refine ⟨fun h => ⟨h.wide.of_shift, fun t => S.I_shift ▸ h.quot ⟨t.1.shift 1, t.2.shift 1, t.3.shift 1⟩⟩,
    fun h => ⟨h.wide.shift 1, fun {A B} t => ?_⟩⟩
  rw [← (S.I_add θ).iso (shiftNegShift B (1 : ℤ)), I_shift]
  exact h.quot ⟨(t.1.shift (-1)).iso₂ (shiftShiftNeg E (1 : ℤ)), t.2.shift (-1), t.3.shift (-1)⟩

variable [IsTriangulated D]

theorem Low.perp (h : S.Low θ E) (k : S.High θ F) : Perp E F := fun f => by
  obtain ⟨K, i, t⟩ := IsTri.cocone f
  obtain ⟨J, p, t'⟩ := IsTri.cone (S.ρ.loι (θ + π / 2) K ≫ i)
  obtain ⟨_, v, s, -, rfl⟩ := (S.ρ.isTri _ K).exists_octahedron t t'
  have a := S.ρ.above_hi (θ + π / 2) K
  have b := S.ρ.below_lo (θ + π / 2) K
  have := k.sub ⟨s.isExt.rot, t'.isExt.below₃ b h.wide, a.shift 1⟩ (h.quot ⟨t'.isExt, b, s.isExt.above₂ a.mono k.wide⟩)
  rw [this.eq_of_src v 0, comp_zero]

theorem Wide.improve (t : S.Wide θ A E B) (l : S.φ < β) : ∃ A' B', IsExt A' E B' ∧ S.ρ.below (θ + β) A' ∧ S.ρ.above (θ - β) B' ∧
    S.I θ A' ≤ S.I θ A ∧ (S.I θ A ≤ S.I θ A' → IsZero A' → IsZero A) := by
  have := S.nonneg
  have c := S.ρ.cuts (θ + β) A
  obtain ⟨W, u, v⟩ := c.1.assoc t.1
  have d := S.ρ.cuts (θ - β) W
  obtain ⟨A', x, y⟩ := u.assoc' d.1
  have p := S.I_pos (t.2.between_hi (θ + β)) (by angles)
  have q := S.I_neg ((v.above₂ c.3.mono t.3).between_lo (θ - β)) (by angles)
  have p' := (em _).elim (fun z => ((S.I_add θ).zero z).ge) fun n => (p n).le
  have q' := (em _).elim (fun z => ((S.I_add θ).zero z).le) fun n => (q n).le
  have e := S.I_add θ c.1
  have e' := S.I_add θ x
  refine ⟨A', _, y, x.below₂ c.2 d.2.mono, d.3, by linarith, fun k z => c.1.isZero ?_ (by_contra fun n => by linarith [p n])⟩
  exact z.of_iso (x.nonempty_iso₁₂ (by_contra fun n => by linarith [q n])).some

end Sketch

structure Closed (μ : D → ℝ) (P : D → Prop) : Prop where
  ext {A B C} : IsExt A B C → P A → P C → P B
  limit {E} : (∀ ε > 0, ∃ A, P A ∧ ((∃ f : A ⟶ E, ConeLE μ f ε) ∨ ∃ f : E ⟶ A, ConeLE μ f ε)) → P E

structure Sketch.Window (S : Sketch D) (θ : ℝ) where
  (P Q : D → Prop)
  (β γ : ℝ)
  r : D → ℝ
  lt : S.φ < β
  nonneg : 0 ≤ γ
  le : γ ≤ π / 2
  closedP : Closed S.μ P
  closedQ : Closed S.μ Q
  of_below {E} : S.ρ.below (θ + β) E → P E
  of_above {E} : S.ρ.above (θ - β) E → Q E
  below {E} : P E → S.ρ.below (θ + γ) E
  above {E} : Q E → S.ρ.above (θ - γ) E
  additive : TriAdditive r
  le_r {E} : S.ρ.Between (θ - γ) (θ + γ) E → S.μ E ≤ r E

end RamanujanBound.Straightening
