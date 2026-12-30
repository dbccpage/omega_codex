import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Defs
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Descent.Main

set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits Real Set Filter RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent ZeroObject FormsAsCovers.Rate.Fast

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {M A B C E G : D} {τ : D → ℝ} {a c ω θ φ : ℝ} {k l : ℕ}

theorem Made.zero (h : σ.above (-(2 * π / 3)) M) : Made σ M 0 := Made.base.sub h.cuts.isExt h

theorem Made.hi (h : Made σ M E) (θ) (l : θ ≤ π / 6 := by angles) : Made σ M (σ.hi θ E) := h.quot (σ.isExt θ E) ((σ.below_lo θ E).mono l)

namespace IsPart

theorem iso (h : IsPart σ M A) (e : A ≅ B) : IsPart σ M B := ⟨h.1.iso e, h.2.of_iso e⟩

theorem sub (h : IsPart σ M E) (t : IsExt A E B) (a : σ.below (π / 6) A) (b : σ.above (-(2 * π / 3)) B) : IsPart σ M A :=
  ⟨h.1.sub t b, t.above₁ h.2.above b, a⟩

theorem quot (h : IsPart σ M E) (t : IsExt A E B) (a : σ.below (π / 6) A) (b : σ.above (-(2 * π / 3)) B) : IsPart σ M B :=
  ⟨h.1.quot t a, b, t.below₃ a h.2.below⟩

theorem lo (h : IsPart σ M E) (θ) : IsPart σ M (σ.lo θ E) := h.sub (σ.isExt θ E) (h.2.below.lo θ) (h.2.above.hi θ)

theorem hi (h : IsPart σ M E) (θ) : IsPart σ M (σ.hi θ E) := h.quot (σ.isExt θ E) (h.2.below.lo θ) (h.2.above.hi θ)

theorem zero (h : IsPart σ M E) : IsPart σ M 0 := h.sub h.2.above.cuts.isExt (.zero (isZero_zero D)) h.2.above

theorem sum (h : IsPart σ M A) (k : IsPart σ M B) : IsPart σ M (A ⊞ B) := ⟨h.1.sum k.1, h.2.biprod k.2⟩

end IsPart

variable (D) in
structure Cost where
  toFun : D → ℝ
  Thick : D → Prop

instance : CoeFun (Cost D) fun _ => D → ℝ := ⟨Cost.toFun⟩

variable {g : Cost D}

variable (σ) in
structure IsSubobjectBoundedSeminormCost (g : Cost D) (c : ℝ) : Prop extends IsSemi g where
  thick : Tests.IsTriClass g.Thick
  keeps {A E B : D} {θ : ℝ} : IsExt A E B → σ.below (θ + 2 * π / 3) A → σ.above θ B → g.Thick E → g.Thick A
  two_le : 2 ≤ c
  cut {A E B : D} {θ : ℝ} : IsExt A E B → σ.below (θ + 2 * π / 3) A → σ.above θ B → g A ≤ c * g E

variable (σ) in
structure Light (g : Cost D) (c ω : ℝ) (k : ℕ) (E : D) : Prop where
  cost : IsSubobjectBoundedSeminormCost σ g c
  thick : g.Thick E
  le : g E ≤ c ^ k * ω

namespace Light

theorem nonneg (h : Light σ g c ω k E) : 0 ≤ ω :=
  nonneg_of_mul_nonneg_right ((h.cost.nonneg E).trans h.le) (pow_pos (by linarith [h.cost.two_le]) k)

theorem mono (h : Light σ g c ω k E) (l) (e : k ≤ l := by omega) : Light σ g c ω l E :=
  ⟨h.cost, h.thick, h.le.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [h.cost.two_le]) e) h.nonneg)⟩

theorem iso (h : Light σ g c ω k A) (e : A ≅ B) : Light σ g c ω k B := ⟨h.cost, h.cost.thick.iso e h.thick, h.cost.iso e ▸ h.le⟩

theorem add_le (h : Light σ g c ω k A) (i : Light σ g c ω l B) : g A + g B ≤ c ^ (max k l + 1) * ω := by
  have a := (h.mono (max k l)).le
  have b := (i.mono (max k l)).le
  rw [pow_succ]; nlinarith [h.cost.two_le, h.cost.nonneg A]

theorem left (t : IsExt A B C) (h : Light σ g c ω k B) (i : Light σ g c ω l C) : Light σ g c ω (max k l + 1) A :=
  ⟨h.cost, h.cost.thick.ext₁ t h.thick i.thick, (h.cost.le₁ t).trans (h.add_le i)⟩

theorem middle (t : IsExt A B C) (h : Light σ g c ω k A) (i : Light σ g c ω l C) : Light σ g c ω (max k l + 1) B :=
  ⟨h.cost, h.cost.thick.ext₂ t h.thick i.thick, (h.cost.le_add t).trans (h.add_le i)⟩

theorem right (t : IsExt A B C) (h : Light σ g c ω k A) (i : Light σ g c ω l B) : Light σ g c ω (max k l + 1) C :=
  ⟨h.cost, h.cost.thick.ext₃ t h.thick i.thick, (h.cost.le₃ t).trans (h.add_le i)⟩

theorem sub (h : Light σ g c ω k E) (t : IsExt A E B) (a : σ.below φ A) (b : σ.above θ B) (l : φ ≤ θ + 2 * π / 3 := by angles) : Light σ g c ω (k + 1) A :=
  ⟨h.cost, h.cost.keeps t (a.mono l) b h.thick, (h.cost.cut t (a.mono l) b).trans (by rw [pow_succ]; nlinarith [h.le, h.cost.two_le])⟩

theorem quot (h : Light σ g c ω k E) (t : IsExt A E B) (a : σ.below φ A) (b : σ.above θ B) (l : φ ≤ θ + 2 * π / 3 := by angles) : Light σ g c ω (k + 2) B :=
  ((h.sub t a b l).right t h).mono _

theorem lo (h : Light σ g c ω k E) (θ) : Light σ g c ω (k + 1) (σ.lo θ E) := h.sub (σ.isExt θ E) (σ.below_lo θ E) (σ.above_hi θ E)

theorem hi (h : Light σ g c ω k E) (θ) : Light σ g c ω (k + 2) (σ.hi θ E) := h.quot (σ.isExt θ E) (σ.below_lo θ E) (σ.above_hi θ E)

end Light

variable (σ) in
structure OnCones (M : D) (τ : D → ℝ) (g : Cost D) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  additive : TriAdditive τ
  le {A B E : D} : IsPart σ M A → IsPart σ M B → IsExt A B E → g.Thick E → |τ E| ≤ a * σ.mass E + g E

namespace OnCones
variable (h : OnCones σ M τ g a) {η : ℝ}
include h

theorem two (p : IsPart σ M A) (q : IsPart σ M B) (t : IsExt A B E) (i : Light σ g c ω k E) (m : σ.mass E ≤ η) (l : k ≤ 12 := by omega) :
    |τ E| ≤ a * η + c ^ 12 * ω := (h.le p q t i.thick).trans (add_le_add (mul_le_mul_of_nonneg_left m h.nonneg) (i.mono _ l).le)

theorem one (p : IsPart σ M E) (i : Light σ g c ω k E) (m : σ.mass E ≤ η) (l : k ≤ 12 := by omega) : |τ E| ≤ a * η + c ^ 12 * ω :=
  h.two p.zero p p.2.above.cuts.isExt i m l

theorem three (p : IsPart σ M A) (q : IsPart σ M B) (r : IsPart σ M C) (t : IsExt A B G) (u : IsExt E G C) (i : Light σ g c ω k E) (m : σ.mass E ≤ η)
    (l : k ≤ 9 := by omega) : |τ E| ≤ a * η + c ^ 12 * ω := by
  have s := σ.cuts (-(2 * π / 3)) E
  obtain ⟨G', v, w⟩ := s.isExt.assoc u
  obtain ⟨I, x, y⟩ := t.assoc' v
  have lo := x.below₂ p.2.below s.below.mono
  have hi := w.above₂ s.above r.2.above
  have e := ((i.mono 9 l).lo (-(2 * π / 3))).add_le ((i.mono 9 l).hi (-(2 * π / 3)))
  have := mul_le_mul_of_nonneg_left m h.nonneg
  rw [σ.mass_cuts s] at this
  grw [h.additive s.isExt, abs_add_le, h.le p (q.sub y lo hi) x (i.lo _).thick, ← abs_neg (τ (σ.hi ..)), show -τ (σ.hi (-(2 * π / 3)) E) = τ ((σ.hi (-(2 * π / 3)) E)⟦(1 : ℤ)⟧) by
    linarith [h.additive w, h.additive w.rot], h.le (q.quot y lo hi) r w.rot (i.cost.thick.shift 1 (i.hi _).thick), σ.isNorm.shift, i.cost.shift]
  norm_num at e; linarith

end OnCones

theorem low_le_six (h : σ.below φ E) : low σ (φ - π / 12) E ≤ 6 * σ.proj (φ - π / 2) E + 7 * low σ (φ - 2 * π / 3) E := by
  have t := σ.cuts_lo (a := φ - 2 * π / 3) (b := φ - π / 12) (by angles) E
  have m := σ.mass_mul_cos_le' (θ := φ - π / 2) (w := π / 2 - π / 12) (σ.between_slice (φ - 2 * π / 3) (φ - π / 12) E).mono (by angles) (by angles)
  have s : 1 / 6 ≤ sin (π / 12) := (mul_le_sin (by angles) (by angles)).trans_eq' (by field_simp; norm_num)
  grw [cos_pi_div_two_sub, ← s] at m
  · unfold low
    linarith [σ.mass_cuts t, σ.proj_additive (φ - π / 2) t.1, σ.proj_additive (φ - π / 2) (σ.isExt (φ - π / 12) E),
      σ.proj_nonneg (θ := φ - π / 2) (h.between_hi (φ - π / 12)).mono, abs_le.1 (abs_proj σ (φ - π / 2) (σ.lo (φ - 2 * π / 3) E))]
  · simp

end FormsAsCovers.Summit.Transport
