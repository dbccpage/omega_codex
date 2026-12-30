import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Descent.Pencil

noncomputable section
namespace FormsAsCovers.Rate.Fast
open CategoryTheory Limits Real Set Filter RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] (σ : Stability D) {A B C E : D} {θ φ a b : ℝ}

theorem abs_proj (θ E) : |σ.proj θ E| ≤ σ.mass E := (σ.abs_proj_le θ E).trans (σ.norm_Z_le E)

def low (θ : ℝ) (E : D) : ℝ := σ.mass (σ.lo θ E)

theorem low_le (θ E) : low σ θ E ≤ σ.mass E := σ.mass_lo_le θ E

theorem low_mono (E : D) (a b : ℝ) (l : a ≤ b := by angles) : low σ a E ≤ low σ b E := σ.monotone_mass_lo E l

theorem low_biprod (θ) (A B : D) : low σ θ (A ⊞ B) = low σ θ A + low σ θ B :=
  (σ.mass_iso (σ.nonempty_lo_biprod θ A B).some).trans (σ.mass_biprod ..)

variable {σ}

theorem low_eq_zero (h : σ.above a E) (θ) (l : θ ≤ a := by angles) : low σ θ E = 0 := σ.mass_lo_eq_zero.2 (h.mono l)

variable (σ) in
theorem low_ext (t : IsExt A B C) (b a : ℝ) (l : b + π / 12 ≤ a := by angles) : low σ b B ≤ 144 * (low σ a A + low σ a C) := by
  have h := σ.mass_lo_ext t (w := π / 12) ⟨by angles, by angles⟩ l
  have c : cos (π / 12) ≤ 1 - 1 / 72 := (cos_le_one_sub_mul_cos_sq (abs_le.2 ⟨by angles, by angles⟩)).trans_eq (by field_simp; ring)
  unfold low; nlinarith [σ.mass_nonneg (σ.lo b B)]

theorem mass_le_two_mul (h : σ.Between (θ - π / 3) (θ + π / 3) E) : σ.mass E ≤ 2 * σ.proj θ E := by
  have := σ.mass_mul_cos_le' h (by angles) (by angles)
  rw [cos_pi_div_three] at this; linarith

theorem low_le_proj (h : σ.below φ E) : low σ (φ - π / 6) E ≤ 2 * σ.proj (φ - π / 2) E + 3 * low σ (φ - 2 * π / 3) E := by
  have t := σ.cuts_lo (a := φ - 2 * π / 3) (b := φ - π / 6) (by angles) E
  unfold low
  linarith [σ.mass_cuts t, σ.proj_additive (φ - π / 2) t.1, σ.proj_additive (φ - π / 2) (σ.isExt (φ - π / 6) E),
    σ.proj_nonneg (θ := φ - π / 2) (h.between_hi (φ - π / 6)).mono, abs_le.1 (abs_proj σ (φ - π / 2) (σ.lo (φ - 2 * π / 3) E)),
    mass_le_two_mul (θ := φ - π / 2) (σ.between_slice (φ - 2 * π / 3) (φ - π / 6) E).mono]

theorem mass_le_proj (h : σ.below φ E) : σ.mass E ≤ σ.proj φ E + 7 * σ.proj (φ - π / 2) E + 9 * low σ (φ - 2 * π / 3) E := by
  have t := σ.isExt (φ - π / 6) E
  have := low_le_proj h
  rw [low] at this
  linarith [σ.mass_lo_add_hi (φ - π / 6) E, σ.proj_additive (φ - π / 2) t, σ.proj_additive φ t, abs_le.1 (abs_proj σ (φ - π / 2) (σ.lo (φ - π / 6) E)),
    abs_le.1 (abs_proj σ φ (σ.lo (φ - π / 6) E)), mass_le_quadrant σ (a := φ - π / 2) (b := φ) (h.between_hi (φ - π / 6)).mono (by ring)]

theorem neg_low_le (h : σ.below φ E) : -low σ (φ - 2 * π / 3) E ≤ σ.proj (φ - π / 2) E := by
  unfold low
  linarith [σ.proj_additive (φ - π / 2) (σ.isExt (φ - 2 * π / 3) E), abs_le.1 (abs_proj σ (φ - π / 2) (σ.lo (φ - 2 * π / 3) E)),
    σ.proj_nonneg (θ := φ - π / 2) (h.between_hi (φ - 2 * π / 3)).mono]

theorem mass_le_wide (h : σ.below (φ + π / 2) E) : σ.mass E ≤ 4 * σ.proj φ E - σ.proj (φ - π / 2) E + 6 * low σ (φ - π / 3) E := by
  have t := σ.cuts_lo (a := φ - π / 3) (b := φ) (by angles) E
  have u := σ.cuts φ E
  have q := mass_le_quadrant σ (h.between_hi φ) rfl
  rw [show φ + π / 2 = φ - π / 2 + π by ring, σ.proj_add_pi] at q
  unfold low
  linarith [σ.proj_nonneg (θ := φ) (h.between_hi φ).mono, σ.mass_cuts t, σ.mass_cuts u,
    σ.proj_additive φ t.1, σ.proj_additive φ u.1, σ.proj_additive (φ - π / 2) t.1, σ.proj_additive (φ - π / 2) u.1,
    abs_le.1 (abs_proj σ (φ - π / 2) (σ.lo (φ - π / 3) E)), abs_le.1 (abs_proj σ φ (σ.lo (φ - π / 3) E)),
    abs_le.1 (abs_proj σ (φ - π / 2) (σ.slice (φ - π / 3) φ E)), mass_le_two_mul (θ := φ) (σ.between_slice (φ - π / 3) φ E).mono]

variable (σ) in
theorem exists_cuts {ι : Type*} [Fintype ι] {A B : ι → D} (f : ∀ i, A i ⟶ B i) {c : ι → ℝ} (p : ∀ i, 0 < c i) (h : ∀ i, σ.mass (cone (f i)) ≤ c i)
    {w : ℝ} (hw : 0 < w) (a : ℝ) (N : ℕ) :
    ∃ s ∈ Ioc a (a + w), ∀ k ≤ N, ∀ i, σ.mass (cone (σ.loMap (s + k * w) (f i))) ≤ (1 + 6 / w * Fintype.card ι) * c i := by
  obtain ⟨s, m, k⟩ := exists_grid σ f (c := fun i => (c i)⁻¹) (fun i => (inv_pos.2 (p i)).le) hw a (N + 1)
  refine ⟨s, m, fun j l i => ?_⟩
  have pos θ i : 0 ≤ (c i)⁻¹ * defect σ θ (f i) := mul_nonneg (inv_pos.2 (p i)).le (by simp)
  have : (c i)⁻¹ * defect σ (s + j * w) (f i) ≤ 6 / w * Fintype.card ι :=
    (Finset.single_le_sum (fun i _ => pos (s + j * w) i) (Finset.mem_univ i)).trans <|
      (Finset.single_le_sum (fun (j : ℕ) _ => Finset.sum_nonneg fun i _ => pos (s + j * w) i) (Finset.mem_range_succ_iff.2 l)).trans <| k.trans <| by
        gcongr; simpa using Finset.sum_le_sum (s := .univ) fun i _ => (inv_mul_le_one₀ (p i)).2 (h i)
  rw [inv_mul_le_iff₀ (p i)] at this
  grw [mass_cone_lo, σ.mass_lo_le, h i]; linarith

variable {P : Pencil D}

theorem Pencil.Gentle.fib_lo (t : P.Gentle σ) (j θ E) : σ.mass (P.fib j (σ.lo θ E)) ≤ 144 * σ.mass (cone (σ.loMap θ (P.x j E))) := by
  have u : σ.below θ (P.tw 1 (σ.lo θ E)) := t.below_tw 1 (σ.below_lo θ E)
  let k := u.lift ((P.T 1).map (σ.loι θ E))
  have e : P.x j _ ≫ k = σ.loMap θ (P.x j E) := (σ.below_lo θ E).hom_ext (by simp [k, P.natural j (σ.loι θ E)])
  have b : σ.above (θ - π / 6) (cone k) := (ext_comp (u.lift_ι _)).above₁
    ((Turns.above t (σ.above_hi θ E)).of_iso ((σ.isTri θ E).map (P.T 1)).coneIso.symm) ((σ.above_hi θ _).of_iso (σ.isTri θ _).coneIso.symm)
  have l := low_ext σ (ext_comp e).inv θ (θ + π / 12)
  rw [low, σ.mass_iso ((ext_cone (P.x j _)).below₃ (σ.below_lo θ E) u).loIso, low_eq_zero (b.shift (θ := θ + π / 12) (-1)) _ le_rfl] at l
  grw [l, low_le, zero_add]

theorem Pencil.vert_fib (j E) : P.vert σ (P.fib j E) = 0 :=
  le_antisymm ((P.vert_le σ (j + 1) _).trans (σ.mass_zero ((tri_cone _).isIso_left.1 (P.far (by simp) E))).le) ((P.isSemi σ).nonneg _)

theorem Pencil.Gentle.vert_lo_fib (t : P.Gentle σ) (j θ E) : P.vert σ (σ.lo θ (P.fib j E)) ≤ 0 := by
  have := P.far (i := j + 1) (j := j) (by simp) E
  have i : IsIso (σ.loMap θ (P.x (j + 1) (P.fib j E))) := (σ.loFunctor θ).map_isIso _
  simpa [σ.mass_zero ((tri_cone _).isIso_left.1 i)] using (P.vert_le σ _ _).trans (t.fib_lo (j + 1) θ (P.fib j E))

variable (P σ) in
structure IsGauge (g : D → ℝ) (w q c : ℝ) : Prop extends IsSemi g where
  one_le : 1 ≤ c
  w_nonneg : 0 ≤ w
  q_nonneg : 0 ≤ q
  ge (E : D) : w * σ.mass E + q * P.vert σ E ≤ g E
  cut {A E B : D} {θ : ℝ} : IsExt A E B → σ.below (θ + 2 * π / 3) A → σ.above θ B → g A ≤ c * (g E + w * σ.mass A + q * P.vert σ A)
  fib (j : ℕ) (E : D) : g (P.fib j E) ≤ c * σ.mass (P.fib j E)

namespace IsGauge
variable {g : D → ℝ} {w q c : ℝ} (h : IsGauge σ P g w q c)
include h

theorem tw (n : ℕ) (E) : g (P.tw n E) ≤ g E + n * c * P.vert σ E :=
  sub_le_iff_le_add'.1 <| P.le_mul_vert σ (mul_nonneg n.cast_nonneg (zero_le_one.trans h.one_le)) fun j => by
    grw [P.semi_tw h.toIsSemi j n E, h.fib]; linarith

theorem lo {k ω : ℝ} (l : g E ≤ ω) (v : q * P.vert σ (σ.lo θ E) ≤ k * ω) : g (σ.lo θ E) ≤ c * ((2 + k) * ω) := by
  have := h.w_nonneg
  refine (h.cut (σ.isExt θ E) (σ.below_lo θ E).mono (σ.above_hi θ E)).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans h.one_le))
  grw [σ.mass_lo_le]; linarith [h.ge E, mul_nonneg h.q_nonneg ((P.isSemi σ).nonneg E)]

end IsGauge
end FormsAsCovers.Rate.Fast
