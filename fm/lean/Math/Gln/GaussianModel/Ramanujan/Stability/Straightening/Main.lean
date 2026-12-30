import Gln.GaussianModel.Ramanujan.Stability.Straightening.ExactFunctorBounds
import Gln.GaussianModel.Ramanujan.Stability.Milnor

namespace RamanujanBound
open CategoryTheory Limits Real Set Straightening Slicing

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  {D' : Type*} [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] [IsTriangulated D']
  {ρ : Slicing D} {σ : Stability D} {τ : Stability D'}

section
variable {U : D ⥤ D'} [U.CommShift ℤ] [U.IsTriangulated] {η : ℝ}

theorem Slicing.straighten (t : ρ.Turns τ U.obj η) (l : η ∈ Icc 0 (1 / 10)) (c : ρ.Complete fun E => τ.mass (U.obj E)) :
    ∃ σ : Stability D, (∀ E, σ.Z E = τ.Z (U.obj E)) ∧ σ.Turns τ U.obj (2 * η) ∧ (∀ β > η, ρ.Turns σ id β) ∧
      ∀ E, σ.mass E ≤ τ.mass (U.obj E) ∧ τ.mass (U.obj E) ≤ 2 * σ.mass E := by
  obtain ⟨p, l⟩ := l
  have := pi_gt_three
  let S : Sketch D := ⟨ρ, _, _, η, c, τ.additive.comp U, p, by angles, fun _ => τ.norm_Z_le _,
    fun h _ => τ.mass_mul_cos_le (t.between h).mono (by angles)⟩
  have W (θ) : S.Window θ :=
  { P := _, Q := _, β := 1 / 5, γ := 3 / 5, r := fun E => 2 * τ.proj θ (U.obj E)
    lt := show η < _ by angles
    nonneg := by angles
    le := by angles
    closedP := (τ.closed_below (θ + 2 / 5)).comap (U := U) one_pos fun _ => (one_mul _).ge
    closedQ := (τ.closed_above (θ - 2 / 5)).comap (U := U) one_pos fun _ => (one_mul _).ge
    of_below h := (t.1 h).mono
    of_above h _ _ := (t.2 h).mono
    below h := isZero_hi.1 (c.eq_zero.1 (τ.mass_zero (t.isZero_map_hi h)))
    above h := isZero_lo.1 (c.eq_zero.1 (τ.mass_zero (t.isZero_map_lo (h (θ - 1 / 2) (by angles)))))
    additive := ((τ.proj_additive θ).comp U).const_mul 2
    le_r {E} h := show τ.mass _ ≤ _ by
      nlinarith [τ.mass_mul_cos_le (θ := θ) (w := 1) (t.between h).mono (by angles), one_sub_sq_div_two_le_cos (x := 1), τ.mass_nonneg (U.obj E)] }
  have k : (S.stability W).Turns τ U.obj (2 * η) :=
    ⟨fun θ _ h => τ.below_of_forall_gt fun a _ => (t.1 (Sketch.Low.below h (show θ + η < a - η by angles))).mono,
      ((raises_id_iff.1 (S.raises W)).comp t.2).mono (two_mul η).ge⟩
  exact ⟨S.stability W, fun _ => rfl, k, fun _ => S.turns W,
    fun E => ⟨Stability.mass_le_map k (by angles) (fun _ => rfl) E, Stability.mass_map_le k (by angles) (fun _ => rfl) E⟩⟩

end

structure Stability.IsPair (σ : Stability D) (τ : Stability D') (U₀ U₁ : D → D') (a₀ a₁ φ₀ φ₁ : ℝ) : Prop where
  Z (E) : σ.Z E = a₀ * Complex.exp (φ₀ * Complex.I) * τ.Z (U₀ E) + a₁ * Complex.exp (φ₁ * Complex.I) * τ.Z (U₁ E)
  below {θ E} : τ.below (θ - φ₀) (U₀ E) → τ.below (θ - φ₁) (U₁ E) → σ.below θ E
  of_below {θ E} : σ.below θ E → τ.below (θ - φ₀) (U₀ E) ∧ τ.below (θ - φ₀) (U₁ E)
  above {θ E} : τ.above (θ - φ₀) (U₀ E) → τ.above (θ - φ₁) (U₁ E) → σ.above θ E
  of_above {θ E} : σ.above θ E → τ.above (θ - φ₁) (U₀ E) ∧ τ.above (θ - φ₁) (U₁ E)
  mass_le (E) : σ.mass E ≤ a₀ * τ.mass (U₀ E) + a₁ * τ.mass (U₁ E)
  le_mass (E) : (a₀ * τ.mass (U₀ E) + a₁ * τ.mass (U₁ E)) * cos ((φ₁ - φ₀) / 2) ≤ σ.mass E

variable {U₀ U₁ : D ⥤ D'} [U₀.CommShift ℤ] [U₀.IsTriangulated] [U₁.CommShift ℤ] [U₁.IsTriangulated] {a₀ a₁ φ₀ φ₁ m φ : ℝ}

namespace Straightening

variable (ρ τ U₀ U₁ a₀ a₁ φ) in
structure Pair : Prop where
  t₀ : ρ.Turns τ U₀.obj 0
  t₁ : ρ.Turns τ U₁.obj 0
  c : ρ.Complete fun E => τ.mass (U₀.obj E) + τ.mass (U₁.obj E)
  p₀ : 0 < a₀
  p₁ : 0 < a₁
  nonneg : 0 ≤ φ
  lt : φ < π / 2

namespace Pair
variable (H : Pair ρ τ U₀ U₁ a₀ a₁ φ) {θ : ℝ} {E : D}
include H

theorem isZero (h : IsZero (U₀.obj E)) (k : IsZero (U₁.obj E)) : IsZero E := H.c.eq_zero.1 (by simp [τ.mass_zero h, τ.mass_zero k])

theorem below (h : τ.below θ (U₀.obj E) ∧ τ.below θ (U₁.obj E)) : ρ.below θ E :=
  isZero_hi.1 (H.isZero (H.t₀.isZero_map_hi h.1) (H.t₁.isZero_map_hi h.2))

theorem above (h : τ.above θ (U₀.obj E)) (k : τ.above θ (U₁.obj E)) : ρ.above θ E :=
  isZero_lo.1 (H.isZero (H.t₀.isZero_map_lo h) (H.t₁.isZero_map_lo k))

theorem complete : ρ.Complete fun E => a₀ * τ.mass (U₀.obj E) + a₁ * τ.mass (U₁.obj E) := by
  have p := H.p₀
  have q := H.p₁
  have l (E) : τ.mass (U₀.obj E) + τ.mass (U₁.obj E) ≤ (min a₀ a₁)⁻¹ * (a₀ * τ.mass (U₀.obj E) + a₁ * τ.mass (U₁.obj E)) := by
    rw [le_inv_mul_iff₀ (by positivity), mul_add]; gcongr <;> simp
  refine H.c.of_le (c' := max a₀ a₁) ⟨fun t => ?_, fun A => ?_, fun {A} => ⟨fun h => H.c.isZero ?_, fun h => ?_⟩⟩ l fun E => ?_
  · nlinarith [τ.isNorm.le_add (t.map U₀), τ.isNorm.le_add (t.map U₁)]
  · congr 2 <;> exact (τ.mass_iso ((Functor.commShiftIso _ (1 : ℤ)).app A)).trans (τ.mass_shift _ _)
  · simpa [h] using l A
  · simp [τ.mass_zero (U₀.map_isZero h), τ.mass_zero (U₁.map_isZero h)]
  · rw [mul_add]; gcongr <;> simp

variable (m)

noncomputable abbrev sketch : Sketch D where
  ρ := ρ.rotate m
  μ E := a₀ * τ.mass (U₀.obj E) + a₁ * τ.mass (U₁.obj E)
  Z E := a₀ * Complex.exp (↑(m - φ) * Complex.I) * τ.Z (U₀.obj E) + a₁ * Complex.exp (↑(m + φ) * Complex.I) * τ.Z (U₁.obj E)
  φ := φ
  complete := H.complete.of_bounded fun _ ⟨_, _, h⟩ => ⟨_, _, h⟩
  additive := ((τ.additive.comp U₀).const_mul _).add ((τ.additive.comp U₁).const_mul _)
  nonneg := H.nonneg
  lt := H.lt
  norm_le E := norm_add_le_of_le (by rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg H.p₀.le]; exact mul_le_mul_of_nonneg_left (τ.norm_Z_le _) H.p₀.le)
    (by rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg H.p₁.le]; exact mul_le_mul_of_nonneg_left (τ.norm_Z_le _) H.p₁.le)
  le_re {θ w E} h l := by
    have := H.nonneg
    have h : ρ.Between (θ - w - m) (θ + w - m) E := ⟨h.1, h.2⟩
    rw [re_add, re_mul, re_mul, add_mul, mul_assoc, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (τ.mass_mul_cos_le (H.t₀.between h).mono (by angles)) H.p₀.le)
      (mul_le_mul_of_nonneg_left (τ.mass_mul_cos_le (H.t₁.between h).mono (by angles)) H.p₁.le)

theorem re_eq : re θ ((H.sketch m).Z E) = a₀ * τ.proj (θ - (m - φ)) (U₀.obj E) + a₁ * τ.proj (θ - (m + φ)) (U₁.obj E) := by
  dsimp only; rw [re_add, re_mul, re_mul]; rfl

theorem window (θ : ℝ) : Nonempty ((H.sketch m).Window θ) := by
  obtain ⟨β, x, y⟩ := exists_between H.lt
  obtain ⟨γ, y, z⟩ := exists_between y
  have := H.nonneg
  have a (E) : τ.mass (U₀.obj E) ≤ a₀⁻¹ * (H.sketch m).μ E := by simp [le_inv_mul_iff₀ H.p₀, H.p₁]
  have b (E) : τ.mass (U₁.obj E) ≤ a₁⁻¹ * (H.sketch m).μ E := by simp [le_inv_mul_iff₀ H.p₁, H.p₀]
  exact ⟨{
    P := _, Q := _, β, γ, r := _, lt := x, nonneg := by angles, le := z.le
    closedP := ((τ.closed_below (θ + β - m)).comap (inv_pos.2 H.p₀) a).and ((τ.closed_below (θ + β - m)).comap (inv_pos.2 H.p₁) b)
    closedQ := ((τ.closed_above (θ - β - m)).comap (inv_pos.2 H.p₀) a).and ((τ.closed_above (θ - β - m)).comap (inv_pos.2 H.p₁) b)
    of_below h := ⟨(H.t₀.1 h).mono, (H.t₁.1 h).mono⟩
    of_above h := ⟨fun _ _ => (H.t₀.2 h).mono, fun _ _ => (H.t₁.2 h).mono⟩
    below h := below_rotate.2 (H.below h).mono
    above h := H.above (h.1 _ (by angles)) (h.2 _ (by angles))
    additive := ((((τ.proj_additive (θ - m)).comp U₀).const_mul a₀).add (((τ.proj_additive (θ - m)).comp U₁).const_mul a₁)).const_mul (cos γ)⁻¹
    le_r {E} h := by
      have h : ρ.Between (θ - γ - m) (θ + γ - m) E := ⟨h.1, h.2⟩
      dsimp only
      rw [le_inv_mul_iff₀' (cos_pos_of_mem_Ioo ⟨by angles, z⟩), add_mul, mul_assoc, mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left (τ.mass_mul_cos_le (H.t₀.between h).mono (by angles)) H.p₀.le)
        (mul_le_mul_of_nonneg_left (τ.mass_mul_cos_le (H.t₁.between h).mono (by angles)) H.p₁.le) }⟩

variable {m} (W : ∀ θ, (H.sketch m).Window θ)

theorem of_low (h : (H.sketch m).Low θ E) : τ.below (θ - (m - φ)) (U₀.obj E) ∧ τ.below (θ - (m - φ)) (U₁.obj E) :=
  ⟨τ.below_of_forall_gt fun a _ => (H.t₀.1 (h.below (show θ + φ < a + m by angles))).mono,
    τ.below_of_forall_gt fun a _ => (H.t₁.1 (h.below (show θ + φ < a + m by angles))).mono⟩

theorem low (h : τ.below (θ - (m - φ)) (U₀.obj E)) (k : τ.below (θ - (m + φ)) (U₁.obj E)) : (H.sketch m).Low θ E := by
  obtain ⟨t₀, t₁, -, p, q, _, _⟩ := id H
  refine ⟨H.below ⟨h.mono, k.mono⟩, fun t => ?_⟩
  have a := τ.proj_nonneg (θ := θ + π / 2 - (m - φ) - π) ⟨(t₀.2 t.3).mono, (t.1.map U₀).below₃ (t₀.1 t.2) h.mono⟩
  have b := τ.proj_nonneg (θ := θ + π / 2 - (m + φ) - π) ⟨(t₁.2 t.3).mono, (t.1.map U₁).below₃ (t₁.1 t.2) k.mono⟩
  rw [Stability.proj_sub_pi] at a b
  rw [Sketch.I, re_eq]
  nlinarith

theorem high (h : τ.above (θ - (m - φ)) (U₀.obj E)) (k : τ.above (θ - (m + φ)) (U₁.obj E)) : (H.sketch m).High θ E := by
  obtain ⟨t₀, t₁, -, p, q, _, _⟩ := id H
  refine ⟨H.above h.mono k.mono, fun {A B} t l => ?_⟩
  have a : τ.Between (θ + π / 2 - (m - φ) - π / 2) _ _ := ⟨(t.1.map U₀).above₁ h.mono (t₀.2 t.3), t₀.1 t.2⟩
  have b : τ.Between (θ + π / 2 - (m + φ) - π / 2) _ _ := ⟨(t.1.map U₁).above₁ k.mono (t₁.2 t.3), t₁.1 t.2⟩
  have x := τ.proj_nonneg ⟨a.1, a.2.mono⟩
  have y := τ.proj_nonneg ⟨b.1, b.2.mono⟩
  rw [Sketch.I, re_eq] at l
  exact H.isZero (by_contra fun n => by nlinarith [τ.proj_pos a n]) (by_contra fun n => by nlinarith [τ.proj_pos b n])

theorem mass_le (E : D) : (Sketch.stability W).mass E ≤ (H.sketch m).μ E := by
  obtain ⟨t₀, t₁, -, p, q, _, l⟩ := id H
  have := le_of_small (f := fun w => (Sketch.stability W).mass E * cos (φ + 2 * w)) (g := fun w => (H.sketch m).μ E * (cos φ + w))
    (half_pos (sub_pos.2 l)) fun w x y => by
      have c : 0 ≤ cos (φ + 2 * w) := cos_nonneg_of_mem_Icc ⟨by angles, by angles⟩
      induction E using ρ.thin_induction x with
      | thin θ E h =>
        have a := (Sketch.stability W).mass_mul_cos_le (θ := θ + m) (w := φ + 2 * w) (E := E) ((Sketch.turns W (show φ < φ + w by angles)).between
          (a := θ + m) (b := θ + m + w) ⟨above_rotate.2 h.1.mono, below_rotate.2 h.2.mono⟩).mono (by angles)
        refine (a.trans_eq (H.re_eq m)).trans ?_
        grw [τ.proj_le_of_thin (θ := θ) (w := w) (t₀.between h).mono, τ.proj_le_of_thin (θ := θ) (w := w) (t₁.between h).mono]
        rw [show θ - (θ + m - (m - φ)) = -φ by ring, show θ - (θ + m - (m + φ)) = φ by ring, cos_neg]
        dsimp only; linarith
      | cut θ A E B t a b =>
        dsimp only at a b ⊢
        grw [(Sketch.stability W).isNorm.le_add t.1, τ.mass_cuts (t₀.cuts t), τ.mass_cuts (t₁.cuts t)]
        linarith
  exact le_of_mul_le_mul_right (by simpa using this) (cos_pos_of_mem_Ioo ⟨by angles, l⟩)

end Pair
end Straightening

theorem Slicing.pair (t₀ : ρ.Turns τ U₀.obj 0) (t₁ : ρ.Turns τ U₁.obj 0) (c : ρ.Complete fun E => τ.mass (U₀.obj E) + τ.mass (U₁.obj E))
    (p₀ : 0 < a₀) (p₁ : 0 < a₁) (l : φ₀ ≤ φ₁) (l' : φ₁ < φ₀ + π) :
    ∃ σ : Stability D, σ.IsPair τ U₀.obj U₁.obj a₀ a₁ φ₀ φ₁ ∧ ρ.Raises σ id φ₁ ∧ ρ.Lowers σ id (-φ₀) ∧ σ.Complete σ.mass := by
  obtain ⟨m, φ, rfl, rfl⟩ : ∃ m φ, φ₀ = m - φ ∧ φ₁ = m + φ := ⟨(φ₀ + φ₁) / 2, (φ₁ - φ₀) / 2, by ring, by ring⟩
  have H : Pair ρ τ U₀ U₁ a₀ a₁ φ := ⟨t₀, t₁, c, p₀, p₁, by angles, by angles⟩
  have W (θ) := (H.window m θ).some
  have r : ρ.Raises (Sketch.stability W) id (m + φ) := fun θ _ h => (Sketch.raises W (θ := θ + m) (below_rotate.2 h.mono)).mono (add_assoc ..).le
  refine ⟨Sketch.stability W, ⟨fun _ => rfl, H.low, H.of_low, H.high,
    fun h => ⟨(t₀.2 (raises_id_iff.1 r h)).mono, (t₁.2 (raises_id_iff.1 r h)).mono⟩, H.mass_le W, fun E => ?_⟩, r,
    raises_id_iff.1 fun _ _ h => (H.below (H.of_low h)).mono, ((H.sketch m).complete.of_turns (Sketch.turns W H.lt)).of_le (Stability.isNorm _)
      (fun E => (le_inv_mul_iff₀' (cos_pos_of_mem_Ioo ⟨by angles, H.lt⟩)).2 (Sketch.le_mass W E)) fun E => (H.mass_le W E).trans (one_mul _).ge⟩
  rw [show (m + φ - (m - φ)) / 2 = φ by ring]
  exact Sketch.le_mass W E

end RamanujanBound
