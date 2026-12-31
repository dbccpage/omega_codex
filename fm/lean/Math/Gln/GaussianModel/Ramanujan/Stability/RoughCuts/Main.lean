import Gln.GaussianModel.Ramanujan.Stability.RoughCuts.Aisle
import Gln.GaussianModel.Ramanujan.Stability.Straightening.Main

namespace RamanujanBound
open CategoryTheory Limits Real Slicing Filter Topology
open scoped ENNReal

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {M : Type*} [Category M] [Preadditive M] [HasZeroObject M] [HasShift M ℤ] [∀ n : ℤ, (shiftFunctor M n).Additive] [Pretriangulated M]
  [IsTriangulated D] [HasCoproducts.{0} D] [HasProductsOfShape ℕ D] [Sized D]
  [IsTriangulated M] [HasCoproducts.{0} M] [HasProductsOfShape ℕ M] [Sized M]
  {τ : Stability (FinPart D)} {U : M ⥤ D} [U.CommShift ℤ] [U.IsTriangulated] [∀ ι : Type, PreservesColimitsOfShape (Discrete ι) U]
  [KeepsFin U] {ε θ C : ℝ}

variable (U C) in
structure KeepsSize : Prop where
  nonneg : 0 ≤ C
  map_le (E : M) : esize (U.obj E) ≤ .ofReal C * esize E
  le_map (E : M) : esize E ≤ .ofReal C * esize (U.obj E)

namespace KeepsSize
variable (k : KeepsSize U C) {E F : M}
include k

theorem fin (h : isFin D (U.obj E)) : isFin M E := (k.le_map E).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)

theorem isZero (h : IsZero (U.obj E)) : IsZero E := esize_eq_zero.1 (by simpa [esize_eq_zero.2 h] using k.le_map E)

theorem norm_map_le (E : FinPart M) : ‖(FinPart.map U).obj E‖ ≤ C * ‖E‖ :=
  ENNReal.toReal_le_of_le_ofReal (mul_nonneg k.nonneg (by simp)) (by rw [ENNReal.ofReal_mul k.nonneg, FinPart.ofReal_norm]; exact k.map_le _)

theorem norm_le_map (E : FinPart M) : ‖E‖ ≤ C * ‖(FinPart.map U).obj E‖ :=
  ENNReal.toReal_le_of_le_ofReal (mul_nonneg k.nonneg (by simp)) (by rw [ENNReal.ofReal_mul k.nonneg, FinPart.ofReal_norm]; exact k.le_map _)

theorem coneSize_le (f : E ⟶ F) : coneSize (U.map f) ≤ .ofReal C * coneSize f ∧ coneSize f ≤ .ofReal C * coneSize (U.map f) := by
  obtain ⟨K, _, t⟩ := IsTri.cone f
  rw [t.coneSize, (t.map U).coneSize]; exact ⟨k.map_le K, k.le_map K⟩

theorem milnor [PreservesLimitsOfShape (Discrete ℕ) U] {ρ : Slicing (FinPart M)} (m : τ.Milnor) (t : ρ.Turns τ (FinPart.map U).obj ε) : ρ.Milnor := by
  have sum {A B : ℕ → M} {f : ∀ n, A n ⟶ B n} (s : ∑' n, coneSize (f n) ≠ ∞) : ∑' n, coneSize (U.map (f n)) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [ENNReal.tsum_mul_left]; finiteness) (ENNReal.tsum_le_tsum fun n => (k.coneSize_le (f n)).1)
  have lim {A B : ℕ → M} {f : ∀ n, A n ⟶ B n} (s : Tendsto (fun n => coneSize (U.map (f n))) atTop (𝓝 0)) : Tendsto (fun n => coneSize (f n)) atTop (𝓝 0) :=
    tendsto_nhds_bot_mono' (by simpa using ENNReal.Tendsto.const_mul s (.inr (ENNReal.ofReal_ne_top (r := C)))) fun n => (k.coneSize_le (f n)).2
  exact ⟨fun {A _ _ _} b s h => lim (m.colimit (A := fun n => (FinPart.map U).obj (A n)) (t.bounded b) (sum s) (h.map U)),
    fun {A _ _ _} b s h => lim (m.limit (A := fun n => (FinPart.map U).obj (A n)) (t.bounded b) (sum s) (h.map U))⟩

end KeepsSize

namespace HasFree
variable (h : HasFree τ U ε) (sp : τ.Spacious) (k : KeepsSize U C)
include h sp k

theorem exists_slicing : ∃ ρ : Slicing (FinPart M), (∀ θ E, ρ.above θ E ↔ τ.Upper θ (U.obj E.obj)) ∧
    (∀ θ E, ρ.below θ E → Aisle τ U ε θ E.obj) ∧ ∀ θ E, τ.below θ ((FinPart.map U).obj E) → ρ.below θ E := by
  let up θ (E : FinPart M) := τ.above θ ((FinPart.map U).obj E)
  let low θ (A : FinPart M) := ∀ E, up θ E → Perp A E
  have up_shift {θ E} {n : ℤ} : up θ (E⟦n⟧) ↔ up (θ + n * π) E := (above_congr (((FinPart.map U).commShiftIso n).app E)).trans above_shift
  have low_shift {θ A} : low θ (A⟦(1 : ℤ)⟧) ↔ low (θ + π) A :=
    ⟨fun l E u => (Perp.map_iff (shiftFunctor _ (1 : ℤ))).1 (l _ (up_shift.2 u.mono)), fun l E u => (Perp.shift_iff 1).2 (l _ (up_shift.2 u.mono))⟩
  have cut θ (E : FinPart M) : ∃ A Q, IsExt A E Q ∧ Aisle τ U ε θ A.obj ∧ low θ A ∧ up θ Q := by
    obtain ⟨A, Q, t, a, f, u⟩ := h.exists_cut (θ := θ) (N := E.obj) sp (B := (FinPart.map U).obj E) (.id_zero _ (isZero_zero D)) (.zero (isZero_zero D))
    exact ⟨⟨A, k.fin f⟩, ⟨Q, t.fin₃ (k.fin f) E.property⟩, FinPart.isExt_iff.2 t, a, fun _ u => FinPart.perp_iff.2 (a.perp u.upper), upper_obj.1 u⟩
  have of_below θ E (b : τ.below θ ((FinPart.map U).obj E)) : low θ E := by
    obtain ⟨A, Q, t, a, l, u⟩ := cut θ E
    obtain ⟨e⟩ := t.nonempty_iso₁₂ <| FinPart.isZero_iff.2 <| k.isZero <| FinPart.isZero_iff.1 <|
      ((t.map (FinPart.map U)).below₃ (a := θ + ε) (Lower.below a.lower) b (by linarith [h.le, two_le_pi])).isZero u
    exact fun F u => (l F u).of_iso e (.refl _)
  refine ⟨⟨low, up, .rfl, fun {θ E} => ⟨fun u _ l => l _ u, fun p => ?_⟩, fun l _ E u => l E u.mono, low_shift,
    fun θ E => have ⟨A, Q, t, _, l⟩ := cut θ E; ⟨A, Q, t, l⟩, fun E => (τ.exists_below _).imp (of_below · E), fun _ => τ.exists_above _⟩,
    fun _ E => (upper_obj (E := (FinPart.map U).obj E)).symm, fun θ E p => ?_, of_below⟩ <;> obtain ⟨A, Q, t, a, l, u⟩ := cut θ E
  · exact u.of_iso ((FinPart.map U).mapIso (t.nonempty_iso₂₃ (t.inv.perp_right (l _ (up_shift.2 u.mono)) (p A l)).isZero).some.symm)
  · have z := FinPart.isZero_iff.1 (t.rot.perp_left (p Q u) (low_shift.2 (fun F u => l F u.mono) Q u)).isZero
    exact .ext (FinPart.isExt_iff.1 t) a ⟨.zero (U.map_isZero z), fun _ => .zero_left z⟩

theorem exists_stability [PreservesLimitsOfShape (Discrete ℕ) U] {δ : ℝ} (pos : 0 < ε) (l : ε ≤ 1 / 10) (e : δ = 2 * ε) :
    ∃ σ : Stability (FinPart M), (∀ E, τ.Z ((FinPart.map U).obj E) = σ.Z E) ∧ σ.Turns τ (FinPart.map U).obj δ ∧
      (∀ θ E, τ.below θ ((FinPart.map U).obj E) → σ.below (θ + δ) E) ∧ (∀ θ X, τ.Upper θ (U.obj X) → σ.Upper (θ - δ) X) ∧
        ∀ θ X V (L : FinPart D), IsExt L.obj (U.obj X) V → τ.Upper (θ + 2 * δ) V →
          ∃ (A : FinPart M) (Q : M), IsExt A.obj X Q ∧ σ.below θ A ∧ σ.Upper θ Q ∧ τ.Upper (θ - δ) (U.obj Q) := by
  obtain ⟨ρ, up, low, of_below⟩ := h.exists_slicing sp k
  have t : ρ.Turns τ (FinPart.map U).obj ε := ⟨fun θ E b => Lower.below (low θ E b).lower, fun θ E a => upper_obj.1 ((up θ E).1 a).mono⟩
  obtain ⟨c, p, l₁⟩ := sp.norm_le
  obtain ⟨c', l₂⟩ := sp.mass_le
  have := k.nonneg
  obtain ⟨σ, z, t', near, -⟩ := straighten t ⟨pos.le, l⟩ <| (k.milnor sp.milnor t).complete.of_le (c := C * c) (c' := |c'| * C)
    ⟨fun t => τ.isNorm.le_add (t.map _), fun E => (τ.mass_iso (((FinPart.map U).commShiftIso (1 : ℤ)).app E)).trans (τ.mass_shift ..),
      τ.mass_eq_zero.trans ⟨fun z => FinPart.isZero_iff.2 (k.isZero (FinPart.isZero_iff.1 z)), Functor.map_isZero _⟩⟩
    (fun E => by grw [mul_assoc, ← l₁, ← k.norm_le_map])
    fun E => by grw [mul_assoc, ← k.norm_map_le, l₂]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (by simp)
  replace near := near δ (by linarith)
  rw [← e] at t'
  have upper θ X (u : τ.Upper θ (U.obj X)) : σ.Upper (θ - δ) X := fun A b => (low θ A (near.symm.below b).mono).perp u
  refine ⟨σ, fun E => (z E).symm, t', fun θ E b => near.below (of_below θ E b), upper, fun θ X V L s u => ?_⟩
  obtain ⟨A, Q, s, -, f, u⟩ := h.exists_cut (θ := θ + δ) sp s u.mono
  obtain ⟨W, a, b⟩ := (FinPart.isExt_iff.1 (σ.isExt θ ⟨A, k.fin f⟩)).assoc s
  exact ⟨_, W, a, σ.below_lo .., b.upper₂ (σ.above_hi ..).upper (upper _ _ u).mono, (b.map U).upper₂ (t'.above (σ.above_hi ..)).upper u.mono⟩

end HasFree
end RamanujanBound
