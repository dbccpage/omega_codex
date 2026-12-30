import Gln.GaussianModel.Ramanujan.Stability.Defs

namespace RamanujanBound
open CategoryTheory Limits Real ZeroObject

macro "angles" : tactic => `(tactic| first | with_reducible exact le_rfl | linarith [Real.pi_pos] | (push_cast; linarith [Real.pi_pos]))

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {σ τ : Slicing D} {θ θ' a b a' b' : ℝ} {A B C E : D}

namespace Slicing

theorem below.mono (h : σ.below a A) (l : a ≤ θ := by angles) : σ.below θ A := σ.below_mono h l

theorem below.perp (h : σ.below a A) (h' : σ.above b B) (l : a ≤ b := by angles) : Perp A B := σ.below_iff.1 (h.mono l) _ h'

theorem above.mono (h : σ.above a A) (l : θ ≤ a := by angles) : σ.above θ A := σ.above_iff.2 fun _ k => k.perp h l

theorem below.isZero (h : σ.below a A) (h' : σ.above b A) (l : a ≤ b := by angles) : IsZero A := (h.perp h' l).isZero

theorem below.zero (h : IsZero A) : σ.below θ A := σ.below_iff.2 fun _ _ => .zero_left h

theorem above.zero (h : IsZero A) : σ.above θ A := σ.above_iff.2 fun _ _ => .zero_right h

theorem below.retract (h : σ.below θ B) (r : Retract A B) : σ.below θ A := σ.below_iff.2 fun _ k => (h.perp k).retract_left r

theorem above.retract (h : σ.above θ B) (r : Retract A B) : σ.above θ A := σ.above_iff.2 fun _ k => (k.perp h).retract_right r

theorem below.of_iso (h : σ.below θ A) (e : A ≅ B) : σ.below θ B := h.retract e.symm.retract

theorem above.of_iso (h : σ.above θ A) (e : A ≅ B) : σ.above θ B := h.retract e.symm.retract

theorem below_congr (e : A ≅ B) : σ.below θ A ↔ σ.below θ B := ⟨(·.of_iso e), (·.of_iso e.symm)⟩

theorem above_congr (e : A ≅ B) : σ.above θ A ↔ σ.above θ B := ⟨(·.of_iso e), (·.of_iso e.symm)⟩

theorem below_shift {n : ℤ} : σ.below θ (A⟦n⟧) ↔ σ.below (θ + n * π) A := by
  have s (n m : ℤ) (h : n + 1 = m) (θ) : σ.below θ (A⟦m⟧) ↔ σ.below (θ + π) (A⟦n⟧) :=
    (below_congr ((shiftFunctorAdd' D n 1 m h).app A)).trans σ.below_shift_one
  induction n generalizing θ with
  | zero => simpa using below_congr ((shiftFunctorZero D ℤ).app A)
  | succ n h => exact (s n _ rfl _).trans (Iff.trans h (by push_cast; ring_nf))
  | pred n h => rw [← sub_add_cancel θ π, ← s _ (-n) (by ring)]; exact Iff.trans h (by push_cast; ring_nf)

theorem above_shift {n : ℤ} : σ.above θ (A⟦n⟧) ↔ σ.above (θ + n * π) A := by
  refine ⟨fun h => σ.above_iff.2 fun B k => (Perp.map_iff (shiftFunctor D n)).1 ((below_shift.2 k).perp h), fun h => σ.above_iff.2 fun B k => ?_⟩
  have : σ.below (θ + n * π) (B⟦-n⟧) := below_shift.2 k.mono
  simpa using (Perp.shift_iff (-n)).1 (this.perp h)

theorem below.shift (h : σ.below a A) (n : ℤ) (l : a ≤ θ + n * π := by angles) : σ.below θ (A⟦n⟧) := below_shift.2 (h.mono l)

theorem above.shift (h : σ.above a A) (n : ℤ) (l : θ + n * π ≤ a := by angles) : σ.above θ (A⟦n⟧) := above_shift.2 (h.mono l)

theorem below.of_shift {n : ℤ} (h : σ.below a (A⟦n⟧)) (l : a + n * π ≤ θ := by angles) : σ.below θ A := (below_shift.1 h).mono l

theorem above.of_shift {n : ℤ} (h : σ.above a (A⟦n⟧)) (l : θ ≤ a + n * π := by angles) : σ.above θ A := (above_shift.1 h).mono l

theorem below_imp_iff : (∀ E, σ.below a E → τ.below b E) ↔ ∀ E, τ.above b E → σ.above a E :=
  ⟨fun h _ k => σ.above_iff.2 fun A l => (h A l).perp k, fun h _ k => τ.below_iff.2 fun B l => k.perp (h B l)⟩

theorem ext_below (h : ∀ θ E, σ.below θ E ↔ τ.below θ E) : σ = τ := by
  ext θ E
  · exact h θ E
  · simp only [σ.above_iff, τ.above_iff, h]

theorem below.of_isColimit {ι : Type*} {A : ι → D} (h : ∀ j, σ.below θ (A j)) {i : ∀ j, A j ⟶ B} (c : IsColimit (Cofan.mk B i)) : σ.below θ B :=
  σ.below_iff.2 fun _ k _ => c.hom_ext fun j => ((h j.as).perp k le_rfl _).trans ((h j.as).perp k le_rfl _).symm

theorem above.of_isLimit {ι : Type*} {A : ι → D} (h : ∀ j, σ.above θ (A j)) {p : ∀ j, B ⟶ A j} (c : IsLimit (Fan.mk B p)) : σ.above θ B :=
  σ.above_iff.2 fun _ k _ => c.hom_ext fun j => (k.perp (h j.as) le_rfl _).trans (k.perp (h j.as) le_rfl _).symm

theorem below.sigma {ι : Type*} {A : ι → D} [HasCoproduct A] (h : ∀ j, σ.below θ (A j)) : σ.below θ (∐ A) :=
  .of_isColimit h (coproductIsCoproduct A)

theorem above.pi {ι : Type*} {A : ι → D} [HasProduct A] (h : ∀ j, σ.above θ (A j)) : σ.above θ (∏ᶜ A) := .of_isLimit h (productIsProduct A)

theorem below.biproduct {ι : Type*} {A : ι → D} [HasBiproduct A] (h : ∀ j, σ.below θ (A j)) : σ.below θ (⨁ A) :=
  (below.sigma h).of_iso (biproduct.isoCoproduct A).symm

theorem above.biproduct {ι : Type*} {A : ι → D} [HasBiproduct A] (h : ∀ j, σ.above θ (A j)) : σ.above θ (⨁ A) :=
  (above.pi h).of_iso (biproduct.isoProduct A).symm

end Slicing

namespace IsExt

theorem below₂ (t : IsExt A B C) (h : σ.below θ A) (h' : σ.below θ C) : σ.below θ B :=
  σ.below_iff.2 fun _ k => t.perp_left (h.perp k) (h'.perp k)

theorem above₂ (t : IsExt A B C) (h : σ.above θ A) (h' : σ.above θ C) : σ.above θ B :=
  σ.above_iff.2 fun _ k => t.perp_right (k.perp h) (k.perp h')

theorem below₁ (t : IsExt A B C) (h : σ.below θ B) (h' : σ.below a C) (l : a + π ≤ θ := by angles) : σ.below θ A := t.inv.below₂ (h'.shift _) h

theorem above₁ (t : IsExt A B C) (h : σ.above θ B) (h' : σ.above a C) (l : θ ≤ a + π := by angles) : σ.above θ A := t.inv.above₂ (h'.shift _) h

theorem below₃ (t : IsExt A B C) (h : σ.below a A) (h' : σ.below θ B) (l : a ≤ θ + π := by angles) : σ.below θ C := t.rot.below₂ h' (h.shift _)

theorem above₃ (t : IsExt A B C) (h : σ.above a A) (h' : σ.above θ B) (l : θ + π ≤ a := by angles) : σ.above θ C := t.rot.above₂ h' (h.shift _)

theorem nonempty_iso₁₂ (t : IsExt A B C) (h : IsZero C) : Nonempty (A ≅ B) :=
  have ⟨f, _, t⟩ := t; have := t.isIso_left.2 h; ⟨asIso f⟩

theorem nonempty_iso₂₃ (t : IsExt A B C) (h : IsZero A) : Nonempty (B ≅ C) :=
  have ⟨_, g, t⟩ := t; have := t.isIso_right.2 h; ⟨asIso g⟩

end IsExt

theorem exists_biprod_of_retract (r : Retract A B) : ∃ C, Nonempty (B ≅ A ⊞ C) := by
  obtain ⟨C, g, h, t⟩ := IsTri.cone r.i
  have := Pretriangulated.Triangle.mor₃_eq_zero_of_mono₁ _ t (inferInstanceAs (Mono r.i))
  exact ⟨C, ⟨(Pretriangulated.exists_iso_binaryBiproduct_of_distTriang _ t this).choose⟩⟩

namespace Slicing

theorem below.biprod (h : σ.below θ A) (h' : σ.below θ B) : σ.below θ (A ⊞ B) := (IsExt.biprod A B).below₂ h h'

theorem above.biprod (h : σ.above θ A) (h' : σ.above θ B) : σ.above θ (A ⊞ B) := (IsExt.biprod A B).above₂ h h'

structure Between (σ : Slicing D) (a b : ℝ) (E : D) : Prop where
  above : σ.above a E
  below : σ.below b E

theorem Between.mono (h : σ.Between a b E) (l : a' ≤ a := by angles) (l' : b ≤ b' := by angles) : σ.Between a' b' E := ⟨h.1.mono, h.2.mono⟩

theorem Between.zero (h : IsZero E) : σ.Between a b E := ⟨.zero h, .zero h⟩

theorem Between.isZero (h : σ.Between a b E) (l : b ≤ a := by angles) : IsZero E := h.2.isZero h.1

theorem Between.retract (h : σ.Between a b B) (r : Retract A B) : σ.Between a b A := ⟨h.1.retract r, h.2.retract r⟩

theorem Between.of_iso (h : σ.Between a b A) (e : A ≅ B) : σ.Between a b B := h.retract e.symm.retract

theorem Between.shift (h : σ.Between a b E) (n : ℤ) (l : a' + n * π ≤ a := by angles) (l' : b ≤ b' + n * π := by angles) :
    σ.Between a' b' (E⟦n⟧) := ⟨h.1.shift n l, h.2.shift n l'⟩

theorem _root_.RamanujanBound.IsExt.between (t : IsExt A B C) (h : σ.Between a b A) (h' : σ.Between a b C) : σ.Between a b B :=
  ⟨t.above₂ h.1 h'.1, t.below₂ h.2 h'.2⟩

theorem Between.biprod (h : σ.Between a b A) (h' : σ.Between a b B) : σ.Between a b (A ⊞ B) := (IsExt.biprod A B).between h h'

theorem Between.biproduct {ι : Type*} {A : ι → D} [HasBiproduct A] (h : ∀ j, σ.Between a b (A j)) : σ.Between a b (⨁ A) :=
  ⟨.biproduct fun j => (h j).1, .biproduct fun j => (h j).2⟩

theorem eventually_between (σ : Slicing D) (E : D) : ∀ᶠ R in Filter.atTop, σ.Between (-R) R E := by
  obtain ⟨a, h⟩ := σ.exists_above E
  obtain ⟨b, k⟩ := σ.exists_below E
  filter_upwards [Filter.eventually_ge_atTop (-a), Filter.eventually_ge_atTop b] with R _ _ using ⟨h.mono, k.mono⟩

theorem exists_between (σ : Slicing D) (E : D) : ∃ R > 0, σ.Between (-R) R E := ((Filter.eventually_gt_atTop 0).and (σ.eventually_between E)).exists

theorem bounded_of_finite (σ : Slicing D) {ι : Type*} [Finite ι] (A : ι → D) : σ.Bounded A :=
  have ⟨R, h⟩ := (Filter.eventually_all.2 fun j => σ.eventually_between (A j)).exists; ⟨-R, R, fun j => ⟨(h j).1, (h j).2⟩⟩

end Slicing
end RamanujanBound
