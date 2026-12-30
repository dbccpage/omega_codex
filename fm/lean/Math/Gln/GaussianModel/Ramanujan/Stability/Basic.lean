import Gln.GaussianModel.Ramanujan.Stability.Truncation
import Gln.GaussianModel.Ramanujan.Stability.Norm
import Gln.GaussianModel.Ramanujan.Stability.FiniteSize

noncomputable section
namespace RamanujanBound.Slicing
open CategoryTheory Limits Real ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {D' : Type*} [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  {D'' : Type*} [Category D''] [Preadditive D''] [HasZeroObject D''] [HasShift D'' ℤ] [∀ n : ℤ, (shiftFunctor D'' n).Additive] [Pretriangulated D'']
  {θ a b ε ε' : ℝ} {A B C E : D}

section
variable {σ : Slicing D} {τ : Slicing D'} {ρ : Slicing D''} {F F' : D → D'} {G : D' → D''}

theorem Raises.mono (h : σ.Raises τ F ε) (l : ε ≤ ε' := by angles) : σ.Raises τ F ε' := fun _ _ k => (h k).mono

theorem Lowers.mono (h : σ.Lowers τ F ε) (l : ε ≤ ε' := by angles) : σ.Lowers τ F ε' := fun _ _ k => (h k).mono

theorem Turns.mono (h : σ.Turns τ F ε) (l : ε ≤ ε' := by angles) : σ.Turns τ F ε' := ⟨h.1.mono, h.2.mono⟩

theorem Raises.comp (h : σ.Raises τ F ε) (h' : τ.Raises ρ G ε') : σ.Raises ρ (fun E => G (F E)) (ε + ε') := fun _ _ k => (h' (h k)).mono

theorem Lowers.comp (h : σ.Lowers τ F ε) (h' : τ.Lowers ρ G ε') : σ.Lowers ρ (fun E => G (F E)) (ε + ε') := fun _ _ k => (h' (h k)).mono

theorem Turns.comp (h : σ.Turns τ F ε) (h' : τ.Turns ρ G ε') : σ.Turns ρ (fun E => G (F E)) (ε + ε') := ⟨h.1.comp h'.1, h.2.comp h'.2⟩

theorem Raises.of_iso (h : σ.Raises τ F ε) (e : ∀ E, F E ≅ F' E) : σ.Raises τ F' ε := fun _ E k => (h k).of_iso (e E)

theorem Lowers.of_iso (h : σ.Lowers τ F ε) (e : ∀ E, F E ≅ F' E) : σ.Lowers τ F' ε := fun _ E k => (h k).of_iso (e E)

theorem Turns.of_iso (h : σ.Turns τ F ε) (e : ∀ E, F E ≅ F' E) : σ.Turns τ F' ε := ⟨h.1.of_iso e, h.2.of_iso e⟩

theorem Turns.refl (σ : Slicing D) : σ.Turns σ id 0 := ⟨fun _ _ k => k.mono, fun _ _ k => k.mono⟩

theorem Turns.between (h : σ.Turns τ F ε) (k : σ.Between a b E) : τ.Between (a - ε) (b + ε) (F E) := ⟨h.2 k.1, h.1 k.2⟩

theorem Turns.bounded (h : σ.Turns τ F ε) {ι : Type*} {A : ι → D} : σ.Bounded A → τ.Bounded fun n => F (A n) :=
  fun ⟨_, _, k⟩ => ⟨_, _, fun n => ⟨h.2 (k n).1, h.1 (k n).2⟩⟩

theorem raises_shift (σ : Slicing D) (n : ℤ) : σ.Raises σ (·⟦n⟧) (-(n * π)) := fun _ _ k => k.shift n

theorem lowers_shift (σ : Slicing D) (n : ℤ) : σ.Lowers σ (·⟦n⟧) (n * π) := fun _ _ k => k.shift n

theorem raises_iff_lowers {G : D' → D} (p : ∀ A B, Perp (F A) B ↔ Perp A (G B)) : σ.Raises τ F ε ↔ τ.Lowers σ G ε :=
  ⟨fun h _ _ k => σ.above_iff.2 fun _ l => (p ..).1 ((h l).perp k), fun h _ _ k => τ.below_iff.2 fun _ l => (p ..).2 (k.perp (h l))⟩

theorem Raises.adjoint {F : D ⥤ D'} {G : D' ⥤ D} (h : σ.Raises τ F.obj ε) (j : F ⊣ G) : τ.Lowers σ G.obj ε :=
  (raises_iff_lowers fun _ _ => Perp.adj_iff j).1 h

theorem Lowers.adjoint {F : D ⥤ D'} {G : D' ⥤ D} (h : τ.Lowers σ G.obj ε) (j : F ⊣ G) : σ.Raises τ F.obj ε :=
  (raises_iff_lowers fun _ _ => Perp.adj_iff j).2 h

theorem Turns.of_raises {e : D ≌ D'} (h : σ.Raises τ e.functor.obj ε) (h' : τ.Raises σ e.inverse.obj ε) : σ.Turns τ e.functor.obj ε :=
  ⟨h, h'.adjoint e.symm.toAdjunction⟩

theorem Turns.of_lowers {e : D ≌ D'} (h : σ.Lowers τ e.functor.obj ε) (h' : τ.Lowers σ e.inverse.obj ε) : σ.Turns τ e.functor.obj ε :=
  ⟨h'.adjoint e.toAdjunction, h⟩

theorem Turns.inverse {e : D ≌ D'} (h : σ.Turns τ e.functor.obj ε) : τ.Turns σ e.inverse.obj ε :=
  ⟨h.2.adjoint e.symm.toAdjunction, h.1.adjoint e.toAdjunction⟩

theorem raises_id_iff {τ : Slicing D} : σ.Raises τ id ε ↔ τ.Lowers σ id ε := raises_iff_lowers fun _ _ => .rfl

theorem Turns.symm {τ : Slicing D} (h : σ.Turns τ id ε) : τ.Turns σ id ε := ⟨raises_id_iff.2 h.2, raises_id_iff.1 h.1⟩

theorem Turns.eq {τ : Slicing D} (h : σ.Turns τ id 0) : σ = τ := ext_below fun _ _ => ⟨fun k => (h.1 k).mono, fun k => (h.symm.1 k).mono⟩

theorem Raises.of_thin (x : ∀ ⦃A B C⦄, IsExt A B C → IsExt (F A) (F B) (F C)) {w : ℝ} (hw : 0 < w)
    (h : ∀ θ E, σ.Between (θ - w) θ E → τ.below (θ + ε) (F E)) : σ.Raises τ F ε := fun θ E k =>
  have ⟨a, p⟩ := σ.exists_above E
  Between.induction (P := fun E => τ.below (θ + ε) (F E)) hw (min_le_right a θ) (fun _ t E _ _ _ _ q => (h t E q.mono).mono)
    (fun _ _ _ _ t => (x t.1).below₂) ⟨p.mono (min_le_left ..), k⟩

theorem Lowers.of_thin (x : ∀ ⦃A B C⦄, IsExt A B C → IsExt (F A) (F B) (F C)) {w : ℝ} (hw : 0 < w)
    (h : ∀ θ E, σ.Between θ (θ + w) E → τ.above (θ - ε) (F E)) : σ.Lowers τ F ε := fun θ E k =>
  have ⟨a, p⟩ := σ.exists_below E
  Between.induction (P := fun E => τ.above (θ - ε) (F E)) hw (le_max_right a θ) (fun s _ E _ _ _ _ q => (h s E q.mono).mono)
    (fun _ _ _ _ t => (x t.1).above₂) ⟨k, p.mono (le_max_left ..)⟩

theorem Turns.cuts {F : D ⥤ D'} [F.CommShift ℤ] [F.IsTriangulated] (h : σ.Turns τ F.obj 0) (t : σ.Cuts θ A E B) :
    τ.Cuts θ (F.obj A) (F.obj E) (F.obj B) := ⟨t.1.map F, (h.1 t.2).mono, (h.2 t.3).mono⟩

theorem Turns.isCut {F : D ⥤ D'} [F.CommShift ℤ] [F.IsTriangulated] (h : σ.Turns τ F.obj 0) {f : A ⟶ E} {g : E ⟶ B} (t : σ.IsCut θ f g) :
    τ.IsCut θ (F.map f) (F.map g) := ⟨t.1.map F, (h.1 t.2).mono, (h.2 t.3).mono⟩

theorem _root_.RamanujanBound.Built.isBelow {S : D → Prop} (h : Built S E) (k : ∀ A, S A → σ.below θ A) : σ.below θ E := by
  induction h with
  | of h => exact k _ h
  | zero h => exact .zero h
  | ext t _ _ p q => exact t.below₂ p q
  | shift _ p => exact p.shift 1
  | retract r _ p => exact p.retract r

def rotate (σ : Slicing D) (a : ℝ) : Slicing D where
  below θ := σ.below (θ - a)
  above θ := σ.above (θ - a)
  below_iff := σ.below_iff
  above_iff := σ.above_iff
  below_mono h _ := h.mono
  below_shift_one := by intros; rw [σ.below_shift_one, sub_add_eq_add_sub]
  exists_cut _ := σ.exists_cut _
  exists_below E := have ⟨θ, h⟩ := σ.exists_below E; ⟨θ + a, h.mono⟩
  exists_above E := have ⟨θ, h⟩ := σ.exists_above E; ⟨θ + a, h.mono⟩

@[simp] theorem below_rotate : (σ.rotate a).below θ E ↔ σ.below (θ - a) E := .rfl

@[simp] theorem above_rotate : (σ.rotate a).above θ E ↔ σ.above (θ - a) E := .rfl

variable (F : D ⥤ D') [F.CommShift ℤ] [F.IsTriangulated] [F.IsEquivalence]

def comap (τ : Slicing D') : Slicing D where
  below θ E := τ.below θ (F.obj E)
  above θ E := τ.above θ (F.obj E)
  below_iff := ⟨fun h _ k => (Perp.map_iff F).1 (h.perp k), fun h => τ.below_iff.2 fun B k =>
    ((Perp.map_iff F).2 (h _ (k.of_iso (F.objObjPreimageIso B).symm))).of_iso (.refl _) (F.objObjPreimageIso B)⟩
  above_iff := ⟨fun h _ k => (Perp.map_iff F).1 (k.perp h), fun h => τ.above_iff.2 fun B k =>
    ((Perp.map_iff F).2 (h _ (k.of_iso (F.objObjPreimageIso B).symm))).of_iso (F.objObjPreimageIso B) (.refl _)⟩
  below_mono h l := h.mono l
  below_shift_one := (below_congr ((F.commShiftIso (1 : ℤ)).app _)).trans τ.below_shift_one
  exists_cut θ E :=
    have t := (τ.cuts θ (F.obj E)).of_iso (F.objObjPreimageIso _).symm (.refl _) (F.objObjPreimageIso _).symm
    ⟨_, _, (isExt_map_iff F).1 t.1, t.2, t.3⟩
  exists_below _ := τ.exists_below _
  exists_above _ := τ.exists_above _

@[simp] theorem below_comap : (τ.comap F).below θ E ↔ τ.below θ (F.obj E) := .rfl

@[simp] theorem above_comap : (τ.comap F).above θ E ↔ τ.above θ (F.obj E) := .rfl

end

variable [Sized D] {σ : Slicing (FinPart D)}

@[simp] theorem upper_obj {E : FinPart D} : σ.Upper θ E.obj ↔ σ.above θ E := by simp only [Upper, σ.above_iff, FinPart.perp_iff]

theorem above.upper {E : FinPart D} (h : σ.above θ E) : σ.Upper θ E.obj := upper_obj.2 h

namespace Upper

theorem mono (h : σ.Upper a E) (l : θ ≤ a := by angles) : σ.Upper θ E := fun A k => h A k.mono

theorem zero (h : IsZero E) : σ.Upper θ E := fun _ _ => .zero_right h

theorem retract (h : σ.Upper θ B) (r : Retract A B) : σ.Upper θ A := fun A k => (h A k).retract_right r

theorem of_iso (h : σ.Upper θ A) (e : A ≅ B) : σ.Upper θ B := h.retract e.symm.retract

theorem shift (h : σ.Upper a E) (n : ℤ) (l : θ + n * π ≤ a := by angles) : σ.Upper θ (E⟦n⟧) := fun A k => by
  simpa using (Perp.shift_iff (-n)).1 ((h _ (k.shift (-n))).of_iso (FinPart.shiftIso A (-n)) (.refl _))

theorem of_shift {n : ℤ} (h : σ.Upper a (E⟦n⟧)) (l : θ ≤ a + n * π := by angles) : σ.Upper θ E := (h.shift (-n)).of_iso (shiftShiftNeg E n)

theorem of_isLimit {ι : Type*} {A : ι → D} (h : ∀ j, σ.Upper θ (A j)) {p : ∀ j, B ⟶ A j} (c : IsLimit (Fan.mk B p)) : σ.Upper θ B :=
  fun A k _ => c.hom_ext fun j => (h j.as A k _).trans (h j.as A k _).symm

theorem pi {ι : Type*} {A : ι → D} [HasProduct A] (h : ∀ j, σ.Upper θ (A j)) : σ.Upper θ (∏ᶜ A) := .of_isLimit h (productIsProduct A)

theorem biproduct {ι : Type*} {A : ι → D} [HasBiproduct A] (h : ∀ j, σ.Upper θ (A j)) : σ.Upper θ (⨁ A) :=
  (pi h).of_iso (biproduct.isoProduct A).symm

end Upper

theorem upper_shift {n : ℤ} : σ.Upper θ (E⟦n⟧) ↔ σ.Upper (θ + n * π) E := ⟨(·.of_shift), (·.shift n)⟩

theorem _root_.RamanujanBound.IsExt.upper₂ (t : IsExt A B C) (h : σ.Upper θ A) (h' : σ.Upper θ C) : σ.Upper θ B := fun X k => t.perp_right (h X k) (h' X k)

theorem _root_.RamanujanBound.IsExt.upper₁ (t : IsExt A B C) (h : σ.Upper θ B) (h' : σ.Upper a C) (l : θ ≤ a + π := by angles) : σ.Upper θ A :=
  t.inv.upper₂ (h'.shift _) h

theorem _root_.RamanujanBound.IsExt.upper₃ (t : IsExt A B C) (h : σ.Upper a A) (h' : σ.Upper θ B) (l : θ + π ≤ a := by angles) : σ.Upper θ C :=
  t.rot.upper₂ h' (h.shift _)

end RamanujanBound.Slicing
