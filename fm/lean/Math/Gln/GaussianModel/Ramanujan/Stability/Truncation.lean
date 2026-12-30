import Gln.GaussianModel.Ramanujan.Stability.AngleBounds

noncomputable section
namespace RamanujanBound.Slicing
open CategoryTheory Limits Real ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {σ : Slicing D} {θ a b c : ℝ} {A B C E A' B' E' X : D} {f : A ⟶ E} {g : E ⟶ B}

structure IsCut (σ : Slicing D) (θ : ℝ) (f : A ⟶ E) (g : E ⟶ B) : Prop where
  tri : IsTri f g
  below : σ.below θ A
  above : σ.above θ B

structure Cuts (σ : Slicing D) (θ : ℝ) (A E B : D) : Prop where
  isExt : IsExt A E B
  below : σ.below θ A
  above : σ.above θ B

namespace IsCut

theorem cuts (t : σ.IsCut θ f g) : σ.Cuts θ A E B := ⟨t.tri.isExt, t.below, t.above⟩

theorem lift (t : σ.IsCut θ f g) (h : σ.below θ X) (u : X ⟶ E) : ∃ v, v ≫ f = u := t.tri.lift u (h.perp t.above le_rfl _)

theorem desc (t : σ.IsCut θ f g) (h : σ.above θ X) (u : E ⟶ X) : ∃ v, g ≫ v = u := t.tri.desc u (t.below.perp h le_rfl _)

theorem lo_ext (t : σ.IsCut θ f g) (h : σ.below θ X) {u v : X ⟶ A} (e : u ≫ f = v ≫ f) : u = v :=
  t.tri.cancel_left (h.perp (t.above.shift (θ := θ) _)) e

theorem hi_ext (t : σ.IsCut θ f g) (h : σ.above θ X) {u v : B ⟶ X} (e : g ≫ u = g ≫ v) : u = v :=
  t.tri.cancel_right ((t.below.shift (θ := θ) _).perp h) e

theorem unique_lo (t : σ.IsCut θ f g) {f' : A' ⟶ E} {g' : E ⟶ B'} (t' : σ.IsCut θ f' g') : ∃ e : A ≅ A', e.hom ≫ f' = f := by
  obtain ⟨u, hu⟩ := t'.lift t.below f
  obtain ⟨v, hv⟩ := t.lift t'.below f'
  exact ⟨⟨u, v, t.lo_ext t.below (by simp [hu, hv]), t'.lo_ext t'.below (by simp [hu, hv])⟩, hu⟩

theorem unique_hi (t : σ.IsCut θ f g) {f' : A' ⟶ E} {g' : E ⟶ B'} (t' : σ.IsCut θ f' g') : ∃ e : B ≅ B', g ≫ e.hom = g' := by
  obtain ⟨u, hu⟩ := t.desc t'.above g'
  obtain ⟨v, hv⟩ := t'.desc t.above g
  exact ⟨⟨u, v, t.hi_ext t.above (by simp [reassoc_of% hu, hv]), t'.hi_ext t'.above (by simp [hu, reassoc_of% hv])⟩, hu⟩

end IsCut

section
variable (σ θ E)

theorem exists_isCut : ∃ (A B : D) (f : A ⟶ E) (g : E ⟶ B), σ.IsCut θ f g :=
  have ⟨A, B, ⟨f, g, t⟩, h, k⟩ := σ.exists_cut θ E; ⟨A, B, f, g, t, h, k⟩

def lo : D := (σ.exists_isCut θ E).choose

def hi : D := (σ.exists_isCut θ E).choose_spec.choose

def loι : σ.lo θ E ⟶ E := (σ.exists_isCut θ E).choose_spec.choose_spec.choose

def hiπ : E ⟶ σ.hi θ E := (σ.exists_isCut θ E).choose_spec.choose_spec.choose_spec.choose

theorem isCut : σ.IsCut θ (σ.loι θ E) (σ.hiπ θ E) := (σ.exists_isCut θ E).choose_spec.choose_spec.choose_spec.choose_spec

attribute [irreducible] lo hi loι hiπ

theorem cuts : σ.Cuts θ (σ.lo θ E) E (σ.hi θ E) := (σ.isCut θ E).cuts

theorem isTri : IsTri (σ.loι θ E) (σ.hiπ θ E) := (σ.isCut θ E).tri

theorem isExt : IsExt (σ.lo θ E) E (σ.hi θ E) := (σ.isTri θ E).isExt

@[simp] theorem below_lo : σ.below θ (σ.lo θ E) := (σ.isCut θ E).below

@[simp] theorem above_hi : σ.above θ (σ.hi θ E) := (σ.isCut θ E).above

@[reassoc (attr := simp)] theorem loι_hiπ : σ.loι θ E ≫ σ.hiπ θ E = 0 := (σ.isTri θ E).zero

end

def below.lift (h : σ.below θ X) (u : X ⟶ E) : X ⟶ σ.lo θ E := ((σ.isCut θ E).lift h u).choose

def above.desc (h : σ.above θ X) (u : E ⟶ X) : σ.hi θ E ⟶ X := ((σ.isCut θ E).desc h u).choose

@[reassoc (attr := simp)] theorem below.lift_ι (h : σ.below θ X) (u : X ⟶ E) : h.lift u ≫ σ.loι θ E = u := ((σ.isCut θ E).lift h u).choose_spec

@[reassoc (attr := simp)] theorem above.π_desc (h : σ.above θ X) (u : E ⟶ X) : σ.hiπ θ E ≫ h.desc u = u := ((σ.isCut θ E).desc h u).choose_spec

theorem below.hom_ext (h : σ.below θ X) {u v : X ⟶ σ.lo θ E} (e : u ≫ σ.loι θ E = v ≫ σ.loι θ E) : u = v := (σ.isCut θ E).lo_ext h e

theorem above.hom_ext (h : σ.above θ X) {u v : σ.hi θ E ⟶ X} (e : σ.hiπ θ E ≫ u = σ.hiπ θ E ≫ v) : u = v := (σ.isCut θ E).hi_ext h e

section
variable (σ θ)

def loMap (u : E ⟶ E') : σ.lo θ E ⟶ σ.lo θ E' := (σ.below_lo θ E).lift (σ.loι θ E ≫ u)

def hiMap (u : E ⟶ E') : σ.hi θ E ⟶ σ.hi θ E' := (σ.above_hi θ E').desc (u ≫ σ.hiπ θ E')

@[reassoc (attr := simp)] theorem loMap_ι (u : E ⟶ E') : σ.loMap θ u ≫ σ.loι θ E' = σ.loι θ E ≫ u := below.lift_ι ..

@[reassoc (attr := simp)] theorem π_hiMap (u : E ⟶ E') : σ.hiπ θ E ≫ σ.hiMap θ u = u ≫ σ.hiπ θ E' := above.π_desc ..

@[simp] theorem loMap_id : σ.loMap θ (𝟙 E) = 𝟙 _ := (σ.below_lo θ E).hom_ext (by simp)

@[simp] theorem hiMap_id : σ.hiMap θ (𝟙 E) = 𝟙 _ := (σ.above_hi θ E).hom_ext (by simp)

@[simp] theorem loMap_comp (u : A ⟶ B) (v : B ⟶ C) : σ.loMap θ (u ≫ v) = σ.loMap θ u ≫ σ.loMap θ v := (σ.below_lo θ A).hom_ext (by simp)

@[simp] theorem hiMap_comp (u : A ⟶ B) (v : B ⟶ C) : σ.hiMap θ (u ≫ v) = σ.hiMap θ u ≫ σ.hiMap θ v := (σ.above_hi θ C).hom_ext (by simp)

@[simp] theorem loMap_add (u v : A ⟶ B) : σ.loMap θ (u + v) = σ.loMap θ u + σ.loMap θ v := (σ.below_lo θ A).hom_ext (by simp)

@[simp] theorem hiMap_add (u v : A ⟶ B) : σ.hiMap θ (u + v) = σ.hiMap θ u + σ.hiMap θ v := (σ.above_hi θ B).hom_ext (by simp)

@[simp] theorem loMap_zero : σ.loMap θ (0 : A ⟶ B) = 0 := (σ.below_lo θ A).hom_ext (by simp)

@[simp] theorem hiMap_zero : σ.hiMap θ (0 : A ⟶ B) = 0 := (σ.above_hi θ B).hom_ext (by simp)

abbrev loFunctor : D ⥤ D := { obj := σ.lo θ, map := σ.loMap θ }

abbrev hiFunctor : D ⥤ D := { obj := σ.hi θ, map := σ.hiMap θ }

instance : (σ.loFunctor θ).Additive where

instance : (σ.hiFunctor θ).Additive where

@[simps] def loNat : σ.loFunctor θ ⟶ 𝟭 D where app := σ.loι θ

@[simps] def hiNat : 𝟭 D ⟶ σ.hiFunctor θ where app := σ.hiπ θ

end

theorem Cuts.nonempty (t : σ.Cuts θ A E B) : Nonempty ((σ.lo θ E ≅ A) × (σ.hi θ E ≅ B)) :=
  have ⟨_, _, k⟩ := t.isExt
  ⟨((σ.isCut θ E).unique_lo ⟨k, t.below, t.above⟩).choose, ((σ.isCut θ E).unique_hi ⟨k, t.below, t.above⟩).choose⟩

def Cuts.loIso (t : σ.Cuts θ A E B) : σ.lo θ E ≅ A := t.nonempty.some.1

def Cuts.hiIso (t : σ.Cuts θ A E B) : σ.hi θ E ≅ B := t.nonempty.some.2

theorem Cuts.of_iso (t : σ.Cuts θ A E B) (u : A ≅ A') (v : E ≅ E') (w : B ≅ B') : σ.Cuts θ A' E' B' :=
  ⟨t.1.of_iso u v w, t.2.of_iso u, t.3.of_iso w⟩

theorem Cuts.shift (t : σ.Cuts a A E B) (n : ℤ) (e : θ + n * π = a := by angles) : σ.Cuts θ (A⟦n⟧) (E⟦n⟧) (B⟦n⟧) :=
  ⟨t.1.shift n, t.2.shift n e.ge, t.3.shift n e.le⟩

theorem below.cuts (h : σ.below θ E) : σ.Cuts θ E E 0 := ⟨.id_zero _ (isZero_zero D), h, .zero (isZero_zero D)⟩

theorem above.cuts (h : σ.above θ E) : σ.Cuts θ 0 E E := ⟨.zero_id (isZero_zero D) _, .zero (isZero_zero D), h⟩

theorem isZero_hi : IsZero (σ.hi θ E) ↔ σ.below θ E :=
  ⟨fun h => (σ.isExt θ E).below₂ (σ.below_lo θ E) (.zero h), fun h => (isZero_zero D).of_iso h.cuts.hiIso⟩

theorem isZero_lo : IsZero (σ.lo θ E) ↔ σ.above θ E :=
  ⟨fun h => (σ.isExt θ E).above₂ (.zero h) (σ.above_hi θ E), fun h => (isZero_zero D).of_iso h.cuts.loIso⟩

theorem isIso_loι : IsIso (σ.loι θ E) ↔ σ.below θ E := (σ.isTri θ E).isIso_left.trans isZero_hi

theorem isIso_hiπ : IsIso (σ.hiπ θ E) ↔ σ.above θ E := (σ.isTri θ E).isIso_right.trans isZero_lo

def below.loIso (h : σ.below θ E) : σ.lo θ E ≅ E := @asIso _ _ _ _ (σ.loι θ E) (isIso_loι.2 h)

def above.hiIso (h : σ.above θ E) : σ.hi θ E ≅ E := (@asIso _ _ _ _ (σ.hiπ θ E) (isIso_hiπ.2 h)).symm

@[simp] theorem below.loIso_hom (h : σ.below θ E) : h.loIso.hom = σ.loι θ E := rfl

@[simp] theorem above.hiIso_inv (h : σ.above θ E) : h.hiIso.inv = σ.hiπ θ E := rfl

theorem below.lo (h : σ.below a E) (θ : ℝ) : σ.below a (σ.lo θ E) :=
  (le_total θ a).elim (fun l => (σ.below_lo θ E).mono l) fun l => h.of_iso (h.mono l).loIso.symm

theorem above.hi (h : σ.above a E) (θ : ℝ) : σ.above a (σ.hi θ E) :=
  (le_total a θ).elim (fun l => (σ.above_hi θ E).mono l) fun l => h.of_iso (h.mono l).hiIso.symm

theorem below.hi (h : σ.below a E) (θ : ℝ) : σ.below a (σ.hi θ E) := (σ.isExt θ E).below₃ (h.lo θ) h

theorem above.lo (h : σ.above a E) (θ : ℝ) : σ.above a (σ.lo θ E) := (σ.isExt θ E).above₁ h (h.hi θ)

theorem Between.lo (h : σ.Between a b E) (θ : ℝ) : σ.Between a b (σ.lo θ E) := ⟨h.1.lo θ, h.2.lo θ⟩

theorem Between.hi (h : σ.Between a b E) (θ : ℝ) : σ.Between a b (σ.hi θ E) := ⟨h.1.hi θ, h.2.hi θ⟩

theorem above.between_lo (h : σ.above a E) (θ : ℝ) : σ.Between a θ (σ.lo θ E) := ⟨h.lo θ, σ.below_lo θ E⟩

theorem below.between_hi (h : σ.below b E) (θ : ℝ) : σ.Between θ b (σ.hi θ E) := ⟨σ.above_hi θ E, h.hi θ⟩

theorem Cuts.below_iff (t : σ.Cuts θ A E B) : σ.below a E ↔ σ.below a A ∧ σ.below a B :=
  ⟨fun h => ⟨(h.lo θ).of_iso t.loIso, (h.hi θ).of_iso t.hiIso⟩, fun h => t.1.below₂ h.1 h.2⟩

theorem Cuts.above_iff (t : σ.Cuts θ A E B) : σ.above a E ↔ σ.above a A ∧ σ.above a B :=
  ⟨fun h => ⟨(h.lo θ).of_iso t.loIso, (h.hi θ).of_iso t.hiIso⟩, fun h => t.1.above₂ h.1 h.2⟩

abbrev slice (σ : Slicing D) (a b : ℝ) (E : D) : D := σ.hi a (σ.lo b E)

@[simp] abbrev sliceMap (σ : Slicing D) (a b : ℝ) (u : E ⟶ E') : σ.slice a b E ⟶ σ.slice a b E' := σ.hiMap a (σ.loMap b u)

abbrev sliceFunctor (σ : Slicing D) (a b : ℝ) : D ⥤ D := { obj := σ.slice a b, map := σ.sliceMap a b }

instance : (σ.sliceFunctor a b).Additive where

theorem between_slice (σ : Slicing D) (a b : ℝ) (E : D) : σ.Between a b (σ.slice a b E) := (σ.below_lo b E).between_hi a

theorem Between.induction {P : D → Prop} {w : ℝ} (hw : 0 < w) (l : a ≤ b)
    (thin : ∀ s t E, a ≤ s → s ≤ t → t ≤ b → t ≤ s + w → σ.Between s t E → P E)
    (cut : ∀ θ A E B, σ.Cuts θ A E B → P A → P B → P E) (h : σ.Between a b E) : P E := by
  have key (n : ℕ) : ∀ t E, a ≤ t → t ≤ b → t ≤ a + n * w → σ.Between a t E → P E := by
    induction n with
    | zero => exact fun t E p q r => thin a t E le_rfl p q (by simp at r; linarith)
    | succ n i =>
      intro t E p q r h
      rcases le_total t (a + w) with k | k
      · exact thin a t E le_rfl p q k h
      push_cast at r
      exact cut _ _ _ _ (σ.cuts (t - w) E) (i (t - w) _ (by linarith) (by linarith) (by linarith) (h.1.between_lo _))
        (thin (t - w) t _ (by linarith) (by linarith) q (by linarith) (h.2.between_hi _))
  obtain ⟨n, hn⟩ := exists_nat_ge ((b - a) / w)
  exact key n b E l le_rfl (by rw [div_le_iff₀ hw] at hn; linarith) h

theorem thin_induction (σ : Slicing D) {P : D → Prop} {w : ℝ} (hw : 0 < w) (thin : ∀ θ E, σ.Between θ (θ + w) E → P E)
    (cut : ∀ θ A E B, σ.Cuts θ A E B → P A → P B → P E) (E : D) : P E :=
  have ⟨_, _, h⟩ := σ.exists_between E
  h.induction hw (by linarith) (fun s _ E _ _ _ _ k => thin s E k.mono) cut

variable [IsTriangulated D]

theorem _root_.RamanujanBound.IsExt.lo_of_below (t : IsExt A B C) (h : σ.below θ A) : IsExt A (σ.lo θ B) (σ.lo θ C) ∧ Nonempty (σ.hi θ B ≅ σ.hi θ C) := by
  obtain ⟨W, p, q⟩ := t.assoc' (σ.isExt θ C)
  have k : σ.Cuts θ W B _ := ⟨q, p.below₂ h (σ.below_lo ..), σ.above_hi ..⟩
  exact ⟨p.iso₂ k.loIso.symm, ⟨k.hiIso⟩⟩

theorem _root_.RamanujanBound.IsExt.hi_of_above (t : IsExt A B C) (h : σ.above θ C) : IsExt (σ.hi θ A) (σ.hi θ B) C ∧ Nonempty (σ.lo θ B ≅ σ.lo θ A) := by
  obtain ⟨W, q, p⟩ := (σ.isExt θ A).assoc t
  have k : σ.Cuts θ _ B W := ⟨q, σ.below_lo .., p.above₂ (σ.above_hi ..) h⟩
  exact ⟨p.iso₂ k.hiIso.symm, ⟨k.loIso⟩⟩

theorem Cuts.lo (t : σ.Cuts a A E B) (θ : ℝ) : σ.Cuts a (σ.lo θ A) (σ.lo θ E) (σ.lo θ B) := by
  refine ⟨?_, t.2.lo θ, t.3.lo θ⟩
  rcases le_total a θ with l | l
  · exact (t.1.lo_of_below (t.2.mono l)).1.iso₁ (t.2.mono l).loIso.symm
  · exact (IsExt.id_zero _ (isZero_lo.2 (t.3.mono l))).iso₁ (t.1.hi_of_above (t.3.mono l)).2.some

theorem Cuts.hi (t : σ.Cuts a A E B) (θ : ℝ) : σ.Cuts a (σ.hi θ A) (σ.hi θ E) (σ.hi θ B) := by
  refine ⟨?_, t.2.hi θ, t.3.hi θ⟩
  rcases le_total a θ with l | l
  · exact (IsExt.zero_id (isZero_hi.2 (t.2.mono l)) _).iso₃ (t.1.lo_of_below (t.2.mono l)).2.some
  · exact (t.1.hi_of_above (t.3.mono l)).1.iso₃ (t.3.mono l).hiIso.symm

variable (σ)

def loLoIso (l : a ≤ b) (E : D) : σ.lo a (σ.lo b E) ≅ σ.lo a E := ((σ.isExt b E).hi_of_above ((σ.above_hi b E).mono l)).2.some.symm

def hiHiIso (l : a ≤ b) (E : D) : σ.hi b (σ.hi a E) ≅ σ.hi b E := ((σ.isExt a E).lo_of_below ((σ.below_lo a E).mono l)).2.some.symm

def sliceIso (a b : ℝ) (E : D) : σ.slice a b E ≅ σ.lo b (σ.hi a E) := ((σ.cuts a E).lo b).hiIso

theorem cuts_lo (l : a ≤ b) (E : D) : σ.Cuts a (σ.lo a E) (σ.lo b E) (σ.slice a b E) := (σ.cuts a _).of_iso (σ.loLoIso l E) (.refl _) (.refl _)

theorem cuts_hi (l : a ≤ b) (E : D) : σ.Cuts b (σ.slice a b E) (σ.hi a E) (σ.hi b E) :=
  ((σ.cuts b E).hi a).of_iso (.refl _) (.refl _) ((σ.above_hi b E).mono l).hiIso

theorem cuts_slice (l : a ≤ b) (l' : b ≤ c) (E : D) : σ.Cuts b (σ.slice a b E) (σ.slice a c E) (σ.slice b c E) :=
  ((σ.cuts_lo l' E).hi a).of_iso (.refl _) (.refl _) ((σ.above_hi b _).mono l).hiIso

end RamanujanBound.Slicing
