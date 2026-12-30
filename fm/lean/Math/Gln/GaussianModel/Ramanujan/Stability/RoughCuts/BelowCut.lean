import Gln.GaussianModel.Ramanujan.Stability.Sums
import Gln.GaussianModel.Ramanujan.Stability.Basic

namespace RamanujanBound.Slicing
open CategoryTheory Limits Real ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [Sized D] {σ : Slicing (FinPart D)} {θ a : ℝ} {X Y W : D} {A : FinPart D}

def Lower (σ : Slicing (FinPart D)) (θ : ℝ) : D → Prop := Generated fun X => ∃ A, σ.below θ A ∧ A.obj = X

theorem below.lower (h : σ.below θ A) : σ.Lower θ A.obj := .of ⟨A, h, rfl⟩

theorem Lower.mono (h : σ.Lower a X) (l : a ≤ θ := by angles) : σ.Lower θ X := Generated.trans h fun _ ⟨_, h, e⟩ => e ▸ (h.mono l).lower

theorem Lower.shift_one (h : σ.Lower a X) (l : a ≤ θ + π := by angles) : σ.Lower θ (X⟦(1 : ℤ)⟧) :=
  Generated.shift_of h fun _ ⟨A, h, e⟩ => e ▸ Generated.iso (h.shift 1).lower (FinPart.shiftIso A 1)

theorem Lower.perp (h : σ.Lower θ X) (k : σ.Upper θ Y) : Perp X Y := by
  induction h generalizing Y with
  | of h => obtain ⟨A, h, rfl⟩ := h; exact k A h
  | ext t _ _ a b => exact t.perp_left (a k) (b k)
  | shift _ a => exact (Perp.shift_iff 1).2 (a (k.shift (-1)))
  | sum i c _ a => exact fun f => Cofan.IsColimit.hom_ext c _ _ fun j => (a j k _).trans (a j k _).symm

theorem Lower.below (h : σ.Lower θ A.obj) : σ.below θ A := σ.below_iff.2 fun _ k => FinPart.perp_iff.2 (h.perp k.upper)

def Onto (σ : Slicing (FinPart D)) (θ : ℝ) (f : X ⟶ Y) : Prop := ∃ (C : D) (g : Y ⟶ C), IsTri f g ∧ σ.Lower θ C

theorem Onto.id (X : D) : σ.Onto θ (𝟙 X) := ⟨0, 0, .id_zero _ (isZero_zero D), .zero (isZero_zero D)⟩

theorem Onto.sigma {ι : Type} {X Y : ι → D} [HasCoproducts.{0} D] {f : ∀ i, X i ⟶ Y i} (h : ∀ i, σ.Onto θ (f i)) :
    σ.Onto θ (Limits.Sigma.map f) := by
  choose C g t l using h
  exact ⟨_, _, .sigma t, .sigma l⟩

theorem Onto.lower {f : X ⟶ Y} (h : σ.Onto θ f) (k : σ.Lower a X) (l : θ ≤ a := by angles) : σ.Lower a Y :=
  have ⟨_, _, t, c⟩ := h; .ext t.isExt k (c.mono l)

variable [IsTriangulated D]

theorem Onto.comp {f : X ⟶ Y} {g : Y ⟶ W} : σ.Onto θ f → σ.Onto θ g → σ.Onto θ (f ≫ g) := fun ⟨_, _, t, c⟩ ⟨_, _, t', c'⟩ =>
  have ⟨_, _, s⟩ := IsTri.cone (f ≫ g)
  have ⟨_, _, o, _⟩ := t.exists_octahedron t' s
  ⟨_, _, s, .ext o.isExt c c'⟩

def Mild (σ : Slicing (FinPart D)) (θ : ℝ) (X : D) : Prop := ∃ (L : D) (Q : FinPart D), IsExt L X Q.obj ∧ σ.Lower θ L ∧ σ.above θ Q

theorem Mild.ext (t : IsExt W X Y) (l : σ.Lower θ W) : σ.Mild θ Y → σ.Mild θ X := fun ⟨_, Q, t', l', h⟩ =>
  have ⟨L, a, b⟩ := t.assoc' t'
  ⟨L, Q, b, .ext a l l', h⟩

theorem Mild.fin (h : isFin D X) : σ.Mild θ X := ⟨_, _, FinPart.isExt_iff.1 (σ.isExt θ ⟨X, h⟩), (σ.below_lo ..).lower, σ.above_hi ..⟩

def Tame (σ : Slicing (FinPart D)) (θ : ℝ) (Y : D) : Prop := ∀ ⦃X C⦄, IsExt Y X C → σ.Mild θ X → σ.Mild θ C

def Into (σ : Slicing (FinPart D)) (θ : ℝ) {J B : FinPart D} (j : J ⟶ B) : Prop := ∃ (Q : FinPart D) (g : B ⟶ Q), IsTri j g ∧ σ.above θ Q

namespace Tame

theorem ext (t : IsExt X Y W) (h : σ.Tame θ X) (h' : σ.Tame θ W) : σ.Tame θ Y := fun _ _ ⟨g, _, t'⟩ m =>
  have ⟨f, _, t⟩ := t
  have ⟨_, _, s⟩ := IsTri.cone (f ≫ g)
  have ⟨_, _, o, _⟩ := t.exists_octahedron t' s
  h' o.isExt (h s.isExt m)

theorem factor (h : σ.Tame θ Y) {B : FinPart D} (y : Y ⟶ B.obj) :
    ∃ (J : FinPart D) (u : Y ⟶ J.obj) (j : J ⟶ B), u ≫ j.hom = y ∧ σ.Onto θ u ∧ σ.Into θ j := by
  obtain ⟨C, g, t⟩ := IsTri.cone y
  obtain ⟨L, Q, ⟨_, q, t'⟩, l, a⟩ := h t.isExt (.fin B.property)
  obtain ⟨J, j, s⟩ := IsTri.cocone (ObjectProperty.homMk (g ≫ q) : B ⟶ Q)
  obtain ⟨u, _, o, e, -⟩ := t.octahedral_cocone t' (FinPart.isTri_iff.1 s)
  exact ⟨J, u, j, e, ⟨_, _, o, l⟩, _, _, s, a⟩

theorem of_factor (h : ∀ (B : FinPart D) (y : Y ⟶ B.obj), ∃ (J : FinPart D) (u : Y ⟶ J.obj) (j : _), u ≫ j = y ∧ σ.Onto θ u) : σ.Tame θ Y := by
  rintro X C ⟨f, g, t⟩ ⟨L, Q, ⟨_, q, t'⟩, l, -⟩
  obtain ⟨J, u, j, e, _, _, a, b⟩ := h Q (f ≫ q)
  obtain ⟨_, _, s⟩ := IsTri.cone (f ≫ q)
  obtain ⟨_, _, s'⟩ := IsTri.cone j
  obtain ⟨_, _, o, -⟩ := t.exists_octahedron t'.rot.choose_spec s
  obtain ⟨_, _, o', -⟩ := a.exists_octahedron s' (e ▸ s)
  exact .ext o.isExt.of_rot l (.ext o'.isExt b (.fin (s'.isExt.fin₃ J.property Q.property)))

theorem fin (h : isFin D Y) : σ.Tame θ Y := of_factor fun _ y => ⟨⟨Y, h⟩, 𝟙 _, y, by simp, .id _⟩

theorem of_lower (h : σ.Lower θ Y) : σ.Tame θ Y := of_factor fun B y =>
  have ⟨u, e⟩ := (FinPart.isTri_iff.1 (σ.isTri θ B)).lift y (h.perp (σ.above_hi ..).upper _)
  have ⟨_, _, t⟩ := IsTri.cone u
  ⟨_, u, _, e, _, _, t, .cone t.isExt h (σ.below_lo ..).lower⟩

end Tame
end RamanujanBound.Slicing
