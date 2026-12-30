import Gln.GaussianModel.Ramanujan.Stability.FiniteSize

namespace RamanujanBound
open CategoryTheory Limits Pretriangulated ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {D' : Type*} [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']

theorem IsTri.sigma {ι : Type} {A B C : ι → D} [HasCoproduct A] [HasCoproduct B] [HasCoproduct C] {f : ∀ i, A i ⟶ B i}
    {g : ∀ i, B i ⟶ C i} (t : ∀ i, IsTri (f i) (g i)) : IsTri (Limits.Sigma.map f) (Limits.Sigma.map g) := by
  choose h t using t
  obtain ⟨K, G, H, T⟩ := distinguished_cocone_triangle (Limits.Sigma.map f)
  have e i : ∃ c : C i ⟶ K, g i ≫ c = Sigma.ι B i ≫ G ∧ h i ≫ (Sigma.ι A i)⟦(1 : ℤ)⟧' = c ≫ H :=
    complete_distinguished_triangle_morphism _ _ (t i) T (Sigma.ι A i) (Sigma.ι B i) (Sigma.ι_map f i).symm
  choose c c₁ c₂ using e
  have col := isColimitOfHasCoproductOfPreservesColimit (shiftFunctor D (1 : ℤ)) A
  have col' := isColimitOfHasCoproductOfPreservesColimit (shiftFunctor D (1 : ℤ)) B
  have inj {X : D} (u : K ⟶ X) (z : ∀ i, c i ≫ u = 0) : u = 0 := by
    obtain ⟨v, rfl⟩ := IsTri.desc (f := G) (g := H) ⟨_, rot_of_distTriang _ T⟩ u (by ext i; simp [← reassoc_of% c₁, z])
    have e i : ∃ w, (-(f i)⟦(1 : ℤ)⟧') ≫ w = (Sigma.ι A i)⟦(1 : ℤ)⟧' ≫ v :=
      IsTri.desc (f := h i) ⟨_, rot_of_distTriang _ (rot_of_distTriang _ (t i))⟩ _ (by rw [reassoc_of% c₂, z])
    choose w e using e
    obtain ⟨W, hW⟩ : ∃ W, ∀ i, (Sigma.ι B i)⟦(1 : ℤ)⟧' ≫ W = w i := ⟨_, Cofan.IsColimit.fac col' w⟩
    have : v = (-(Limits.Sigma.map f)⟦(1 : ℤ)⟧') ≫ W := Cofan.IsColimit.hom_ext col _ _ fun i =>
      show (Sigma.ι A i)⟦(1 : ℤ)⟧' ≫ v = (Sigma.ι A i)⟦(1 : ℤ)⟧' ≫ (-(Limits.Sigma.map f)⟦(1 : ℤ)⟧') ≫ W by
        rw [Preadditive.neg_comp, Preadditive.comp_neg, ← Functor.map_comp_assoc, Sigma.ι_map]; simp [← e, hW]
    rw [this, IsTri.zero_assoc (f := H) (g := -(Limits.Sigma.map f)⟦(1 : ℤ)⟧') ⟨_, rot_of_distTriang _ (rot_of_distTriang _ T)⟩, zero_comp]
  obtain ⟨u, hu⟩ := IsTri.desc ⟨_, T⟩ (Limits.Sigma.map g) (by ext i; simp [IsTri.zero_assoc ⟨_, t i⟩])
  have e i : ∃ w, h i ≫ w = Sigma.ι C i - c i ≫ u :=
    IsTri.desc (f := g i) ⟨_, rot_of_distTriang _ (t i)⟩ _ (by simp [reassoc_of% c₁, hu])
  choose w e using e
  obtain ⟨W, hW⟩ : ∃ W, ∀ i, (Sigma.ι A i)⟦(1 : ℤ)⟧' ≫ W = w i := ⟨_, Cofan.IsColimit.fac col w⟩
  have key i : c i ≫ (u + H ≫ W) = Sigma.ι C i := by simp [← reassoc_of% c₂, hW, e]
  refine IsTri.of_iso ⟨_, T⟩ (.refl _) (.refl _) ⟨u + H ≫ W, Sigma.desc c, sub_eq_zero.1 (inj _ fun i => ?_), ?_⟩ (by simp) ?_
  · rw [Preadditive.comp_sub, reassoc_of% key]; simp
  · ext i; rw [Sigma.ι_comp_desc_assoc, key]; simp
  · simp [hu, IsTri.zero_assoc (f := G) (g := H) ⟨_, rot_of_distTriang _ T⟩]

namespace Generated
variable {S : D → Prop} {S' : D' → Prop} {A B C : D}

theorem zero (h : IsZero A) : Generated S A :=
  .sum (A := Empty.elim) (fun a => a.elim) (Cofan.IsColimit.mk _ (fun _ => 0) (fun _ a => a.elim) fun _ _ _ => h.eq_of_src ..) fun a => a.elim

theorem iso (h : Generated S A) (e : A ≅ B) : Generated S B := .ext ((IsExt.id_zero A (isZero_zero D)).iso₂ e) h (.zero (isZero_zero D))

theorem cone (t : IsExt A B C) (h : Generated S A) (h' : Generated S B) : Generated S C := .ext t.rot h' h.shift

theorem sigma {ι : Type} {A : ι → D} [HasCoproduct A] (h : ∀ i, Generated S (A i)) : Generated S (∐ A) :=
  .sum _ (coproductIsCoproduct A) h

theorem map (h : Generated S A) (F : D ⥤ D') [F.CommShift ℤ] [F.IsTriangulated] [∀ ι : Type, PreservesColimitsOfShape (Discrete ι) F]
    (k : ∀ A, S A → Generated S' (F.obj A)) : Generated S' (F.obj A) := by
  induction h with
  | of h => exact k _ h
  | ext t _ _ a b => exact .ext (t.map F) a b
  | shift _ a => exact a.shift.iso ((F.commShiftIso (1 : ℤ)).app _).symm
  | sum i c _ a => exact .sum _ (isColimitCofanMkObjOfIsColimit F _ i c) a

theorem trans {T : D → Prop} (h : Generated S A) (k : ∀ A, S A → Generated T A) : Generated T A := h.map (𝟭 D) k

theorem shift_of {T : D → Prop} (h : Generated S A) (k : ∀ A, S A → Generated T (A⟦(1 : ℤ)⟧)) : Generated T (A⟦(1 : ℤ)⟧) := by
  induction h with
  | of h => exact k _ h
  | ext t _ _ a b => exact .ext (t.shift 1) a b
  | shift _ a => exact a.shift
  | sum i c _ a => exact .sum _ (isColimitCofanMkObjOfIsColimit (shiftFunctor D (1 : ℤ)) _ i c) a

end Generated
end RamanujanBound
