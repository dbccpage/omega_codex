import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Ranks.Defs

noncomputable section

namespace SteinbergRankThree.Picard.Slices
open GaussianFoundations CategoryTheory Limits Pretriangulated Triangles

variable {T : Type} [Category.{0} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {B X Y : T} {t : Triangle T} (ρ : Rank T)

theorem cone_eq (m : t ∈ distTriang T) : cone t.mor₁ = cls t.obj₃ := by
  obtain ⟨_, _, n⟩ := (distinguished_cocone_triangle t.mor₁).choose_spec
  exact cls_eq.2 ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ n m (.refl _) (.refl _) (by simp))⟩

namespace Rank

theorem iso_comp (e : B ≅ X) (f : X ⟶ Y) : ρ.rk (e.hom ≫ f) = ρ.rk f := by
  obtain ⟨Q, p, w, m⟩ := distinguished_cocone_triangle f
  have n : Triangle.mk (e.hom ≫ f) p (w ≫ e.inv⟦1⟧') ∈ distTriang T :=
    isomorphic_distinguished _ m _ (Triangle.isoMk _ _ e (.refl _) (.refl _) (by simp) (by simp) (by simp))
  exact add_right_cancel ((ρ.exact n).trans (ρ.exact m).symm)

theorem desc_comm (f : B ⟶ Y) (g : X ⟶ Y) : ρ.rk (biprod.desc f g) = ρ.rk (biprod.desc g f) := by
  rw [← ρ.iso_comp (biprod.braiding X B)]
  congr 1
  ext <;> simp

theorem comp_le_right (f : B ⟶ X) (g : X ⟶ Y) : ρ.rk (f ≫ g) ≤ ρ.rk g := by
  obtain ⟨_, p, _, m⟩ := distinguished_cocone_triangle g
  obtain ⟨_, q, _, n⟩ := distinguished_cocone_triangle (f ≫ g)
  have z : g ≫ p = 0 := comp_distTriang_mor_zero₁₂ _ m
  have e : ρ.rk g + ρ.rk ((f ≫ g) ≫ p) = ρ.rk (f ≫ g) + ρ.rk (g ≫ q) := (ρ.rk_desc m _).symm.trans ((ρ.desc_comm ..).trans (ρ.rk_desc n g))
  rw [Category.assoc, z, comp_zero, ρ.rk_zero] at e
  linarith [ρ.nonneg (g ≫ q)]

theorem comp_le_left (f : B ⟶ X) (g : X ⟶ Y) : ρ.rk (f ≫ g) ≤ ρ.rk f := by
  obtain ⟨K, k, _, m⟩ := distinguished_cocone_triangle₁ f
  obtain ⟨L, l, _, n⟩ := distinguished_cocone_triangle₁ (f ≫ g)
  have z : k ≫ f = 0 := comp_distTriang_mor_zero₁₂ _ m
  obtain ⟨a, rfl⟩ : ∃ a : K ⟶ L, k = a ≫ l := Triangle.coyoneda_exact₂ _ n k (by simp [reassoc_of% z])
  have e : ρ.rk (a ≫ l) + ρ.rk f = ρ.rk l + ρ.rk (f ≫ g) := (ρ.exact m).trans (ρ.exact n).symm
  linarith [ρ.comp_le_right a l]

theorem frobenius {A} (f : A ⟶ B) (g : B ⟶ X) (h : X ⟶ Y) : ρ.rk (f ≫ g) + ρ.rk (g ≫ h) ≤ ρ.rk g + ρ.rk (f ≫ g ≫ h) := by
  obtain ⟨K, k, _, o⟩ := distinguished_cocone_triangle₁ h
  obtain ⟨P, p, _, m⟩ := distinguished_cocone_triangle g
  obtain ⟨Q, q, _, n⟩ := distinguished_cocone_triangle (f ≫ g)
  have z : g ≫ p = 0 := comp_distTriang_mor_zero₁₂ _ m
  obtain ⟨a, rfl⟩ : ∃ a : Q ⟶ P, p = q ≫ a := Triangle.yoneda_exact₂ _ n p (by simp [z])
  have e : ρ.rk g + ρ.rk (k ≫ q ≫ a) = ρ.rk k + ρ.rk (g ≫ h) := (ρ.rk_desc m _).symm.trans ((ρ.desc_comm ..).trans (ρ.rk_desc o g))
  have e' : ρ.rk (f ≫ g) + ρ.rk (k ≫ q) = ρ.rk k + ρ.rk ((f ≫ g) ≫ h) := (ρ.rk_desc n _).symm.trans ((ρ.desc_comm ..).trans (ρ.rk_desc o _))
  have := ρ.comp_le_left (k ≫ q) a
  rw [Category.assoc] at this e'
  linarith

theorem rk_map {X' Y'} (f : X ⟶ Y) (g : X' ⟶ Y') : ρ.rk (biprod.map f g) = ρ.rk f + ρ.rk g := by
  obtain ⟨P, p, _, m⟩ := distinguished_cocone_triangle (f ≫ biprod.inl (Y := Y'))
  obtain ⟨a, e⟩ : ∃ a : P ⟶ Y', biprod.snd = p ≫ a := Triangle.yoneda_exact₂ _ m biprod.snd (by simp)
  rw [show biprod.map f g = biprod.desc (f ≫ biprod.inl) (g ≫ biprod.inr) by ext <;> simp]
  refine (ρ.rk_desc m _).trans (congr_arg₂ _ ((ρ.comp_le_left f _).antisymm ?_) (le_antisymm ?_ ?_))
  · simpa using ρ.comp_le_left (f ≫ biprod.inl (Y := Y')) biprod.fst
  · simpa using ρ.comp_le_left g (biprod.inr ≫ p)
  · simpa [← e] using ρ.comp_le_left (g ≫ biprod.inr ≫ p) a

end Rank

theorem exists_pullback {B'} (f : B ⟶ X) (s : X ⟶ Y) (g : B' ⟶ Y) : ∃ (P : T) (p : P ⟶ B) (q : P ⟶ B'), p ≫ f ≫ s = q ≫ g ∧
    ∀ ρ : Rank T, ρ.rk (p ≫ f) + ρ.rk (biprod.desc (f ≫ s) g) = ρ.rk f + ρ.rk g := by
  obtain ⟨P, k, _, m⟩ := distinguished_cocone_triangle₁ (biprod.desc (f ≫ s) g)
  obtain ⟨L, l, _, n⟩ := distinguished_cocone_triangle₁ (biprod.fst (Y := B') ≫ f)
  have z : k ≫ biprod.desc (f ≫ s) g = 0 := comp_distTriang_mor_zero₁₂ _ m
  have y : l ≫ biprod.fst ≫ f = 0 := comp_distTriang_mor_zero₁₂ _ n
  obtain ⟨a, e⟩ : ∃ a : B' ⟶ L, biprod.inr = a ≫ l := Triangle.coyoneda_exact₂ _ n biprod.inr (by simp)
  refine ⟨P, k ≫ biprod.fst, -k ≫ biprod.snd, by simpa [biprod.desc_eq, eq_neg_iff_add_eq_zero] using z, fun ρ => ?_⟩
  have h₁ : ρ.rk k + ρ.rk (l ≫ biprod.desc (f ≫ s) g) = ρ.rk l + ρ.rk (k ≫ biprod.fst ≫ f) :=
    (ρ.rk_desc m _).symm.trans ((ρ.desc_comm ..).trans (ρ.rk_desc n _))
  have h₂ : ρ.rk k + ρ.rk (biprod.desc (f ≫ s) g) = ρ.rk l + ρ.rk (biprod.fst (Y := B') ≫ f) := (ρ.exact m).trans (ρ.exact n).symm
  have h₃ := (ρ.comp_le_right (biprod.fst (Y := B')) f).antisymm (by simpa using ρ.comp_le_right (biprod.inl (Y := B')) (biprod.fst ≫ f))
  have h₄ : ρ.rk (l ≫ biprod.desc (f ≫ s) g) = ρ.rk g := le_antisymm
    (by simpa [biprod.desc_eq, reassoc_of% y] using ρ.comp_le_right (l ≫ biprod.snd) g)
    (by simpa [← reassoc_of% e] using ρ.comp_le_right a (l ≫ biprod.desc (f ≫ s) g))
  rw [Category.assoc]
  linarith

variable [IsTriangulated T]

theorem tri_of_mem (m : t ∈ distTriang T) : Tri (cls t.obj₁) (cls t.obj₂) (cls t.obj₃) := ⟨t, m, rfl, rfl, rfl⟩

theorem tri_cone (f : X ⟶ Y) : Tri (cls X) (cls Y) (cone f) :=
  let ⟨_, _, m⟩ := (distinguished_cocone_triangle f).choose_spec
  tri_of_mem m

theorem tri_comp (f : B ⟶ X) (g : X ⟶ Y) : Tri (cone f) (cone (f ≫ g)) (cone g) := by
  obtain ⟨_, _, m⟩ := (distinguished_cocone_triangle f).choose_spec
  obtain ⟨_, _, n⟩ := (distinguished_cocone_triangle g).choose_spec
  obtain ⟨_, _, o⟩ := (distinguished_cocone_triangle (f ≫ g)).choose_spec
  exact tri_of_mem (Triangulated.someOctahedron rfl m n o).mem

theorem exists_of_tri {A Q : Cls T} (h : Tri A (cls Y) Q) : ∃ (X : T) (f : X ⟶ Y), cls X = A ∧ cone f = Q := by
  obtain ⟨t, m, rfl, b, rfl⟩ := h
  obtain ⟨f, _, _, n⟩ := exists_triangle m rfl b rfl
  exact ⟨_, f, rfl, cone_eq n⟩

theorem cone_desc (m : t ∈ distTriang T) (g : B ⟶ t.obj₂) : cone (biprod.desc t.mor₁ g) = cone (g ≫ t.mor₂) := by
  obtain ⟨_, _, n⟩ := (distinguished_cocone_triangle (biprod.desc t.mor₁ g)).choose_spec
  have o := Triangulated.someOctahedron (biprod.inl_desc t.mor₁ g) (binaryBiproductTriangle_distinguished _ _) n m
  rw [show g ≫ t.mor₂ = o.m₁ by simpa using (biprod.inr ≫= o.comm₁).symm]
  exact (cone_eq o.mem).symm

end SteinbergRankThree.Picard.Slices
