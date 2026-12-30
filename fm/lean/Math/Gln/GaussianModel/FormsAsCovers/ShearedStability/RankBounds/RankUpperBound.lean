import Gln.GaussianModel.FormsAsCovers.ShearedStability.Deformation

noncomputable section
namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {σ : Stability D} {A B C E X Y : D} {a b : ℝ} {f f' : A ⟶ B} {g : B ⟶ C}

def RankLE (σ : Stability D) (f : A ⟶ B) (a : ℝ) : Prop := ∃ (K : D) (u : A ⟶ K) (v : K ⟶ B), u ≫ v = f ∧ σ.rk 0 K ≤ a

theorem rk_heart (h : InHeart σ E) : σ.rk 0 E = rank σ E := rank_eq_proj σ ▸ σ.rk_eq_proj (Between.mono h)

namespace RankLE

theorem mono (h : RankLE σ f a) (l : a ≤ b := by linarith) : RankLE σ f b := have ⟨K, u, v, e, k⟩ := h; ⟨K, u, v, e, k.trans l⟩
theorem nonneg : RankLE σ f a → 0 ≤ a := fun ⟨_, _, _, _, k⟩ => (σ.rk_nonneg ..).trans k
theorem congr (h : RankLE σ f a) (e : f = f' := by simp) : RankLE σ f' a := e ▸ h
theorem comp : RankLE σ f a → ∀ g : B ⟶ C, RankLE σ (f ≫ g) a := fun ⟨K, u, v, e, k⟩ g => ⟨K, u, v ≫ g, by simp [← e], k⟩
theorem pre : RankLE σ g a → ∀ f : A ⟶ B, RankLE σ (f ≫ g) a := fun ⟨K, u, v, e, k⟩ f => ⟨K, f ≫ u, v, by simp [← e], k⟩
theorem src (f : A ⟶ B) (h : σ.rk 0 A ≤ a) : RankLE σ f a := ⟨A, 𝟙 _, f, by simp, h⟩
theorem tgt (f : A ⟶ B) (h : σ.rk 0 B ≤ a) : RankLE σ f a := ⟨B, f, 𝟙 _, by simp, h⟩
theorem zero (h : f = 0) : RankLE σ f 0 := ⟨0, 0, 0, by simp [h], (σ.rk_le_mass ..).trans (σ.mass_zero (isZero_zero _)).le⟩

theorem add : RankLE σ f a → RankLE σ f' b → RankLE σ (f + f') (a + b) := fun ⟨K, u, v, e, k⟩ ⟨K', u', v', e', k'⟩ =>
  ⟨K ⊞ K', biprod.lift u u', biprod.desc v v', by simp [e, e'], σ.rk_biprod .. ▸ add_le_add k k'⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → (A ⟶ B)} (h : ∀ i ∈ s, RankLE σ (f i) a) : RankLE σ (∑ i ∈ s, f i) (s.card * a) := by
  induction s using Finset.cons_induction with
  | empty => exact (zero Finset.sum_empty).mono (by simp)
  | cons i s _ k =>
    rw [Finset.sum_cons]
    exact ((h i (by simp)).add (k fun j m => h j (by simp [m]))).mono (by rw [Finset.card_cons]; push_cast; linarith)

theorem rk_le : RankLE σ (𝟙 A) a → σ.rk 0 A ≤ a := fun ⟨_, u, v, e, k⟩ => by
  obtain ⟨C, ⟨i⟩⟩ := exists_biprod_of_retract ⟨u, v, e⟩
  rw [σ.rk_iso i, σ.rk_biprod] at k; linarith [σ.rk_nonneg 0 C]

theorem ghost (t : IsTri f g) {u : X ⟶ B} {v : B ⟶ Y} : RankLE σ (u ≫ g) a → RankLE σ (f ≫ v) b → RankLE σ (u ≫ v) (a + b) := by
  rintro ⟨K, p, q, e, k⟩ ⟨K', p', q', e', k'⟩
  obtain ⟨h, d⟩ := t
  have z : g ≫ h = 0 := Pretriangulated.comp_distTriang_mor_zero₂₃ _ d
  obtain ⟨P, i, j, d'⟩ := Pretriangulated.distinguished_cocone_triangle₂ (q ≫ h)
  obtain ⟨m, m₁, m₂⟩ : ∃ m : P ⟶ B, i ≫ m = 𝟙 A ≫ f ∧ j ≫ q = m ≫ g :=
    Pretriangulated.complete_distinguished_triangle_morphism₂ _ _ d' d (𝟙 A) q (show (q ≫ h) ≫ (𝟙 A)⟦(1 : ℤ)⟧' = q ≫ h by simp)
  rw [Category.id_comp] at m₁
  obtain ⟨u₁, h₁⟩ : ∃ u₁ : X ⟶ P, p = u₁ ≫ j := Pretriangulated.Triangle.coyoneda_exact₃ _ d' p (show p ≫ q ≫ h = 0 by simp [reassoc_of% e, z])
  obtain ⟨u₂, h₂⟩ := IsTri.lift ⟨h, d⟩ (u - u₁ ≫ m) (by simp [← m₂, ← e, h₁])
  have s := tri_cone (biprod.lift i (-p'))
  obtain ⟨w, h₃⟩ := s.desc (biprod.desc (m ≫ v) q') (by simp [reassoc_of% m₁, e'])
  refine ⟨_, (u₁ + u₂ ≫ i) ≫ biprod.inl ≫ toCone _, w, by simp [h₃, reassoc_of% m₁, reassoc_of% h₂], ?_⟩
  have b : IsTri (biprod.inr : K' ⟶ P ⊞ K') biprod.fst :=
    (IsTri.biprod K' P).of_iso (.refl _) (biprod.braiding _ _) (.refl _) (by ext <;> simp)
  obtain ⟨c⟩ := cross s b
  rw [biprod.lift_fst] at c
  linarith [σ.rk_le₂ ((ext_cone _).iso₃ (c ≪≫ IsTri.coneIso ⟨_, d'⟩)) 0]

theorem of_pre {v : B ⟶ Y} (h : RankLE σ (f ≫ v) b) (t : IsTri f g) (k : σ.rk 0 C ≤ a) : RankLE σ v (a + b) :=
  (ghost t (u := 𝟙 B) (tgt _ k) h).congr

theorem of_comp {u : X ⟶ B} (h : RankLE σ (u ≫ g) a) (t : IsTri f g) (k : σ.rk 0 A ≤ b) : RankLE σ u (a + b) :=
  (ghost t (v := 𝟙 B) h (src _ k)).congr

theorem of_pre_cone {v : B ⟶ Y} (h : RankLE σ (f ≫ v) b) (k : σ.mass (cone f) ≤ a) : RankLE σ v (a + b) :=
  h.of_pre (tri_cone f) ((σ.rk_le_mass ..).trans k)

theorem of_comp_cone {u : X ⟶ B} (h : RankLE σ (u ≫ g) a) (k : σ.mass (cone g) ≤ b) : RankLE σ u (a + b) :=
  h.of_comp (tri_cone g).inv.choose_spec ((σ.rk_le_mass ..).trans (by simpa))

end RankLE
end FormsAsCovers.Shear
