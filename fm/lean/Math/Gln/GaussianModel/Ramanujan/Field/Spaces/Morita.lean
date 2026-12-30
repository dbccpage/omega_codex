import Gln.GaussianModel.Ramanujan.Field.Spaces.SplitCategories

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits

variable {C D : Type*} [Category C] [Category D] [Abelian D] (K : Type*) [Semiring K] [Linear K D] {W : C} {Y : D}

def Through [Preadditive C] (W : C) {X Z : C} (f : X ⟶ Z) : Prop := ∃ (n : ℕ) (u : Fin n → (X ⟶ W)) (v : Fin n → (W ⟶ Z)), ∑ i, u i ≫ v i = f

theorem exists_functor_of_action [Preadditive C] (φ : End W →+* End Y)
    (h : ∀ X, ∃ e : X ⟶ X, Through W e ∧ ∀ (b : W ⟶ X) (a : X ⟶ W), φ (b ≫ e ≫ a) = φ (b ≫ a)) :
    ∃ (F : C ⥤ D) (_ : F.Additive) (ι : F.obj W ≅ Y), (∀ x : W ⟶ W, F.map x ≫ ι.hom = ι.hom ≫ φ x) ∧
      ∀ {X} (f : X ⟶ X) (c : K), (∀ (b : W ⟶ X) (a : X ⟶ W), φ (b ≫ f ≫ a) = c • φ (b ≫ a)) → F.map f = c • 𝟙 _ := by
  have := Abelian.hasFiniteBiproducts (C := D)
  obtain ⟨ψ, one, mul, eq⟩ : ∃ ψ : (W ⟶ W) →+ (Y ⟶ Y), ψ (𝟙 W) = 𝟙 Y ∧ (∀ x y, ψ x ≫ ψ y = ψ (x ≫ y)) ∧ ∀ x, ψ x = φ x :=
    ⟨φ.toAddMonoidHom, φ.map_one, fun x y => (φ.map_mul y x).symm, fun _ => rfl⟩
  replace h (X) : ∃ (n : ℕ) (u : Fin n → (X ⟶ W)) (v : Fin n → (W ⟶ X)), ∀ b a,
      (biproduct.lift fun i => ψ (b ≫ u i)) ≫ (biproduct.desc fun i => ψ (v i ≫ a)) = ψ (b ≫ a) := by
    obtain ⟨_, ⟨n, u, v, rfl⟩, e⟩ := h X
    refine ⟨n, u, v, fun b a => .trans ?_ (((eq _).trans (e b a)).trans (eq _).symm)⟩
    simp [biproduct.lift_desc, mul, Preadditive.sum_comp, Preadditive.comp_sum]
  choose n u v h using h
  obtain ⟨F, _, i, p, ip, e⟩ := exists_functor_of_semi (fun X => ⨁ fun _ : Fin (n X) => Y)
    (fun {X Z} f => biproduct.desc fun j => biproduct.lift fun k => ψ (v X j ≫ f ≫ u Z k)) (fun f g => by ext; simp) fun {X Z T} f g => by
      ext k j
      have : (biproduct.desc fun j => biproduct.lift fun k => ψ (v Z j ≫ g ≫ u T k)) ≫ biproduct.π _ k = biproduct.desc fun j => ψ (v Z j ≫ g ≫ u T k) := by ext; simp
      simpa [this] using h Z (v X j ≫ f) (g ≫ u T k)
  have map {X Z} (f : X ⟶ Z) : F.map f = i X ≫ (p X ≫ F.map f ≫ i Z) ≫ p Z := by simp [ip, reassoc_of% ip]
  obtain ⟨a, b, ab, m⟩ : ∃ a b, a ≫ b = 𝟙 Y ∧ ∀ x, p W ≫ F.map x ≫ i W = b ≫ ψ x ≫ a :=
    ⟨_, _, (h W (𝟙 _) (𝟙 _)).trans (by simpa), fun x => by rw [e]; ext; simp [mul]⟩
  have pi : p W ≫ i W = b ≫ a := by simpa [one] using m (𝟙 W)
  refine ⟨F, ‹_›, ⟨i W ≫ b, a ≫ p W, by simp [← reassoc_of% pi, ip], by simp [reassoc_of% pi, ab]⟩, fun x => ?_, fun {X} f c k => ?_⟩
  · rw [← eq, map x, m]; simp [reassoc_of% pi, ab]
  replace k (b a) : ψ (b ≫ f ≫ a) = c • ψ (b ≫ a) := by rw [eq, eq]; exact k b a
  rw [map f, show p X ≫ F.map f ≫ i X = c • (p X ≫ F.map (𝟙 X) ≫ i X) by rw [e, e]; ext; simp [k]]
  simp [ip]

theorem exists_functor_of_rank [Abelian C] [SemiLength C] [IsSplit C] [Length D] {c : ℝ} (φ : End W →+* End Y) (r : ∀ x : W ⟶ W, rank (φ x) = c * rank x)
    (h : ∀ X, ∃ e : X ⟶ X, Through W e ∧ rank (e - 𝟙 X) = 0) :
    ∃ (F : C ⥤ D) (_ : F.Additive) (ι : F.obj W ≅ Y), (∀ x : W ⟶ W, F.map x ≫ ι.hom = ι.hom ≫ φ x) ∧ (∀ {X Z} (f : X ⟶ Z), rank (F.map f) = c * rank f) ∧
      ∀ {X} (f : X ⟶ X) (c : K), (∀ (b : W ⟶ X) (a : X ⟶ W), φ (b ≫ f ≫ a) = c • φ (b ≫ a)) → F.map f = c • 𝟙 _ := by
  have null {X} {f : X ⟶ X} (z : rank f = 0) (b : W ⟶ X) (a : X ⟶ W) : φ (b ≫ f ≫ a) = 0 :=
    rank_eq_zero_iff.1 ((r _).trans (by rw [((rank_comp_comp_le b f a).trans z.le).antisymm (rank_nonneg _), mul_zero]))
  obtain ⟨F, _, ι, e, s⟩ := exists_functor_of_action K φ fun X => (h X).imp fun f => And.imp_right fun z b a =>
    sub_eq_zero.1 ((φ.map_sub ..).symm.trans (.trans (congrArg φ (show b ≫ f ≫ a - b ≫ a = _ by simp)) (null z b a)))
  have ⟨_, _⟩ := IsSplit.exact F
  suffices ∀ X, len (F.obj X) = c * len X from have : Scales F c := ⟨this⟩; ⟨F, ‹_›, ι, e, rank_map F, s⟩
  have key {I : Type} (t : Finset I) {X} (u : I → (X ⟶ W)) (m : ∀ {Z} (g : Z ⟶ X), (∀ i ∈ t, g ≫ u i = 0) → rank g = 0) : len (F.obj X) = c * len X := by
    induction t using Finset.cons_induction generalizing X with
    | empty => have z := m (𝟙 X) (by simp); rw [← rank_id X, z, ← rank_id, ← F.map_id, s _ 0 fun b a => by rw [null z, zero_smul]]; simp
    | cons i t n h =>
      have a := h (fun j => kernel.ι (u i) ≫ u j) fun g z => by simpa using m (g ≫ kernel.ι _) (by simpa using z)
      obtain ⟨g, q⟩ := IsSplit.regular (u i)
      have b : rank (F.map (g ≫ u i)) = c * rank (g ≫ u i) := (rank_congr ι ι (e _).symm).trans (r _)
      rw [F.map_comp, (rank_comp_le_right g _).antisymm (by simpa [q] using rank_comp_le_right (u i) (g ≫ u i)),
        (rank_comp_le_right (F.map g) _).antisymm (by simpa only [← F.map_comp, q] using rank_comp_le_right (F.map (u i)) (F.map (g ≫ u i))),
        rank_map_eq_len] at b
      rw [(isAdditive_len.comp F).kernel, len_kernel, b] at a; linarith
  intro X
  obtain ⟨_, ⟨n, u, v, rfl⟩, z⟩ := h X
  refine key .univ u fun g k => le_antisymm ?_ (rank_nonneg _)
  simpa [Preadditive.comp_sum, reassoc_of% k] using (rank_comp_le_right g _).trans z.le

end RamanujanBound
