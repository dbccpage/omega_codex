import Gln.GaussianModel.FormsAsCovers.Sheaf.Fibre.Frame

noncomputable section

namespace FormsAsCovers.Sheaf.Fibre

open CategoryTheory Limits RamanujanBound
open NullSerreQuotient (Q)

variable {P C : Type*} [Category P] [Preadditive P] [Category C] [Abelian C] {L : Line P} {W : P ⥤ C} [W.Additive]

def Pole.of (h : ∀ V {Z} (u : _ ⟶ Z), W.map (L.sec (L.τ.obj V) L.x) ≫ u = 0 → W.map (L.sec _ L.y) ≫ u = 0 → u = 0) : Pole L W where
  O := { obj V := cokernel ((L.nat W L.x).app V), map k := cokernel.map _ _ _ _ ((L.nat W L.x).naturality k).symm }
  additive := { }
  p := { app _ := cokernel.π _ }
  zero := by ext; exact cokernel.condition _
  epi _ := coequalizer.π_epi
  desc u z := ⟨_, cokernel.π_desc _ u z⟩
  koszul V := Preadditive.epi_of_cancel_zero _ fun u z => zero_of_epi_comp (cokernel.π ((L.nat W L.x).app (L.τ.obj V))) <|
    h V _ ((cokernel.condition_assoc ..).trans zero_comp) ((Category.assoc ..).symm.trans z)

variable [HasFiniteBiproducts P] [SemiLength C]

theorem Line.Thick.of_uniform (z : CharZero C)
    (dense : ∀ {U Z} (g : W.obj U ⟶ Z), ∀ ε > 0, ∃ (R : P) (r : R ⟶ U), W.map r ≫ g = 0 ∧ len (W.obj U) ≤ rank (W.map r) + rank g + ε)
    (uniform : ∀ V : P, ∀ ε > 0, ∃ s, ∀ {U} (g : V ⟶ U),
      ∃ (N : P) (k : N ⟶ V), L.Spans W s N ∧ k ≫ g = 0 ∧ len (W.obj V) ≤ rank (W.map k) + rank (W.map g) + ε) : L.Thick W := by
  have := hasBinaryBiproducts_of_finite_biproducts P; have := preservesBinaryBiproducts_of_preservesBiproducts W
  refine ⟨z, fun V U Z g ε pos => ?_⟩
  obtain ⟨R, r, zero, near⟩ := dense g _ (half_pos pos)
  refine (uniform (V ⊞ R) _ (half_pos pos)).imp fun s h f => ?_
  obtain ⟨N, k, span, e, l⟩ := h (biprod.desc f r)
  replace e : W.map (k ≫ biprod.fst) ≫ W.map f + W.map (k ≫ biprod.snd) ≫ W.map r = 0 := by simpa [biprod.desc_eq] using W.congr_map e
  have w : W.map k = W.map (k ≫ biprod.fst) ≫ W.map biprod.inl + W.map (k ≫ biprod.snd) ≫ W.map biprod.inr := by
    simp only [← W.map_comp, ← W.map_add, Category.assoc, ← Preadditive.comp_add, biprod.total, Category.comp_id]
  refine ⟨N, k ≫ biprod.fst, span, by simpa [zero] using e =≫ g, ?_⟩
  generalize W.map (k ≫ biprod.fst) = a, W.map (k ≫ biprod.snd) = b at e w
  have p := rank_sylvester (W.map (biprod.desc f r)) g
  have q := rank_sylvester (kernel.ι a) (W.map k)
  rw [show W.map (biprod.desc f r) ≫ g = W.map biprod.fst ≫ W.map f ≫ g by simp [biprod.desc_eq, zero]] at p
  rw [show kernel.ι a ≫ W.map k = (kernel.ι a ≫ b) ≫ W.map biprod.inr by simp [w], rank_ι] at q
  rw [len_congr (W.mapBiprod V R), len_biprod] at l
  linarith [rank_comp_le_right (W.map (biprod.fst : V ⊞ R ⟶ V)) (W.map f ≫ g), rank_comp_le_left (kernel.ι a ≫ b) (W.map (biprod.inr : R ⟶ V ⊞ R)),
    rank_add_rank_le (f := kernel.ι a ≫ b) (g := W.map r) (by simpa using kernel.ι a ≫= e)]

variable (Γ : P ⥤ C) [Γ.Additive]

abbrev universal : P ⥤ NullSerreQuotient (Formulas Γ) := Formulas.of Γ ⋙ Q _

instance : Scales (Formulas.eval Γ Γ) 1 := ⟨fun _ => (one_mul _).symm⟩

theorem rank_formulas {A B : Formulas Γ} (f : A ⟶ B) : rank f = rank ((Formula.lift Γ).map f) := ((rank_map (Formulas.eval Γ Γ) f).trans (one_mul _)).symm

theorem rank_universal {U V : P} (f : U ⟶ V) : rank ((universal Γ).map f) = rank (Γ.map f) :=
  (NullSerreQuotient.rank_map _).trans ((rank_formulas Γ _).trans (rank_lift_of Γ f))

theorem charZero_universal (h : ∀ ⦃n : ℤ⦄, n ≠ 0 → ∀ V : P, IsIso (n • 𝟙 V)) : CharZero (NullSerreQuotient (Formulas Γ)) := fun n z X => by
  obtain ⟨A, rfl⟩ := NullSerreQuotient.obj_surjective X
  obtain ⟨B, V, p, i, -, _, _⟩ : ∃ (B : Formulas Γ) (V : P) (p : B ⟶ A) (i : B ⟶ (Formulas.of Γ).obj V), _ ∧ Epi p ∧ Mono i := Formula.exists_subquotient A
  have := h z V
  have : Mono (n • 𝟙 ((Q _).obj B)) := mono_of_mono_fac (f := (Q _).map i) (h := (Q _).map i ≫ (Q _).map ((Formulas.of Γ).map (n • 𝟙 V))) (by simp)
  have := isIso_of_mono_of_len_le (n • 𝟙 ((Q _).obj B)) le_rfl
  exact epi_of_epi_fac (f := (Q _).map p) (h := (n • 𝟙 _) ≫ (Q _).map p) (by simp)

variable {Γ} in
theorem dense_universal {S} (h : FlatOn Γ S) {U Z} (g : (universal Γ).obj U ⟶ Z) (ε : ℝ) (pos : 0 < ε) :
    ∃ (R : P) (r : R ⟶ U), (universal Γ).map r ≫ g = 0 ∧ len ((universal Γ).obj U) ≤ rank ((universal Γ).map r) + rank g + ε := by
  obtain ⟨Z, rfl⟩ := NullSerreQuotient.obj_surjective Z
  obtain ⟨Y, t, s, _, e⟩ := NullSerreQuotient.exists_leftFraction g
  have k {Y} (t : (Formula.of P).obj U ⟶ Y) : ∃ (R : P) (r : R ⟶ U), (Formula.of P).map r ≫ t = 0 ∧
      len ((Formula.lift Γ).obj ((Formula.of P).obj U)) ≤ rank (Γ.map r) + rank ((Formula.lift Γ).map t) + ε := by
    obtain ⟨R, q, -, l⟩ := h.exists_onto (kernel t) pos
    obtain ⟨r, e⟩ := (Formula.of P).map_surjective (q ≫ kernel.ι t)
    rw [len_congr (PreservesKernel.iso _ _), len_kernel] at l
    exact ⟨R, r, by simp [e], by rw [← rank_lift_of Γ r, e, Functor.map_comp, rank_comp_mono]; linarith⟩
  obtain ⟨R, r, z : (Formulas.of Γ).map r ≫ t = 0, l⟩ := k t
  refine ⟨R, r, zero_of_comp_mono ((Q _).map s) (by rw [Category.assoc, e, Functor.comp_map, ← Functor.map_comp, z, Functor.map_zero]), ?_⟩
  rwa [rank_universal, ← rank_comp_mono g ((Q _).map s), e, NullSerreQuotient.rank_map, rank_formulas]

end FormsAsCovers.Sheaf.Fibre
