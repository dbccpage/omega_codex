import Mathlib
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.TensorProduct

noncomputable section

open CategoryTheory Limits Abelian

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.CoreA

section tens

variable {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {R : C ⥤ CommRingCat.{0}}

theorem exists_map (𝒯 : Tens R) (G : C' ⥤ C) {E : C ⥤ AddCommGrpCat.{1}} {F : C' ⥤ AddCommGrpCat.{1}} (w : G ⋙ E ⟶ F)
    (N : C' → Type) [∀ c, CommRing (N c)] (e : ∀ c, F.obj c ≃+ N c) (ρ : ∀ {c c' : C'}, (c ⟶ c') → N c →+* N c')
    (he : ∀ {c c'} (u : c ⟶ c') x, e c' ((F.map u).hom x) = ρ u (e c x)) (π : ∀ c, R.obj (G.obj c) →+* N c)
    (hπ : ∀ {c c'} (u : c ⟶ c') a, π c' ((R.map (G.map u)).hom a) = ρ u (π c a))
    (piece : ∀ c (ε : R.obj (G.obj c)), IsIdempotentElem ε →
      ∃ (c' : C') (u : c ⟶ c'), (R.map (G.map u)).hom ε = 1 ∧ ∀ x, ρ u x = 0 → π c ε * x = 0) :
    ∃ ν : G ⋙ 𝒯.T.obj E ⟶ F, ∀ c a (m : E.obj (G.obj c)),
      (ν.app c).hom (𝒯.tm E (G.obj c) a m) = (e c).symm (π c a * e c ((w.app c).hom m)) := by
  have nat : ∀ {c c'} (u : c ⟶ c') (m : E.obj (G.obj c)),
      e c' ((w.app c').hom ((E.map (G.map u)).hom m)) = ρ u (e c ((w.app c).hom m)) := fun u m =>
    (congrArg (fun φ => e _ (AddCommGrpCat.Hom.hom φ m)) (w.naturality u)).trans (he u _)
  have key : ∀ c, ∃ l : (𝒯.T.obj E).obj (G.obj c) →+ N c, ∀ a m,
      l (𝒯.tm E (G.obj c) a m) = π c a * e c ((w.app c).hom m) := fun c =>
    𝒯.lift E (G.obj c) (N c) (π c) ((e c).toAddMonoidHom.comp (w.app c).hom) fun ε m h => by
      obtain ⟨c', u, h1, h2⟩ := piece c ε h.1
      refine h2 _ ((nat u m).symm.trans ?_)
      rw [h.2 _ _ h1]
      exact (congrArg (e c') (map_zero (w.app c').hom)).trans (map_zero _)
  choose l hl using key
  refine ⟨{ app c := AddCommGrpCat.ofHom ((e c).symm.toAddMonoidHom.comp (l c))
            naturality c c' u := AddCommGrpCat.hom_ext (𝒯.hom_ext fun a m => (e c').injective ?_) },
    fun c a m => congrArg (e c).symm (hl c a m)⟩
  change e c' ((e c').symm (l c' (((𝒯.T.obj E).map (G.map u)).hom _))) = e c' ((F.map u).hom ((e c).symm (l c _)))
  rw [he, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, 𝒯.map_c, hl, hl, map_mul, hπ, nat]

theorem exists_map' (𝒯 : Tens R) {E F : C ⥤ AddCommGrpCat.{1}} (w : E ⟶ F)
    (N : C → Type) [∀ c, CommRing (N c)] (e : ∀ c, F.obj c ≃+ N c) (ρ : ∀ {c c' : C}, (c ⟶ c') → N c →+* N c')
    (he : ∀ {c c'} (u : c ⟶ c') x, e c' ((F.map u).hom x) = ρ u (e c x)) (π : ∀ c, R.obj c →+* N c)
    (hπ : ∀ {c c'} (u : c ⟶ c') a, π c' ((R.map u).hom a) = ρ u (π c a))
    (piece : ∀ c (ε : R.obj c), IsIdempotentElem ε →
      ∃ (c' : C) (u : c ⟶ c'), (R.map u).hom ε = 1 ∧ ∀ x, ρ u x = 0 → π c ε * x = 0) :
    ∃ μ : 𝒯.T.obj E ⟶ F, ∀ c a (m : E.obj c),
      (μ.app c).hom (𝒯.tm E c a m) = (e c).symm (π c a * e c ((w.app c).hom m)) :=
  exists_map 𝒯 (𝟭 C) (E := E) w N e ρ he π hπ piece

theorem map_eq_one {c c' : C} {u : c ⟶ c'} {ε : R.obj c} (hu : IsPiece R u ε) : (R.map u).hom ε = 1 := by
  have : 1 - ε ∈ RingHom.ker (R.map u).hom := hu.ker ▸ Ideal.mem_span_singleton_self _
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this
  exact this.symm

theorem exists_section (𝒯 : Tens R) {D : Type*} [Category* D] (Φ : D ⥤ C ⥤ AddCommGrpCat.{1}) (b : ∀ c, R.obj c)
    (nat : ∀ {c c'} (u : c ⟶ c'), (R.map u).hom (b c) = b c') :
    ∃ t : Φ ⟶ Φ ⋙ 𝒯.T, ∀ B c m, ((t.app B).app c).hom m = 𝒯.tm (Φ.obj B) c (b c) m := by
  obtain ⟨η, hη⟩ := 𝒯.exists_unit
  obtain ⟨s, hs⟩ := 𝒯.exists_mul b nat
  refine ⟨Functor.whiskerLeft Φ (η ≫ s), fun B c m => ?_⟩
  change ((s.app (Φ.obj B)).app c).hom (((η.app (Φ.obj B)).app c).hom m) = _
  rw [hη, hs, mul_one]

end tens

universe w v u

variable {D : Type u} [Category.{v} D] [Abelian D] [HasExt.{w} D]

theorem glue {Z P Q Q' N N' L : D} {i j m : ℕ} (hij : i + j = m) (a : Z ⟶ P) (x : Ext.{w} P Q i) (y : Ext.{w} Q N j)
    (y' : Ext.{w} Q' N' j) (tQ : Q ⟶ Q') (tN : N ⟶ N') (μ : N' ⟶ L)
    (nat : y.comp (Ext.mk₀ tN) (add_zero j) = (Ext.mk₀ tQ).comp y' (zero_add j)) :
    ((Ext.mk₀ a).comp (x.comp (Ext.mk₀ tQ) (add_zero i)) (zero_add i)).comp (y'.comp (Ext.mk₀ μ) (add_zero j)) hij =
      (Ext.mk₀ a).comp ((x.comp y hij).comp (Ext.mk₀ (tN ≫ μ)) (add_zero m)) (zero_add m) := by
  rw [Ext.comp_assoc _ _ _ (zero_add i) hij (by omega), Ext.comp_assoc_of_second_deg_zero,
    ← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ tQ), ← nat, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_third_deg_zero]

theorem sum_glue {Z P Q Q' N N' L : D} {i j m r : ℕ} (hij : i + j = m) (a : Z ⟶ P) (x : Fin r → Ext.{w} P Q i)
    (y : Ext.{w} Q N j) (y' : Ext.{w} Q' N' j) (tQ : Fin r → (Q ⟶ Q')) (tN : Fin r → (N ⟶ N')) (μ : N' ⟶ L)
    (nat : ∀ l, y.comp (Ext.mk₀ (tN l)) (add_zero j) = (Ext.mk₀ (tQ l)).comp y' (zero_add j))
    (h : ∑ l, (Ext.mk₀ a).comp ((x l).comp (Ext.mk₀ (tQ l)) (add_zero i)) (zero_add i) = 0) :
    ∑ l, (Ext.mk₀ a).comp (((x l).comp y hij).comp (Ext.mk₀ (tN l ≫ μ)) (add_zero m)) (zero_add m) = 0 := by
  have := congrArg ((y'.comp (Ext.mk₀ μ) (add_zero j)).postcomp Z hij) h
  rw [map_sum, map_zero] at this
  exact (Finset.sum_congr rfl fun l _ => (glue hij a (x l) y y' (tQ l) (tN l) μ (nat l)).symm).trans this

universe w' v' u' w'' v'' u''

variable {A : Type u'} [Category.{v'} A] [Abelian A] [HasExt.{w'} A] {D' : Type u''} [Category.{v''} D'] [Abelian D'] [HasExt.{w''} D']

theorem map_eq (G : D ⥤ D') (Φ : A ⥤ D') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] [Φ.Additive]
    [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] {Z P Q E : D} {O P' Q' N : A} {L : D'} {i : ℕ}
    (x : Ext.{w} P Q i) (x' : Ext.{w'} P' Q' i) (tP : G.obj P ⟶ Φ.obj P') (tQ : G.obj Q ⟶ Φ.obj Q') (a : Z ⟶ P) (t : Q ⟶ E)
    (ν : G.obj E ⟶ L) (a' : G.obj Z ⟶ Φ.obj O) (o : O ⟶ P') (κ : Q' ⟶ N) (w₁ : Φ.obj N ⟶ L)
    (nat : Ext.comp (x.mapExactFunctor G : Ext.{w''} _ _ i) (Ext.mk₀ tQ) (add_zero i) =
      (Ext.mk₀ tP).comp (x'.mapExactFunctor Φ) (zero_add i))
    (hA : G.map a ≫ tP = a' ≫ Φ.map o) (hB : tQ ≫ Φ.map κ ≫ w₁ = G.map t ≫ ν) :
    (Ext.mk₀ a').comp (Ext.comp (((Ext.mk₀ o).comp (x'.comp (Ext.mk₀ κ) (add_zero i)) (zero_add i)).mapExactFunctor Φ :
      Ext.{w''} _ _ i) (Ext.mk₀ w₁) (add_zero i)) (zero_add i) =
    (((Ext.mk₀ a).comp (x.comp (Ext.mk₀ t) (add_zero i)) (zero_add i)).mapExactFunctor G).comp (Ext.mk₀ ν) (add_zero i) := by
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀_assoc, ← hA, ← hB]
  rw [← Ext.mk₀_comp_mk₀ tQ, ← Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ tQ), nat, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀_assoc]

theorem sum_map {Φ Ψ : A ⥤ D} [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] [Ψ.Additive]
    [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ] {Z L : D} {O B N : A} {i j m r : ℕ} (hij : i + j = m)
    (a : Z ⟶ Φ.obj O) (x : Fin r → Ext.{w'} O B i) (y : Ext.{w'} B N j) (t : Fin r → (Φ ⟶ Ψ)) (μ : Ψ.obj N ⟶ L)
    (nat : ∀ l, Ext.comp (y.mapExactFunctor Φ : Ext.{w} _ _ j) (Ext.mk₀ ((t l).app N)) (add_zero j) =
      (Ext.mk₀ ((t l).app B)).comp (y.mapExactFunctor Ψ) (zero_add j))
    (h : ∑ l, (Ext.mk₀ a).comp (Ext.comp ((x l).mapExactFunctor Φ : Ext.{w} _ _ i) (Ext.mk₀ ((t l).app B)) (add_zero i))
      (zero_add i) = 0) :
    ∑ l, (Ext.mk₀ a).comp (Ext.comp (((x l).comp y hij).mapExactFunctor Φ : Ext.{w} _ _ m) (Ext.mk₀ ((t l).app N ≫ μ))
      (add_zero m)) (zero_add m) = 0 := by
  simp only [Ext.mapExactFunctor_comp]
  exact sum_glue hij a _ _ _ _ _ μ nat h

theorem comp_right {Z P Q E E' : D} {i : ℕ} (a : Z ⟶ P) (x : Ext.{w} P Q i) (t : Q ⟶ E) (g : E ⟶ E') :
    ((Ext.mk₀ a).comp (x.comp (Ext.mk₀ t) (add_zero i)) (zero_add i)).comp (Ext.mk₀ g) (add_zero i) =
      (Ext.mk₀ a).comp (x.comp (Ext.mk₀ (t ≫ g)) (add_zero i)) (zero_add i) := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.CoreA
