import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalModel.Main
import Gln.GaussianModel.FormsAsCovers.GenericFibre.Descent.SuperadditiveLowerBound

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Language.Model
open CategoryTheory.Limits hiding span
open CategoryTheory RamanujanBound RamanujanBound.OfObject GaussianFoundations FormsAsCovers.Tuples FormsAsCovers.GenericFibreTheory ZeroObject
open FormsAsCovers.Shear.Good (Short)

variable {C : Type} [SmallCategory C] [Abelian C] [Length C] {𝓜 : Type*} [Category 𝓜] [Abelian 𝓜] [Length 𝓜] {M P Q T : 𝓜}

theorem span_le_iff {A B O : C} {f : A ⟶ O} {g : B ⟶ O} : span f ≤ span g ↔ f ≫ cokernel.π g = 0 := by
  rw [← range_le_iff]
  exact ⟨fun h y => (mem_span (x := fun _ => _)).1 (h (mem_span.2 ⟨y, rfl⟩)), fun h x m => (mem_span.1 m).elim fun y e => mem_span.2 (e ▸ h y)⟩

theorem span_comp_le {A B O : C} (f : A ⟶ B) (g : B ⟶ O) : span (f ≫ g) ≤ span g := span_le_iff.2 (by simp)

theorem span_epi_comp {A B O : C} (f : A ⟶ B) [Epi f] (g : B ⟶ O) : span (f ≫ g) = span g :=
  (span_comp_le ..).antisymm (span_le_iff.2 (zero_of_epi_comp f (by rw [← Category.assoc, cokernel.condition])))

abbrev part (f : P ⟶ M) (g : Q ⟶ M) : 𝓜 := image (g ≫ cokernel.π f)

theorem short_part (f : P ⟶ M) (k : Q ⟶ T) (h : T ⟶ M) [Mono k] [Mono h] (z : f ≫ cokernel.π (k ≫ h) = 0) [Mono f] :
    Short (part f (k ≫ h)) (part f h) (part (k ≫ h) h) := by
  have key {P Q : 𝓜} (f : P ⟶ M) (g : Q ⟶ M) [Mono f] [Mono g] (u : P ⟶ Q) (e : u ≫ g = f) : len (part f g) = len Q - len P := by
    have a := rank_sylvester g (cokernel.π f)
    have b := rank_frobenius u g (cokernel.π f)
    simp only [reassoc_of% e, e, cokernel.condition, rank_zero, rank_of_mono, rank_of_epi, len_cokernel] at a b
    rw [len_image]; linarith
  have e := Abelian.monoLift_comp _ f z
  let a : part f (k ≫ h) ⟶ part f h := image.lift ⟨_, image.ι _, k ≫ factorThruImage (h ≫ cokernel.π f), by simp⟩
  have ha : a ≫ image.ι _ = image.ι _ := image.lift_fac _
  let sq : Arrow.mk (h ≫ cokernel.π f) ⟶ Arrow.mk (h ≫ cokernel.π (k ≫ h)) := Arrow.homMk (𝟙 _) (cokernel.desc f _ z) (by simp)
  have : Mono a := mono_of_mono_fac ha
  have : Epi (image.map sq) := epi_of_epi_fac ((image.factor_map sq).trans (Category.id_comp _))
  have w : a ≫ image.map sq = 0 := zero_of_comp_mono (image.ι _) <| by
    rw [Category.assoc, image.map_ι]
    exact ((reassoc_of% ha) _).trans (image_ι_comp_eq_zero (by rw [Category.assoc]; exact (_ ≫= cokernel.π_desc ..).trans (cokernel.condition _)))
  refine ⟨a, image.map sq, w, ⟨exact_of_len_le ?_⟩⟩
  change len (part f h) ≤ RamanujanBound.rank a + RamanujanBound.rank (image.map sq)
  rw [rank_of_mono, rank_of_epi]
  change _ ≤ _ + len (part (k ≫ h) h)
  rw [key f h (_ ≫ k) ((Category.assoc ..).trans e), key f _ _ e, key _ h k rfl]; linarith

variable (F : 𝓜 ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [Scales F 1] {A B X Y : (lin (F.obj M)).Sub Unit}

def IsSub (X : (lin (F.obj M)).Sub Unit) : Prop := ∃ (P : 𝓜) (f : P ⟶ M), span (F.map f) = X

theorem exists_pick (X : (lin (F.obj M)).Sub Unit) : ∃ P : Subobject M, IsSub F X → span (F.map P.arrow) = X := by
  by_cases h : IsSub F X
  · obtain ⟨P, f, rfl⟩ := h
    exact ⟨imageSubobject f, fun _ => by rw [← span_epi_comp (F.map (factorThruImageSubobject f)), ← F.map_comp, imageSubobject_arrow_comp]⟩
  · exact ⟨⊥, h.elim⟩

def pick (X : (lin (F.obj M)).Sub Unit) : Subobject M := (exists_pick F X).choose

abbrev layer (A B : (lin (F.obj M)).Sub Unit) : 𝓜 := part (pick F A).arrow (pick F B).arrow

theorem comp_π_iff {Z : C} (h : Z ⟶ F.obj M) (g : Q ⟶ M) : h ≫ F.map (cokernel.π g) = 0 ↔ span h ≤ span (F.map g) := by
  rw [span_le_iff, ← PreservesCokernel.π_iso_hom F g, ← Category.assoc]
  exact ⟨fun h => by rw [h, zero_comp], zero_of_comp_mono _⟩

theorem span_map_le {f : P ⟶ M} {g : Q ⟶ M} : span (F.map f) ≤ span (F.map g) ↔ f ≫ cokernel.π g = 0 := by
  rw [← comp_π_iff, ← F.map_comp, ← RamanujanBound.rank_eq_zero_iff, rank_map, one_mul, RamanujanBound.rank_eq_zero_iff]

variable {F}

theorem IsSub.span_pick (h : IsSub F X) : span (F.map (pick F X).arrow) = X := (exists_pick F X).choose_spec h

theorem IsSub.bot : IsSub F (M := M) ⊥ := ⟨M, 0, by rw [F.map_zero]; exact (chart _).sub_zero⟩

theorem span_map_desc (f : P ⟶ M) (g : Q ⟶ M) : span (F.map (biprod.desc f g)) = span (F.map f) ⊔ span (F.map g) := by
  simpa [chart] using ((chart _).comap F (.refl _)).sub_desc f g

theorem IsSub.sup : IsSub F X → IsSub F Y → IsSub F (X ⊔ Y) := fun ⟨_, f, a⟩ ⟨_, g, b⟩ => ⟨_, biprod.desc f g, a ▸ b ▸ span_map_desc f g⟩

theorem IsSub.comp_π (a : IsSub F A) (b : IsSub F B) (l : A ≤ B) : (pick F A).arrow ≫ cokernel.π (pick F B).arrow = 0 :=
  (span_map_le F).1 (by rwa [a.span_pick, b.span_pick])

theorem short_layer (a : IsSub F A) (b : IsSub F B) (c : IsSub F X) (l : A ≤ B) (k : B ≤ X) : Short (layer F A B) (layer F A X) (layer F B X) := by
  have e := Abelian.monoLift_comp _ _ (b.comp_π c k)
  have := mono_of_mono_fac e
  have := short_part (pick F A).arrow (Abelian.monoLift _ _ (b.comp_π c k)) (pick F X).arrow (by rw [e]; exact a.comp_π b l)
  rwa [e] at this

theorem nonempty_iso (f : P ⟶ M) [Mono f] : Nonempty (P ≅ layer F ⊥ (span (F.map f))) := by
  have e := IsSub.span_pick (F := F) ⟨_, f, rfl⟩
  have z : (pick F (M := M) ⊥).arrow = 0 := by
    have := (span_map_le F (f := (pick F (M := M) ⊥).arrow) (g := (0 : M ⟶ M))).1 (IsSub.bot.span_pick.trans_le bot_le)
    exact zero_of_comp_mono _ this
  have : IsIso (cokernel.π (pick F (M := M) ⊥).arrow) := by rw [z]; infer_instance
  exact ⟨⟨Abelian.monoLift _ _ ((span_map_le F).1 e.ge), Abelian.monoLift _ _ ((span_map_le F).1 e.le), by simp [← cancel_mono f],
    by ext; simp⟩ ≪≫ (imageMonoIsoSource _).symm⟩

variable [p : Fact (0 < len (F.obj M))]

theorem rank_comp_π {Z : C} (h : Z ⟶ F.obj M) (g : Q ⟶ M) : RamanujanBound.rank (h ≫ F.map (cokernel.π g)) = exc (span h) (span (F.map g)) * len (F.obj M) := by
  rw [excess_span_eq_rank_div_len, div_mul_cancel₀ _ p.out.ne', ← PreservesCokernel.π_iso_hom F g, ← Category.assoc, rank_comp_mono _ (Iso.hom _)]

theorem len_layer (a : IsSub F A) (b : IsSub F B) : len (layer F A B) = exc B A * len (F.obj M) := by
  rw [len_image, ← one_mul (RamanujanBound.rank _), ← rank_map F, F.map_comp, rank_comp_π, a.span_pick, b.span_pick]

theorem rk_map (f : P ⟶ M) : rk (span (F.map f)) * len (F.obj M) = RamanujanBound.rank f := by rw [rk_span, div_mul_cancel₀ _ p.out.ne', rank_map, one_mul]

variable {t : 𝓜 → ℝ} {L : ℝ} (h : IsWild t L)
include h

omit p in
theorem abs_le_len (X : 𝓜) : |t X| ≤ L * len X := by
  simpa [h.zero (isZero_zero _), isoError_eq] using h.near (0 : X ⟶ 0)

theorem test_sup (x : IsSub F X) (y : IsSub F Y) (d : rk (X ⊔ Y) = rk X + rk Y) : t (layer F ⊥ (X ⊔ Y)) = t (layer F ⊥ X) + t (layer F ⊥ Y) := by
  have e := span_map_desc (F := F) (pick F X).arrow (pick F Y).arrow
  have k {P} (f : P ⟶ M) [Mono f] {X} (e : span (F.map f) = X) : t (layer F ⊥ X) = t P := e ▸ h.congr (nonempty_iso f).some.symm
  have : Mono (biprod.desc (pick F X).arrow (pick F Y).arrow) := (mono_iff_rank _).2 <| by
    rw [len_biprod, ← rank_of_mono (pick F X).arrow, ← rank_of_mono (pick F Y).arrow]
    simp only [← rk_map (F := F), e, x.span_pick, y.span_pick, d, add_mul]
  rw [x.span_pick, y.span_pick] at e
  rw [k _ e, k _ x.span_pick, k _ y.span_pick, h.sum]

omit h in
theorem test_dist (h : ∀ {X Y : 𝓜} (f : X ⟶ Y), |t X - t Y| ≤ L * isoError f) (x : IsSub F X) (y : IsSub F Y) : |t (layer F ⊥ X) - t (layer F ⊥ Y)| ≤ L * len (F.obj M) * dist X Y := by
  have key {A B : (lin (F.obj M)).Sub Unit} (a : IsSub F A) (b : IsSub F B) (l : A ≤ B) :
      |t (layer F ⊥ A) - t (layer F ⊥ B)| ≤ L * len (F.obj M) * (rk B - rk A) := by
    obtain ⟨f, g, w, s⟩ := short_layer .bot a b bot_le l
    have : Mono f := s.mono_f
    refine (h f).trans_eq ?_
    rw [isoError_eq, rank_of_mono, len_layer .bot a, len_layer .bot b]; simp; ring
  have a := key x (x.sup y) le_sup_left
  have b := key y (x.sup y) le_sup_right
  have := rk_sup_add_inf X Y
  rw [abs_sub_comm] at b
  grw [abs_sub_le _ (t (layer F ⊥ (X ⊔ Y))), a, b, dist_eq_excess_add_excess, exc, exc, sup_comm Y]
  linarith

end FormsAsCovers.Language.Model
