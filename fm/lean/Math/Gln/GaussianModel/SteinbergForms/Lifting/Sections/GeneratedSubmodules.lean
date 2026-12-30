import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.LevelSubmodule

noncomputable section

namespace SteinbergForms.Lifting.Levels
open CategoryTheory Limits RamanujanBound Degrees
open BigLength (finite)

variable {J R : Type} [Ring R] [BigLength R] {r : ℕ} {A : Levels J r} {T : Set J} {P : Type*} [Category* P] {U : P ⥤ A.Mod (ModuleCat.{0} R)}
  (f : ∀ N a, finite R (.of R (part T (U.obj N) a))) {M N : P} {α β γ : J} {a : ℕ}

@[reassoc] theorem map_include {M N : A.Mod (ModuleCat.{0} R)} (f g) (u : M ⟶ N) :
    ((generateMap (T := T) f g u).app (γ, a)).hom ≫ include' g γ a = include' f γ a ≫ u.app _ := rfl

instance {M : A.Mod (ModuleCat.{0} R)} (f) : Mono (include' (T := T) (M := M) f γ a) := (ModuleCat.mono_iff_injective _).2 Subtype.val_injective

theorem include_ext {G} {M : A.Mod (ModuleCat.{0} R)} {f} {u v : G ⟶ generate (T := T) (M := M) f}
    (h : ∀ γ a, (u.app (γ, a)).hom ≫ include' f γ a = (v.app (γ, a)).hom ≫ include' f γ a) : u = v :=
  Mod.hom_ext fun a => ObjectProperty.hom_ext _ ((cancel_mono _).1 (h a.1 a.2))

def generator : P ⥤ A.Mod (finite R).FullSubcategory where
  obj N := generate (f N)
  map u := generateMap _ _ (U.map u)
  map_id _ := by rw [U.map_id]; rfl
  map_comp _ _ := by rw [U.map_comp]; rfl

instance generator_additive [Preadditive P] [U.Additive] : (generator f).Additive :=
  ⟨(congrArg (generateMap _ _) U.map_add).trans (include_ext fun _ _ => rfl)⟩

theorem mono_generator (u : M ⟶ N) (h : ∀ a, Function.Injective ((U.map u).app (γ, a))) : Mono (((generator f).map u).app (γ, a)) :=
  (finite R).ι.mono_of_mono_map ((ModuleCat.mono_iff_injective _).2 fun _ _ e => Subtype.ext (h _ (congrArg Subtype.val e)))

theorem epi_generator (u : M ⟶ N) (h : ∀ γ ∈ T, ∀ a, Function.Surjective ((U.map u).app (γ, a))) (a) : Epi (((generator f).map u).app a) := by
  have : part T (U.obj N) a ≤ (part T (U.obj M) a).map ((U.map u).app _).hom := Mod.span_le.2 fun b t s m y => by
    obtain ⟨z, rfl⟩ := h _ t.1 b.2 y
    exact ⟨_, Mod.mem_span t m z, congr($((U.map u).comm m) z)⟩
  exact (finite R).ι.epi_of_epi_map ((ModuleCat.epi_iff_surjective _).2 fun y => have ⟨z, m, e⟩ := this y.2; ⟨⟨z, m⟩, Subtype.ext e⟩)

theorem act_generator {s} (m : s ∈ A.sec α β 0)
    (h : ∀ γ ∈ T, ∀ b, ∀ t ∈ A.hom (γ, r) (α, b), (U.obj N).act (γ, r) (α, b) t ≫ (U.obj N).act _ (β, b) s = 0) :
    ((generator f).obj N).act (α, a) (β, a) s = 0 := by
  have : part T (U.obj N) (α, a) ≤ LinearMap.ker ((U.obj N).act _ (β, r + 1 + a) s).hom := Mod.span_le.2 <| by
    rintro ⟨γ, _⟩ ⟨k, rfl : _ = _⟩ t m y; exact congr($(h γ k _ t m) y)
  exact ObjectProperty.hom_ext _ (zero_of_comp_mono (Y := ((generate (f N)).obj (β, a)).obj) (include' (f N) β a)
    ((act_include (f N) (mem_hom m)).trans (ModuleCat.hom_ext (LinearMap.ext fun y => this y.2))))

theorem exists_dense (Q : (poly r).Mod (finite R).FullSubcategory) (e : A.ray (U.obj N) γ ⟶ Q.map (finite R).ι) (m : γ ∈ T)
    (h : ∀ a, Function.Bijective (e.app a)) : ∃ i : A.ray ((generator f).obj N) γ ⟶ _, poly.Dense (P := Q) i := ⟨_, dense_toRay (f N) e m h⟩

end SteinbergForms.Lifting.Levels
