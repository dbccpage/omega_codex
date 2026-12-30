import Gln.GaussianModel.SteinbergForms.Lifting.Basic.MatrixRanks
import Gln.GaussianModel.SteinbergForms.Lifting.Statements
import Mathlib.RingTheory.Finiteness.Small
import Mathlib.CategoryTheory.PathCategory.Basic

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Finset
open scoped RamanujanBound.Freyd

variable {H : Type*} [Category* H] [Abelian H] [Linear ℚ H]

structure Image {P : Type} [SmallCategory P] (F : P ⥤ H) where
  out : P

namespace Image

variable {P : Type} [SmallCategory P] (F : P ⥤ H)

instance instCategory : Category (Image F) where
  Hom a b := Submodule.span ℚ (.range (F.map (X := a.1) (Y := b.1)))
  id _ := ⟨_, Submodule.subset_span ⟨_, F.map_id _⟩⟩
  comp u v := ⟨u.1 ≫ v.1, Submodule.span_mono (by rintro _ ⟨_, ⟨f, rfl⟩, _, ⟨g, rfl⟩, rfl⟩; exact ⟨_, F.map_comp f g⟩)
    ((Submodule.map₂_span_span ..).le (Submodule.apply_mem_map₂ (Linear.comp (S := ℚ) ..) u.2 v.2))⟩

instance instPreadditive : Preadditive (Image F) :=
  ⟨fun _ _ => Submodule.addCommGroup _, by intros; exact Subtype.ext (Preadditive.add_comp ..), by intros; exact Subtype.ext (Preadditive.comp_add ..)⟩

instance : Linear ℚ (Image F) :=
  ⟨fun _ _ => Submodule.module _, by intros; exact Subtype.ext (Linear.smul_comp ..), by intros; exact Subtype.ext (Linear.comp_smul ..)⟩

instance : LocallySmall.{0} (Image F) := ⟨fun _ _ => Submodule.small_span _⟩

end Image

variable [SemiLength H]

omit [Linear ℚ H] in
theorem exists_same {P : Type} [Category* P] [Preadditive P] [Linear ℚ P] [LocallySmall.{0} P] (U : P ⥤ H) [U.Additive] :
    ∃ (D : LenCat ℚ) (G : P ⥤ D) (_ : G.Additive), SameRanks G U ∧
      ∀ {B J : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} (N : A.Mod P), (N.map G).ranks = (N.map U).ranks := by
  have := Freyd.essentiallySmall_mat (P := P)
  obtain ⟨D, G, _, h⟩ := exists_copy (Freyd.matLift U)
  exact ⟨D, Mat_.embedding P ⋙ G, inferInstance, h.comp _ (matLiftIso U), fun N =>
    .trans (funext fun _ => ((rank_matrix_map G _).trans (h _)).trans (rank_matrix_map (Freyd.matLift U) _).symm)
      (Degrees.Mod.ranks_congr (M := N.map (Mat_.embedding P ⋙ Freyd.matLift U))
        (Degrees.Mod.isoMk (fun _ => (matLiftIso U).app _) fun _ => (matLiftIso U).hom.naturality _))⟩

theorem exists_small {B J : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} (N : A.Mod H) : ∃ (D : LenCat ℚ) (M : A.Mod D), M.ranks = N.ranks := by
  let : Quiver J := ⟨fun _ _ => B⟩
  let F := Paths.lift (V := J) (C := H) ⟨N.obj, fun {a b} => N.act a b⟩
  let U : Image F ⥤ H := { obj a := F.obj a.1, map := Subtype.val }
  have : U.Additive := ⟨rfl⟩
  obtain ⟨D, G, _, -, same⟩ := exists_same U
  exact ⟨D, _, same ⟨fun a => ⟨a⟩, fun a b u =>
    ⟨N.act a b u, Submodule.subset_span ⟨Quiver.Hom.toPath (V := J) u, Paths.lift_toPath ..⟩⟩,
      fun _ => Subtype.ext (N.act_one _), fun a b => Subtype.ext (N.act_add a b), fun a b => Subtype.ext (N.act_mul a b)⟩⟩

theorem nonempty_rounding {J : Type} {r w : ℕ} {K : ℝ} {c : ℕ → ℝ} {A : Levels J r} {C : LenCat ℚ} {N : A.Mod C} (T : (poly r).Mod C ⥤ H) [T.Additive]
    {P M : A.base.Mod H} (p : P ⟶ (A.rays N).map T) (q : P ⟶ M)
    (exact : ∀ {P Q S : (poly r).Mod C} (u : P ⟶ Q) (v : Q ⟶ S), (∀ a, Epi (v.app a) ∧ ∃ z, (ShortComplex.mk (u.app a) (v.app a) z).Exact) →
      Epi (T.map v) ∧ ∃ z, (ShortComplex.mk (T.map u) (T.map v) z).Exact)
    (le : ∀ P, len (T.obj P) ≤ K * ∑ j ∈ range w, len (P.obj j)) (eq : ∀ P, |len (T.obj P) - ∑ j ∈ range w, c j * len (P.obj j)| ≤ K * poly.defect w P)
    (epi : ∀ γ, Epi (q.app γ)) (near : ∀ γ, isoError (p.app γ) + isoError (q.app γ) ≤ K * poly.defect w (A.ray N γ))
    (iso : ∀ {γ}, (∀ a < w, r ≤ a + 1 → Epi (biproduct.desc fun i => N.act (γ, a) (γ, a + 1) (A.x i))) → IsIso (p.app γ))
    (kills : ∀ {α β s}, s ∈ A.sec α β 0 → (∀ a, N.act (α, a) (β, a) s = 0) → P.act α β s = 0)
    (regular : ∀ {γ n} {y : Fin n → A.B}, A.IsNet γ y → M.homology γ y = 0) : Nonempty (A.Rounding w K c N) := by
  let V := (poly r).Mod C ⊕ J ⊕ J
  let X : V → H := Sum.elim T.obj (Sum.elim P.obj M.obj)
  let : Quiver V := ⟨fun
    | .inl P, .inl Q => P ⟶ Q
    | .inr (.inl _), .inr (.inl _) | .inr (.inr _), .inr (.inr _) => A.B
    | .inr (.inl γ), .inl P => PLift (A.ray N γ = P)
    | .inr (.inl α), .inr (.inr β) => PLift (α = β)
    | _, _ => Empty⟩
  let f : ∀ a b : V, (a ⟶ b) → (X a ⟶ X b)
    | .inl _, .inl _ => T.map
    | .inr (.inl α), .inr (.inl β) => P.act α β
    | .inr (.inr α), .inr (.inr β) => M.act α β
    | .inr (.inl γ), .inl _ => fun e => e.down ▸ p.app γ
    | .inr (.inl α), .inr (.inr _) => fun e => e.down ▸ q.app α
    | _, _ => 0
  let F := Paths.lift (V := V) (C := H) ⟨X, fun {a b} => f a b⟩
  let o (a : V) : Image F := ⟨a⟩
  let e a b u : o a ⟶ o b :=
    ⟨f a b u, Submodule.subset_span ⟨Quiver.Hom.toPath u, Paths.lift_toPath ..⟩⟩
  let U : Image F ⥤ H := { obj a := F.obj a.1, map := Subtype.val }
  have : U.Additive := ⟨rfl⟩
  obtain ⟨D, G, _, s, same⟩ := exists_same U
  let T' : (poly r).Mod C ⥤ Image F :=
    ⟨fun P => o (.inl P), e (.inl _) (.inl _), fun _ => Subtype.ext (T.map_id _), fun _ _ => Subtype.ext (T.map_comp ..)⟩
  have : T'.Additive := ⟨Subtype.ext T.map_add⟩
  let P' : A.base.Mod (Image F) := ⟨fun γ => o (.inr (.inl γ)), fun _ _ => e (.inr (.inl _)) (.inr (.inl _)), fun _ => Subtype.ext (P.act_one _),
    fun a b => Subtype.ext (P.act_add a b), fun a b => Subtype.ext (P.act_mul a b)⟩
  let M' : A.base.Mod (Image F) := ⟨fun γ => o (.inr (.inr γ)), fun _ _ => e (.inr (.inr _)) (.inr (.inr _)), fun _ => Subtype.ext (M.act_one _),
    fun a b => Subtype.ext (M.act_add a b), fun a b => Subtype.ext (M.act_mul a b)⟩
  let p' : P' ⟶ (A.rays N).map T' := ⟨fun γ => e (.inr (.inl γ)) (.inl _) ⟨rfl⟩, fun m => Subtype.ext (p.comm m)⟩
  let q' : P' ⟶ M' := ⟨fun γ => e (.inr (.inl γ)) (.inr (.inr γ)) ⟨rfl⟩, fun m => Subtype.ext (q.comm m)⟩
  have err {a b} (u : a ⟶ b) : isoError (G.map u) = isoError (U.map u) := by simp only [isoError_eq, s.len_obj, s u]
  refine ⟨D, T' ⋙ G, fun u v h => ?_, fun P => (s.len_obj _).trans_le (le P), fun P => (s.len_obj (T'.obj P)).symm ▸ eq P, P'.map G, M'.map G,
    (Degrees.Mod.mapFunctor _ G).map p', (Degrees.Mod.mapFunctor _ G).map q',
    fun γ => (epi_iff_rank _).2 ((s _).trans ((rank_of_epi (q.app γ)).trans (s.len_obj (M'.obj γ)).symm)),
    fun γ => congr($(err (p'.app γ)) + $(err (q'.app γ))).trans_le (near γ),
    fun {γ} h => have : IsIso (U.map (p'.app γ)) := iso h; s.isIso (p'.app γ), fun {α β t} m z => ?_, fun h => ?_⟩
  · obtain ⟨_, _, h⟩ := exact u v h
    simp only [Functor.comp_map, Functor.comp_obj, s.len_obj, s (T'.map _)]
    exact ⟨rank_of_epi (T.map v), ((len_of_exact h).trans (congrArg _ (rank_of_epi (T.map v)))).symm⟩
  · have := Degrees.Mod.epi_of_app q epi
    exact rank_eq_zero_iff.1 ((s (M'.act α β t)).trans ((congrArg rank (Degrees.Mod.act_eq_zero_of_epi q m (kills m z))).trans rank_zero))
  · rw [Degrees.Mod.homology_of_ranks (c := 1) ((same M').trans (one_smul ..).symm) ⟨h.mem, h.comm⟩, one_mul]
    exact regular h

end SteinbergForms.Lifting
