import Gln.GaussianModel.Ramanujan.Lifting.Lattice
import Gln.GaussianModel.Ramanujan.Lifting.KanExtension
import Gln.GaussianModel.Ramanujan.Sheaf.Elements
import Mathlib.RingTheory.LaurentSeries

noncomputable section

namespace RamanujanBound.Lift
open CategoryTheory Limits
open scoped PowerSeries LaurentSeries

section
variable {Λ : Type} [CommRing Λ] {T C : Cat Λ} (F : ExactLengthFunctor T C)

instance : F.obj.Additive := F.2.choose_spec.additive
instance : F.obj.Linear Λ := F.2.choose_spec.linear
instance : PreservesFiniteLimits F.obj := F.2.choose_spec.preserves.1
instance : PreservesFiniteColimits F.obj := F.2.choose_spec.preserves.2

end

namespace Sections

variable {k : Type} [Field k] {G B σ : Type} [AddCommGroup G] [Ring B] [SetLike σ B] {𝒜 : G → σ} {τ : Set B} (S : Sections k 𝒜 τ) (C : ℕ → LenCat k)

structure Weighted where
  obj : GrMod 𝒜 (Fam C)
  w : ℝ
  out : S.IsLattice obj w

abbrev Lattice := InducedCategory _ (Weighted.obj (S := S) (C := C))

@[reducible] def value (n : ℕ) (D : Cat k⟦X⟧) : S.Lattice C ⥤ ExactLengthFunctor (Tors (C (n + 1))) D ⥤ Tors (C n) ⥤
    ObjectProperty.FullSubcategory fun M : GrMod 𝒜 D.toLen => S.Reg M ∧ Nil τ M where
  obj E := {
    obj F := ObjectProperty.lift _ ((E.obj.map (Fam.level n)).unflip ⋙ GrMod.mapCoefficientsFunctor 𝒜 F.obj) fun U =>
      have h := (E.out.weighs n U).map F.2.choose_spec.functor
      ⟨h.1, h.2⟩
    map f := ⟨fun U => ObjectProperty.homMk ((E.obj.map (Fam.ev U)).mapNat f.hom), fun _ _ _ =>
      ObjectProperty.hom_ext _ (GrMod.hom_ext fun _ => f.hom.naturality _)⟩
    map_id _ := rfl
    map_comp _ _ := rfl }
  map f := ⟨fun F => ⟨fun U => ObjectProperty.homMk ((GrMod.mapCoefficientsFunctor 𝒜 (Fam.ev U ⋙ F.obj)).map f.hom), fun _ _ u =>
      ObjectProperty.hom_ext _ (GrMod.hom_ext fun a => (Functor.whiskerRight ((Fam.level n).map (f.hom.app a)) F.obj).naturality u)⟩,
    fun _ _ g => NatTrans.ext (funext fun _ => ObjectProperty.hom_ext _ (GrMod.hom_ext fun _ => (g.hom.naturality _).symm))⟩
  map_id E := by ext F U a; exact (Fam.ev U ⋙ F.obj).map_id _
  map_comp f g := by ext F U a; exact (Fam.ev U ⋙ F.obj).map_comp (f.hom.app a) (g.hom.app a)

theorem operates (n : ℕ) : Operates (L := S.Lattice C) Weighted.w {K | (∀ j, K.d j ≫ K.d (j + 1) = 0) ∧
    ∀ δ ∈ S.box, Resolves K.m (X := fun j => (K.X j).obj.obj δ) fun j => (K.d j).hom.app δ} {K | ShortOn S.Δ K.f.hom K.g.hom}
    (Tors (C n)) (Tors (C (n + 1))) := by
  intro D
  obtain ⟨D', Φ, _, hl, hs, hr⟩ := S.exists_functor D.toLen
  let Ψ := Act.lift (k := ℤ) (ϖ := (0 : k⟦X⟧)) Φ (fun X c => by simp [Int.cast_smul_eq_zsmul]) fun _ => ⟨1, by simp⟩
  have j : Joint fun _ : Unit => Act.forget ℤ (0 : k⟦X⟧) D' := fun h => Act.hom_ext (h ())
  have add {M N : ObjectProperty.FullSubcategory _} {f g h : M ⟶ N} (e : ∀ a, GrMod.Hom.app h.hom a = GrMod.Hom.app f.hom a + GrMod.Hom.app g.hom a) :
    Ψ.map h = Ψ.map f + Ψ.map g := (Ψ.congr_map (ObjectProperty.hom_ext _ (GrMod.hom_ext e))).trans Ψ.map_add
  have smul {M N : ObjectProperty.FullSubcategory fun M : GrMod 𝒜 D.toLen => S.Reg M ∧ Nil τ M} {f h : M ⟶ N} {c : k⟦X⟧}
      (e : ∀ a, h.hom.app a = c • f.hom.app a) : Ψ.map h = c • Ψ.map f :=
    (Ψ.congr_map (ObjectProperty.hom_ext _ (GrMod.hom_ext e))).trans (Ψ.map_smul c f)
  refine ⟨.of (Act ℤ (0 : k⟦X⟧) D'), S.value C n D ⋙ (Functor.whiskeringRight ..).obj ((Functor.whiskeringRight ..).obj Ψ), ⟨?_⟩, ⟨?_⟩,
    fun E => ⟨⟨?_⟩, ⟨?_⟩, fun {F c} h => ⟨⟨?_⟩, ⟨?_⟩, fun s => ?_, fun U => ?_⟩, fun s U => ?_⟩, fun K s F U => ?_, fun K s F U => ?_⟩
  · intro _ _ f g; ext F U : 4; exact add fun a => (Fam.ev U ⋙ F.obj).map_add (f := f.hom.app a) (g := g.hom.app a)
  · intro _ _ f c; ext F U : 4; exact smul fun a => (Fam.ev U ⋙ F.obj).map_smul c (f.hom.app a)
  · intros; ext U : 2; exact add fun _ => rfl
  · intros; ext U : 2; exact smul fun _ => rfl
  · exact add fun a => ((Fam.level n).obj (E.obj.obj a) ⋙ F.obj).map_add
  · exact fun f c => smul fun a => ((Fam.level n).obj (E.obj.obj a) ⋙ F.obj).map_smul c f
  · refine Joint.short j fun _ => hs _ _ ⟨GrMod.hom_ext fun a => ?_, fun δ m => (E.out.flat δ m s).map F.obj⟩
    exact (((Fam.level n).obj (E.obj.obj a) ⋙ F.obj).map_comp ..).symm.trans (by rw [s.zero, Functor.map_zero]; rfl)
  · exact ((hl _).trans ((E.out.weighs n U).eq h.functor)).trans (by ring)
  · exact Joint.short j fun _ => hs _ _ ⟨GrMod.hom_ext fun _ => (s _).zero, fun _ _ => s _⟩
  · exact Joint.short j fun _ => hs _ _ ((ShortOn.map (Fam.ev U) s).map F.obj)
  · refine Joint.resolves j fun _ => hr ⟨K.m, fun j => (((S.value C n D).obj (K.X j)).obj F).obj U, fun j => (((S.value C n D).map (K.d j)).app F).app U⟩
      (fun j => ObjectProperty.hom_ext _ ?_) fun δ m => ((s.2 δ m).map (Fam.ev U)).map F.obj
    exact ((ShortComplex.mk _ _ (s.1 j)).map (inducedFunctor _ ⋙ GrMod.mapCoefficientsFunctor 𝒜 (Fam.ev U ⋙ F.obj))).zero

structure Lifted (D : LenCat k⸨X⸩) where
  T : GrMod 𝒜 (Fam C) ⥤ ModuleCat.{0} (FreydMitchellRing D)
  [additive : T.Additive]
  iso {M w} : S.IsLattice M w → ∃ (W : D) (e : (FreydMitchellEmbedding D).obj W ≅ T.obj M), len W = w ∧
    ∀ a : k⟦X⟧, (FreydMitchellEmbedding D).map (algebraMap _ k⸨X⸩ a • 𝟙 W) ≫ e.hom = e.hom ≫ T.map (a • 𝟙 M)
  short {M N Q} {f : M ⟶ N} {g : N ⟶ Q} : ShortOn S.Δ f g → S.lattice M → S.lattice N → S.lattice Q → Short (T.map f) (T.map g)
  resolves (K : Sequence (GrMod 𝒜 (Fam C))) : (∀ j, S.lattice (K.X j)) → (∀ j, K.d j ≫ K.d (j + 1) = 0) →
    (∀ δ ∈ S.box, Resolves K.m (X := fun j => (K.X j).obj δ) fun j => (K.d j).app δ) → Resolves K.m (X := fun j => T.obj (K.X j)) fun j => T.map (K.d j)

attribute [instance] Lifted.additive

theorem exists_lifted {p : ℕ} [Fact p.Prime] [CharP k p] {F : Fld p} (h : C 0 = F.spaces k) : ∃ D : LenCat k⸨X⸩, D.Over F ∧ Nonempty (S.Lifted C D) := by
  obtain ⟨D, Φ, _, hD, smul, hl, hs, hr⟩ := Lift.exists_functor (F := F) (k := k) (ϖ := ϖ k) k⸨X⸩ (T := fun n => Tors (C n)) (h ▸ deep (C 0)) (S.operates C)
  obtain ⟨T, _, ⟨e⟩⟩ := exists_total (inducedFunctor _) (Φ ⋙ FreydMitchellEmbedding D)
  have n {M N : S.Lattice C} (f : M ⟶ N) : e.hom.app M ≫ T.map f.hom = (FreydMitchellEmbedding D).map (Φ.map f) ≫ e.hom.app N := (e.hom.naturality f).symm
  refine ⟨D, hD, ⟨T, fun {M w} h => ⟨Φ.obj ⟨M, w, h⟩, e.app ⟨M, w, h⟩, hl _, fun a => ?_⟩, fun {M N Q f g} s ⟨_, a⟩ ⟨_, b⟩ ⟨_, c⟩ => ?_, fun K l z r => ?_⟩⟩
  · have := n (a • 𝟙 (show S.Lattice C from ⟨M, w, h⟩))
    rw [smul, Φ.map_id] at this; exact this.symm
  · let K : ShortComplex (S.Lattice C) := .mk (X₁ := ⟨_, _, a⟩) (X₂ := ⟨_, _, b⟩) (X₃ := ⟨_, _, c⟩) ⟨f⟩ ⟨g⟩ (InducedCategory.hom_ext s.zero)
    exact ((hs K s).map (FreydMitchellEmbedding D)).of_iso (e.hom.app K.X₁) (e.hom.app K.X₂) (e.hom.app K.X₃) (n K.f) (n K.g)
  · let K' : Sequence (S.Lattice C) := ⟨K.m, fun j => ⟨_, _, (l j).choose_spec⟩, fun j => ⟨K.d j⟩⟩
    obtain ⟨m, x⟩ := (hr K' ⟨fun j => InducedCategory.hom_ext (z j), r⟩).map (FreydMitchellEmbedding D)
    exact ⟨((MorphismProperty.monomorphisms _).arrow_mk_iso_iff (Arrow.isoMk' _ _ (e.app _) (e.app _) (n (K'.d 0)))).1 m, fun j l =>
      (x j l).of_iso (e.hom.app (K'.X _)) (e.hom.app (K'.X _)) (e.hom.app (K'.X _)) (n (K'.d _)) (n (K'.d _))⟩

end Sections

end RamanujanBound.Lift
