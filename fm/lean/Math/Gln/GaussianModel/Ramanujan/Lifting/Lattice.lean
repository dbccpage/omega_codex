import Gln.GaussianModel.Ramanujan.Lifting.FlatFamily
import Gln.GaussianModel.Ramanujan.Sheaf.Abelian

noncomputable section

namespace RamanujanBound.Lift
open CategoryTheory Limits Filter
open scoped PowerSeries

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type} [Field k] {G B σ : Type} [AddCommGroup G] [Ring B] [SetLike σ B] {𝒜 : G → σ} {Δ : Set G} {τ : Set B} {a b c w : ℝ}

section
variable {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D] {M N Q : GrMod 𝒜 C} {f : M ⟶ N} {g : N ⟶ Q} (T : C ⥤ D) [T.Additive]

instance [Linear k⟦X⟧ C] : SMul k⟦X⟧ (M ⟶ N) := ⟨fun c f => { app a := c • f.app a }⟩

@[simp] theorem smul_app [Linear k⟦X⟧ C] (c : k⟦X⟧) (f : M ⟶ N) (a) : (c • f).app a = c • f.app a := rfl

instance [Linear k⟦X⟧ C] : Linear k⟦X⟧ (GrMod 𝒜 C) where
  homModule M N := Function.Injective.module _ (AddMonoidHom.mk' (fun f : M ⟶ N => f.app) fun _ _ => rfl) (fun _ _ => GrMod.Hom.ext) fun _ _ => rfl
  smul_comp _ _ _ _ _ _ := GrMod.hom_ext fun _ => Linear.smul_comp ..
  comp_smul _ _ _ _ _ _ := GrMod.hom_ext fun _ => Linear.comp_smul ..

structure ShortOn (Δ : Set G) (f : M ⟶ N) (g : N ⟶ Q) : Prop where
  zero : f ≫ g = 0
  short : ∀ δ ∈ Δ, Short (f.app δ) (g.app δ)

theorem Short.on (h : Short f g) : ShortOn Δ f g := ⟨h.zero, fun δ _ => h.map (GrMod.eval 𝒜 C δ)⟩

theorem ShortOn.map (h : ShortOn Δ f g) [PreservesFiniteLimits T] [PreservesFiniteColimits T] :
    ShortOn Δ ((GrMod.mapCoefficientsFunctor 𝒜 T).map f) ((GrMod.mapCoefficientsFunctor 𝒜 T).map g) :=
  ⟨by rw [← Functor.map_comp, h.zero, Functor.map_zero], fun δ m => (h.short δ m).map T⟩

theorem ShortOn.of_isIso (h : ∀ δ ∈ Δ, IsIso (f.app δ)) (z : IsZero Q) : ShortOn Δ f (0 : N ⟶ Q) := ⟨by simp, fun δ m =>
  have := h δ m
  ⟨inferInstance, ⟨by simp, (ShortComplex.exact_iff_epi _ rfl).2 inferInstance⟩, (GrMod.isZero_iff.1 z δ).epi _⟩⟩

def Nil (τ : Set B) (M : GrMod 𝒜 C) : Prop := ∀ x ∈ τ, ∀ᶠ d : ℕ in atTop, ∀ a b, M.act a b (x ^ d) = 0

theorem Nil.map (h : Nil τ M) : Nil τ (M.map T) := fun x m => (h x m).mono fun _ e => by simp [e]
theorem Nil.zero (h : IsZero M) : Nil τ M := fun _ _ => .of_forall fun _ a _ => (GrMod.isZero_iff.1 h a).eq_of_src ..

theorem Nil.of_mono (h : Nil τ N) (f : M ⟶ N) [Mono f] : Nil τ M :=
  fun x m => (h x m).mono fun _ e a b => by simp [← cancel_mono (f.app b), e]

theorem Nil.of_epi (h : Nil τ M) (f : M ⟶ N) [Epi f] : Nil τ N :=
  fun x m => (h x m).mono fun _ e a b => by rw [← cancel_epi (f.app a), ← f.comm, e]; simp

theorem Nil.of_total {r : N ⟶ M} {s : Q ⟶ N} (t : r ≫ f + g ≫ s = 𝟙 _) (h : Nil τ M) (h' : Nil τ Q) : Nil τ N :=
  fun x m => ((h x m).and (h' x m)).mono fun d e a b => by simpa [e.1, e.2] using congrArg (N.act a b (x ^ d) ≫ ·.app b) t.symm

end

variable (k 𝒜 τ) in
structure Sections where
  Δ : Set G
  box : Set G
  box_le : box ⊆ Δ
  Reg {C : LenCat k} : GrMod 𝒜 C → Prop
  ν {C : LenCat k} : GrMod 𝒜 C → ℝ
  reg_map {C D : LenCat k} {M : GrMod 𝒜 C} {c : ℝ} (F : LenFunctor k C D c) : Reg M → Reg (M.map F.toFunctor)
  reg₀ {C : LenCat k} {M : GrMod 𝒜 C} : IsZero M → Reg M
  reg₁ {C : LenCat k} {M N Q : GrMod 𝒜 C} {f : M ⟶ N} {g : N ⟶ Q} : ShortOn Δ f g → Reg N → Reg Q → Reg M
  reg₂ {C : LenCat k} {M N Q : GrMod 𝒜 C} {f : M ⟶ N} {g : N ⟶ Q} : ShortOn Δ f g → Reg M → Reg Q → Reg N
  exists_functor (C : LenCat k) : ∃ (D : LenCat k) (Φ : ObjectProperty.FullSubcategory (fun M : GrMod 𝒜 C => Reg M ∧ Nil τ M) ⥤ D),
    Φ.Additive ∧ (∀ M, len (Φ.obj M) = ν M.obj) ∧
    (∀ {M N Q : ObjectProperty.FullSubcategory _} (f : M ⟶ N) (g : N ⟶ Q), ShortOn Δ f.hom g.hom → Short (Φ.map f) (Φ.map g)) ∧
    ∀ K : Sequence (ObjectProperty.FullSubcategory _), (∀ j, K.d j ≫ K.d (j + 1) = 0) →
      (∀ δ ∈ box, Resolves K.m (X := fun j => GrMod.obj (K.X j).obj δ) fun j => GrMod.Hom.app (K.d j).hom δ) →
      Resolves K.m (X := fun j => Φ.obj (K.X j)) fun j => Φ.map (K.d j)

namespace Sections
variable (S : Sections k 𝒜 τ)

section
variable {C D : LenCat k} {M N Q : GrMod 𝒜 C} {f : M ⟶ N} {g : N ⟶ Q}

structure Weighs (M : GrMod 𝒜 C) (w : ℝ) : Prop where
  reg : S.Reg M
  nil : Nil τ M
  eq {D : LenCat k} {c : ℝ} (F : LenFunctor k C D c) : S.ν (M.map F.toFunctor) = c * w

variable {S}

theorem ν_add (s : ShortOn S.Δ f g) (a : S.Reg M ∧ Nil τ M) (b : S.Reg N ∧ Nil τ N) (d : S.Reg Q ∧ Nil τ Q) (F : LenFunctor k C D c) :
    S.ν (N.map F.toFunctor) = S.ν (M.map F.toFunctor) + S.ν (Q.map F.toFunctor) := by
  obtain ⟨_, Φ, -, l, h, -⟩ := S.exists_functor D
  simpa only [l] using (@h ⟨_, S.reg_map F a.1, a.2.map _⟩ ⟨_, S.reg_map F b.1, b.2.map _⟩ ⟨_, S.reg_map F d.1, d.2.map _⟩
    (ObjectProperty.homMk _) (ObjectProperty.homMk _) (s.map F.toFunctor)).len

theorem weighs_zero (z : IsZero M) : S.Weighs M 0 :=
  have h : S.Reg M ∧ Nil τ M := ⟨S.reg₀ z, .zero z⟩
  ⟨h.1, h.2, fun F => by linarith [ν_add (.of_isIso (f := 𝟙 M) (fun _ _ => inferInstance) z) h h h F]⟩

theorem weighs_sub (s : ShortOn S.Δ f g) (n : Nil τ M) (h : S.Weighs N b) (h' : S.Weighs Q c) : S.Weighs M (b - c) :=
  have r := S.reg₁ s h.1 h'.1
  ⟨r, n, fun F => by linarith [ν_add s ⟨r, n⟩ ⟨h.1, h.2⟩ ⟨h'.1, h'.2⟩ F, h.eq F, h'.eq F]⟩

theorem weighs_add (s : ShortOn S.Δ f g) (n : Nil τ N) (h : S.Weighs M a) (h' : S.Weighs Q c) : S.Weighs N (a + c) :=
  have r := S.reg₂ s h.1 h'.1
  ⟨r, n, fun F => by linarith [ν_add s ⟨h.1, h.2⟩ ⟨r, n⟩ ⟨h'.1, h'.2⟩ F, h.eq F, h'.eq F]⟩

theorem Weighs.push (h : S.Weighs M w) (f : M ⟶ N) (i : ∀ δ ∈ S.Δ, IsIso (f.app δ)) (n : Nil τ N) : S.Weighs N w :=
  add_zero w ▸ weighs_add (.of_isIso i (isZero_zero _)) n h (weighs_zero (isZero_zero _))

theorem Weighs.pull (h : S.Weighs N w) (f : M ⟶ N) (i : ∀ δ ∈ S.Δ, IsIso (f.app δ)) (n : Nil τ M) : S.Weighs M w :=
  sub_zero w ▸ weighs_sub (.of_isIso i (isZero_zero _)) n h (weighs_zero (isZero_zero _))

theorem Weighs.of_iso (h : S.Weighs M w) (e : M ≅ N) : S.Weighs N w := h.push e.hom (fun _ _ => inferInstance) (h.nil.of_epi e.hom)

theorem Weighs.map (h : S.Weighs M w) (F : LenFunctor k C D c) : S.Weighs (M.map F.toFunctor) (c * w) :=
  ⟨S.reg_map F h.1, h.2.map _, fun H => (h.eq (F.comp H rfl)).trans (by ring)⟩

end

variable {C : ℕ → LenCat k} {M N Q : GrMod 𝒜 (Fam C)} {f : M ⟶ N} {g : N ⟶ Q}

def _root_.RamanujanBound.Lift.Torsion (τ : Set B) (M : GrMod 𝒜 (Fam C)) : Prop := ∀ n (U : Tors (C n)), Nil τ (M.map (Fam.ev U))

theorem _root_.RamanujanBound.Lift.Torsion.of_mono (h : Torsion τ N) (f : M ⟶ N) [Mono f] : Torsion τ M :=
  fun n U => have := (GrMod.mapCoefficientsFunctor 𝒜 (Fam.ev U)).map_mono f; (h n U).of_mono ((GrMod.mapCoefficientsFunctor 𝒜 (Fam.ev U)).map f)

theorem _root_.RamanujanBound.Lift.Torsion.of_epi (h : Torsion τ M) (f : M ⟶ N) [Epi f] : Torsion τ N :=
  fun n U => have := (GrMod.mapCoefficientsFunctor 𝒜 (Fam.ev U)).map_epi f; (h n U).of_epi ((GrMod.mapCoefficientsFunctor 𝒜 (Fam.ev U)).map f)

structure IsLattice (M : GrMod 𝒜 (Fam C)) (w : ℝ) : Prop where
  flat : ∀ δ ∈ S.Δ, Fam.Flat (M.obj δ)
  weighs (n) (U : Tors (C n)) : S.Weighs (C := (Tors _).toLen) (M.map (Fam.ev U)) (w * len U)

def lattice : ObjectProperty (GrMod 𝒜 (Fam C)) := fun M => ∃ w, S.IsLattice M w

variable {S}

theorem IsLattice.torsion (h : S.IsLattice M w) : Torsion τ M := fun n U => (h.weighs n U).nil

theorem IsLattice.of_thin (flat : ∀ δ ∈ S.Δ, Fam.Flat (M.obj δ)) (t : Torsion τ M)
    (h : ∀ n (U : Tors (C n)), Thin U → S.Weighs (M.map (Fam.val U)) (w * len U)) : S.IsLattice M w := by
  refine ⟨flat, fun n U => ?_⟩
  induction U using Tors.induction with
  | base U u =>
    refine (one_mul (w * len U) ▸ (h n U u).map (D := (Tors _).toLen) (Tors.triv _)).of_iso ?_
    exact GrMod.isoMk (fun a => Tors.trivIso (u.map ((Fam.level n).obj (M.obj a)))) fun _ _ _ => Tors.trivIso_comm ..
  | @step U V W u v s hU hW =>
    let m {U V : Tors (C n)} (u : U ⟶ V) : M.map (Fam.ev U) ⟶ M.map (Fam.ev V) := (M.map (Fam.level n)).unflip.map u
    rw [s.len, mul_add]
    exact weighs_add (C := (Tors _).toLen) (f := m u) (g := m v)
      ⟨GrMod.hom_ext fun a => ((ShortComplex.mk u v s.zero).map ((Fam.level n).obj (M.obj a))).zero, fun δ h => flat δ h s⟩ (t n V) hU hW

theorem isLattice₀ (z : IsZero M) : S.IsLattice M 0 :=
  ⟨fun δ _ => Fam.flat_zero (GrMod.isZero_iff.1 z δ), fun _ U =>
    (zero_mul (len U)).symm ▸ weighs_zero (C := (Tors _).toLen) ((GrMod.mapCoefficientsFunctor 𝒜 (Fam.ev U)).map_isZero z)⟩

theorem isLattice₁ (s : ShortOn S.Δ f g) (t : Torsion τ M) (h : S.IsLattice N b) (h' : S.IsLattice Q c) : S.IsLattice M (b - c) :=
  ⟨fun δ m => Fam.flat₁ (s.2 δ m) (h.1 δ m) (h'.1 δ m), fun n U =>
    sub_mul b c _ ▸ weighs_sub (C := (Tors _).toLen) (s.map (Fam.ev U)) (t n U) (h.2 n U) (h'.2 n U)⟩

theorem isLattice₂ (s : ShortOn S.Δ f g) (t : Torsion τ N) (h : S.IsLattice M a) (h' : S.IsLattice Q c) : S.IsLattice N (a + c) :=
  ⟨fun δ m => Fam.flat₂ (s.2 δ m) (h.1 δ m) (h'.1 δ m), fun n U =>
    add_mul a c _ ▸ weighs_add (C := (Tors _).toLen) (s.map (Fam.ev U)) (t n U) (h.2 n U) (h'.2 n U)⟩

theorem IsLattice.push (h : S.IsLattice M w) (f : M ⟶ N) (i : ∀ δ ∈ S.Δ, IsIso (f.app δ)) (t : Torsion τ N) : S.IsLattice N w :=
  add_zero w ▸ isLattice₂ (.of_isIso i (isZero_zero _)) t h (isLattice₀ (isZero_zero _))

theorem IsLattice.of_iso (h : S.IsLattice M w) (e : M ≅ N) : S.IsLattice N w := h.push e.hom (fun _ _ => inferInstance) (h.torsion.of_epi e.hom)

instance : (S.lattice (C := C)).IsClosedUnderIsomorphisms := ⟨fun e h => h.imp fun _ h => h.of_iso e⟩
instance : (S.lattice (C := C)).ContainsZero := ⟨_, isZero_zero _, _, isLattice₀ (isZero_zero _)⟩

theorem IsLattice.biprod (h : S.IsLattice M a) (h' : S.IsLattice N b) : S.IsLattice (M ⊞ N) (a + b) := by
  refine isLattice₂ (short_of (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact).on (fun n U => ?_) h h'
  have := (GrMod.mapCoefficientsFunctor 𝒜 (Fam.ev U)).congr_map (biprod.total (X := M) (Y := N))
  rw [Functor.map_add, Functor.map_comp, Functor.map_comp, CategoryTheory.Functor.map_id] at this
  exact .of_total this (h.torsion n U) (h'.torsion n U)

instance : (S.lattice (C := C)).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    obtain ⟨a, ha⟩ := p.prop_diag_obj ⟨.left⟩
    obtain ⟨b, hb⟩ := p.prop_diag_obj ⟨.right⟩
    exact ⟨_, (ha.biprod hb).of_iso (biprod.isoProd _ _ ≪≫ (p.isLimit.conePointsIsoOfNatIso (limit.isLimit _) (diagramIsoPair _)).symm)⟩

instance : (S.lattice (C := C)).IsClosedUnderFiniteProducts := .mk'

theorem lattice_sum {ι : Type} [Finite ι] {M : ι → GrMod 𝒜 (Fam C)} (h : ∀ i, S.lattice (M i)) : S.lattice (⨁ M) :=
  S.lattice.prop_of_isLimit (biproduct.isLimit M) fun _ => h _

end Sections

end RamanujanBound.Lift
