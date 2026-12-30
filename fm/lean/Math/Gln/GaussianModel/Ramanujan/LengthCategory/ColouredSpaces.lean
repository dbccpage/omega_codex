import Gln.GaussianModel.Ramanujan.LengthCategory.Operators
import Gln.GaussianModel.Ramanujan.LengthCategory.ColourMeasures
import Mathlib.CategoryTheory.Abelian.Transfer

noncomputable section
namespace RamanujanBound.Coloured
open CategoryTheory Limits ZeroObject
variable {Ω : Type} [MeasurableSpace Ω] {𝒞 : Colours Ω} {C D : Type*} [Category C] [Abelian C] [SemiLength C] [Category D] [Abelian D]
  [SemiLength D] {U V W : Coloured 𝒞 C} {R : Type*} [Semiring R] [Linear R C] [Linear R D] {c : ℝ}

theorem density_le (h : ∀ B, rank (U.e B) ≤ c * 𝒞.mass B) : U.density ≤ c :=
  csInf_le ⟨0, fun c h => by simpa using (rank_nonneg _).trans (h ⊤)⟩ h

theorem rank_le (U : Coloured 𝒞 C) (B : 𝒞) : rank (U.e B) ≤ U.density * 𝒞.mass B := by
  rcases (𝒞.mass_nonneg B).eq_or_lt with h | h
  · obtain ⟨c, l⟩ := U.bounded; simpa [← h] using l B
  · exact (div_le_iff₀ h).1 (le_csInf U.bounded fun c l => (div_le_iff₀ h).2 (l B))

theorem density_le_iff : U.density ≤ c ↔ ∀ B, rank (U.e B) ≤ c * 𝒞.mass B :=
  ⟨fun h B => (U.rank_le B).trans (mul_le_mul_of_nonneg_right h (𝒞.mass_nonneg B)), density_le⟩

theorem len_le_density (U : Coloured 𝒞 C) : len U.obj ≤ U.density := by simpa [U.rules.top] using U.rank_le ⊤
@[simp] theorem density_nonneg (U : Coloured 𝒞 C) : 0 ≤ U.density := (len_nonneg _).trans U.len_le_density

abbrev ofMono (V : Coloured 𝒞 C) {X : C} (e : 𝒞 → (X ⟶ X)) (f : X ⟶ V.obj) [Mono f] (w : ∀ B, e B ≫ f = f ≫ V.e B) : Coloured 𝒞 C :=
  ⟨X, e, V.rules.of_mono f w, V.density, fun B => le_trans (by rw [← rank_comp_mono _ f, w]; exact rank_comp_le_right ..) (V.rank_le B)⟩

abbrev ofEpi (V : Coloured 𝒞 C) {X : C} (e : 𝒞 → (X ⟶ X)) (f : V.obj ⟶ X) [Epi f] (w : ∀ B, V.e B ≫ f = f ≫ e B) : Coloured 𝒞 C :=
  ⟨X, e, V.rules.of_epi f w, V.density, fun B => le_trans (by rw [← rank_epi_comp f, ← w]; exact rank_comp_le_left ..) (V.rank_le B)⟩

abbrev sum (U V : Coloured 𝒞 C) : Coloured 𝒞 C :=
  ⟨U.obj ⊞ V.obj, fun B => biprod.map (U.e B) (V.e B), U.rules.biprod V.rules, U.density + V.density,
    fun B => by simpa [add_mul] using add_le_add (U.rank_le B) (V.rank_le B)⟩

theorem density_sum_le (U V : Coloured 𝒞 C) : (sum U V).density ≤ U.density + V.density :=
  density_le fun B => by simpa [add_mul] using add_le_add (U.rank_le B) (V.rank_le B)

section
variable {ι : Type*} [Fintype ι] (U : ι → Coloured 𝒞 C) [HasBiproduct fun i => (U i).obj]

theorem rank_pi_le (B : 𝒞) : rank (biproduct.map fun i => (U i).e B) ≤ (∑ i, (U i).density) * 𝒞.mass B := by
  rw [rank_biproduct_map, Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => (U i).rank_le B

abbrev pi : Coloured 𝒞 C := ⟨⨁ fun i => (U i).obj, fun B => biproduct.map fun i => (U i).e B, .biproduct fun i => (U i).rules, _, rank_pi_le U⟩
theorem density_pi_le : (pi U).density ≤ ∑ i, (U i).density := density_le (rank_pi_le U)
end

variable (𝒞 C) in
@[reducible] def forget : Coloured 𝒞 C ⥤ C where
  obj := obj
  map := Hom.f

variable (𝒞 C) in
@[reducible] def toOps : Coloured 𝒞 C ⥤ Ops 𝒞 C where
  obj U := ⟨U.obj, U.e⟩
  map f := ⟨f.f, f.comm⟩

@[simps] def isoMk (i : U.obj ≅ V.obj) (h : ∀ B, U.e B ≫ i.hom = i.hom ≫ V.e B) : U ≅ V where
  hom := ⟨i.hom, h⟩
  inv := ⟨i.inv, fun B => by simp [← cancel_mono i.hom, h]⟩

instance : (forget 𝒞 C).Faithful := ⟨fun h => hom_ext h⟩
instance : (forget 𝒞 C).ReflectsIsomorphisms := ⟨fun f (_ : IsIso f.f) => (isoMk (asIso f.f) f.comm).isIso_hom⟩
instance : Zero (U ⟶ V) := ⟨0, by simp⟩
instance : Add (U ⟶ V) := ⟨fun f g => ⟨f.f + g.f, by simp [Hom.comm]⟩⟩
instance : Neg (U ⟶ V) := ⟨fun f => ⟨-f.f, by simp [Hom.comm]⟩⟩
instance : Sub (U ⟶ V) := ⟨fun f g => ⟨f.f - g.f, by simp [Hom.comm]⟩⟩
instance : SMul R (U ⟶ V) := ⟨fun r f => ⟨r • f.f, by simp [Hom.comm]⟩⟩

@[simp] theorem zero_f : (0 : U ⟶ V).f = 0 := rfl
@[simp] theorem add_f (f g : U ⟶ V) : (f + g).f = f.f + g.f := rfl
@[simp] theorem neg_f (f : U ⟶ V) : (-f).f = -f.f := rfl
@[simp] theorem sub_f (f g : U ⟶ V) : (f - g).f = f.f - g.f := rfl
@[simp] theorem smul_f (r : R) (f : U ⟶ V) : (r • f).f = r • f.f := rfl

instance preadditive : Preadditive (Coloured 𝒞 C) where
  homGroup U V := Function.Injective.addCommGroup (fun f : U ⟶ V => f.f) (fun _ _ => hom_ext) rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance : (forget 𝒞 C).Additive := ⟨rfl⟩
instance : (toOps 𝒞 C).Additive := ⟨rfl⟩

instance instLinear : Linear R (Coloured 𝒞 C) where
  homModule U V := Function.Injective.module R (forget 𝒞 C).mapAddHom (fun _ _ => hom_ext) fun _ _ => rfl

instance : (forget 𝒞 C).Linear R := ⟨fun _ _ => rfl⟩

variable (𝒞 C) in
def prop : ObjectProperty (Ops 𝒞 C) := fun X => ∃ U, (toOps 𝒞 C).obj U = X

instance : (prop 𝒞 C).IsClosedUnderSubobjects := ⟨by rintro X _ f _ ⟨V, rfl⟩; exact ⟨V.ofMono X.e f.f f.comm, rfl⟩⟩
instance : (prop 𝒞 C).IsClosedUnderQuotients := ⟨by rintro _ X f _ ⟨V, rfl⟩; exact ⟨V.ofEpi X.e f.f f.comm, rfl⟩⟩

instance : (prop 𝒞 C).ContainsZero :=
  ⟨⟨0, fun _ => 0⟩, (IsZero.iff_id_eq_zero _).2 (Ops.hom_ext (by simp)), ⟨0, fun _ => 0, by constructor <;> simp, 0, by simp⟩, rfl⟩

instance : (prop 𝒞 C).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    have key (Y Z) (y : prop 𝒞 C Y) (z : prop 𝒞 C Z) : prop 𝒞 C (Y ⊞ Z) := by
      obtain ⟨U, rfl⟩ := y; obtain ⟨V, rfl⟩ := z
      let b : BinaryBicone ((toOps 𝒞 C).obj U) ((toOps 𝒞 C).obj V) := {
        pt := (toOps 𝒞 C).obj (sum U V)
        fst := ⟨biprod.fst, by simp⟩, snd := ⟨biprod.snd, by simp⟩, inl := ⟨biprod.inl, by simp⟩, inr := ⟨biprod.inr, by simp⟩ }
      exact ObjectProperty.prop_of_iso _ (biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal b (Ops.hom_ext biprod.total))) ⟨sum U V, rfl⟩
    exact ObjectProperty.prop_of_iso _ (biprod.isoProd _ _ ≪≫ (p.isLimit.conePointsIsoOfNatIso (limit.isLimit _) (diagramIsoPair _)).symm)
      (key _ _ (p.prop_diag_obj _) (p.prop_diag_obj _))

instance : (prop 𝒞 C).IsClosedUnderFiniteProducts := .mk'

variable (𝒞 C) in
def toProp : Coloured 𝒞 C ⥤ (prop 𝒞 C).FullSubcategory := ObjectProperty.lift _ (toOps 𝒞 C) fun U => ⟨U, rfl⟩

instance : (toProp 𝒞 C).IsEquivalence where
  faithful := ⟨fun h => hom_ext congr($(h).hom.f)⟩
  full := ⟨fun f => ⟨⟨f.hom.f, f.hom.comm⟩, rfl⟩⟩
  essSurj := ⟨by rintro ⟨_, U, rfl⟩; exact ⟨U, ⟨.refl _⟩⟩⟩

instance : Abelian (Coloured 𝒞 C) where
  toPreadditive := preadditive
  __ := haveI : HasFiniteProducts (Coloured 𝒞 C) := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (toProp 𝒞 C)⟩
    abelianOfEquivalence (toProp 𝒞 C)

instance : PreservesFiniteLimits (toOps 𝒞 C) := comp_preservesFiniteLimits (toProp 𝒞 C) (prop 𝒞 C).ι
instance : PreservesFiniteColimits (toOps 𝒞 C) := comp_preservesFiniteColimits (toProp 𝒞 C) (prop 𝒞 C).ι
instance : PreservesFiniteLimits (forget 𝒞 C) := comp_preservesFiniteLimits (toOps 𝒞 C) (Ops.forget 𝒞 C)
instance : PreservesFiniteColimits (forget 𝒞 C) := comp_preservesFiniteColimits (toOps 𝒞 C) (Ops.forget 𝒞 C)
instance (f : U ⟶ V) [Mono f] : Mono f.f := (forget 𝒞 C).map_mono f
instance (f : U ⟶ V) [Epi f] : Epi f.f := (forget 𝒞 C).map_epi f
instance : SemiLength (Coloured 𝒞 C) := .comap (forget 𝒞 C)
instance : Scales (forget 𝒞 C) 1 := ⟨fun _ => (one_mul _).symm⟩

instance {C : Type*} [Category C] [Abelian C] [Length C] : Length (Coloured 𝒞 C) :=
  ⟨fun {U} h => (IsZero.iff_id_eq_zero _).2 (hom_ext ((isZero_of_len (X := U.obj) h).eq_of_src ..))⟩

theorem len_eq (U : Coloured 𝒞 C) : len U = len U.obj := rfl
theorem rank_eq (f : U ⟶ V) : rank f = rank f.f := (rank_map_eq_len (forget 𝒞 C) f).symm
theorem exact_iff (S : ShortComplex (Coloured 𝒞 C)) : S.Exact ↔ (S.map (forget 𝒞 C)).Exact := (S.exact_map_iff_of_faithful _).symm

theorem density_le_of_mono (f : U ⟶ V) [Mono f.f] : U.density ≤ V.density :=
  density_le fun B => le_trans (by rw [← rank_comp_mono _ f.f, f.comm]; exact rank_comp_le_right ..) (V.rank_le B)

theorem density_le_of_epi (f : U ⟶ V) [Epi f.f] : V.density ≤ U.density :=
  density_le fun B => le_trans (by rw [← rank_epi_comp f.f, ← f.comm]; exact rank_comp_le_left ..) (U.rank_le B)

theorem isAdditive_rank (B : 𝒞) : IsAdditive fun U : Coloured 𝒞 C => rank (U.e B) := fun S s => by
  have := s.mono_f; have := s.epi_g
  have l (B) : rank (S.X₁.e B) + rank (S.X₃.e B) ≤ rank (S.X₂.e B) := by
    have z : S.f.f ≫ S.g.f = 0 := congr($(S.zero).f)
    have h := rank_frobenius S.f.f (S.X₂.e B) S.g.f
    rw [← S.f.comm, S.g.comm, reassoc_of% z] at h
    simpa using h
  have c (U : Coloured 𝒞 C) : rank (U.e Bᶜ) = len U - rank (U.e B) := U.rules.rank_compl B
  linarith [l B, l Bᶜ, c S.X₁, c S.X₂, c S.X₃, len_add S s]

theorem density_le_add {S : ShortComplex (Coloured 𝒞 C)} (s : S.Exact) : S.X₂.density ≤ S.X₁.density + S.X₃.density :=
  density_le fun B => by
    linarith [(isAdditive_rank B).homology S, (isAdditive_rank B).of_isZero (S.exact_iff_isZero_homology.1 s),
      density_le_iff.1 (density_le_of_epi (factorThruImage S.f)) B, density_le_iff.1 (density_le_of_mono (image.ι S.g)) B]

section
variable (𝒞) (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [Scales F c]

@[reducible] def map : Coloured 𝒞 C ⥤ Coloured 𝒞 D where
  obj U := ⟨F.obj U.obj, fun B => F.map (U.e B), U.rules.map F, |c| * U.density, fun B => by
    rw [rank_map F, mul_assoc]; exact mul_le_mul (le_abs_self c) (U.rank_le B) (rank_nonneg _) (abs_nonneg c)⟩
  map f := ⟨F.map f.f, fun B => by simp only [← F.map_comp, Hom.comm]⟩

instance : (map 𝒞 F).Additive := ⟨hom_ext F.map_add⟩
instance [F.Linear R] : (map 𝒞 F).Linear R := ⟨fun _ _ => hom_ext (F.map_smul ..)⟩
instance : Scales (map 𝒞 F) c := ⟨fun U => len_obj F U.obj⟩

instance : PreservesFiniteLimits (map 𝒞 F) :=
  have : PreservesFiniteLimits (map 𝒞 F ⋙ forget 𝒞 D) := comp_preservesFiniteLimits (forget 𝒞 C) F
  preservesFiniteLimits_of_reflects_of_preserves _ (forget 𝒞 D)

instance : PreservesFiniteColimits (map 𝒞 F) :=
  have : PreservesFiniteColimits (map 𝒞 F ⋙ forget 𝒞 D) := comp_preservesFiniteColimits (forget 𝒞 C) F
  preservesFiniteColimits_of_reflects_of_preserves _ (forget 𝒞 D)

variable {𝒞} in
theorem density_map_le (hc : 0 ≤ c) (U : Coloured 𝒞 C) : ((map 𝒞 F).obj U).density ≤ c * U.density :=
  density_le fun B => (rank_map F _).trans_le (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (U.rank_le B) hc)

abbrev _root_.RamanujanBound.LenFunctor.coloured (F : LenFunctor R C D c) : LenFunctor R (Coloured 𝒞 C) (Coloured 𝒞 D) c where
  toFunctor := map 𝒞 F.toFunctor

variable {𝒞} in
abbrev forgetful : LenFunctor R (Coloured 𝒞 C) C 1 where toFunctor := forget 𝒞 C
end

variable {Γ : Type*} [Group Γ] [MulAction Γ Ω] [𝒞.Invariant Γ] {γ δ : Γ} {f f' : U.obj ⟶ V.obj} {g : V.obj ⟶ W.obj}

variable (𝒞 C γ) in
@[reducible] def rename : Coloured 𝒞 C ⥤ Coloured 𝒞 C where
  obj U := ⟨U.obj, fun B => U.e (γ • B), U.rules.comp (𝒞.orderIso γ), U.density, fun B => by simpa using U.rank_le (γ • B)⟩
  map f := ⟨f.f, fun _ => f.comm _⟩

instance : (rename 𝒞 C γ).Additive := ⟨rfl⟩
instance : (rename 𝒞 C γ).Linear R := ⟨fun _ _ => rfl⟩
instance : Scales (rename 𝒞 C γ) 1 := ⟨fun _ => (one_mul _).symm⟩

instance : (rename 𝒞 C γ).IsEquivalence :=
  .mk' (rename 𝒞 C γ⁻¹) (NatIso.ofComponents fun _ => isoMk (.refl _) (by simp)) (NatIso.ofComponents fun _ => isoMk (.refl _) (by simp))

@[simp] theorem density_rename (U : Coloured 𝒞 C) : ((rename 𝒞 C γ).obj U).density = U.density :=
  le_antisymm (density_le fun B => by simpa using U.rank_le (γ • B))
    (density_le fun B => by simpa using ((rename 𝒞 C γ).obj U).rank_le (γ⁻¹ • B))

theorem Hom.isMap (f : U ⟶ V) : IsMap (1 : Γ) U V f.f := fun B => by simpa using f.comm B

namespace IsMap
abbrev hom (h : IsMap γ U V f) : U ⟶ (rename 𝒞 C γ).obj V := ⟨f, h⟩
theorem zero : IsMap γ U V 0 := by simp [IsMap]
theorem add (h : IsMap γ U V f) (h' : IsMap γ U V f') : IsMap γ U V (f + f') := fun B => by simp [h B, h' B]
theorem sub (h : IsMap γ U V f) (h' : IsMap γ U V f') : IsMap γ U V (f - f') := fun B => by simp [h B, h' B]
theorem smul (h : IsMap γ U V f) (r : R) : IsMap γ U V (r • f) := fun B => by simp [h B]
theorem comp (h : IsMap γ U V f) (k : IsMap δ V W g) : IsMap (δ * γ) U W (f ≫ g) := fun B => by simp [reassoc_of% h B, k _, mul_smul]
protected theorem inv [IsIso f] (h : IsMap γ U V f) : IsMap γ⁻¹ V U (inv f) := fun B => by simp [← cancel_mono f, h _]

protected theorem map (h : IsMap γ U V f) (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [Scales F c] :
    IsMap γ ((map 𝒞 F).obj U) ((map 𝒞 F).obj V) (F.map f) := fun B => by simp only [← F.map_comp, h B]

theorem block (h : IsMap γ U V f) {A B : 𝒞} (d : Disjoint (γ • A) B) : U.e A ≫ f ≫ V.e B = 0 := by
  rw [reassoc_of% h A, V.rules.disjoint d, comp_zero]
end IsMap

end RamanujanBound.Coloured
