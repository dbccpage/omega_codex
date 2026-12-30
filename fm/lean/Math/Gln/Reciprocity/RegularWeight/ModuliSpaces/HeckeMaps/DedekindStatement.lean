import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleHasseInvariant
import Gln.Functoriality.SmallRank.Schemes.ProjectiveSpace.ProjectiveLineGluing
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.GeometricData02
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.ReductionSystems
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
def HeckeMapsOverDedekind : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀),
  Function.Injective s₀ → i.Ok s₀ → i'.Ok s₀ → (∀ a ∈ i'.K, δ⁻¹ * a * δ ∈ i.K) →
  IsUnit (i.m : R) → IsUnit (i'.m : R) → Smooth S.f → Smooth S'.f →
  (∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) →
  ∃ a : S'.X ⟶ S.X, a ≫ S.f = S'.f ∧ IsFinite a ∧ Etale a ∧
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : R →+* Ω) (p p' : InfiniteLevelPoint D (s.comp s₀))
      (u : NaiveModuliObject i' Ω) (u' : NaiveModuliObject i Ω) (x : Sp Ω ⟶ S'.X), Function.Injective s → Rel δ p p' → IsImageAtLevel i' p u → IsImageAtLevel i p' u' →
      x ≫ S'.c = S'.pt s u → x ≫ a ≫ S.c = S.pt s u') ∧
    IsogCl S S' δ a
def GraphClosed : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (X Y XK YK : SmallScheme₄) (f : X ⟶ Sp R)
  (g : Y ⟶ Sp R) (fK : XK ⟶ Sp K) (gK : YK ⟶ Sp K) (jX : XK ⟶ X) (jY : YK ⟶ Y) (aK : XK ⟶ YK),
  IsPullback jX fK f (spm (algebraMap R K)) → IsPullback jY gK g (spm (algebraMap R K)) → IsSeparated gK →
  aK ≫ gK = fK → ∀ (h₁ : jX ≫ f = (aK ≫ jY) ≫ g)
    (h₂ : pullback.lift jX (aK ≫ jY) h₁ ≫ pullback.fst f g ≫ f = fK ≫ spm (algebraMap R K)),
    IsClosedImmersion (pullback.lift _ fK h₂)
def ProperMonoIso : Prop := ∀ (R K : Type) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (X XK Z : SmallScheme₄) (f : X ⟶ Sp R) (fK : XK ⟶ Sp K) (j : XK ⟶ X) (q : Z ⟶ X) (s : XK ⟶ Z),
  IsPullback j fK f (spm (algebraMap R K)) → Flat f → IsProper q → Mono q → s ≫ q = j → IsIso q
def FlatCorrValuativeProper : Prop := ∀ (R : Type) [CommRing R] [IsDedekindDomain R] [CharZero R] (X X' C : SmallScheme₄) (f : X ⟶ Sp R)
  (f' : X' ⟶ Sp R) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (c : C ⟶ X) (c' : C ⟶ X')
  (h : c' ≫ f' = c ≫ f), IsFiniteOverQuasiProjective f' → LocallyOfFiniteType f' → IsFinite (pullback.lift c' c h) → Flat (c ≫ f) →
  (∀ (T L : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field L] [CharZero L] [Algebra T L]
    [IsFractionRing T L] (x : Sp T ⟶ X) (z : Sp L ⟶ C) (s : R →+* T), x ≫ f = spm s → Function.Injective s →
    z ≫ c = spm (algebraMap T L) ≫ x →
    ∃ (T' L' : Type) (_ : CommRing T') (_ : IsDomain T') (_ : IsLocalRing T') (_ : Field L') (_ : Algebra T' L')
      (_ : IsFractionRing T' L') (φ : T →+* T') (_ : IsLocalHom φ) (χ : L →+* L') (x' : Sp T' ⟶ X'),
      χ.comp (algebraMap T L) = (algebraMap T' L').comp φ ∧ spm (algebraMap T' L') ≫ x' = spm χ ≫ z ≫ c') →
  IsProper c
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
def IsModelGenericFibre {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) {K : Type} [Field K] [Algebra R K]
    (SK : Sh i ((algebraMap R K).comp s₀)) (jM : SK.M ⟶ S.M) (j : SK.X ⟶ S.X) : Prop :=
  IsPullback j SK.f S.f (spm (algebraMap R K)) ∧ j ≫ S.c = SK.c ≫ jM ∧
    ∀ (T : Type) [CommRing T] (s : K →+* T) (u : NaiveModuliObject i T), SK.pt s u ≫ jM = S.pt (s.comp (algebraMap R K)) u
def HeckeModelHypotheses {i i' : Lev D} (δ : D.G) {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) (S' : Sh i' s₀) {K : Type}
    [Field K] [Algebra R K] (SK : Sh i ((algebraMap R K).comp s₀)) (S'K : Sh i' ((algebraMap R K).comp s₀))
    (jM : SK.M ⟶ S.M) (j : SK.X ⟶ S.X) (jM' : S'K.M ⟶ S'.M) (j' : S'K.X ⟶ S'.X) (aK : S'K.X ⟶ SK.X) : Prop :=
  Function.Injective s₀ ∧ i.Ok s₀ ∧ i'.Ok s₀ ∧ (∀ a ∈ i'.K, δ⁻¹ * a * δ ∈ i.K) ∧ IsUnit (i.m : R) ∧
    IsUnit (i'.m : R) ∧ IsModelGenericFibre S SK jM j ∧ IsModelGenericFibre S' S'K jM' j' ∧ HeckePointDescription SK S'K δ aK ∧ IsogCl SK S'K δ aK
def HeckeGraphClosureMono : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀) (SK : Sh i ((algebraMap R K).comp s₀))
  (S'K : Sh i' ((algebraMap R K).comp s₀)) (jM : SK.M ⟶ S.M) (j : SK.X ⟶ S.X) (jM' : S'K.M ⟶ S'.M)
  (j' : S'K.X ⟶ S'.X) (aK : S'K.X ⟶ SK.X) (Z : SmallScheme₄) (c : Z ⟶ pullback S'.f S.f) (jZ : S'K.X ⟶ Z),
  HeckeModelHypotheses δ S S' SK S'K jM j jM' j' aK → IsClosedImmersion c → jZ ≫ c ≫ pullback.fst S'.f S.f = j' →
  jZ ≫ c ≫ pullback.snd S'.f S.f = aK ≫ j →
  IsPullback jZ S'K.f (c ≫ pullback.fst S'.f S.f ≫ S'.f) (spm (algebraMap R K)) →
  Flat (c ≫ pullback.fst S'.f S.f ≫ S'.f) →
  Mono (c ≫ pullback.fst S'.f S.f) ∧
  ∀ (T L : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field L] [CharZero L] [Algebra T L]
    [IsFractionRing T L] (x : Sp T ⟶ S'.X) (z : Sp L ⟶ Z) (s : R →+* T), x ≫ S'.f = spm s →
    Function.Injective s → z ≫ c ≫ pullback.fst S'.f S.f = spm (algebraMap T L) ≫ x →
    ∃ (T' L' : Type) (_ : CommRing T') (_ : IsDomain T') (_ : IsLocalRing T') (_ : Field L') (_ : Algebra T' L')
      (_ : IsFractionRing T' L') (φ : T →+* T') (_ : IsLocalHom φ) (χ : L →+* L') (x' : Sp T' ⟶ S.X),
      χ.comp (algebraMap T L) = (algebraMap T' L').comp φ ∧
      spm (algebraMap T' L') ≫ x' = spm χ ≫ z ≫ c ≫ pullback.snd S'.f S.f
def HkExt : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀) (SK : Sh i ((algebraMap R K).comp s₀))
  (S'K : Sh i' ((algebraMap R K).comp s₀)) (jM : SK.M ⟶ S.M) (j : SK.X ⟶ S.X) (jM' : S'K.M ⟶ S'.M)
  (j' : S'K.X ⟶ S'.X) (aK : S'K.X ⟶ SK.X) (a : S'.X ⟶ S.X),
  HeckeModelHypotheses δ S S' SK S'K jM j jM' j' aK → a ≫ S.f = S'.f → j' ≫ a = aK ≫ j →
  IsFinite a ∧ Etale a ∧ HeckePointDescription S S' δ a ∧ IsogCl S S' δ a
namespace WeakIsogenyClause
theorem isog_weak {i i' : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} {S : Sh i s₀} {S' : Sh i' s₀} {δ : D.G}
    {a : S'.X ⟶ S.X} (h : IsogCl S S' δ a) :
    ∀ (T : Type) [CommRing T] (x : Sp T ⟶ S'.X) (s : R →+* T) (u : NaiveModuliObject i' T) (u' : NaiveModuliObject i T)
      (U : S'.X.Opens), IsAffineOpen U → ⊤ ≤ x ⁻¹ᵁ U → x ≫ S'.c = S'.pt s u → x ≫ a ≫ S.c = S.pt s u' →
      ∃ (m : ℕ) (φ : Hom u.X u'.X) (ψ : Hom u'.X u.X), 0 < m ∧ IsOrderLinearHom u.ι u'.ι φ ∧ Hom.comp ψ φ = m • Hom.id _ := by
  obtain ⟨_m, n, -, hn, -, -, H⟩ := h
  intro T _ x s u u' U hU hxU hx hx'
  obtain ⟨φ, ψ, h1, -, h2, -⟩ := H T x s u u' U hU hxU hx hx'
  exact ⟨n, φ, ψ, hn, h1, h2⟩
end WeakIsogenyClause
theorem heckeMaps_of_field_of_dedekind (hF : HeckeMapsOverField) (hD : HeckeMapsOverDedekind) : HeckeR := by
  intro k _ _ D i i' δ R _ _ _ _ s₀ S S' hs₀ hi hi' hK hR hm hm' hsmS hsm hMa
  rcases hR with hR | hR
  · obtain ⟨a, h1, h2, h3, h4, h5⟩ := hD k D i i' δ R s₀ S S' hs₀ hi hi' hK hm hm' hsmS hsm hMa
    exact ⟨a, h1, h2, h3, h4, WeakIsogenyClause.isog_weak h5⟩
  · obtain ⟨a, h1, h2, h3, h4, h5⟩ := hF k D i i' δ R s₀ S S' hs₀ hK hMa hR
    exact ⟨a, h1, h2, h3, fun Ω _ _ _ s p p' u u' x _ => h4 Ω s p p' u u' x, WeakIsogenyClause.isog_weak h5⟩
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace HeckeMapPointExt
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {R K : Type} [CommRing R] [Field K] [Algebra R K]
  {s₀ : 𝓞 k →+* R}

theorem specMap_ringHom_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (φ : A →+* B) (ψ : B →+* C) :
    spm (ψ.comp φ) = spm ψ ≫ spm φ := by
  simp [spm, Spec.map_comp]

theorem pt_gen {i : Lev D} {S : Sh i s₀} {SK : Sh i ((algebraMap R K).comp s₀)} {jM : SK.M ⟶ S.M} {j : SK.X ⟶ S.X}
    (h : IsModelGenericFibre S SK jM j) {Ω : Type} [CommRing Ω] (sK : K →+* Ω) (x : Sp Ω ⟶ SK.X) (hx : x ≫ SK.f = spm sK)
    (u : NaiveModuliObject i Ω) (e : x ≫ j ≫ S.c = S.pt (sK.comp (algebraMap R K)) u) : x ≫ SK.c = SK.pt sK u := by
  obtain ⟨w, hw⟩ := SK.pt_surj sK (x ≫ SK.c) (by rw [Category.assoc]; exact hx)
  have e' : S.pt (sK.comp (algebraMap R K)) w = S.pt (sK.comp (algebraMap R K)) u := by
    rw [← h.2.2 Ω sK w, hw, ← e, h.2.1, Category.assoc]
  rw [← hw]
  exact (SK.pt_iff sK w u).2 ((S.pt_iff _ w u).1 e')

theorem heckePointDescription_ext [IsDomain R] [IsFractionRing R K] {i i' : Lev D} {δ : D.G} {S : Sh i s₀} {S' : Sh i' s₀}
    {SK : Sh i ((algebraMap R K).comp s₀)} {S'K : Sh i' ((algebraMap R K).comp s₀)} {jM : SK.M ⟶ S.M} {j : SK.X ⟶ S.X}
    {jM' : S'K.M ⟶ S'.M} {j' : S'K.X ⟶ S'.X} {aK : S'K.X ⟶ SK.X} {a : S'.X ⟶ S.X} (h : IsModelGenericFibre S SK jM j)
    (h' : IsModelGenericFibre S' S'K jM' j') (hk : HeckePointDescription SK S'K δ aK) (h₁ : a ≫ S.f = S'.f) (ha : j' ≫ a = aK ≫ j) :
    HeckePointDescription S S' δ a := by
  refine ⟨h₁, fun Ω _ _ _ s p p' u u' x hs hr hu hu' hx => ?_⟩
  obtain ⟨sK, rfl⟩ : ∃ sK : K →+* Ω, sK.comp (algebraMap R K) = s :=
    ⟨IsFractionRing.lift hs, RingHom.ext fun r => IsFractionRing.lift_algebraMap hs r⟩
  have hf : x ≫ S'.f = spm sK ≫ spm (algebraMap R K) := by
    rw [← specMap_ringHom_comp, ← Category.assoc, hx, S'.pt_over]
  let y := h'.1.lift x (spm sK) hf
  have hy : y ≫ j' = x := h'.1.lift_fst _ _ _
  have hy' : y ≫ S'K.f = spm sK := h'.1.lift_snd _ _ _
  have e := pt_gen h' sK y hy' u (by rw [← Category.assoc, hy, hx])
  have e2 := hk.2 Ω sK p p' u u' y sK.injective hr hu hu' e
  rw [← hy, Category.assoc, ← Category.assoc j', ha, ← h.2.2 Ω sK u', ← e2]
  simp only [Category.assoc, h.2.1]

end HeckeMapPointExt
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
def HeckeMapExtends : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀) (SK : Sh i ((algebraMap R K).comp s₀))
  (S'K : Sh i' ((algebraMap R K).comp s₀)) (jM : SK.M ⟶ S.M) (j : SK.X ⟶ S.X) (jM' : S'K.M ⟶ S'.M)
  (j' : S'K.X ⟶ S'.X) (aK : S'K.X ⟶ SK.X), HeckeModelHypotheses δ S S' SK S'K jM j jM' j' aK →
  (∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) → Smooth S.f → Smooth S'.f →
  ∃ a : S'.X ⟶ S.X, a ≫ S.f = S'.f ∧ j' ≫ a = aK ≫ j
def IsogExtR : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀) (SK : Sh i ((algebraMap R K).comp s₀))
  (S'K : Sh i' ((algebraMap R K).comp s₀)) (jM : SK.M ⟶ S.M) (j : SK.X ⟶ S.X) (jM' : S'K.M ⟶ S'.M)
  (j' : S'K.X ⟶ S'.X) (aK : S'K.X ⟶ SK.X) (a : S'.X ⟶ S.X), HeckeModelHypotheses δ S S' SK S'K jM j jM' j' aK →
  (∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) → Smooth S.f → Smooth S'.f →
  a ≫ S.f = S'.f → j' ≫ a = aK ≫ j → IsogCl S S' δ a
def HeckeExtensionOverDedekind : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀) (SK : Sh i ((algebraMap R K).comp s₀))
  (S'K : Sh i' ((algebraMap R K).comp s₀)) (jM : SK.M ⟶ S.M) (j : SK.X ⟶ S.X) (jM' : S'K.M ⟶ S'.M)
  (j' : S'K.X ⟶ S'.X) (aK : S'K.X ⟶ SK.X) (a : S'.X ⟶ S.X), HeckeModelHypotheses δ S S' SK S'K jM j jM' j' aK →
  (∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) → Smooth S.f → Smooth S'.f →
  a ≫ S.f = S'.f → j' ≫ a = aK ≫ j → IsFinite a ∧ Etale a ∧ HeckePointDescription S S' δ a ∧ IsogCl S S' δ a
namespace HeckeMapPointExt
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R]
  {s₀ : 𝓞 k →+* R}

theorem hecke (hm : HeckeMapExtends) (rf : HeckeMapsOverField) (se : ShEx) (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    (hs₀ : Function.Injective s₀) {M : ℕ} (hM : 0 < M) (hu : IsUnit (M : R)) (l₁ l₂ : Lev D) (A : Sh l₁ s₀) (B : Sh l₂ s₀)
    (ε : D.G) (o₁ : l₁.Ok s₀) (o₂ : l₂.Ok s₀) (m₁ : IsUnit (l₁.m : R)) (m₂ : IsUnit (l₂.m : R))
    (hc : ∀ b ∈ l₁.K, ε⁻¹ * b * ε ∈ l₂.K) (hε : ∀ y ∈ D.Λ, M • ε • y ∈ D.Λ ∧ M • ε⁻¹ • y ∈ D.Λ)
    (sA : Smooth A.f) (sB : Smooth B.f) : ∃ b : A.X ⟶ B.X, HeckePointDescription B A ε b := by
  have inj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have : CharZero K := charZero_of_injective_algebraMap inj
  obtain ⟨AK, jMA, jA, a1, a2, a3⟩ := (se k D l₁ R s₀ hs₀ o₁).2 A |>.1 K (nonZeroDivisors R)
  obtain ⟨BK, jMB, jB, b1, b2, b3⟩ := (se k D l₂ R s₀ hs₀ o₂).2 B |>.1 K (nonZeroDivisors R)
  have hK : Function.Injective ((algebraMap R K).comp s₀) := inj.comp hs₀
  obtain ⟨aK, h1, -, -, h4, h5⟩ := rf k D l₂ l₁ ε K ((algebraMap R K).comp s₀) BK AK hK hc
    ⟨M, hM, (Nat.cast_ne_zero.2 hM.ne').isUnit, hε⟩ fun x hx => hx.isUnit
  have hp : HeckePointDescription BK AK ε aK := ⟨h1, fun Ω _ _ _ s p p' u u' x _ => h4 Ω s p p' u u' x⟩
  have gA : IsModelGenericFibre A AK jMA jA := ⟨a1, a2, a3⟩
  have gB : IsModelGenericFibre B BK jMB jB := ⟨b1, b2, b3⟩
  obtain ⟨b, e1, e2⟩ := hm k D l₂ l₁ ε R K s₀ B A BK AK jMB jB jMA jA aK
    ⟨hs₀, o₂, o₁, hc, m₂, m₁, gB, gA, hp, h5⟩ ⟨M, hM, hu, hε⟩ sB sA
  exact ⟨b, heckePointDescription_ext gB gA hp e1 e2⟩

end HeckeMapPointExt

theorem heckeExtensionOverDedekind_holds (et : EtForR) (cr : HeckeCompR) (etr : EtTrick) (se : ShEx) (rf : HeckeMapsOverField) (hm : HeckeMapExtends)
    (ie : IsogExtR) : HeckeExtensionOverDedekind := by
  intro k _ _ D i i' δ R _ _ _ K _ _ _ s₀ S S' SK S'K jM j jM' j' aK a hd hM sm sm' h₁ h₂
  obtain ⟨hs₀, o, o', -, m, m', g, g', hp, -⟩ := id hd
  have hpa := HeckeMapPointExt.heckePointDescription_ext g g' hp h₁ h₂
  obtain ⟨M, hM0, hu, hδ⟩ := id hM
  obtain ⟨e1, e2⟩ := HeckeMapPointExt.core et cr etr se hs₀ S S' o o' m m' hM0 hu hδ sm sm'
    (fun l₁ l₂ A B ε => HeckeMapPointExt.hecke hm rf se K hs₀ hM0 hu l₁ l₂ A B ε) a hpa
  exact ⟨e1, e2, hpa, ie k D i i' δ R K s₀ S S' SK S'K jM j jM' j' aK a hd hM sm sm' h₁ h₂⟩

end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels

theorem graphClosed_holds : GraphClosed := by
  intro R K _ _ _ X Y XK YK f g fK gK jX jY aK hX hY hs hk h₁ h₂
  have hP := IsPullback.of_hasPullback f g
  have hQ := IsPullback.of_hasPullback (pullback.fst f g ≫ f) (spm (algebraMap R K))
  set u := pullback.fst (pullback.fst f g ≫ f) (spm (algebraMap R K)) with hu
  set w := pullback.snd (pullback.fst f g ≫ f) (spm (algebraMap R K)) with hw
  let π := hX.lift (u ≫ pullback.fst f g) w (by simpa using hQ.w)
  have π₁ : π ≫ jX = u ≫ pullback.fst f g := hX.lift_fst _ _ _
  have π₂ : π ≫ fK = w := hX.lift_snd _ _ _
  have H1 : IsPullback u π (pullback.fst f g) jX :=
    IsPullback.of_bot (by rw [π₂]; exact hQ) π₁.symm hX
  have H2 := H1.paste_horiz hP.flip
  have e₀ : (u ≫ pullback.snd f g) ≫ g = (π ≫ fK) ≫ spm (algebraMap R K) := by
    rw [Category.assoc, ← hP.w, π₂, ← hQ.w]
  let q := hY.lift (u ≫ pullback.snd f g) (π ≫ fK) e₀
  have q₁ : q ≫ jY = u ≫ pullback.snd f g := hY.lift_fst _ _ _
  have q₂ : q ≫ gK = π ≫ fK := hY.lift_snd _ _ _
  have H3 : IsPullback q π gK fK :=
    IsPullback.of_right (by rw [q₁, ← hX.w]; exact H2) q₂ hY
  have hsep : IsSeparated π := MorphismProperty.of_isPullback (P := @IsSeparated) H3 hs
  have e : pullback.lift (pullback.lift jX (aK ≫ jY) h₁) fK h₂ ≫ π = 𝟙 _ := by
    apply hX.hom_ext
    · rw [Category.assoc, π₁, Category.id_comp, hu, pullback.lift_fst_assoc, pullback.lift_fst]
    · rw [Category.assoc, π₂, Category.id_comp, hw, pullback.lift_snd]
  have hc : IsClosedImmersion (pullback.lift (pullback.lift jX (aK ≫ jY) h₁) fK h₂ ≫ π) := by
    rw [e]; infer_instance
  exact MorphismProperty.of_postcomp (W := @IsClosedImmersion) (W' := @IsSeparated) _ π hsep hc

theorem properMonoIso_holds : ProperMonoIso := by
  intro R K _ _ _ _ _ X XK Z f fK j q s hX hf hp hm hs
  have : IsClosedImmersion q := (IsClosedImmersion.iff_isProper_and_mono q).2 ⟨hp, hm⟩
  exact (((clos_holds R K).2 X XK f fK j hX).1 Z q) ⟨s, hs⟩

end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
def HomSpread : Prop := ∀ (R : Type) [CommRing R] [IsDedekindDomain R] (C : Type) [CommRing C] [IsNoetherianRing C]
  (sC : R →+* C), Smooth (spm sC) → ∀ (g g' : ℕ) (X : AbS C g) (Y : AbS C g')
  (X' : AbS (Localization ((nonZeroDivisors R).map sC)) g) (Y' : AbS (Localization ((nonZeroDivisors R).map sC)) g')
  (gX : X'.A ⟶ X.A) (gY : Y'.A ⟶ Y.A), IsBC (algebraMap C _) X X' gX → IsBC (algebraMap C _) Y Y' gY →
  ∀ Φ' : Hom X' Y', ∃ Φ : Hom X Y, Hom.m Φ' ≫ gY = gX ≫ Hom.m Φ ∧
    ∀ Φ₂ : Hom X Y, Hom.m Φ' ≫ gY = gX ≫ Hom.m Φ₂ → Φ₂ = Φ
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
def IsogClN {i i' : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) (S' : Sh i' s₀) (δ : D.G)
    (a : S'.X ⟶ S.X) (m n : ℕ) : Prop :=
  ∀ (T : Type) [CommRing T] (x : Sp T ⟶ S'.X) (s : R →+* T) (u : NaiveModuliObject i' T) (u' : NaiveModuliObject i T)
    (U : S'.X.Opens), IsAffineOpen U → ⊤ ≤ x ⁻¹ᵁ U → x ≫ S'.c = S'.pt s u → x ≫ a ≫ S.c = S.pt s u' →
    ∃ (φ : Hom u.X u'.X) (ψ : Hom u'.X u.X), IsOrderLinearHom u.ι u'.ι φ ∧ IsOrderLinearHom u'.ι u.ι ψ ∧ Hom.comp ψ φ = n • Hom.id _ ∧
      Hom.comp φ ψ = n • Hom.id _ ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (σ : T →+* Ω) (v : NaiveModuliObject i' Ω) (v' : NaiveModuliObject i Ω)
        (g : v.X.A ⟶ u.X.A) (g' : v'.X.A ⟶ u'.X.A) (φΩ : Hom v.X v'.X) (p p' : InfiniteLevelPoint D ((σ.comp s).comp s₀))
        (θ : Hom p.X v.X) (θ' : Hom p'.X v'.X), Function.Injective (σ.comp s) → u.IsNaiveObjectBaseChange σ v g → u'.IsNaiveObjectBaseChange σ v' g' →
        Hom.m φΩ ≫ g' = g ≫ Hom.m φ →
        Rel δ p p' → IsLevelImageBy i' p v θ → IsLevelImageBy i p' v' θ' →
        ∀ y, Hom.app φΩ _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app θ' _ (p'.μ.η (m • y))
theorem isogCl_iff {i i' : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} {S : Sh i s₀} {S' : Sh i' s₀} {δ : D.G}
    {a : S'.X ⟶ S.X} : IsogCl S S' δ a ↔ ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m ∣ n ∧ IsUnit (n : R) ∧ IsogClN S S' δ a m n :=
  Iff.rfl
def IsogExtU : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀) (SK : Sh i ((algebraMap R K).comp s₀))
  (S'K : Sh i' ((algebraMap R K).comp s₀)) (jM : SK.M ⟶ S.M) (j : SK.X ⟶ S.X) (jM' : S'K.M ⟶ S'.M)
  (j' : S'K.X ⟶ S'.X) (aK : S'K.X ⟶ SK.X) (a : S'.X ⟶ S.X),
  HeckeModelHypotheses δ S S' SK S'K jM j jM' j' aK →
  (∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m ∣ n ∧ IsUnit (n : R) ∧ IsogClN SK S'K δ aK m n) →
  (∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) →
  Smooth S.f → Smooth S'.f → a ≫ S.f = S'.f → j' ≫ a = aK ≫ j → IsogCl S S' δ a
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels
def IsogPtsN : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (K : Type)
  [Field K] [CharZero K] (s₀ : 𝓞 k →+* K) (S : Sh i s₀) (S' : Sh i' s₀) (a : S'.X ⟶ S.X),
  Function.Injective s₀ → (∀ a ∈ i'.K, δ⁻¹ * a * δ ∈ i.K) → IsHeckeMap S' S δ a →
  ∀ M : ℕ, 0 < M → (∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) →
  ∃ N m : ℕ, 0 < N ∧ 0 < m ∧ (∀ p : ℕ, p.Prime → p ∣ N → p ∣ M * (i.n * i.m) * (i'.n * i'.m)) ∧ m ∣ N ^ 2 ∧
    IsogClN S S' δ a m (N ^ 2)
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.GenericFibrePointLifting
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)

theorem isPullback_of_proper_mono_section (hPM : IwahoriModel.SG.ProperMonoIso) {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (K : Type) [Field K] [Algebra O K] [IsFractionRing O K] {C' C Y' Y : SmallScheme₄} (m : C' ⟶ C) (c' : C' ⟶ Y') (c : C ⟶ Y)
    (a : Y' ⟶ Y) (f' : Y' ⟶ Sp O) (w : m ≫ c = c' ≫ a) (hfl : Flat (pullback.snd c a ≫ f'))
    (hp : IsProper (pullback.lift m c' w)) (hm : Mono (pullback.lift m c' w))
    (hg : ∃ s : pullback (pullback.snd c a ≫ f') (spm (algebraMap O K)) ⟶ C',
      s ≫ pullback.lift m c' w = pullback.fst _ _) : IsPullback m c' c a := by
  obtain ⟨s, hs⟩ := hg
  have hi : IsIso (pullback.lift m c' w) :=
    hPM O K _ _ C' _ _ _ _ s (IsPullback.of_hasPullback _ _) hfl hp hm hs
  exact IsPullback.of_iso_pullback ⟨w⟩ (asIso (pullback.lift m c' w))
    (by rw [asIso_hom]; exact pullback.lift_fst _ _ _) (by rw [asIso_hom]; exact pullback.lift_snd _ _ _)

theorem lift_proper {C' C Y' Y : SmallScheme₄} (m : C' ⟶ C) (c' : C' ⟶ Y') (c : C ⟶ Y) (a : Y' ⟶ Y) (w : m ≫ c = c' ≫ a)
    [IsProper c'] [IsSeparated c] : IsProper (pullback.lift m c' w) := by
  have : IsSeparated (pullback.snd c a) := inferInstance
  have e : pullback.lift m c' w ≫ pullback.snd c a = c' := pullback.lift_snd _ _ _
  have : IsProper (pullback.lift m c' w ≫ pullback.snd c a) := by rw [e]; infer_instance
  exact MorphismProperty.of_postcomp (W := @IsProper) (W' := @IsSeparated) _ (pullback.snd c a) inferInstance this

theorem flat_pullback_snd_of_etale {O : Type} [CommRing O] {C Y' Y : SmallScheme₄} (c : C ⟶ Y) (a : Y' ⟶ Y) (f : Y ⟶ Sp O) [Etale a]
    [Flat (c ≫ f)] : Flat (pullback.snd c a ≫ a ≫ f) := by
  have e : pullback.snd c a ≫ a ≫ f = pullback.fst c a ≫ c ≫ f := by rw [← Category.assoc, ← pullback.condition]; simp
  rw [e]
  have : Flat (pullback.fst c a) := inferInstance
  infer_instance

end IwahoriModel.GenericFibrePointLifting
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.GenericFibrePointLifting
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)

theorem away_frac (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) :
    IsLocalization.Away ϖ (FractionRing O) := by
  have hne : ϖ ≠ 0 := hϖ.ne_zero
  have : IsLocalization (nonZeroDivisors O) (Localization.Away ϖ) :=
    IsLocalization.of_le (Submonoid.powers ϖ) _ (powers_le_nonZeroDivisors_of_noZeroDivisors hne) (fun r hr => by
      obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hr) hϖ
      rw [map_mul, map_pow]
      exact (u.isUnit.map _).mul ((IsLocalization.Away.algebraMap_isUnit ϖ).pow n))
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers ϖ)
    (IsLocalization.algEquiv (nonZeroDivisors O) (Localization.Away ϖ) (FractionRing O))

theorem open_frac (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    IsOpenImmersion (spm (algebraMap O (FractionRing O))) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have := away_frac O hϖ
  exact IsOpenImmersion.of_isLocalization ϖ

theorem gen_sec {O K : Type} [CommRing O] [CommRing K] [Algebra O K] [IsOpenImmersion (spm (algebraMap O K))]
    {C' P : SmallScheme₄} (q : C' ⟶ P) [IsClosedImmersion q] (f : P ⟶ Sp O) [IsReduced P]
    (h : ∀ x : ↥(pullback f (spm (algebraMap O K))), ∃ y : C', q y = (pullback.fst f (spm (algebraMap O K))) x) :
    ∃ s : pullback f (spm (algebraMap O K)) ⟶ C', s ≫ q = pullback.fst f _ := by
  have : IsReduced (pullback f (spm (algebraMap O K))) := isReduced_of_isOpenImmersion (pullback.fst f _)
  have : Surjective (pullback.snd q (pullback.fst f (spm (algebraMap O K)))) := ⟨fun x => by
    obtain ⟨y, hy⟩ := h x
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback y x hy
    exact ⟨z, hz⟩⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd q (pullback.fst f (spm (algebraMap O K))))
  exact ⟨inv (pullback.snd q (pullback.fst f (spm (algebraMap O K)))) ≫ pullback.fst q _, by rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

theorem pts_onto {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] (hO : Function.Injective (algebraMap O K))
    {C' P : SmallScheme₄} (q : C' ⟶ P) (f : P ⟶ Sp O)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : O →+* Ω), Function.Injective s →
      ∀ t : Sp Ω ⟶ P, t ≫ f = spm s → ∃ z : Sp Ω ⟶ C', z ≫ q = t)
    (x : ↥(pullback f (spm (algebraMap O K)))) : ∃ y : C', q y = (pullback.fst f (spm (algebraMap O K))) x := by
  set κ := (pullback f (spm (algebraMap O K))).residueField x
  let g : Sp (AlgebraicClosure κ) ⟶ pullback f (spm (algebraMap O K)) :=
    Spec.map (CommRingCat.ofHom (algebraMap κ (AlgebraicClosure κ))) ≫
      (pullback f (spm (algebraMap O K))).fromSpecResidueField x
  let σ : K →+* AlgebraicClosure κ := (Spec.preimage (g ≫ pullback.snd f (spm (algebraMap O K)))).hom
  have hσ : spm σ = g ≫ pullback.snd f (spm (algebraMap O K)) := Spec.map_preimage _
  have : CharZero (AlgebraicClosure κ) := charZero_of_injective_ringHom σ.injective
  have ht : (g ≫ pullback.fst f (spm (algebraMap O K))) ≫ f = spm (σ.comp (algebraMap O K)) := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, ← hσ]
    show Spec.map (CommRingCat.ofHom σ) ≫ Spec.map (CommRingCat.ofHom (algebraMap O K)) =
      Spec.map (CommRingCat.ofHom (σ.comp (algebraMap O K)))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  obtain ⟨z, hz⟩ := h (AlgebraicClosure κ) (σ.comp (algebraMap O K)) (σ.injective.comp hO) _ ht
  obtain ⟨p0⟩ : Nonempty (Sp (AlgebraicClosure κ)) := inferInstance
  refine ⟨z p0, ?_⟩
  rw [← Scheme.Hom.comp_apply, hz, Scheme.Hom.comp_apply]
  congr 1
  simp only [g, Scheme.Hom.comp_apply]
  exact Scheme.fromSpecResidueField_apply _ _

end IwahoriModel.GenericFibrePointLifting
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open scoped Matrix
noncomputable section
namespace IwahoriModel
namespace HeckeBaseChange
open IwahoriModel.SG (Dat Lev PELLocalDataAtPlace)
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {L : SplitPlaceIdempotents D.O D.I}
  {E : Type} [Field E] [NumberField E]

theorem ext_G (g g' : D.G) (h : ∀ y : D.V, g • y = g' • y) : g = g' := by
  have := D.G_faith (g'⁻¹ * g) fun y => by rw [mul_smul, h, inv_smul_smul, sub_self]; exact D.Λ.zero_mem
  exact (inv_mul_eq_one.mp this).symm

theorem comm_loc {w : D.I} {u : AutomorphyLiftingStatement.Pl E} (lw : PELLocalDataAtPlace D L w u) (m : D.G) (h1 : ∀ y, m • lw.ι₁ y = lw.ι₁ y)
    (h2 : ∃ ν : DefiniteUnitaryGroup.Ew E u, ∀ y, m • lw.ι₂ y = lw.ι₂ (ν • y)) (h3 : ∀ z ∈ lw.Vo, m • z ∈ lw.Vo) (δ : LocalGL₃ u) :
    Commute m (lw.inc δ) := by
  obtain ⟨ν, hν⟩ := h2
  show m * lw.inc δ = lw.inc δ * m
  refine ext_G _ _ fun y => ?_
  obtain ⟨a, b, z, hz, rfl⟩ := lw.dec y
  simp only [mul_smul, smul_add, lw.inc₁, lw.inc₂, lw.inc₀ δ z hz, h1, hν, lw.inc₀ δ _ (h3 z hz), Matrix.mulVec_smul]

theorem comm_one {w : D.I} {u : AutomorphyLiftingStatement.Pl E} (lw : PELLocalDataAtPlace D L w u) (γ : D.G) (δ : LocalGL₃ u) :
    Commute (γ * lw.inc (lw.cw γ)⁻¹) (lw.inc δ) := by
  refine comm_loc lw _ (fun y => ?_) ?_ (fun z hz => ?_) δ
  · rw [mul_smul, lw.inc₁, lw.cw₁, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec]
  · obtain ⟨ν, hν⟩ := lw.cw₂ γ
    refine ⟨ν, fun y => ?_⟩
    rw [mul_smul, lw.inc₂, hν, inv_inv, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Matrix.transpose_one, Matrix.one_mulVec]
  · rw [mul_smul, lw.inc₀ _ z hz]; exact lw.cw₀ γ z hz

section KLf
variable {w : D.I} {u : AutomorphyLiftingStatement.Pl E} (lw : PELLocalDataAtPlace D L w u)

theorem int_iff (y : VLf u) : lw.ι₁ y ∈ D.Λ ↔ IsIntegralLocalVector y := by
  have := lw.mem y 0 0 lw.Vo.zero_mem
  simp only [map_zero, add_zero] at this
  rw [this]; simp [IsIntegralLocalVector]

theorem val_nat_le (n : ℕ) : Valued.v (n : DefiniteUnitaryGroup.Ew E u) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact le_trans (Valuation.map_add _ _ _) (max_le ih (by simp))

theorem val_int_le (n : ℤ) : Valued.v (n : DefiniteUnitaryGroup.Ew E u) ≤ 1 := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using val_nat_le (u := u) m
  · simpa [Valuation.map_neg] using val_nat_le (u := u) m

theorem val_nat_one {M : ℕ} (hd : DegOne u L.l) (hl : L.l.Prime) (hM : ¬ L.l ∣ M) :
    Valued.v (M : DefiniteUnitaryGroup.Ew E u) = 1 := by
  refine le_antisymm (val_nat_le M) (not_lt.mp fun hlt => ?_)
  have hco : Nat.gcd L.l M = 1 := hl.coprime_iff_not_dvd.2 hM
  have e : (1 : DefiniteUnitaryGroup.Ew E u) = (L.l : DefiniteUnitaryGroup.Ew E u) * (Nat.gcdA L.l M : DefiniteUnitaryGroup.Ew E u) +
      (M : DefiniteUnitaryGroup.Ew E u) * (Nat.gcdB L.l M : DefiniteUnitaryGroup.Ew E u) := by
    have := congrArg (fun z : ℤ => (z : DefiniteUnitaryGroup.Ew E u)) (Nat.gcd_eq_gcd_ab L.l M)
    simp only [hco] at this
    push_cast at this
    exact this
  have h1 : Valued.v ((L.l : DefiniteUnitaryGroup.Ew E u) * (Nat.gcdA L.l M : DefiniteUnitaryGroup.Ew E u)) < 1 := by
    rw [map_mul, hd.2]
    calc WithZero.exp (-1 : ℤ) * Valued.v (Nat.gcdA L.l M : DefiniteUnitaryGroup.Ew E u) ≤ WithZero.exp (-1 : ℤ) * 1 :=
          mul_le_mul' le_rfl (val_int_le _)
      _ < 1 := by rw [mul_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have h2 : Valued.v ((M : DefiniteUnitaryGroup.Ew E u) * (Nat.gcdB L.l M : DefiniteUnitaryGroup.Ew E u)) < 1 := by
    rw [map_mul]
    calc Valued.v (M : DefiniteUnitaryGroup.Ew E u) * Valued.v (Nat.gcdB L.l M : DefiniteUnitaryGroup.Ew E u) ≤ Valued.v (M : DefiniteUnitaryGroup.Ew E u) * 1 :=
          mul_le_mul' le_rfl (val_int_le _)
      _ < 1 := by rw [mul_one]; exact hlt
  have := lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h1 h2)
  rw [← e, map_one] at this
  exact lt_irrefl _ this

theorem int_of_nsmul {M : ℕ} (hd : DegOne u L.l) (hl : L.l.Prime) (hM : ¬ L.l ∣ M) (y : VLf u)
    (h : IsIntegralLocalVector (M • y)) : IsIntegralLocalVector y := fun i => by
  have := h i
  rwa [Pi.smul_apply, nsmul_eq_mul, map_mul, val_nat_one hd hl hM, one_mul] at this

theorem cw_mem_kLf_of_intV (g : D.G) (h1 : ∀ y, IsIntegralLocalVector y → IsIntegralLocalVector ((lw.cw g).val *ᵥ y))
    (h2 : ∀ y, IsIntegralLocalVector y → IsIntegralLocalVector ((lw.cw g)⁻¹.val *ᵥ y)) : lw.cw g ∈ KLf u := by
  have hs : ∀ j, IsIntegralLocalVector (Pi.single j (1 : DefiniteUnitaryGroup.Ew E u)) := fun j i => by
    by_cases e : i = j
    · subst e; simp
    · simp [Pi.single_eq_of_ne e]
  show _ ∈ Subgroup.closure (UnitarySimilitudeShimura.IntegralGLSet u (2 * Rank.r))
  apply Subgroup.subset_closure
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · simpa [Matrix.mulVec_single] using h1 _ (hs j) i
  · simpa [Matrix.mulVec_single] using h2 _ (hs j) i

theorem cw_mem_kLf_of_smul_mem_lattice (g : D.G) (M : ℕ) (hM : ¬ L.l ∣ M) (hl : L.l.Prime)
    (h : ∀ y ∈ D.Λ, M • g • y ∈ D.Λ ∧ M • g⁻¹ • y ∈ D.Λ) : lw.cw g ∈ KLf u := by
  refine cw_mem_kLf_of_intV lw g (fun y hy => ?_) (fun y hy => ?_)
  · refine int_of_nsmul lw.deg hl hM _ ?_
    rw [← int_iff lw, map_nsmul, ← lw.cw₁]
    exact (h _ ((int_iff lw y).2 hy)).1
  · refine int_of_nsmul lw.deg hl hM _ ?_
    rw [← int_iff lw, map_nsmul, ← map_inv, ← lw.cw₁]
    exact (h _ ((int_iff lw y).2 hy)).2

theorem cw_mem_kLf_of_stabilises_lattice (g : D.G) (h : ∀ y, g • y ∈ D.Λ ↔ y ∈ D.Λ) (hl : L.l.Prime) : lw.cw g ∈ KLf u :=
  cw_mem_kLf_of_smul_mem_lattice lw g 1 (fun e => hl.one_lt.ne' (Nat.dvd_one.mp e)) hl fun y hy => by
    refine ⟨by rw [one_smul, h]; exact hy, by rw [one_smul, ← h, smul_inv_smul]; exact hy⟩
end KLf

variable {ι : Type} [Fintype ι] {w : ι → D.I} {v : ι → AutomorphyLiftingStatement.Pl E} (lw : ∀ a, PELLocalDataAtPlace D L (w a) (v a))
  (comm : ∀ a a', a ≠ a' → ∀ x y, Commute ((lw a).inc x) ((lw a').inc y))

def localCorrectionProd (γ : D.G) : D.G :=
  Finset.univ.noncommProd (fun a => (lw a).inc ((lw a).cw γ)⁻¹) fun a _ b _ hab => comm a b hab _ _

theorem localCorrectionProd_comm [DecidableEq ι] (γ : D.G) (b : ι) (g : LocalGL₃ (v b)) :
    Commute (γ * localCorrectionProd lw comm γ) ((lw b).inc g) := by
  have e : localCorrectionProd lw comm γ = (lw b).inc ((lw b).cw γ)⁻¹ * (Finset.univ.erase b).noncommProd
      (fun a => (lw a).inc ((lw a).cw γ)⁻¹) (fun a _ c _ hac => comm a c hac _ _) :=
    (Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ b) (fun a => (lw a).inc ((lw a).cw γ)⁻¹)
      (fun a _ c _ hac => comm a c hac _ _)).symm
  rw [e, ← mul_assoc]
  refine Commute.mul_left (comm_one (lw b) γ g) ?_
  exact (Finset.noncommProd_commute _ _ _ _ fun a ha => (comm a b (Finset.ne_of_mem_erase ha) _ _).symm).symm

theorem localCorrectionProd_mem (K : Subgroup D.G) (γ : D.G) (h : ∀ a, (lw a).inc ((lw a).cw γ)⁻¹ ∈ K) : localCorrectionProd lw comm γ ∈ K :=
  Subgroup.noncommProd_mem _ _ fun a _ => h a

end HeckeBaseChange
end IwahoriModel
end
end
