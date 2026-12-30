import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.Defs
import Gln.Reciprocity.RegularWeight.Algebra.Patching.Ultrapatching
import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
section

open ChangeOfWeight Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
variable {l : ℕ} [Fact l.Prime]
structure IsIntegralPoint₂ {E : Cf l} {T : Type} [CommRing T] (o : OE E →+* T) (y : T →+* Ql l) : Prop where
  con : ∀ c, y (o c) = c
  fin : ∃ E' : Cf l, FiniteDimensional ℚ_[l] E' ∧ ∀ t, y t ∈ OE E'
def KillsCohomologyImage {R : ℕ → Type} [∀ n, CommRing (R n)] {T' T : ComplexTower₂ R} (f : T'.Hom T) (j i n : ℕ) (b : R n) : Prop :=
  ∀ x : ComplexCohomology (T'.X n (f.σ i)) j, b • hm (f.f n i) j x = 0
namespace T
def OperatorQuotientFinite : Prop := ∀ (A T M : Type) [CommRing A] [IsNoetherianRing A] [CommRing T] [AddCommGroup M] [Module T M] (α : A →+* T)
  (p : ℕ), IsFiniteUpToPower α p M → ∃ (I : Ideal T) (c : ℕ), ((Ideal.Quotient.mk I).comp α).Finite ∧ (∀ t ∈ I, ∀ x : M, ((p : T) ^ c * t) • x = 0) ∧
    ∀ t : T, (∀ x : M, ∃ e : ℕ, ((p : T) ^ e * t) • x = 0) → t ∈ I
def Curve : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (h : ℕ) (T : Type) [CommRing T] (α : PS E h →+* T) (s : PS E h)
  (𝔮 : Ideal T) (z : T →+* Ql l), FiniteDimensional ℚ_[l] E → 𝔮.IsPrime → ((Ideal.Quotient.mk 𝔮).comp α).Finite →
  IsIntegralPoint₂ (α.comp MvPowerSeries.C) z → 𝔮 ≤ RingHom.ker z → z (α s) = 0 → α s ∉ 𝔮 →
  ∀ N : ℕ, ∀ᶠ k in atTop, ∃ y : T →+* Ql l, IsIntegralPoint₂ (α.comp MvPowerSeries.C) y ∧ 𝔮 ≤ RingHom.ker y ∧ y (α s) = (l : Ql l) ^ k ∧
    ∀ t, ‖y t - z t‖ ≤ ‖(l : Ql l)‖ ^ N
def IntPt : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (h : ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)] (U : Ultrafilter ℕ)
  (α : PS E h →+* ∀ n, R n) (T' T : ComplexTower₂ R) (f : T'.Hom T) (j : ℕ) (y : (∀ n, R n) →+* Ql l) [IsLocalRing (PS E h)],
  FiniteDimensional ℚ_[l] E → T'.Bdd U → T.Bdd U → Tendsto f.σ atTop atTop →
  (∀ x ∈ IsLocalRing.maximalIdeal (PS E h), T.Nil U (α x)) → IsFiniteUpToPower α l (T.L U j) → IsIntegralPoint₂ (α.comp MvPowerSeries.C) y →
  ¬ ZeroAt (RingHom.ker y) (LinearMap.range (f.lm U j)) →
  ∀ K : ℕ, ∃ i, ∃ x : ∀ n, R n → Ql l, (∀ᶠ n in (U : Filter ℕ), (∀ b, KillsCohomologyImage f j i n b → ‖x n b‖ ≤ ‖(l : Ql l)‖ ^ K) ∧
      (∀ b, ‖x n b‖ ≤ 1) ∧ ‖x n 1 - 1‖ ≤ ‖(l : Ql l)‖ ^ K ∧ ∀ b b', ‖x n (b + b') - (x n b + x n b')‖ ≤ ‖(l : Ql l)‖ ^ K ∧
        ‖x n (b * b') - x n b * x n b'‖ ≤ ‖(l : Ql l)‖ ^ K) ∧
    ∀ b : ∀ n, R n, ∀ᶠ n in (U : Filter ℕ), ‖x n (b n) - y b‖ ≤ ‖(l : Ql l)‖ ^ K
def LyingOverForSupports : Prop := ∀ (l : ℕ) [Fact l.Prime] (T₀ T M : Type) [CommRing T₀] [CommRing T] [AddCommGroup M] [Module T M] (φ : T₀ →+* T)
  (S : Set T) (z : T₀ →+* Ql l) (x : M), (∀ t ∈ S, ∃ P : Polynomial T₀, P.Monic ∧ ∀ v : M, (P.eval₂ φ t) • v = 0) →
  (∀ b, φ b • x = 0 → z b = 0) →
  ∃ z' : Subring.closure (Set.range φ ∪ S) →+* Ql l, (∀ b hb, z' ⟨φ b, hb⟩ = z b) ∧ ∀ t : Subring.closure (Set.range φ ∪ S), (t : T) • x = 0 → z' t = 0
def UnitTors : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (h : ℕ) (T₀ T M : Type) [CommRing T₀] [CommRing T] [AddCommGroup M] [Module T M]
  (ρ : T₀ →+* T) (α : PS E h →+* T₀) (r k : ℕ) (z : T₀ →+* Ql l) (f : T) (g : Fin r → T) (s t : PS E h), FiniteDimensional ℚ_[l] E →
  IsFiniteUpToPower (ρ.comp α) l M → IsIntegralPoint₂ (α.comp MvPowerSeries.C) z → z (α t) ≠ 0 → (∀ x : M, f • x = 0) →
  (∀ i, ∃ y ∈ Ideal.span (Set.range g) ^ i, ∀ x : M, (f - ρ (α (s ^ k * t)) - y) • x = 0) →
  (∀ z' : T →+* Ql l, (∀ b, z' (ρ b) = z b) → (∀ b, (∀ x : M, b • x = 0) → z' b = 0) → ∀ j, ‖z' (g j)‖ < 1) →
  ∀ x : M, ∃ b ∉ RingHom.ker z, ∃ i : ℕ, ρ (b * α s ^ i) • x = 0
def PigeonholeProduct : Prop := ∀ (K : Type) [Field K] (m l₂ : ℕ) (a b : Multiset K) (ζ ω : K), l₂.Prime → (2 * m).choose m ≤ l₂ → m < l₂ →
  IsPrimitiveRoot ζ l₂ → a.card = m → b.card = m → 0 ∉ b → 0 ∉ a →
  (∀ e : ℕ, ∃ c : Multiset K, c.card = m ∧ c ≤ a + b.map (· * ζ ^ e) ∧ c.prod = ω) → ω = a.prod
def ResSep : Prop := ∀ (l : ℕ) [Fact l.Prime] (m l₂ N₀ : ℕ) (a b c : Multiset (Ql l)) (θ₀ θ₁ : Ql l), l₂.Prime → m < l₂ → l₂ ≠ l →
  N₀.Coprime l₂ → θ₀ ^ l₂ = 1 → θ₁ ^ l₂ = 1 → θ₀ ≠ θ₁ → a.card = m → c.card = m →
  (∀ x ∈ a + b, ‖x ^ N₀ - 1‖ < 1) → c ≤ a.map (· * θ₀) + b.map (· * θ₁) → ‖c.prod - (a.map (· * θ₀)).prod‖ < 1 →
  c = a.map (· * θ₀)
def SidonMultisetUnique : Prop := ∀ (N : ℕ) (κ σ : Fin N → ℤ), (∀ n : Fin N → ℕ, ∑ i, n i = N → ∑ i, (n i : ℤ) * σ i = ∑ i, σ i → n = 1) →
  ∀ᶠ M : ℕ in atTop, ∀ C : ℤ, |C| * 4 ≤ M → ∀ n : Fin N → ℕ, ∑ i, n i = N →
    |∑ i, (n i : ℤ) * (κ i + M * σ i) - ∑ i, (κ i + M * σ i)| ≤ |C| → n = 1
end T
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open NormFunctor (ratioNormIdeal diamondAugmentationIdeal diamondEliminationIdeal)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
section
variable {R R' Γ : Type} [CommRing R] [CommRing R'] [Group Γ]
def RestrictScalarsModule₂ (ρ : R' →+* R) (N : Rep.{0} R Γ) : Type := N.V
instance (ρ : R' →+* R) (N : Rep.{0} R Γ) : AddCommGroup (RestrictScalarsModule₂ ρ N) := inferInstanceAs (AddCommGroup N.V)
instance (ρ : R' →+* R) (N : Rep.{0} R Γ) : Module R' (RestrictScalarsModule₂ ρ N) := Module.compHom N.V ρ
def restrictScalarsLinearMap₃ (ρ : R' →+* R) {N N' : Rep.{0} R Γ} (f : N.V →ₗ[R] N'.V) : RestrictScalarsModule₂ ρ N →ₗ[R'] RestrictScalarsModule₂ ρ N' where
  toFun := f
  map_add' := f.map_add
  map_smul' c v := f.map_smul (ρ c) v
def restrictScalarsRepFunctor (ρ : R' →+* R) : Rep.{0} R Γ ⥤ Rep.{0} R' Γ where
  obj N := Rep.of (X := RestrictScalarsModule₂ ρ N)
    { toFun := fun γ => restrictScalarsLinearMap₃ ρ (N.ρ γ)
      map_one' := LinearMap.ext fun v => LinearMap.congr_fun (map_one N.ρ) v
      map_mul' := fun x y => LinearMap.ext fun v => LinearMap.congr_fun (map_mul N.ρ x y) v }
  map f := Rep.ofHom ⟨restrictScalarsLinearMap₃ ρ f.hom.toLinearMap, fun γ => LinearMap.ext fun v => Rep.hom_comm_apply f γ v⟩
  map_id N := by ext v; rfl
  map_comp f g := by ext v; rfl
def stableSubmoduleRep₂ (N : Rep.{0} R Γ) (S : Submodule R N.V) (h : ∀ γ, ∀ v ∈ S, N.ρ γ v ∈ S) : Rep.{0} R Γ := Rep.of (X := S)
  { toFun := fun γ => (N.ρ γ).restrict (h γ)
    map_one' := LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun (map_one N.ρ) v.1)
    map_mul' := fun x y => LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun (map_mul N.ρ x y) v.1) }
def stableSubmoduleRepHom {N N' : Rep.{0} R Γ} {S : Submodule R N.V} {S' : Submodule R N'.V} {h h'} (f : N ⟶ N') (hf : ∀ v ∈ S, f.hom v ∈ S') :
    stableSubmoduleRep₂ N S h ⟶ stableSubmoduleRep₂ N' S' h' :=
  Rep.ofHom ⟨f.hom.toLinearMap.restrict hf, fun γ => LinearMap.ext fun v => Subtype.ext (Rep.hom_comm_apply f γ v.1)⟩
def repSubfunctor {𝒞 : Type 1} [Category.{0} 𝒞] (F : 𝒞 ⥤ Rep.{0} R Γ) (S : ∀ X, Submodule R (F.obj X).V)
    (h : ∀ X γ, ∀ v ∈ S X, (F.obj X).ρ γ v ∈ S X) (hf : ∀ {X Y} (f : X ⟶ Y), ∀ v ∈ S X, (F.map f).hom v ∈ S Y) : 𝒞 ⥤ Rep.{0} R Γ where
  obj X := stableSubmoduleRep₂ (F.obj X) (S X) (h X)
  map f := stableSubmoduleRepHom (F.map f) (hf f)
  map_id X := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => Subtype.ext (by
    show (F.map (𝟙 X)).hom v.1 = v.1
    rw [CategoryTheory.Functor.map_id]; rfl)))
  map_comp f g := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => Subtype.ext (by
    show (F.map (f ≫ g)).hom v.1 = (F.map g).hom ((F.map f).hom v.1)
    rw [CategoryTheory.Functor.map_comp]; rfl)))
def idealQuotientRepFunctor (𝔞 : Ideal R) : Rep.{0} R Γ ⥤ Rep.{0} R Γ where
  obj N := Rep.of (X := N.V ⧸ (𝔞 • ⊤ : Submodule R N.V))
    { toFun := fun γ => Submodule.mapQ _ _ (N.ρ γ) (by
        rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']; exact Submodule.smul_mono le_rfl le_top)
      map_one' := Submodule.linearMap_qext _ (by ext v; simp)
      map_mul' := fun x y => Submodule.linearMap_qext _ (by ext v; simp) }
  map f := Rep.ofHom ⟨Submodule.mapQ _ _ f.hom.toLinearMap (by
        rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']; exact Submodule.smul_mono le_rfl le_top),
      fun γ => Submodule.linearMap_qext _ (LinearMap.ext fun v =>
        congrArg Submodule.Quotient.mk (Rep.hom_comm_apply f γ v))⟩
  map_id N := Rep.hom_ext (Representation.IntertwiningMap.ext (Submodule.linearMap_qext _ rfl))
  map_comp f g := Rep.hom_ext (Representation.IntertwiningMap.ext (Submodule.linearMap_qext _ rfl))
end
def moduleReductionFunctor {A : Type} [CommRing A] (J : Ideal A) : ModuleCat.{0} A ⥤ ModuleCat.{0} (A ⧸ J) where
  obj M := ModuleCat.of (A ⧸ J) (M ⧸ (J • ⊤ : Submodule A M))
  map {M N} f := ModuleCat.ofHom
    { toFun := Submodule.mapQ (J • ⊤ : Submodule A M) (J • ⊤ : Submodule A N) f.hom (by
        rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']; exact Submodule.smul_mono le_rfl le_top)
      map_add' := map_add _
      map_smul' := fun c v => by
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact map_smul _ c v }
  map_id M := ModuleCat.hom_ext (LinearMap.ext fun v => by induction v using Submodule.Quotient.induction_on; rfl)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun v => by induction v using Submodule.Quotient.induction_on; rfl)

def InvariantRing (R W : Type) [CommRing R] [Group W] [MulSemiringAction W R] : Type := FixedPoints.subring R W
instance (R W : Type) [CommRing R] [Group W] [MulSemiringAction W R] : CommRing (InvariantRing R W) :=
  inferInstanceAs (CommRing (FixedPoints.subring R W))
def InvariantRing.val (R W : Type) [CommRing R] [Group W] [MulSemiringAction W R] : InvariantRing R W →+* R := (FixedPoints.subring R W).subtype

structure IwahoriLevelFunctor (A R Γ ι W : Type) [CommRing A] [CommRing R] [Group Γ] [Group W] [MulAction W ι] [MulSemiringAction W R]
    (a : A →+* R) (M : ℕ) (δ : ι → Rˣ) : Type 1 where
  C : ModuleCat.{0} A ⥤ Rep.{0} R Γ
  add : C.Additive
  smul : ∀ (X : ModuleCat.{0} A) (c : A) v, (C.map (c • 𝟙 X)).hom v = a c • v
  s : W → ∀ X, (C.obj X).V →+ (C.obj X).V
  fix : ∀ (w : W) c, w • a c = a c
  perm : ∀ (w : W) l, w • (δ l : R) = δ (w • l)
  s_nat : ∀ w {X Y} (f : X ⟶ Y) v, s w Y ((C.map f).hom v) = (C.map f).hom (s w X v)
  s_rho : ∀ w X γ v, s w X ((C.obj X).ρ γ v) = (C.obj X).ρ γ (s w X v)
  s_smul : ∀ w X (r : R) v, s w X (r • v) - (w • r) • s w X v ∈ (ratioNormIdeal M δ • ⊤ : Submodule R (C.obj X).V)
  s_one : ∀ X v, s 1 X v = v
  s_mul : ∀ w w' X v, s w X (s w' X v) - s (w * w') X v ∈ (ratioNormIdeal M δ • ⊤ : Submodule R (C.obj X).V)

section
variable {A R Γ ι W : Type} [CommRing A] [CommRing R] [Group Γ] [Group W] [Fintype W] [MulAction W ι] [MulSemiringAction W R]
  {a : A →+* R} {M : ℕ} {δ : ι → Rˣ} (L : IwahoriLevelFunctor A R Γ ι W a M δ) (P : ι → R)
def IwahoriLevelFunctor.E : ModuleCat.{0} A ⥤ Rep.{0} R Γ := L.C ⋙ idealQuotientRepFunctor (diamondEliminationIdeal δ P)
def IwahoriLevelFunctor.nrm (X : ModuleCat.{0} A) : (L.C.obj X).V →+ (L.C.obj X).V := ∑ w, L.s w X
theorem IwahoriLevelFunctor.nrm_apply (X : ModuleCat.{0} A) (v) : L.nrm X v = ∑ w, L.s w X v := by simp [IwahoriLevelFunctor.nrm]
def IwahoriLevelFunctor.mkE (X : ModuleCat.{0} A) : (L.C.obj X).V →ₗ[R] ((L.E P).obj X).V := Submodule.mkQ _
variable (hN : ratioNormIdeal M δ ≤ diamondEliminationIdeal δ P)
def IwahoriLevelFunctor.NormSubmodule (X : ModuleCat.{0} A) : Submodule (InvariantRing R W) ((L.E P ⋙ restrictScalarsRepFunctor (InvariantRing.val R W)).obj X).V where
  carrier := Set.range fun x => L.mkE P X (L.nrm X x)
  zero_mem' := ⟨0, by simp only [map_zero]; rfl⟩
  add_mem' := by rintro _ _ ⟨y, rfl⟩ ⟨y', rfl⟩; exact ⟨y + y', by simp only [map_add]; rfl⟩
  smul_mem' := by
    rintro t _ ⟨y, rfl⟩
    refine ⟨t.1 • y, (Submodule.Quotient.eq _).2 ?_⟩
    show L.nrm X (t.1 • y) - t.1 • L.nrm X y ∈ _
    rw [L.nrm_apply, L.nrm_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun w _ => Submodule.smul_mono hN le_rfl ?_
    have := L.s_smul w X t.1 y
    rwa [t.2 w] at this
def IwahoriLevelFunctor.D : ModuleCat.{0} A ⥤ Rep.{0} (InvariantRing R W) Γ := repSubfunctor (L.E P ⋙ restrictScalarsRepFunctor (InvariantRing.val R W)) (L.NormSubmodule P hN)
  (by
    rintro X γ _ ⟨x, rfl⟩
    refine ⟨(L.C.obj X).ρ γ x, congrArg Submodule.Quotient.mk ?_⟩
    rw [L.nrm_apply, L.nrm_apply, map_sum]; exact Finset.sum_congr rfl fun w _ => L.s_rho w X γ x)
  (by
    rintro X Y f _ ⟨x, rfl⟩
    refine ⟨(L.C.map f).hom x, congrArg Submodule.Quotient.mk ?_⟩
    rw [L.nrm_apply, L.nrm_apply]
    exact (Finset.sum_congr rfl fun w _ => L.s_nat w f x).trans (map_sum (L.C.map f).hom.toLinearMap _ _).symm)
def IwahoriLevelFunctor.toInvariantRing : A →+* InvariantRing R W := a.codRestrict (FixedPoints.subring R W) fun c w => L.fix w c
end
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical TensorProduct

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
section
variable {A Γ Γ' : Type} [CommRing A] [Group Γ] [Group Γ'] {U : Ultrafilter ℕ} {R R' : ℕ → Type} [∀ n, CommRing (R n)]
  [∀ n, CommRing (R' n)]
def PrimeToPFunctor.restrictScalarsFamily (𝒳 : PrimeToPFunctor A Γ U R) (ρ : ∀ n, R' n →+* R n) (s' : ∀ n, A →+* R' n) (h : ∀ n a, ρ n (s' n a) = 𝒳.s n a) : PrimeToPFunctor A Γ U R' where
  s := s'
  I := 𝒳.I
  κ := 𝒳.κ
  lim := 𝒳.lim
  F n := 𝒳.F n ⋙ restrictScalarsRepFunctor (ρ n)
  add n := haveI := 𝒳.add n; ⟨fun {X Y f g} => by
    ext v
    show ((𝒳.F n).map (f + g)).hom v = ((𝒳.F n).map f).hom v + ((𝒳.F n).map g).hom v
    simp; rfl⟩
  smul n M _ _ a v := (𝒳.smul n M a v).trans (by rw [← h]; rfl)
  exact := 𝒳.exact
def PrimeToPFunctor.From (𝒳 : PrimeToPFunctor A Γ U R) (F : ∀ n, ModuleCat.{0} (A ⧸ 𝒳.I ^ 𝒳.κ n) ⥤ Rep.{0} (R n) Γ) : Prop :=
  ∀ n, 𝒳.F n = moduleReductionFunctor (𝒳.I ^ 𝒳.κ n) ⋙ F n
abbrev PrimeToPFunctor.Nat (𝒳 𝒴 : PrimeToPFunctor A Γ U R) : Type 1 := ∀ n, 𝒳.F n ⟶ 𝒴.F n
end
def ExF {A R Γ : Type} [CommRing A] [CommRing R] [Group Γ] (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) : Prop :=
  ∀ (M N L : Type) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup L] [Module A L]
    (φ : M →ₗ[A] N) (ψ : N →ₗ[A] L), Finite N → Function.Injective φ → Function.Surjective ψ →
    Function.Exact φ ψ → Function.Injective (fm F φ) ∧ Function.Surjective (fm F ψ) ∧ Function.Exact (fm F φ) (fm F ψ)

section
variable {O A Γ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] {U : Ultrafilter ℕ} {R₀ : ℕ → Type}
  [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)]
def TensorExtensionRing (O A : Type) [CommRing O] [CommRing A] [Algebra O A] (R₀ : Type) [CommRing R₀] [Algebra O R₀] : Type := R₀ ⊗[O] A
instance (R₀ : Type) [CommRing R₀] [Algebra O R₀] : CommRing (TensorExtensionRing O A R₀) := inferInstanceAs (CommRing (R₀ ⊗[O] A))
def TensorExtensionRing.inl (O A : Type) [CommRing O] [CommRing A] [Algebra O A] (R₀ : Type) [CommRing R₀] [Algebra O R₀] : R₀ →+* TensorExtensionRing O A R₀ :=
  (Algebra.TensorProduct.includeLeftRingHom : R₀ →+* R₀ ⊗[O] A)
def TensorExtensionRing.inr (O A : Type) [CommRing O] [CommRing A] [Algebra O A] (R₀ : Type) [CommRing R₀] [Algebra O R₀] : A →+* TensorExtensionRing O A R₀ :=
  (Algebra.TensorProduct.includeRight : A →ₐ[O] R₀ ⊗[O] A).toRingHom
def TensorExtensionRing.aug (R₀ : Type) [CommRing R₀] [Algebra O R₀] (ε : A →ₐ[O] O) : TensorExtensionRing O A R₀ →+* R₀ :=
  (Algebra.TensorProduct.lift (AlgHom.id O R₀) ((Algebra.ofId O R₀).comp ε) fun _ _ => Commute.all _ _).toRingHom
abbrev underlyingModuleFunctor (O : Type) [CommRing O] {A : Type} [CommRing A] [Algebra O A] : ModuleCat.{0} A ⥤ ModuleCat.{0} O :=
  ModuleCat.restrictScalars (algebraMap O A)
structure IsExt (𝒳₀ : PrimeToPFunctor O Γ U R₀) (𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n))
    (e : ∀ n M, ((𝒳.F n).obj M).V →+ ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).obj M).V) : Prop where
  s₀ : ∀ n, 𝒳₀.s n = algebraMap O (R₀ n)
  s₁ : ∀ n, 𝒳.s n = TensorExtensionRing.inr O A (R₀ n)
  kap : 𝒳.κ = 𝒳₀.κ
  le : 𝒳₀.I.map (algebraMap O A) ≤ 𝒳.I
  bij : ∀ n (M : ModuleCat.{0} A), (𝒳.I ^ 𝒳.κ n • ⊤ : Submodule A M) = ⊥ → Function.Bijective (e n M)
  act : ∀ n M γ v, e n M (((𝒳.F n).obj M).ρ γ v) = ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).obj M).ρ γ (e n M v)
  lin : ∀ n M (r : R₀ n) v, e n M (TensorExtensionRing.inl O A (R₀ n) r • v) = r • e n M v
  nat : ∀ n {M N} (f : M ⟶ N) v, e n N (((𝒳.F n).map f).hom v) = ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).map f).hom (e n M v)
end

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {Γ : Type} [Group Γ]
structure RepTower.Hom (𝒩 𝒩' : RepTower R Γ) : Type where
  σ : ℕ → ℕ
  mono : Monotone σ
  f : ∀ n i, 𝒩.N n (σ i) ⟶ 𝒩'.N n i
  comm : ∀ n {i i' : ℕ} (h : i ≤ i') v, (f n i).hom ((𝒩.tr n (mono h)).hom v) = (𝒩'.tr n h).hom ((f n i').hom v)
def RepTower.Hom.cy {Y : Type} [MulAction Γ Y] {𝒩 𝒩' : RepTower R Γ} (φ : 𝒩.Hom 𝒩') {𝒜 ℬ 𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y}
    (hA : ∀ A, 𝒜'.mem A → 𝒜.mem A) (hB : ∀ A, 𝒜'.mem A → ℬ'.mem A → ℬ.mem A) : (𝒩.cy 𝒜 ℬ).Hom (𝒩'.cy 𝒜' ℬ') where
  σ := φ.σ
  mono := φ.mono
  f n i := cyM (IntegralDuality.Mor.ofLe hA hB) (φ.f n i)
  comm n _ _ h j v := Subtype.ext (funext fun y => by
    show (if 𝒜'.fr.mem (Set.range y) then (φ.f n _).hom (if 𝒜.fr.mem (Set.range y) then (𝒩.tr n (φ.mono h)).hom (v.1 y) else 0) else 0) =
      if 𝒜'.fr.mem (Set.range y) then (𝒩'.tr n h).hom (if 𝒜'.fr.mem (Set.range y) then (φ.f n _).hom (v.1 y) else 0) else 0
    by_cases h' : 𝒜'.fr.mem (Set.range y)
    · rw [if_pos h', if_pos h', if_pos h', if_pos (show 𝒜.fr.mem (Set.range y) from hA _ h')]; exact φ.comm n h _
    · rw [if_neg h', if_neg h'])
def RepTower.idH (𝒩 : RepTower R Γ) : 𝒩.Hom 𝒩 := ⟨id, monotone_id, fun _ _ => 𝟙 _, fun _ _ _ _ _ => rfl⟩
def RepTower.restrictTowerAlongHom {Γ' : Type} [Group Γ'] (𝒩 : RepTower R Γ) (π : Γ' →* Γ) : RepTower R Γ' where
  N n i := Rep.res π (𝒩.N n i)
  tr n _ _ h := (Rep.resFunctor π).map (𝒩.tr n h)
  tr_id := 𝒩.tr_id
  tr_tr := 𝒩.tr_tr
def RepTower.pull {Γ' Y Y' : Type} [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y} {𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ' Y'}
    (𝒩 : RepTower R Γ) (m : IntegralDuality.Mor 𝒜' ℬ' 𝒜 ℬ) : (𝒩.cy 𝒜 ℬ).Hom ((𝒩.restrictTowerAlongHom m.φ).cy 𝒜' ℬ') where
  σ := id
  mono := monotone_id
  f n i := cyM m (𝟙 _)
  comm n _ _ h j v := Subtype.ext (funext fun y => by
    show (if 𝒜'.fr.mem (Set.range y) then (if 𝒜.fr.mem (Set.range fun i => m.fr.ψ (y i)) then
        (𝒩.tr n h).hom (v.1 fun i => m.fr.ψ (y i)) else 0) else 0) =
      if 𝒜'.fr.mem (Set.range y) then (𝒩.tr n h).hom (if 𝒜'.fr.mem (Set.range y) then v.1 fun i => m.fr.ψ (y i) else 0) else 0
    by_cases h' : 𝒜'.fr.mem (Set.range y)
    · have := m.fr.hA _ h'
      rw [← Set.range_comp] at this
      rw [if_pos h', if_pos h', if_pos h', if_pos (show 𝒜.fr.mem (Set.range fun i => m.fr.ψ (y i)) from this)]
    · rw [if_neg h', if_neg h'])
def ComplexTower₂.kos (T : ComplexTower₂ R) : List (∀ n, R n) → ComplexTower₂ R
  | [] => T
  | θ :: l => (ComplexTower₂.kos T l).cone θ
end

section
variable {A Γ 𝒢 σ : Type} [CommRing A] [Group Γ] [Group 𝒢] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
def IsTowerHomOfModuleMap (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) {M N : ProfiniteCoefficientModule A P.Δ} (f : M.X →ₗ[A] N.X) (φ : (𝒳.tw P M).Hom (𝒳.tw P N)) : Prop :=
  Tendsto φ.σ atTop atTop ∧ ∀ i, ∃ h : M.F (φ.σ i) ≤ (N.F i).comap f, ∀ n (v : IndS P (𝒳.F n) (M.q (φ.σ i))) g,
    (show IndS P (𝒳.F n) (N.q i) from (φ.f n i).hom v).1 g = fm (𝒳.F n) (Submodule.mapQ _ _ f h) (v.1 g)
def IsTowerHomOfNatMap {𝒳 𝒴 : PrimeToPFunctor A Γ U R} (P : HeckeMonoidDatum Γ 𝒢 σ) (M : ProfiniteCoefficientModule A P.Δ) (τ : 𝒳.Nat 𝒴) (φ : (𝒳.tw P M).Hom (𝒴.tw P M)) : Prop :=
  ∃ h : φ.σ = id, ∀ n i (v : IndS P (𝒳.F n) (M.q i)) (v' : IndS P (𝒳.F n) (M.q (φ.σ i))), HEq v v' → ∀ g,
    (show IndS P (𝒴.F n) (M.q i) from (φ.f n i).hom v').1 g = ((τ n).app _).hom (v.1 g)
def HeckeMonoidDatum.comapGlobalGroup {Γ' : Type} [Group Γ'] (P : HeckeMonoidDatum Γ 𝒢 σ) (π : Γ' →* Γ) : HeckeMonoidDatum Γ' 𝒢 σ := { P with ι := P.ι.comp π }
end
end Classicality
end
end
