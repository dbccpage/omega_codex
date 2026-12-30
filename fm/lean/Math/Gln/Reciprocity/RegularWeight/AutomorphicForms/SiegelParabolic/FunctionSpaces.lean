import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.Statements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
section

open ChangeOfWeight Filter CategoryTheory IsDedekindDomain NumberField
open NormFunctor (ratioNormIdeal diamondAugmentationIdeal diamondEliminationIdeal GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi fixedVectors₂ hkG diamondElementPi piQ permElementPi weylProductAction HyperspecialFactorData TaylorWilesLocalData₂)
open NormFunctor.DiamondLaurentRing (DiamondLaurentAlgebra diamondLaurentDeltaUnit tUnit rAct)
open ArithmeticGroupCohomology (Level)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
section
variable {S T ℋ : Type} [CommRing S] [CommRing T] [Algebra S T] [Group ℋ] (Z : Type) [MulAction ℋ Z]
  (X : Type) [AddCommGroup X] [Module S X]
def trZ : MonoidAlgebra S ℋ →ₐ[S] Module.End S (Z → X) := MonoidAlgebra.lift S _ ℋ
  { toFun := fun h => LinearMap.funLeft S X (h⁻¹ • ·)
    map_one' := by ext f g; simp
    map_mul' := fun a b => by ext f g; simp [LinearMap.funLeft, mul_smul] }
variable {Z X} in
theorem translate_single₂ (h : ℋ) (c : S) (f : Z → X) (z : Z) : trZ Z X (MonoidAlgebra.single h c) f z = c • f (h⁻¹ • z) := by
  simp [trZ, LinearMap.funLeft]
variable (S) in
def subZ (K : Subgroup ℋ) : Submodule S (Z → X) := ⨅ x ∈ (Level.triv S K).ideal, LinearMap.ker (trZ Z X x)
variable {Z X} in
theorem mem_subZ_iff_translate_eq_zero {K : Subgroup ℋ} {f : Z → X} : f ∈ subZ S Z X K ↔ ∀ x ∈ (Level.triv S K).ideal, trZ Z X x f = 0 := by
  simp [subZ]
variable {K : Subgroup ℋ} (a : (Level.triv S K).Act T)
variable {Z X} in
theorem translate_congr_of_sub_mem {x y : MonoidAlgebra S ℋ} (h : x - y ∈ (Level.triv S K).ideal) {f : Z → X} (hf : f ∈ subZ S Z X K) :
    trZ Z X x f = trZ Z X y f := by
  have := mem_subZ_iff_translate_eq_zero.1 hf _ h
  rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
def invariantFunctionsEndHom : T →ₐ[S] Module.End S (subZ S Z X K) where
  toFun t := (trZ Z X (a.op t)).restrict fun _ hf => mem_subZ_iff_translate_eq_zero.2 fun x hx => by
    rw [← Module.End.mul_apply, ← map_mul]; exact mem_subZ_iff_translate_eq_zero.1 hf _ (a.mem t x hx)
  map_add' s t := LinearMap.ext fun f => Subtype.ext ((translate_congr_of_sub_mem (a.add s t) f.2).trans (by simp))
  map_mul' s t := LinearMap.ext fun f => Subtype.ext ((translate_congr_of_sub_mem (a.mul s t) f.2).trans (by simp))
  commutes' s := LinearMap.ext fun f => Subtype.ext ((translate_congr_of_sub_mem (a.alg s) f.2).trans (by rw [AlgHom.commutes]; rfl))
  map_one' := LinearMap.ext fun f => Subtype.ext
    ((translate_congr_of_sub_mem (y := 1) (by have := a.alg 1; rwa [map_one, map_one] at this) f.2).trans (by simp))
  map_zero' := LinearMap.ext fun f => Subtype.ext ((translate_congr_of_sub_mem (y := 0) (by simpa using a.alg 0) f.2).trans (by simp))
def EquivariantFunctions (_a : (Level.triv S K).Act T) (Z : Type) [MulAction ℋ Z] (X : Type) [AddCommGroup X] [Module S X] : Type := subZ S Z X K
instance : AddCommGroup (EquivariantFunctions a Z X) := inferInstanceAs (AddCommGroup (subZ S Z X K))
instance : Module T (EquivariantFunctions a Z X) := Module.compHom (subZ S Z X K) (invariantFunctionsEndHom Z X a).toRingHom
variable {a Z X} in
def EquivariantFunctions.val (f : EquivariantFunctions a Z X) : Z → X := Subtype.val f
end

section
variable {S T Γ 𝒬 ℋ : Type} [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒬] [Group ℋ] {K : Subgroup ℋ}
structure IsFn (a : (Level.triv S K).Act T) (Z : Type) [MulAction ℋ Z] [MulAction Γ Z] (j : 𝒬 →* ℋ)
    (𝒩 : ModuleCat.{0} S ⥤ Rep.{0} T (Γ × 𝒬)) (e : ∀ X, (𝒩.obj X).V ≃ₗ[T] EquivariantFunctions a Z X) : Prop where
  act : ∀ X γ h f z, (e X ((𝒩.obj X).ρ (γ, h) f)).val z = (e X f).val (γ⁻¹ • (j h)⁻¹ • z)
  nat : ∀ {X Y} (φ : X ⟶ Y) f z, (e Y ((𝒩.map φ).hom f)).val z = φ.hom ((e X f).val z)
end

section
variable {F : Type} [Field F] [NumberField F] {q : ℕ} (w : Fin q → HeightOneSpectrum (𝓞 F)) (m : ℕ)
abbrev PlaceRankIndex (q m : ℕ) : Type := Fin q × Fin m
instance (q m : ℕ) : MulAction (NormFunctor.WQ q m) (PlaceRankIndex q m) := weylProductAction q m
def LevelLaurentRing (T : Type) [CommRing T] (q m M : ℕ) : Type := DiamondLaurentAlgebra T (PlaceRankIndex q m) M
instance (T : Type) [CommRing T] (q m M : ℕ) : CommRing (LevelLaurentRing T q m M) := inferInstanceAs (CommRing (DiamondLaurentAlgebra T (PlaceRankIndex q m) M))
instance (T : Type) [CommRing T] (q m M : ℕ) : Algebra T (LevelLaurentRing T q m M) := inferInstanceAs (Algebra T (DiamondLaurentAlgebra T (PlaceRankIndex q m) M))
instance (T : Type) [CommRing T] (q m M : ℕ) : MulSemiringAction (NormFunctor.WQ q m) (LevelLaurentRing T q m M) := rAct (NormFunctor.WQ q m)
def laurentDeltaUnit (T : Type) [CommRing T] (q m M : ℕ) (z : PlaceRankIndex q m) : (LevelLaurentRing T q m M)ˣ := diamondLaurentDeltaUnit z
def levelLaurentUnit (T : Type) [CommRing T] (q m M : ℕ) (z : PlaceRankIndex q m) : (LevelLaurentRing T q m M)ˣ := tUnit z
variable {w m} {S T Γ : Type} [CommRing S] [CommRing T] [Algebra S T] [Group Γ] {M : ℕ} (ϖ u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ)
abbrev auxiliaryPlacesRep (N : Rep.{0} T (Γ × GQ w m)) : Representation T (GQ w m) N.V := N.ρ.comp (MonoidHom.inr _ _)
abbrev LvT (S T Γ : Type) [CommRing S] [CommRing T] [Algebra S T] [Group Γ] (q m M : ℕ) : Type 1 :=
  IwahoriLevelFunctor S (LevelLaurentRing T q m M) Γ (PlaceRankIndex q m) (NormFunctor.WQ q m) ((algebraMap T (LevelLaurentRing T q m M)).comp (algebraMap S T)) M (laurentDeltaUnit T q m M)
structure IsAuxiliaryLevel (𝒩 : ModuleCat.{0} S ⥤ Rep.{0} T (Γ × GQ w m)) (L : LvT S T Γ q m M)
    (e : ∀ X, (L.C.obj X).V →+ (𝒩.obj X).V) : Prop where
  inj : ∀ X, Function.Injective (e X)
  rng : ∀ X y, y ∈ Set.range (e X) ↔ y ∈ fixedVectors₂ (auxiliaryPlacesRep (𝒩.obj X)) (IwahoriPowerSubgroupPi w m M)
  nat : ∀ {X Y} (φ : X ⟶ Y) x, e Y ((L.C.map φ).hom x) = (𝒩.map φ).hom (e X x)
  act : ∀ X γ x, e X ((L.C.obj X).ρ γ x) = (𝒩.obj X).ρ (γ, 1) (e X x)
  sca : ∀ X (c : T) x, e X (algebraMap T (LevelLaurentRing T q m M) c • x) = c • e X x
  dia : ∀ X z x, e X ((laurentDeltaUnit T q m M z : LevelLaurentRing T q m M) • x) = auxiliaryPlacesRep (𝒩.obj X) (diamondElementPi u z) (e X x)
  upOperator : ∀ X (z : PlaceRankIndex q m) x, e X ((∏ i ∈ TameTaylorWilesSystems.firstS m (z.2.val + 1), (levelLaurentUnit T q m M (z.1, i) : LevelLaurentRing T q m M)) • x) =
    hkG (auxiliaryPlacesRep (𝒩.obj X)) (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) (piQ ϖ z.1 (TameTaylorWilesSystems.firstS m (z.2.val + 1))) (e X x)
  weylOperator₃ : ∀ σ X x, e X (L.s σ X x) = hkG (auxiliaryPlacesRep (𝒩.obj X)) (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) (permElementPi σ) (e X x)
end

end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial
open NormFunctor (ratioNormIdeal diamondAugmentationIdeal diamondEliminationIdeal)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
section
variable {A R Γ ι : Type} [CommRing A] [CommRing R] [Group Γ]
def relationIdealOn (δ : ι → Rˣ) (P : ι → R) (S : Set ι) : Ideal R := Ideal.span ((fun l => (δ l : R) - 1 - P l) '' S)
def CTv (C : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (M : ℕ) (δ : ι → Rˣ) (P : ι → R) : Prop := ∃ y : ι → R,
  ∀ (X : ModuleCat.{0} A), Finite X → (∀ l (v : (C.obj X).V), (y l * (1 + P l)) • v = v ∧ (δ l * y l) ^ M • v = v) ∧
    ∀ (S : Set ι) (l : ι), l ∉ S → ∀ v : (C.obj X).V ⧸ (relationIdealOn δ P S • ⊤ : Submodule R (C.obj X).V),
      (((δ l : R) * y l - 1) • v = 0 → ∃ v', v = (∑ i ∈ Finset.range M, ((δ l : R) * y l) ^ i) • v') ∧
      ((∑ i ∈ Finset.range M, ((δ l : R) * y l) ^ i) • v = 0 → ∃ v', v = ((δ l : R) * y l - 1) • v')
end
section
variable {A Γ ι : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
structure IsElim (𝒞 ℰ : PrimeToPFunctor A Γ U R) (M : ℕ → ℕ) (δ : ∀ n, ι → (R n)ˣ) (P : ∀ n, ι → R n) : Prop where
  s : ℰ.s = 𝒞.s
  I : ℰ.I = 𝒞.I
  κ : ℰ.κ = 𝒞.κ
  F : ∀ n, ℰ.F n = 𝒞.F n ⋙ idealQuotientRepFunctor (diamondEliminationIdeal (δ n) (P n))
  ct : ∀ n, CTv (𝒞.F n) (M n) (δ n) (P n)
variable {W : Type} [Group W] [Fintype W] [∀ n, MulSemiringAction W (R n)]
structure IsNorm (ℰ : PrimeToPFunctor A Γ U R) (𝒟 : PrimeToPFunctor A Γ U fun n => InvariantRing (R n) W) (s : ∀ n, W → ∀ X, ((ℰ.F n).obj X).V →+ ((ℰ.F n).obj X).V)
    (i : ∀ n X, ((𝒟.F n).obj X).V →+ ((ℰ.F n).obj X).V) : Prop where
  hs : ∀ n a, InvariantRing.val _ W (𝒟.s n a) = ℰ.s n a
  I : 𝒟.I = ℰ.I
  κ : 𝒟.κ = ℰ.κ
  s_nat : ∀ n w {X Y} (f : X ⟶ Y) v, s n w Y (((ℰ.F n).map f).hom v) = ((ℰ.F n).map f).hom (s n w X v)
  s_rho : ∀ n w X γ v, s n w X (((ℰ.F n).obj X).ρ γ v) = ((ℰ.F n).obj X).ρ γ (s n w X v)
  s_smul : ∀ n w X (r : R n) v, s n w X (r • v) = (w • r) • s n w X v
  s_one : ∀ n X v, s n 1 X v = v
  s_mul : ∀ n w w' X v, s n w X (s n w' X v) = s n (w * w') X v
  inj : ∀ n X, Function.Injective (i n X)
  rng : ∀ n X v, v ∈ Set.range (i n X) ↔ ∃ x, ∑ w, s n w X x = v
  nat : ∀ n {X Y} (f : X ⟶ Y) v, i n Y (((𝒟.F n).map f).hom v) = ((ℰ.F n).map f).hom (i n X v)
  rho : ∀ n X γ v, i n X (((𝒟.F n).obj X).ρ γ v) = ((ℰ.F n).obj X).ρ γ (i n X v)
  lin : ∀ n X (r : InvariantRing (R n) W) v, i n X (r • v) = InvariantRing.val _ W r • i n X v
def upW (W σ : Type) [Group W] (R : ℕ → Type) [∀ n, CommRing (R n)] [∀ n, MulSemiringAction W (R n)] :
    (∀ n, MvPolynomial σ (InvariantRing (R n) W)) →+* ∀ n, MvPolynomial σ (R n) :=
  RingHom.pi fun n => (MvPolynomial.map (InvariantRing.val (R n) W)).comp (Pi.evalRingHom _ n)
end
def KillsAllFiniteCohomology {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
    [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (j : ℕ) (b : ∀ n, R n) : Prop :=
  ∀ M : ProfiniteCoefficientModule A P.Δ, 𝒳.Sees M → ((𝒳.tw P M).cy 𝒜 ℬ).KillsCohomology₂ U j (cR σ b)
def FibSh {A Γ 𝒢 σ : Type} [CommRing A] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ) (a : σ) (ϖ : A) (M : ProfiniteCoefficientModule A P.Δ) : Prop :=
  (∀ v : M.X, ϖ • v = 0 → v = 0) ∧ ∀ i, ∃ k : ℕ, (∀ v, ϖ ^ k • v ∈ M.F i) ∧ (∀ v ∈ M.F i, ∃ v', M.act (P.t a) v = ϖ ^ k • v') ∧
    ∀ i', ∃ i'', ∀ v, ϖ ^ k • v ∈ M.F i'' → v ∈ M.F i'

namespace T
def TwMaps : Prop := ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ =>
  (∀ M : ProfiniteCoefficientModule A P.Δ, 𝒳.Sees M → ((𝒳.tw P M).cy 𝒜 ℬ).Onto U ∧ (∀ x ∈ 𝒳.I, ((𝒳.tw P M).cy 𝒜 ℬ).Nil U (𝒳.cA σ x)) ∧
    (∀ i i' (h : i ≤ i'), ∀ᶠ n in (U : Filter ℕ), Function.Surjective ((𝒳.tw P M).tr n h).hom) ∧
    ∀ (𝒞 : IntegralDuality.InvariantDownwardFamily Γ Y) (h : ℬ.FamilyLe 𝒜) (h' : 𝒞.FamilyLe ℬ),
      ComplexTower₂.Ses U (((𝒳.tw P M).idH).cy (𝒜 := 𝒜) (ℬ := ℬ) (𝒜' := 𝒜) (ℬ' := 𝒞) (fun _ a => a) fun A _ a => h' A a)
        (((𝒳.tw P M).idH).cy (𝒜 := 𝒜) (ℬ := 𝒞) (𝒜' := ℬ) (ℬ' := 𝒞) h fun _ _ a => a)) ∧
  (∀ (M N : ProfiniteCoefficientModule A P.Δ) (f : ProfiniteCoefficientModule.Hom M N), ∃ φ, IsTowerHomOfModuleMap 𝒳 P f.1 φ) ∧
  (∀ (M N L : ProfiniteCoefficientModule A P.Δ) (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N L) φ ψ, 𝒳.Sees N → ProfiniteCoefficientModule.Ses f g → IsTowerHomOfModuleMap 𝒳 P f.1 φ → IsTowerHomOfModuleMap 𝒳 P g.1 ψ →
    𝒳.Sees M ∧ 𝒳.Sees L ∧ ComplexTower₂.Ses U (φ.cy (𝒜 := 𝒜) (ℬ := ℬ) (fun _ a => a) fun _ _ a => a) (ψ.cy (𝒜 := 𝒜) (ℬ := ℬ) (fun _ a => a) fun _ _ a => a)) ∧
  (∀ (M : ProfiniteCoefficientModule A P.Δ) (x : A) φ, IsTowerHomOfModuleMap 𝒳 P (x • LinearMap.id : M.X →ₗ[A] M.X) φ → ∀ i i' (h₁ : φ.σ i ≤ i')
    (h₂ : i ≤ i') n v, (φ.f n i).hom (((𝒳.tw P M).tr n h₁).hom v) = 𝒳.cA σ x n • ((𝒳.tw P M).tr n h₂).hom v) ∧
  ∀ (𝒴 : PrimeToPFunctor A Γ U R) (τ : 𝒳.Nat 𝒴) (M : ProfiniteCoefficientModule A P.Δ), ∃ φ, IsTowerHomOfNatMap P M τ φ
def ExtEx : Prop := ∀ (O A Γ : Type) [CommRing O] [CommRing A] [Algebra O A] [Group Γ] (U : Ultrafilter ℕ) (R₀ : ℕ → Type)
  [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] (𝒳₀ : PrimeToPFunctor O Γ U R₀) (I : Ideal A), (∀ n, 𝒳₀.s n = algebraMap O (R₀ n)) →
  𝒳₀.I.map (algebraMap O A) ≤ I → ∃ (𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)) (e : _), 𝒳.I = I ∧ IsExt 𝒳₀ 𝒳 e
def VShift : Prop := ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒞 P 𝒜 ℬ => ∀ (ι : Type) [Fintype ι] (ℰ : PrimeToPFunctor A Γ U R) (M : ℕ → ℕ) δ Pl
  (g : ∀ n, R n) (q D : ℕ), IsElim (ι := ι) 𝒞 ℰ M δ Pl →
  ((∀ j < q, KillsAllFiniteCohomology 𝒞 P 𝒜 ℬ j g) → ∀ j < q, KillsAllFiniteCohomology ℰ P 𝒜 ℬ j (g ^ (q + 1) ^ Fintype.card ι)) ∧
  ((∀ j > D, KillsAllFiniteCohomology ℰ P 𝒜 ℬ j 1) → (∀ j > D, KillsAllFiniteCohomology 𝒞 P 𝒜 ℬ j 1) → (∀ j > q, KillsAllFiniteCohomology 𝒞 P 𝒜 ℬ j g) →
    ∀ j > q, KillsAllFiniteCohomology ℰ P 𝒜 ℬ j (g ^ (D + 1) ^ Fintype.card ι))
def NormsTransferKilling : Prop := ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ ℰ P 𝒜 ℬ => ∀ (W : Type) [Group W] [Fintype W] [∀ n, MulSemiringAction W (R n)]
  (𝒟 : PrimeToPFunctor A Γ U fun n => InvariantRing (R n) W) s i (M : ProfiniteCoefficientModule A P.Δ) (θ : List (∀ n, MvPolynomial σ (InvariantRing (R n) W))) (j : ℕ), IsNorm ℰ 𝒟 s i →
  (∀ b, (((ℰ.tw P M).cy 𝒜 ℬ).kos (θ.map (upW W σ R))).KillsCohomology₂ U j (upW W σ R b) →
    (((𝒟.tw P M).cy 𝒜 ℬ).kos θ).KillsCohomology₂ U j ((Fintype.card W : ∀ n, MvPolynomial σ (InvariantRing (R n) W)) * b)) ∧
  (∀ b (f : ∀ n, R n), (∀ n, ∃ (r : ℕ) (x y : Fin r → R n), ∀ w : W, ∑ k, x k * w • y k = if w = 1 then f n else 0) →
    (((𝒟.tw P M).cy 𝒜 ℬ).kos θ).KillsCohomology₂ U j b → (((ℰ.tw P M).cy 𝒜 ℬ).kos (θ.map (upW W σ R))).KillsCohomology₂ U j (cR σ f * upW W σ R b)) ∧
  ∀ (b : ∀ n, MvPolynomial σ (R n)) (w : W), (((ℰ.tw P M).cy 𝒜 ℬ).kos (θ.map (upW W σ R))).KillsCohomology₂ U j b →
    (((ℰ.tw P M).cy 𝒜 ℬ).kos (θ.map (upW W σ R))).KillsCohomology₂ U j fun n => MvPolynomial.map (MulSemiringAction.toRingHom W (R n) w) (b n)
def KoszulFamilyChange : Prop := ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒞 P 𝒜 ℬ => ∀ (ι : Type) [Fintype ι] (ℰ ℰ' : PrimeToPFunctor A Γ U R) (M : ℕ → ℕ) δ
  (Pl Pl' : ∀ n, ι → R n) (N : ProfiniteCoefficientModule A P.Δ) (φ : List (∀ n, R n)) (θ : List (∀ n, MvPolynomial σ (R n))) (D : ℕ), 𝒞.Sees N →
  IsElim 𝒞 ℰ M δ Pl → IsElim 𝒞 ℰ' M δ Pl' → (∀ (S : Set ι) n, CTv (𝒞.F n) (M n) (δ n) fun l => if l ∈ S then Pl n l else Pl' n l) →
  (∀ n l, Pl n l - Pl' n l ∈ Ideal.span {x | ∃ y ∈ φ, y n = x}) → (∀ j > D, KillsAllFiniteCohomology 𝒞 P 𝒜 ℬ j 1) → (∀ j > D, KillsAllFiniteCohomology ℰ P 𝒜 ℬ j 1) →
  ∃ e : ℕ, ∀ b, (∀ j, (((ℰ'.tw P N).cy 𝒜 ℬ).kos (φ.map (cR σ) ++ θ)).KillsCohomology₂ U j b) →
    ∀ j, (((ℰ.tw P N).cy 𝒜 ℬ).kos (φ.map (cR σ) ++ θ)).KillsCohomology₂ U j (b ^ e)
def KoszulNakayama : Prop := ForallRingSeqUltrafilter fun R _ U => ∀ (T : ComplexTower₂ R) (φ : List (∀ n, R n)) (z : Ideal (∀ n, R n)), z.IsPrime →
  (∀ x ∈ φ, ∃ b ∉ z, ∃ e : ℕ, ∀ j, T.KillsCohomology₂ U j (b * x ^ e)) → (T.OccursInCohomology U z ↔ (T.kos φ).OccursInCohomology U z)
def Lev : Prop := TowerLongExactSequence → TwLaw → TwMaps → Coef → ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ => ∀ (M : ProfiniteCoefficientModule A P.Δ) (a : σ) (ϖ u : A) (D : ℕ)
  (θ : List (∀ n, MvPolynomial σ (R n))), 𝒳.Sees M → FinAll 𝒳 P 𝒜 ℬ D → FibSh P a ϖ M → ∀ b,
  (∀ j (x : ((((𝒳.tw P M).cy 𝒜 ℬ).cone (uX R a - 𝒳.cA σ u)).kos θ).L U j), b • x = 0) →
  ∀ j, ((((𝒳.tw P M).cy 𝒜 ℬ).cone (uX R a - 𝒳.cA σ u)).kos θ).KillsCohomology₂ U j (b ^ 2 * 𝒳.cA σ u ^ (2 ^ (θ.length + 1)))
def Five : Prop := ∀ (A R Γ : Type) [CommRing A] [CommRing R] [Group Γ] (F F' : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (τ : F ⟶ F') (ϖ : A)
  (k : ℕ), ϖ ^ k = 0 → ExF F → ExF F' → (∀ X : ModuleCat.{0} A, Finite X → (∀ v : X, ϖ • v = 0) → Function.Bijective (τ.app X).hom) →
  ∀ X : ModuleCat.{0} A, Finite X → Function.Bijective (τ.app X).hom
def Devis : Prop := ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ =>
  (∀ D, (∀ M : FiniteCoefficientModule A P.bare.Δ, (𝒳.I • ⊤ : Submodule A M.X) = ⊥ → ∀ j, (∃ c : ℕ, ∀ᶠ n in (U : Filter ℕ),
      Finite (ComplexCohomology (cyC 𝒜 ℬ (indRep P.bare (𝒳.F n) M)) j) ∧ Nat.card (ComplexCohomology (cyC 𝒜 ℬ (indRep P.bare (𝒳.F n) M)) j) ≤ c) ∧
      (D < j → ∀ᶠ n in (U : Filter ℕ), Subsingleton (ComplexCohomology (cyC 𝒜 ℬ (indRep P.bare (𝒳.F n) M)) j))) → FinAll 𝒳 P 𝒜 ℬ D) ∧
  ∀ (𝒴 : PrimeToPFunctor A Γ U R) (τ : 𝒳.Nat 𝒴) (M : ProfiniteCoefficientModule A P.Δ) φ, 𝒴.I = 𝒳.I → 𝒳.Sees M → IsTowerHomOfNatMap P M τ φ →
    (∀ (N : ProfiniteCoefficientModule A P.bare.Δ) ψ, (𝒳.I • ⊤ : Submodule A N.X) = ⊥ → IsTowerHomOfNatMap P.bare N τ ψ →
      (ψ.cy (𝒜 := 𝒜) (ℬ := ℬ) (fun _ a => a) fun _ _ a => a).IsEventualQuasiIso U) →
    (φ.cy (𝒜 := 𝒜) (ℬ := ℬ) (fun _ a => a) fun _ _ a => a).IsEventualQuasiIso U
end T
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial IsDedekindDomain NumberField
open NormFunctor (ratioNormIdeal diamondAugmentationIdeal diamondEliminationIdeal GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi fixedVectors₂ hkG diamondElementPi piQ permElementPi HyperspecialFactorData TaylorWilesLocalData₂ IsSys)
open ArithmeticGroupCohomology (Level)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
structure AuxiliaryLocalData (F : Type) [Field F] [NumberField F] (l q : ℕ) (U : Ultrafilter ℕ) : Type where
  κ : ℕ → ℕ
  lim : Tendsto κ (U : Filter ℕ) atTop
  w : ℕ → Fin q → HeightOneSpectrum (𝓞 F)
  π : ∀ n i, (TameTaylorWilesSystems.Fv (w n i))ˣ
  u : ∀ n i, (TameTaylorWilesSystems.Fv (w n i))ˣ
  tw : ∀ n i, TaylorWilesLocalData₂ (l ^ n) (π n i) (u n i)
def IsPrincipalCongruence {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)} (g : GQ w m) : Prop :=
  ∀ i a b, Valued.v ((g i).val a b - (1 : Matrix (Fin m) (Fin m) _) a b) < 1
section
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} (Λ : AuxiliaryLocalData F l q U) (m : ℕ)
structure GlobalLevelData (ℋ : Type) [Group ℋ] : Type 1 where
  K : Subgroup ℋ
  D : ∀ n, HyperspecialFactorData (Λ.w n) m ℋ K
  I : ℕ → Type
  X : ∀ n, I n → Multiset ℋ
  away : ∀ n i, ∀ x ∈ X n i, (D n).p x = 1
  sys : ∀ n (S : Type) [CommRing S], ∃ a : (Level.triv S ((D n).lev ⊥)).Act (MvPolynomial (I n) S), IsSys a (X n)
variable {Λ m} {ℋ : Type} [Group ℋ] (𝒬 : GlobalLevelData Λ m ℋ)
def GlobalLevelData.Tame (Z : Type) [MulAction ℋ Z] : Prop := ∀ n (z : Z), ∀ k ∈ MaximalCompactAtQ (Λ.w n) m, ∀ x ∈ (𝒬.D n).lev ⊥,
  (𝒬.D n).j k • z = x • z → ∃ e : ℕ, e.Coprime l ∧ IsPrincipalCongruence (k ^ e)
variable {A : Type} [CommRing A] (J : Ideal A)
abbrev GlobalLevelData.T (n : ℕ) : Type := MvPolynomial (𝒬.I n) (A ⧸ J ^ Λ.κ n)
abbrev GlobalLevelData.R (n : ℕ) : Type := LevelLaurentRing (𝒬.T J n) q m (l ^ n)
abbrev GlobalLevelData.WeylInvariantLevelRing (n : ℕ) : Type := InvariantRing (𝒬.R J n) (NormFunctor.WQ q m)
def GlobalLevelData.δ (n : ℕ) : PlaceRankIndex q m → (𝒬.R J n)ˣ := laurentDeltaUnit _ q m _
def GlobalLevelData.t (n : ℕ) : PlaceRankIndex q m → (𝒬.R J n)ˣ := levelLaurentUnit _ q m _
def GlobalLevelData.o (n : ℕ) : A →+* 𝒬.R J n := (algebraMap (𝒬.T J n) _).comp (C.comp (Ideal.Quotient.mk _))
def GlobalLevelData.op (n : ℕ) (i : 𝒬.I n) : 𝒬.R J n := algebraMap (𝒬.T J n) _ (MvPolynomial.X i)
def GlobalLevelData.tW (n : ℕ) : 𝒬.T J n →+* 𝒬.WeylInvariantLevelRing J n := (algebraMap (𝒬.T J n) (𝒬.R J n)).codRestrict
  (FixedPoints.subring (𝒬.R J n) (NormFunctor.WQ q m)) fun c w => NormFunctor.DiamondLaurentRing.smul_alg (NormFunctor.WQ q m) w _
abbrev LaurentRingAtQ (O : Type) [CommRing O] (q m : ℕ) : Type := AddMonoidAlgebra O (PlaceRankIndex q m → ℤ)
variable {O : Type} [CommRing O] [Algebra O A]
def GlobalLevelData.laurentToHecke (n : ℕ) : LaurentRingAtQ O q m →+* 𝒬.R J n :=
  AddMonoidAlgebra.liftNCRingHom ((𝒬.o J n).comp (algebraMap O A)) ((Units.coeHom _).comp
    { toFun := fun e : Multiplicative (PlaceRankIndex q m → ℤ) => ∏ z, 𝒬.t J n z ^ Multiplicative.toAdd e z, map_one' := by simp
      map_mul' := fun x y => by simp [zpow_add, Finset.prod_mul_distrib] }) fun _ _ => Commute.all _ _
def GlobalLevelData.P {h : ℕ} (η : Fin h → A) (c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m) (n : ℕ) (z : PlaceRankIndex q m) : 𝒬.R J n :=
  ∑ a, 𝒬.o J n (η a) * 𝒬.laurentToHecke J n (c n z a)
def Eqv {O : Type} [CommRing O] {q m h : ℕ} (c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m) : Prop :=
  ∀ n (w : NormFunctor.WQ q m) z a, c n (w • z) a = AddMonoidAlgebra.mapDomain (fun e y => e (w⁻¹ • y)) (c n z a)
abbrev CoefficientReduction (Λ : AuxiliaryLocalData F l q U) (J : Ideal A) (n : ℕ) (X : ModuleCat.{0} A) : Type := (moduleReductionFunctor (J ^ Λ.κ n)).obj X
variable (Γ Z : Type) [Group Γ] [MulAction ℋ Z] [MulAction Γ Z]
structure IsC (𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)) (e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)) : Prop where
  I : 𝒞.I = J
  κ : 𝒞.κ = Λ.κ
  s : ∀ n, 𝒞.s n = 𝒬.o J n
  inj : ∀ n X, Function.Injective (e n X)
  rng : ∀ n X f, f ∈ Set.range (e n X) ↔ ∀ k ∈ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)), ∀ z, f (k • z) = f z
  nat : ∀ n {X Y} (φ : X ⟶ Y) x z, e n Y (((𝒞.F n).map φ).hom x) z = ((moduleReductionFunctor _).map φ).hom (e n X x z)
  act : ∀ n X γ x z, e n X (((𝒞.F n).obj X).ρ γ x) z = e n X x (γ⁻¹ • z)
  operatorDatum : ∀ n X i x z, e n X (𝒬.op J n i • x) z = ((𝒬.X n i).map fun h => e n X x (h⁻¹ • z)).sum
  dia : ∀ n X y x z, e n X ((𝒬.δ J n y : 𝒬.R J n) • x) z = e n X x (((𝒬.D n).j (diamondElementPi (Λ.u n) y))⁻¹ • z)
  upOperator : ∀ n X (y : PlaceRankIndex q m) x z (Y : Multiset ℋ), (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (piQ (Λ.π n) y.1 (TameTaylorWilesSystems.firstS m (y.2.val + 1))) Y →
    e n X ((∏ i ∈ TameTaylorWilesSystems.firstS m (y.2.val + 1), (𝒬.t J n (y.1, i) : 𝒬.R J n)) • x) z = (Y.map fun h => e n X x (h⁻¹ • z)).sum
variable {𝒬 J Γ Z}
def eliminationClass {𝒞 ℰ : PrimeToPFunctor A Γ U (𝒬.R J)} {M : ℕ → ℕ} {P : ∀ n, PlaceRankIndex q m → 𝒬.R J n} (h : IsElim 𝒞 ℰ M (𝒬.δ J) P) (n : ℕ) (X : ModuleCat.{0} A)
    (x : ((𝒞.F n).obj X).V) : ((ℰ.F n).obj X).V :=
  cast (by rw [h.F n]; rfl) (Submodule.Quotient.mk x : ((𝒞.F n).obj X).V ⧸ (diamondEliminationIdeal (𝒬.δ J n) (P n) • ⊤ : Submodule _ _))
structure CochainPackage (𝒬 : GlobalLevelData Λ m ℋ) (J : Ideal A) (Γ Z : Type) [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {h : ℕ} (η : Fin h → A)
    (c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m) : Type 1 where
  𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)
  e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)
  hC : IsC 𝒬 J Γ Z 𝒞 e
  ℰ : PrimeToPFunctor A Γ U (𝒬.R J)
  hE : IsElim 𝒞 ℰ (l ^ ·) (𝒬.δ J) (𝒬.P J η c)
  𝒟 : PrimeToPFunctor A Γ U (𝒬.WeylInvariantLevelRing J)
  s : ∀ n, NormFunctor.WQ q m → ∀ X, ((ℰ.F n).obj X).V →+ ((ℰ.F n).obj X).V
  i : ∀ n X, ((𝒟.F n).obj X).V →+ ((ℰ.F n).obj X).V
  hD : IsNorm ℰ 𝒟 s i
  weylOperator₃ : ∀ n σ X x x' (Y : Multiset ℋ), (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (permElementPi σ) Y →
    (∀ z, e n X x' z = (Y.map fun h => e n X x (h⁻¹ • z)).sum) → s n σ X (eliminationClass hE n X x) = eliminationClass hE n X x'
  g : ∀ n (X : ModuleCat.{0} A), ((𝒟.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)
  g_inj : ∀ n (X : ModuleCat.{0} A), Finite X → (∀ a (v : X), η a • v = 0) → Function.Injective (g n X) ∧
    ∀ f, f ∈ Set.range (g n X) ↔ ∀ k ∈ 𝒬.K, ∀ z, f (k • z) = f z
  g_val : ∀ n (X : ModuleCat.{0} A), Finite X → (∀ a (v : X), η a • v = 0) → ∀ v x (Y : Finset (GQ (Λ.w n) m)),
    (∀ k ∈ MaximalCompactAtQ (Λ.w n) m, ∃! y, y ∈ Y ∧ y⁻¹ * k ∈ IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) → (∀ y ∈ Y, y ∈ MaximalCompactAtQ (Λ.w n) m) →
    i n X v = ∑ σ, s n σ X (eliminationClass hE n X x) → ∀ z, g n X v z = ∑ y ∈ Y, e n X x (((𝒬.D n).j y)⁻¹ • z)
end

section
variable {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)]
structure SemilinearNatMap (𝒳 : PrimeToPFunctor A Γ U R) (𝒴 : PrimeToPFunctor A Γ U R') (G : ∀ n, R n → R' n → Prop)
    (τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V) : Prop where
  nat : ∀ n {X Y} (f : X ⟶ Y) v, τ n Y (((𝒳.F n).map f).hom v) = ((𝒴.F n).map f).hom (τ n X v)
  rho : ∀ n X γ v, τ n X (((𝒳.F n).obj X).ρ γ v) = ((𝒴.F n).obj X).ρ γ (τ n X v)
  lin : ∀ n X r r' v, G n r r' → τ n X (r • v) = r' • τ n X v
def CoeffwiseRelated (σ : Type) (G : ∀ n, R n → R' n → Prop) (b : ∀ n, MvPolynomial σ (R n)) (b' : ∀ n, MvPolynomial σ (R' n)) : Prop :=
  ∀ n d, G n (coeff d (b n)) (coeff d (b' n))
end

namespace T
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
def Slow {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} (Λ : AuxiliaryLocalData F l q U) (n₀ : ℕ → ℕ) : Prop :=
  ∀ n, Λ.κ n = 0 ∨ n₀ (Λ.κ n) ≤ n
def ForallFunctionSpaceSetting (Φ : ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (h : ℕ) (A : Type) [CommRing A] [Algebra (OE E) A] (J : Ideal A) (η : Fin h → A)
    (F : Type) [Field F] [NumberField F] (q m : ℕ) (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData F l q U) (ℋ Γ Z : Type) [Group ℋ] [Group Γ]
    [MulAction ℋ Z] [MulAction Γ Z], GlobalLevelData Λ m ℋ → Prop) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (h : ℕ), ∃ n₀ : ℕ → ℕ, ∀ (E : Cf l), FiniteDimensional ℚ_[l] E →
  ∀ (A : Type) [CommRing A] [Algebra (OE E) A] (J : Ideal A) (η : Fin h → A) (F : Type) [Field F] [NumberField F] (q m : ℕ)
    (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData F l q U) (ℋ Γ Z : Type) [Group ℋ] [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] [SMulCommClass Γ ℋ Z]
    (𝒬 : GlobalLevelData Λ m ℋ), (∀ a, η a ∈ J) → (∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ A o ∈ J) → 0 < m → Slow Λ n₀ → 𝒬.Tame Z →
    Φ l E h A J η F q m U Λ ℋ Γ Z 𝒬
def CEx : Prop := ForallFunctionSpaceSetting fun l _ E h A _ _ J η F _ _ q m U Λ ℋ Γ Z _ _ _ _ 𝒬 => ∃ 𝒞 e, IsC 𝒬 J Γ Z 𝒞 e
def EEx : Prop := ForallFunctionSpaceSetting fun l _ E h A _ _ J η F _ _ q m U Λ ℋ Γ Z _ _ _ _ 𝒬 => ∀ 𝒞 e, IsC 𝒬 J Γ Z 𝒞 e →
  ∀ c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ (OE E) q m, ∃ ℰ, IsElim 𝒞 ℰ (l ^ ·) (𝒬.δ J) (𝒬.P J η c)
def PackageExists : Prop := ForallFunctionSpaceSetting fun l _ E h A _ _ J η F _ _ q m U Λ ℋ Γ Z _ _ _ _ 𝒬 => ∀ 𝒞 e, IsC 𝒬 J Γ Z 𝒞 e →
  ∀ c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ (OE E) q m, Eqv c → ∃ Pk : CochainPackage 𝒬 J Γ Z η c, Pk.𝒞 = 𝒞 ∧ HEq Pk.e e
def SemilinearNatMapKilling : Prop := ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ => ∀ (R' : ℕ → Type) [∀ n, CommRing (R' n)] (𝒴 : PrimeToPFunctor A Γ U R') G τ τ'
  (c : ∀ n, R n) (M : ProfiniteCoefficientModule A P.Δ) (θ : List ((∀ n, MvPolynomial σ (R n)) × ∀ n, MvPolynomial σ (R' n))) b b' j,
  SemilinearNatMap 𝒳 𝒴 G τ → SemilinearNatMap 𝒴 𝒳 (fun n r' r => G n r r') τ' → (∀ n X v, τ' n X (τ n X v) = c n • v) → (∀ x ∈ θ, CoeffwiseRelated σ G x.1 x.2) →
  CoeffwiseRelated σ G b b' → (((𝒴.tw P M).cy 𝒜 ℬ).kos (θ.map Prod.snd)).KillsCohomology₂ U j b' → (((𝒳.tw P M).cy 𝒜 ℬ).kos (θ.map Prod.fst)).KillsCohomology₂ U j (cR σ c * b)
end T
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial IsDedekindDomain NumberField
open NormFunctor (diamondEliminationIdeal)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
section
variable {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)]
def IsIntertwined {𝒳 : PrimeToPFunctor A Γ U R} {𝒴 : PrimeToPFunctor A Γ U R'} (τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V) (n : ℕ) (r : R n) (r' : R' n) : Prop :=
  ∀ X v, τ n X (r • v) = r' • τ n X v
def LevAt (T : ComplexTower₂ R) (U : Ultrafilter ℕ) (c : ∀ n, R n) : Prop :=
  ∀ b, (∀ j (x : T.L U j), b • x = 0) → ∀ j, T.KillsCohomology₂ U j (b ^ 2 * c)
def QuotientCohomologyVanishesAbove {𝒢 σ Y ι : Type} [Group 𝒢] [MulAction Γ Y] (𝒞 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (D : ℕ) (δ : ∀ n, ι → (R n)ˣ)
    (Pl : ∀ n, ι → R n) : Prop := ∀ n (S : Set ι) (a : FiniteCoefficientModule A P.Δ) j, D < j →
  Subsingleton (ComplexCohomology (cyC 𝒜 ℬ (indRep P (𝒞.F n ⋙ idealQuotientRepFunctor (relationIdealOn (δ n) (Pl n) S)) a)) j)
structure PNat (𝒳 : PrimeToPFunctor A Γ U R) (A₀ : Subring A) (R₀ : ∀ n, Subring (R n))
    (φ : ∀ n (X Y : ModuleCat.{0} A), (X →ₗ[A₀] Y) → (((𝒳.F n).obj X).V →+ ((𝒳.F n).obj Y).V)) : Prop where
  mem : ∀ n, ∀ a ∈ A₀, 𝒳.s n a ∈ R₀ n
  all : ∀ n (X Y Z : ModuleCat.{0} A), (𝒳.I ^ 𝒳.κ n • ⊤ : Submodule A X) = ⊥ → (𝒳.I ^ 𝒳.κ n • ⊤ : Submodule A Y) = ⊥ →
    (𝒳.I ^ 𝒳.κ n • ⊤ : Submodule A Z) = ⊥ → (∀ (f : X ⟶ Y) v, φ n X Y (f.hom.restrictScalars A₀) v = ((𝒳.F n).map f).hom v) ∧
    (∀ f g v, φ n X Y (f + g) v = φ n X Y f v + φ n X Y g v) ∧ (∀ f g v, φ n X Z (g ∘ₗ f) v = φ n Y Z g (φ n X Y f v)) ∧
    (∀ f γ v, φ n X Y f (((𝒳.F n).obj X).ρ γ v) = ((𝒳.F n).obj Y).ρ γ (φ n X Y f v)) ∧
    ∀ f, ∀ r ∈ R₀ n, ∀ v, φ n X Y f (r • v) = r • φ n X Y f v
def subringCoeffPolynomials (σ : Type) (R₀ : ∀ n, Subring (R n)) (n : ℕ) : Subring (MvPolynomial σ (R n)) := (MvPolynomial.map (R₀ n).subtype).range
end
def IsPowerSeriesModuleOver {A Δ : Type} [CommRing A] [Monoid Δ] (A₀ : Subring A) (M : ProfiniteCoefficientModule A Δ) (Y : A) : Prop :=
  ∃ (e : ℕ → M.X →ₗ[A₀] (filteredQuotientSMul M Y).X) (ι : (filteredQuotientSMul M Y).X →ₗ[A₀] M.X),
    (∀ l δ v, e l (M.act δ v) = (filteredQuotientSMul M Y).act δ (e l v)) ∧ (∀ δ v, ι ((filteredQuotientSMul M Y).act δ v) = M.act δ (ι v)) ∧
    (∀ l i, ∃ k, ∀ v ∈ M.F k, e l v ∈ (filteredQuotientSMul M Y).F i) ∧ (∀ i, ∃ k, ∀ v ∈ (filteredQuotientSMul M Y).F k, ι v ∈ M.F i) ∧
    (∀ v, e 0 v = Submodule.Quotient.mk v) ∧ (∀ l v, e (l + 1) (Y • v) = e l v) ∧
    (∀ l v, e l (ι v) = if l = 0 then v else 0) ∧
    ∀ i, ∃ k, ∀ v, Y ^ k • v ∈ M.F i ∧ v - ∑ l ∈ Finset.range k, Y ^ l • ι (e l v) ∈ M.F i
section
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ} {ℋ : Type} [Group ℋ]
  (𝒬 : GlobalLevelData Λ m ℋ) {A A' : Type} [CommRing A] [CommRing A'] (J : Ideal A)
def GlobalLevelData.sub (A₀ : Subring A) (n : ℕ) : Subring (𝒬.WeylInvariantLevelRing J n) := (Subring.closure (𝒬.o J n '' A₀ ∪ Set.range (𝒬.op J n) ∪
  Set.range (fun z => (𝒬.δ J n z : 𝒬.R J n)) ∪ Set.range (fun z => (𝒬.t J n z : 𝒬.R J n)) ∪
  Set.range fun z => ((𝒬.t J n z)⁻¹ : (𝒬.R J n)ˣ).val)).comap (InvariantRing.val _ _)
def GlobalLevelData.IsCoeffBaseChange (J' : Ideal A') (f : A →+* A') (ρ : ∀ n, 𝒬.WeylInvariantLevelRing J n →+* 𝒬.WeylInvariantLevelRing J' n) : Prop :=
  ∀ n, ∃ ρ' : 𝒬.R J n →+* 𝒬.R J' n, (∀ x, InvariantRing.val _ _ (ρ n x) = ρ' (InvariantRing.val _ _ x)) ∧ (∀ a, ρ' (𝒬.o J n a) = 𝒬.o J' n (f a)) ∧
    (∀ i, ρ' (𝒬.op J n i) = 𝒬.op J' n i) ∧ ∀ z, ρ' (𝒬.δ J n z) = 𝒬.δ J' n z ∧ ρ' (𝒬.t J n z) = 𝒬.t J' n z
def GlobalLevelData.IsElementarySymmetricInvariant (n : ℕ) (i : Fin q) (k : ℕ) (x : 𝒬.WeylInvariantLevelRing J n) : Prop :=
  InvariantRing.val _ _ x = NormFunctor.elementarySymmetricValue (fun a => (𝒬.t J n (i, a) : 𝒬.R J n)) k
end
def piMvPolynomialMap (σ : Type) {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] (ρ : ∀ n, R n →+* R' n) :
    (∀ n, MvPolynomial σ (R n)) →+* ∀ n, MvPolynomial σ (R' n) :=
  RingHom.pi fun n => (MvPolynomial.map (ρ n)).comp (Pi.evalRingHom _ n)

namespace T
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
def Desc : Prop := ∀ (A Γ ι ι' W W' : Type) [CommRing A] [Group Γ] [Group W] [Fintype W] [Group W'] [Fintype W'] (U : Ultrafilter ℕ)
  (R R' : ℕ → Type) [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] [∀ n, MulSemiringAction W (R n)] [∀ n, MulSemiringAction W' (R' n)]
  (𝒞 ℰ : PrimeToPFunctor A Γ U R) (𝒞' ℰ' : PrimeToPFunctor A Γ U R') M M' (δ : ∀ n, ι → (R n)ˣ) (δ' : ∀ n, ι' → (R' n)ˣ) P P' (h : IsElim 𝒞 ℰ M δ P)
  (h' : IsElim 𝒞' ℰ' M' δ' P') τ (π : 𝒞.Nat ℰ) (π' : 𝒞'.Nat ℰ'), SemilinearNatMap 𝒞 𝒞' (IsIntertwined τ) τ →
  (∀ n X, Function.Surjective ((π n).app X).hom ∧ ∀ v, ((π n).app X).hom v = 0 ↔ v ∈ (diamondEliminationIdeal (δ n) (P n) • ⊤ : Submodule (R n) ((𝒞.F n).obj X).V)) →
  (∀ n X v, v ∈ (diamondEliminationIdeal (δ' n) (P' n) • ⊤ : Submodule (R' n) ((𝒞'.F n).obj X).V) → ((π' n).app X).hom v = 0) →
  (∀ n X l v, τ n X (((δ n l : R n) - 1 - P n l) • v) ∈ (diamondEliminationIdeal (δ' n) (P' n) • ⊤ : Submodule (R' n) ((𝒞'.F n).obj X).V)) →
  ∃ τE, SemilinearNatMap ℰ ℰ' (IsIntertwined τ) τE ∧ (∀ n X v, τE n X (((π n).app X).hom v) = ((π' n).app X).hom (τ n X v)) ∧
    ∀ (𝒟 : PrimeToPFunctor A Γ U fun n => InvariantRing (R n) W) (𝒟' : PrimeToPFunctor A Γ U fun n => InvariantRing (R' n) W') s i s' i', IsNorm ℰ 𝒟 s i → IsNorm ℰ' 𝒟' s' i' →
      (∀ n X v, ∃ v', τE n X (∑ w, s n w X v) = ∑ w, s' n w X v') →
      ∃ τD, SemilinearNatMap 𝒟 𝒟' (fun n r r' => IsIntertwined τE n (InvariantRing.val _ W r) (InvariantRing.val _ W' r')) τD ∧ ∀ n X v, i' n X (τD n X v) = τE n X (i n X v)
def OccurrenceTransferCorrespondence : Prop := SemilinearNatMapKilling → ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ => ∀ (R' : ℕ → Type) [∀ n, CommRing (R' n)] (𝒴 : PrimeToPFunctor A Γ U R') τ τ'
  (c : ∀ n, R n) (M : ProfiniteCoefficientModule A P.Δ) (a : σ) (u : A) (z : Ideal (∀ n, MvPolynomial σ (R n))),
  let G := fun n r r' => IsIntertwined τ n r r' ∧ IsIntertwined τ' n r' r
  z.IsPrime → SemilinearNatMap 𝒳 𝒴 (IsIntertwined τ) τ → SemilinearNatMap 𝒴 𝒳 (IsIntertwined τ') τ' → (∀ n X v, τ' n X (τ n X v) = c n • v) → cR σ c ∉ z →
  (∀ n r', ∃ r, G n r r') → (∀ n x, G n (𝒳.s n x) (𝒴.s n x)) → ((𝒳.cy P 𝒜 ℬ M).cone (𝒳.th a u)).OccursInCohomology U z →
  ∃ z' : Ideal (∀ n, MvPolynomial σ (R' n)), z'.IsPrime ∧ ((𝒴.cy P 𝒜 ℬ M).cone (𝒴.th a u)).OccursInCohomology U z' ∧
    ∀ b b', CoeffwiseRelated σ G b b' → (b ∈ z ↔ b' ∈ z')
def ExtPt : Prop := ForallRingSeqUltrafilter fun R _ U => ∀ (O : Type) [CommRing O] [IsDomain O] [IsNoetherianRing O] (α : O →+* ∀ n, R n) (p : ℕ) (T : ComplexTower₂ R)
  (c : O) (D : ℕ), T.Top U D → (∀ j, IsFiniteUpToPower α p (T.L U j)) → LevAt T U (α c) →
  (∀ z : Ideal (∀ n, R n), z.IsPrime → (p : ∀ n, R n) ∉ z → α c ∉ z → (T.OccursInCohomology U z ↔ ∃ j, ¬ ZeroAt z (T.L U j))) ∧
  (ringKrullDim O ≤ 1 → (p : O) ≠ 0 → c ≠ 0 → ∀ a, ∃ Φ : Polynomial O, Φ ≠ 0 ∧ ∀ j, T.KillsCohomology₂ U j (Φ.eval₂ α a)) ∧
  ∀ (R₀ : ℕ → Type) [∀ n, CommRing (R₀ n)] (ρ : ∀ n, R₀ n →+* R n) (α₀ : O →+* ∀ n, R₀ n) (z₀ : Ideal (∀ n, R₀ n)), z₀.IsPrime →
    (∀ o n, ρ n (α₀ o n) = α o n) → (p : ∀ n, R₀ n) ∉ z₀ → α₀ c ∉ z₀ → (T.res ρ).OccursInCohomology U z₀ →
    ∃ z : Ideal (∀ n, R n), z.IsPrime ∧ T.OccursInCohomology U z ∧ ∀ b, (fun n => ρ n (b n) : ∀ n, R n) ∈ z ↔ b ∈ z₀
def InvariantEquivariantDifference {O A F ℋ : Type} [CommRing O] [CommRing A] [Algebra O A] [Field F] [NumberField F] [Group ℋ] {l q m h r : ℕ} {U : Ultrafilter ℕ}
    {Λ : AuxiliaryLocalData F l q U} (𝒬 : GlobalLevelData Λ m ℋ) (J : Ideal A) (c c' : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m) (φ' : Fin r → ∀ n, 𝒬.WeylInvariantLevelRing J n) : Prop :=
  ∃ (φ : Fin r → ℕ → LaurentRingAtQ O q m) (Q : Fin r → ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m), (∀ i, Eqv (Q i)) ∧
    (∀ i n, InvariantRing.val _ _ (φ' i n) = 𝒬.laurentToHecke J n (φ i n)) ∧
    ∀ n y a, 𝒬.laurentToHecke J n (c' n y a - c n y a) = 𝒬.laurentToHecke J n (∑ i, φ i n * Q i n y a)
def InvariantFamilyChange : Prop := ForallFunctionSpaceSetting fun l _ E h A _ _ J η F _ _ q m U Λ ℋ Γ Z _ _ _ _ 𝒬 => ∀ (c c' : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ (OE E) q m)
  (Pk : CochainPackage 𝒬 J Γ Z η c) (Pk' : CochainPackage 𝒬 J Γ Z η c') (r : ℕ) (φ : Fin r → ∀ n, 𝒬.WeylInvariantLevelRing J n) (𝒢 σ Y : Type) [Group 𝒢] [MulAction Γ Y]
  (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (M : ProfiniteCoefficientModule A P.Δ) (θ : List (∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing J n))), Eqv c → Eqv c' →
  InvariantEquivariantDifference 𝒬 J c c' φ → IsTopologicallyNilpotentOn J M → ∃ e : ℕ, ∀ b, (∀ j, ((Pk.𝒟.cy P 𝒜 ℬ M).kos (List.ofFn (fun i => cR σ (φ i)) ++ θ)).KillsCohomology₂ U j b) →
    ∀ j, ((Pk'.𝒟.cy P 𝒜 ℬ M).kos (List.ofFn (fun i => cR σ (φ i)) ++ θ)).KillsCohomology₂ U j
      (((Fintype.card (NormFunctor.WQ q m) : ∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing J n)) * b) ^ e)
def OccurrenceOfSwap : Prop := KoszulNakayama → ForallRingSeqUltrafilter fun R _ U => ∀ (O : Type) [CommRing O] [IsDomain O] (α : O →+* ∀ n, R n) (T T' : ComplexTower₂ R) (θ : ∀ n, R n) (r : ℕ)
  (x : Fin r → ∀ n, R n) (a : Fin r → O) (z : Ideal (∀ n, R n)), z.IsPrime → z.comap α = ⊥ → (∀ i, x i - α (a i) ∈ z) →
  (∀ i, ∃ Φ : Polynomial O, Φ ≠ 0 ∧ ∀ j, (T.cone θ).KillsCohomology₂ U j (Φ.eval₂ α (x i))) →
  (∃ (e : ℕ) (c₀ : O), c₀ ≠ 0 ∧ ∀ b, (∀ j, (T'.kos (List.ofFn (fun i => x i - α (a i)) ++ [θ])).KillsCohomology₂ U j b) →
    ∀ j, (T.kos (List.ofFn (fun i => x i - α (a i)) ++ [θ])).KillsCohomology₂ U j ((α c₀ * b) ^ e)) → (T.cone θ).OccursInCohomology U z → (T'.cone θ).OccursInCohomology U z
def PowOf : Prop := ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ => ∀ (A₀ : Subring A) (R₀ : ∀ n, Subring (R n)) φ (M : ProfiniteCoefficientModule A P.Δ) (y : A),
  PNat 𝒳 A₀ R₀ φ → IsTopologicallyNilpotentOn 𝒳.I M → IsPowerSeriesModuleOver A₀ M y →
  Nonempty (ComplexTower₂.Pow U (subringCoeffPolynomials σ R₀) (𝒳.cy P 𝒜 ℬ M) (𝒳.cy P 𝒜 ℬ (filteredQuotientSMul M y)) (𝒳.al σ y))
def ForallPackage (Φ : ∀ (O A Γ F ℋ Z : Type) [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [Field F] [NumberField F] [Group ℋ] [MulAction ℋ Z]
    [MulAction Γ Z] (l q m h : ℕ) (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData F l q U) (𝒬 : GlobalLevelData Λ m ℋ) (J : Ideal A) (η : Fin h → A)
    (c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m), CochainPackage 𝒬 J Γ Z η c → Prop) : Prop :=
  ∀ (O A Γ F ℋ Z : Type) [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [Field F] [NumberField F] [Group ℋ] [MulAction ℋ Z]
    [MulAction Γ Z] (l q m h : ℕ) (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData F l q U) (𝒬 : GlobalLevelData Λ m ℋ) (J : Ideal A) (η : Fin h → A)
    (c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m) (Pk : CochainPackage 𝒬 J Γ Z η c), Φ O A Γ F ℋ Z l q m h U Λ 𝒬 J η c Pk
def NormsNatural : Prop := ForallPackage fun O A Γ F ℋ Z _ _ _ _ _ _ _ _ _ l q m h U Λ 𝒬 J η c Pk => ∀ A₀ : Subring A, (∀ a, η a ∈ A₀) →
  (∀ o, algebraMap O A o ∈ A₀) → (∃ φ, PNat Pk.𝒟 A₀ (𝒬.sub J A₀) φ) ∧
  ∀ (σ : Type) (y : A), (∀ x : A, ∃ x₀ ∈ A₀, ∃ x₁, x = x₀ + y * x₁) → Spl (subringCoeffPolynomials σ (𝒬.sub J A₀)) (Pk.𝒟.al σ y)
def BaseCh : Prop := ForallPackage fun O A Γ F ℋ Z _ _ _ _ _ _ _ _ _ l q m h U Λ 𝒬 J η c Pk => ∀ (A' : Type) [CommRing A'] [Algebra O A']
  (J' : Ideal A') (f : A →ₐ[O] A') (Pk' : CochainPackage 𝒬 J' Γ Z (f ∘ η) c), J ≤ J'.comap f →
  ∃ ρ, 𝒬.IsCoeffBaseChange J J' (f : A →+* A') ρ ∧ (Function.Surjective f → ∀ n, Function.Surjective (ρ n) ∧
      RingHom.ker (ρ n) = (J'.comap f ^ Λ.κ n ⊔ RingHom.ker f).map (Pk.𝒟.s n)) ∧
    ∀ (𝒢 σ Y : Type) [Group 𝒢] [MulAction Γ Y] (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (M : ProfiniteCoefficientModule A P.Δ) (M' : ProfiniteCoefficientModule A' P.Δ) (e : M.X ≃+ M'.X)
      (θ : List (∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing J n))) j, IsTopologicallyNilpotentOn J' M' → (∀ x v, e (x • v) = f x • e v) → (∀ δ v, e (M.act δ v) = M'.act δ (e v)) →
      (∀ i v, v ∈ M.F i ↔ e v ∈ M'.F i) →
      (∀ b, ((Pk.𝒟.cy P 𝒜 ℬ M).kos θ).KillsCohomology₂ U j b ↔ ((Pk'.𝒟.cy P 𝒜 ℬ M').kos (θ.map (piMvPolynomialMap σ ρ))).KillsCohomology₂ U j (piMvPolynomialMap σ ρ b)) ∧
      ∃ ε : ((Pk.𝒟.cy P 𝒜 ℬ M).kos θ).L U j ≃+ ((Pk'.𝒟.cy P 𝒜 ℬ M').kos (θ.map (piMvPolynomialMap σ ρ))).L U j, ∀ b x, ε (b • x) = piMvPolynomialMap σ ρ b • ε x
end T
end Classicality
end
end
