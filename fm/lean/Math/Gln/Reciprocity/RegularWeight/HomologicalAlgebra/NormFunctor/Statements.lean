import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.Families.Patching.TaylorWilesLevel
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.DiagonalPermutation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.ProductGroup
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.InvariantsModuloIdeals
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.BruhatDecomposition
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.OperatorProducts
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TameSums
section

open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi fixedVectors₂ hkG diamondElementPi piQ permElementPi HyperspecialFactorData TaylorWilesLocalData₂ WQ)
open Classicality (PlaceRankIndex LevelLaurentRing laurentDeltaUnit levelLaurentUnit)
open scoped Classical

noncomputable section
namespace NormFunctor.HSetFunctionStatements
section
variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {ℋ : Type} [Group ℋ] {K : Subgroup ℋ} (D : HyperspecialFactorData w m ℋ K) (Z : Type) [MulAction ℋ Z]

def kernelInvariantFunctions (T Y : Type) [CommRing T] [AddCommGroup Y] [Module T Y] : Submodule T (Z → Y) where
  carrier := {f | ∀ k ∈ K, D.p k = 1 → ∀ z, f (k • z) = f z}
  add_mem' := fun ha hb k hk hp z => by simp [ha k hk hp z, hb k hk hp z]
  zero_mem' := fun _ _ _ _ => rfl
  smul_mem' := fun c f hf k hk hp z => by simp [hf k hk hp z]

theorem translate_mem_kernelInvariantFunctions (T Y : Type) [CommRing T] [AddCommGroup Y] [Module T Y] (g : GQ w m) (f : Z → Y)
    (hf : f ∈ kernelInvariantFunctions D Z T Y) : (fun z => f ((D.j g)⁻¹ • z)) ∈ kernelInvariantFunctions D Z T Y := by
  intro k hk hp z
  have hc : Commute k (D.j g)⁻¹ := (D.cm k g hp).inv_right
  simp only
  rw [← mul_smul, ← hc.eq, mul_smul]
  exact hf k hk hp _

def kernelInvariantFunctionsRep (T Y : Type) [CommRing T] [AddCommGroup Y] [Module T Y] : Representation T (GQ w m) (kernelInvariantFunctions D Z T Y) where
  toFun g :=
    { toFun := fun f => ⟨fun z => f.1 ((D.j g)⁻¹ • z), translate_mem_kernelInvariantFunctions D Z T Y g f.1 f.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f z; simp
  map_mul' := fun g g' => by ext f z; simp [mul_smul]

def fnLev (J : Subgroup (GQ w m)) (Y : Type) [AddCommGroup Y] : AddSubgroup (Z → Y) where
  carrier := {f | ∀ k ∈ D.lev J, ∀ z, f (k • z) = f z}
  add_mem' := fun ha hb k hk z => by simp [ha k hk z, hb k hk z]
  zero_mem' := fun _ _ _ => rfl
  neg_mem' := fun ha k hk z => by simp [ha k hk z]

def HasTameStabilizers (l : ℕ) : Prop := ∀ (z : Z), ∀ k ∈ MaximalCompactAtQ w m, ∀ x ∈ D.lev ⊥, D.j k • z = x • z → ∃ e : ℕ, e.Coprime l ∧ Classicality.IsPrincipalCongruence (k ^ e)
end

def TameC1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q m : ℕ)
  (w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (l n : ℕ) (ϖ u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ)
  (ℋ Z : Type) [Group ℋ] [MulAction ℋ Z] (K : Subgroup ℋ) (D : HyperspecialFactorData w m ℋ K) (T Y : Type) [CommRing T] [Finite T]
  [AddCommGroup Y] [Module T Y], l.Prime → (∀ i, TaylorWilesLocalData₂ (l ^ n) (ϖ i) (u i)) → 0 < m → (l : T) ^ n = 0 → HasTameStabilizers D Z l →
  letI ρ := kernelInvariantFunctionsRep D Z T Y
  (∀ y ∈ fixedVectors₂ ρ (IwQ w m), ∃ x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m (l ^ n)), hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m (l ^ n)) 1 x = y) ∧
  (∀ y ∈ fixedVectors₂ ρ (MaximalCompactAtQ w m), ∃ x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m (l ^ n)), hkG ρ (MaximalCompactAtQ w m) (IwahoriPowerSubgroupPi w m (l ^ n)) 1 x = y) ∧
  (∀ (𝔠 : Ideal T), ∀ x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m (l ^ n)),
    hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m (l ^ n)) 1 x ∈ 𝔠 • fixedVectors₂ ρ (IwQ w m) ↔
    x ∈ 𝔠 • fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m (l ^ n)) ⊔ ⨆ z, (fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m (l ^ n))).map (ρ (diamondElementPi u z) - 1)) ∧
  (∀ (𝔠 : Ideal T), ∀ y ∈ fixedVectors₂ ρ (MaximalCompactAtQ w m), y ∈ 𝔠 • fixedVectors₂ ρ (IwQ w m) → y ∈ 𝔠 • fixedVectors₂ ρ (MaximalCompactAtQ w m))

def TameC2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q m : ℕ)
  (w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (l n : ℕ) (ϖ u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ)
  (ℋ Z : Type) [Group ℋ] [MulAction ℋ Z] (K : Subgroup ℋ) (D : HyperspecialFactorData w m ℋ K) (T κ : Type) [CommRing T] [Finite T],
  l.Prime → (∀ i, TaylorWilesLocalData₂ (l ^ n) (ϖ i) (u i)) → 0 < m → (l : T) ^ n = 0 → HasTameStabilizers D Z l →
  letI ρ := kernelInvariantFunctionsRep D Z T (κ → T)
  ∀ (𝔠 𝔠' : Ideal T), (∀ c, 2 * c ∈ 𝔠 → c ∈ 𝔠') → ∀ x ∈ fixedVectors₂ ρ (IwQ w m),
    (∀ σ : WQ q m, hkG ρ (IwQ w m) (IwQ w m) (permElementPi σ) x - x ∈ 𝔠 • fixedVectors₂ ρ (IwQ w m)) →
    ∃ y ∈ fixedVectors₂ ρ (MaximalCompactAtQ w m), x - y ∈ 𝔠' • fixedVectors₂ ρ (IwQ w m)

def DegreeZeroIwahoriComplex : Prop := TameC1 → TameC2 → ∀ (F : Type) [Field F] [NumberField F] (q m : ℕ)
  (w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (l n : ℕ) (ϖ u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ)
  (ℋ Z : Type) [Group ℋ] [MulAction ℋ Z] (K : Subgroup ℋ) (D : HyperspecialFactorData w m ℋ K) (A : Type) [CommRing A] [IsLocalRing A] (tr : Ideal A),
  Finite (A ⧸ tr) → l.Prime → (∀ i, TaylorWilesLocalData₂ (l ^ n) (ϖ i) (u i)) → 0 < m → (l : A) ^ n ∈ tr → HasTameStabilizers D Z l →
  ∃ L : ChangeOfWeight.FunctorialTaylorWilesLevel A (LevelLaurentRing (A ⧸ tr) q m (l ^ n)) (A ⧸ tr) (PlaceRankIndex q m) (WQ q m) Unit Unit Unit Unit 1 (Ideal.Quotient.mk tr)
    (algebraMap _ _) (l ^ n) (laurentDeltaUnit (A ⧸ tr) q m (l ^ n)), L.tr = tr ∧
  ∃ e : ∀ X : ChangeOfWeight.FiniteCoefficientModule A Unit, (L.C₁ X).X 0 ≃+ fnLev D Z (IwahoriPowerSubgroupPi w m (l ^ n)) (X.X ⧸ (tr • ⊤ : Submodule A X.X)),
    (∀ X j, j ≠ 0 → Subsingleton ((L.C₁ X).X j)) ∧
    (∀ X (c : A) v z, (e X (algebraMap _ (LevelLaurentRing (A ⧸ tr) q m (l ^ n)) (Ideal.Quotient.mk tr c) • v)).1 z = c • (e X v).1 z) ∧
    (∀ X y v z, (e X ((laurentDeltaUnit (A ⧸ tr) q m (l ^ n) y : LevelLaurentRing (A ⧸ tr) q m (l ^ n)) • v)).1 z = (e X v).1 ((D.j (diamondElementPi u y))⁻¹ • z)) ∧
    (∀ X (y : PlaceRankIndex q m) v z (Y : Multiset ℋ), D.IsDoubleCosetList (IwahoriPowerSubgroupPi w m (l ^ n)) (piQ ϖ y.1 (TameTaylorWilesSystems.firstS m (y.2.val + 1))) Y →
      (e X ((∏ i ∈ TameTaylorWilesSystems.firstS m (y.2.val + 1), (levelLaurentUnit (A ⧸ tr) q m (l ^ n) (y.1, i) : LevelLaurentRing (A ⧸ tr) q m (l ^ n))) • v)).1 z =
        (Y.map fun h => (e X v).1 (h⁻¹ • z)).sum) ∧
    (∀ X σ v z (Y : Multiset ℋ), D.IsDoubleCosetList (IwahoriPowerSubgroupPi w m (l ^ n)) (permElementPi σ) Y →
      (e X (L.s σ X 0 v)).1 z = (Y.map fun h => (e X v).1 (h⁻¹ • z)).sum) ∧
    ∀ (X X' : ChangeOfWeight.FiniteCoefficientModule A Unit) (f : ChangeOfWeight.FiniteCoefficientModule.Hom X X') v z,
      (e X' ((L.map₁ f).f 0 v)).1 z = Submodule.mapQ _ _ f.1 (by
        rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']; exact Submodule.smul_mono le_rfl le_top) ((e X v).1 z)
end NormFunctor.HSetFunctionStatements

end
end
section

open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi fixedVectors₂ hkG diamondElementPi piQ permElementPi HyperspecialFactorData TaylorWilesLocalData₂ WQ)
open Classicality
open scoped Classical

noncomputable section
namespace NormFunctor.DoubleCosetFunctionSum
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z]
  [MulAction Γ Z] {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}

abbrev quotientCoefficientFunctionRep (𝒬 : GlobalLevelData Λ m ℋ) (J : Ideal A) (Z : Type) [MulAction ℋ Z] (n : ℕ) (X : ModuleCat.{0} A) :
    Representation (A ⧸ J ^ Λ.κ n) (GQ (Λ.w n) m) (NormFunctor.HSetFunctionStatements.kernelInvariantFunctions (𝒬.D n) Z (A ⧸ J ^ Λ.κ n) (CoefficientReduction Λ J n X)) :=
  NormFunctor.HSetFunctionStatements.kernelInvariantFunctionsRep (𝒬.D n) Z (A ⧸ J ^ Λ.κ n) (CoefficientReduction Λ J n X)

theorem lev_K0 (n : ℕ) {k : ℋ} (hk : k ∈ 𝒬.K) (hp : (𝒬.D n).p k = 1) :
    k ∈ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) := ⟨hk, by simp [hp, one_mem]⟩

theorem lev_j (n : ℕ) {g : GQ (Λ.w n) m} (hg : g ∈ IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (hK : IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n) ≤ MaximalCompactAtQ (Λ.w n) m) :
    (𝒬.D n).j g ∈ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) :=
  ⟨(𝒬.D n).jK g (hK hg), by simp [(𝒬.D n).pj, hg]⟩

theorem e_K0 (hC : IsC 𝒬 J Γ Z 𝒞 e) (n : ℕ) (X : ModuleCat.{0} A) (x : ((𝒞.F n).obj X).V) :
    e n X x ∈ NormFunctor.HSetFunctionStatements.kernelInvariantFunctions (𝒬.D n) Z (A ⧸ J ^ Λ.κ n) (CoefficientReduction Λ J n X) := fun k hk hp z =>
  ((hC.rng n X _).1 ⟨x, rfl⟩ k (lev_K0 n hk hp) z)

theorem k1_le (n : ℕ) : IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n) ≤ MaximalCompactAtQ (Λ.w n) m := (NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroupPi_le_iwahoriPi _).trans NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ

theorem e_fix (hC : IsC 𝒬 J Γ Z 𝒞 e) (n : ℕ) (X : ModuleCat.{0} A) (x : ((𝒞.F n).obj X).V) :
    (⟨e n X x, e_K0 hC n X x⟩ : NormFunctor.HSetFunctionStatements.kernelInvariantFunctions (𝒬.D n) Z (A ⧸ J ^ Λ.κ n) (CoefficientReduction Λ J n X)) ∈
      fixedVectors₂ (quotientCoefficientFunctionRep 𝒬 J Z n X) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) := by
  simp only [fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  intro g hg
  apply Subtype.ext; funext z
  exact (hC.rng n X _).1 ⟨x, rfl⟩ _ (inv_mem (lev_j n hg (k1_le n))) z

def iwahoriPowerInvariantsEquiv (hC : IsC 𝒬 J Γ Z 𝒞 e) (n : ℕ) (X : ModuleCat.{0} A) :
    ((𝒞.F n).obj X).V ≃+ fixedVectors₂ (quotientCoefficientFunctionRep 𝒬 J Z n X) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun x => (⟨⟨e n X x, e_K0 hC n X x⟩, e_fix hC n X x⟩ :
      fixedVectors₂ (quotientCoefficientFunctionRep 𝒬 J Z n X) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)))) fun x y => by ext; simp)
    ⟨fun x y h => hC.inj n X (congrArg (fun v => v.1.1) h), fun y => by
      obtain ⟨x, hx⟩ := (hC.rng n X y.1.1).2 fun k hk z => by
        obtain ⟨hkK, hkp⟩ := hk
        have hy := y.2
        simp only [fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hy
        set g := (𝒬.D n).p k
        have hjg : (𝒬.D n).j g ∈ 𝒬.K := (𝒬.D n).jK _ (k1_le n hkp)
        have h1 : k * ((𝒬.D n).j g)⁻¹ ∈ 𝒬.K := mul_mem hkK (inv_mem hjg)
        have h2 : (𝒬.D n).p (k * ((𝒬.D n).j g)⁻¹) = 1 := by simp [g, (𝒬.D n).pj]
        have e1 := congrArg (fun v => v.1 z) (hy g⁻¹ (inv_mem hkp))
        simp only [NormFunctor.HSetFunctionStatements.kernelInvariantFunctionsRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_inv, inv_inv,
          Module.End.one_apply] at e1
        have e2 := y.1.2 _ h1 h2 ((𝒬.D n).j g • z)
        rw [← mul_smul, mul_assoc, inv_mul_cancel, mul_one] at e2
        rw [e2, e1]
      exact ⟨x, Subtype.ext (Subtype.ext hx)⟩⟩

theorem coe_iwahoriPowerInvariantsEquiv (hC : IsC 𝒬 J Γ Z 𝒞 e) (n : ℕ) (X : ModuleCat.{0} A) (x : ((𝒞.F n).obj X).V) :
    ((iwahoriPowerInvariantsEquiv hC n X x : _) : Z → CoefficientReduction Λ J n X) = e n X x := rfl

section dc
variable {F' : Type} [Field F'] [NumberField F'] {q' m' : ℕ}
  {w' : Fin q' → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F')} {ℋ' : Type} [Group ℋ']
  {K' : Subgroup ℋ'} (D : HyperspecialFactorData w' m' ℋ' K') (Z' : Type) [MulAction ℋ' Z'] {T Y : Type} [CommRing T] [AddCommGroup Y]
  [Module T Y]

theorem heckeOperator_apply_eq_doubleCoset_sum (J : Subgroup (GQ w' m')) (g : GQ w' m') (Ys : Multiset ℋ') (hD : D.IsDoubleCosetList J g Ys)
    (hfin : Finite (J ⧸ TameTaylorWilesSystems.cap J J g)) (f : NormFunctor.HSetFunctionStatements.kernelInvariantFunctions D Z' T Y) (hf : f ∈ fixedVectors₂ (NormFunctor.HSetFunctionStatements.kernelInvariantFunctionsRep D Z' T Y) J) (x : Z') :
    ((hkG (NormFunctor.HSetFunctionStatements.kernelInvariantFunctionsRep D Z' T Y) J J g f : NormFunctor.HSetFunctionStatements.kernelInvariantFunctions D Z' T Y) : Z' → Y) x =
      (Ys.map fun h => (f : Z' → Y) (h⁻¹ • x)).sum := by
  obtain ⟨Z'', rfl, h1, h2⟩ := hD
  have := Fintype.ofFinite (J ⧸ TameTaylorWilesSystems.cap J J g)
  simp only [fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hf
  have hex : ∀ c : J ⧸ TameTaylorWilesSystems.cap J J g, ∃ z, z ∈ Z'' ∧ z⁻¹ * (((c.out : J) : GQ w' m') * g) ∈ J :=
    fun c => (h2 _ c.out.2).exists
  rw [hkG, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply, Multiset.map_map]
  rw [show (Multiset.map ((fun h => (f : Z' → Y) (h⁻¹ • x)) ∘ D.j) Z''.val).sum =
    ∑ z ∈ Z'', (f : Z' → Y) ((D.j z)⁻¹ • x) from rfl]
  apply Finset.sum_bij (fun c _ => (hex c).choose)
  · intro c _; exact (hex c).choose_spec.1
  · intro c1 _ c2 _ he
    have s1 := (hex c1).choose_spec.2
    have s2 := (hex c2).choose_spec.2
    rw [he] at s1
    exact (QuotientGroup.out_eq' c1).symm.trans
      ((QuotientGroup.eq.2 (NormFunctor.HeckeOperatorValueSum.cap_of s1 s2)).trans (QuotientGroup.out_eq' c2))
  · intro b hb
    obtain ⟨c, hc, c', hc', rfl⟩ := h1 b hb
    refine ⟨QuotientGroup.mk ⟨c, hc⟩, Finset.mem_univ _, ?_⟩
    obtain ⟨dd, hd⟩ := QuotientGroup.mk_out_eq_mul (TameTaylorWilesSystems.cap J J g) (⟨c, hc⟩ : J)
    have hdm : ((dd : J) : GQ w' m') ∈ J.map (MulAut.conj g).toMonoidHom := Subgroup.mem_subgroupOf.1 dd.2
    rw [Subgroup.mem_map] at hdm
    obtain ⟨e', he', hde⟩ := hdm
    apply (h2 _ (QuotientGroup.mk (s := TameTaylorWilesSystems.cap J J g) (⟨c, hc⟩ : J)).out.2).unique (hex _).choose_spec
    refine ⟨hb, ?_⟩
    rw [hd, Subgroup.coe_mul, ← hde]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    convert mul_mem (inv_mem hc') he' using 1
    group
  · intro c _
    have s := (hex c).choose_spec.2
    set z := (hex c).choose
    have e1 := congrArg (fun v => (v : NormFunctor.HSetFunctionStatements.kernelInvariantFunctions D Z' T Y).1 ((D.j z)⁻¹ • x)) (hf _ s)
    simp only [NormFunctor.HSetFunctionStatements.kernelInvariantFunctionsRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Module.End.one_apply] at e1
    simp only [NormFunctor.HSetFunctionStatements.kernelInvariantFunctionsRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← e1, ← mul_smul]
    simp only [map_mul, map_inv]
    group

theorem exists_doubleCoset_multiset (J : Subgroup (GQ w' m')) (g : GQ w' m') (hfin : Finite (J ⧸ TameTaylorWilesSystems.cap J J g)) : ∃ Ys, D.IsDoubleCosetList J g Ys := by
  have := Fintype.ofFinite (J ⧸ TameTaylorWilesSystems.cap J J g)
  have key : ∀ (c : J) (c' : J ⧸ TameTaylorWilesSystems.cap J J g), (((c'.out : J) : GQ w' m') * g)⁻¹ * ((c : GQ w' m') * g) ∈ J →
      c' = QuotientGroup.mk c := by
    intro c c' hc
    have h1 : (((c'.out : J) : GQ w' m') * g)⁻¹ * (((c'.out : J) : GQ w' m') * g) ∈ J := by simp [one_mem]
    exact (QuotientGroup.out_eq' c').symm.trans (QuotientGroup.eq.2 (NormFunctor.HeckeOperatorValueSum.cap_of h1 hc))
  refine ⟨(Finset.univ.image fun c : J ⧸ TameTaylorWilesSystems.cap J J g => ((c.out : J) : GQ w' m') * g).val.map D.j,
    _, rfl, ?_, ?_⟩
  · intro z hz
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨_, (c.out : J).2, 1, one_mem _, by simp⟩
  · intro c hc
    refine ⟨((QuotientGroup.mk (⟨c, hc⟩ : J) : J ⧸ TameTaylorWilesSystems.cap J J g).out : GQ w' m') * g,
      ⟨Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · obtain ⟨dd, hd⟩ := QuotientGroup.mk_out_eq_mul (TameTaylorWilesSystems.cap J J g) (⟨c, hc⟩ : J)
      have hdm : ((dd : J) : GQ w' m') ∈ J.map (MulAut.conj g).toMonoidHom := Subgroup.mem_subgroupOf.1 dd.2
      rw [Subgroup.mem_map] at hdm
      obtain ⟨e', he', hde⟩ := hdm
      rw [hd, Subgroup.coe_mul, ← hde]
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      convert inv_mem he' using 1
      group
    · rintro z ⟨hz, hz'⟩
      obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hz
      rw [key ⟨c, hc⟩ c' hz']

theorem repSum (J J' : Subgroup (GQ w' m')) (Ys : Finset (GQ w' m')) (hY : ∀ k ∈ J, ∃! y, y ∈ Ys ∧ y⁻¹ * k ∈ J')
    (hYJ : ∀ y ∈ Ys, y ∈ J) (hfin : Finite (J ⧸ TameTaylorWilesSystems.cap J J' 1)) (f : NormFunctor.HSetFunctionStatements.kernelInvariantFunctions D Z' T Y)
    (hf : f ∈ fixedVectors₂ (NormFunctor.HSetFunctionStatements.kernelInvariantFunctionsRep D Z' T Y) J') (x : Z') :
    ((hkG (NormFunctor.HSetFunctionStatements.kernelInvariantFunctionsRep D Z' T Y) J J' 1 f : NormFunctor.HSetFunctionStatements.kernelInvariantFunctions D Z' T Y) : Z' → Y) x =
      ∑ y ∈ Ys, (f : Z' → Y) ((D.j y)⁻¹ • x) := by
  have := Fintype.ofFinite (J ⧸ TameTaylorWilesSystems.cap J J' 1)
  simp only [fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hf
  have hcap : ∀ {a b : J}, ((a : GQ w' m')⁻¹ * b ∈ J') → (QuotientGroup.mk a : J ⧸ TameTaylorWilesSystems.cap J J' 1) = QuotientGroup.mk b := by
    intro a b h
    refine QuotientGroup.eq.2 ?_
    rw [TameTaylorWilesSystems.cap, Subgroup.mem_subgroupOf, Subgroup.mem_map]
    exact ⟨_, h, by simp⟩
  have hex : ∀ c : J ⧸ TameTaylorWilesSystems.cap J J' 1, ∃ y, y ∈ Ys ∧ y⁻¹ * ((c.out : J) : GQ w' m') ∈ J' :=
    fun c => (hY _ c.out.2).exists
  rw [hkG, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  apply Finset.sum_bij (fun c _ => (hex c).choose)
  · intro c _; exact (hex c).choose_spec.1
  · intro c1 _ c2 _ he
    have s1 := (hex c1).choose_spec.2
    have s2 := (hex c2).choose_spec.2
    rw [he] at s1
    have h12 : (((c1.out : J) : GQ w' m'))⁻¹ * ((c2.out : J) : GQ w' m') ∈ J' := by
      have := mul_mem (inv_mem s1) s2
      simpa [mul_assoc] using this
    exact (QuotientGroup.out_eq' c1).symm.trans ((hcap h12).trans (QuotientGroup.out_eq' c2))
  · intro b hb
    refine ⟨QuotientGroup.mk ⟨b, hYJ b hb⟩, Finset.mem_univ _, ?_⟩
    apply (hY _ (QuotientGroup.mk (s := TameTaylorWilesSystems.cap J J' 1) (⟨b, hYJ b hb⟩ : J)).out.2).unique (hex _).choose_spec
    refine ⟨hb, ?_⟩
    obtain ⟨dd, hd⟩ := QuotientGroup.mk_out_eq_mul (TameTaylorWilesSystems.cap J J' 1) (⟨b, hYJ b hb⟩ : J)
    have hdm : ((dd : J) : GQ w' m') ∈ J'.map (MulAut.conj (1 : GQ w' m')).toMonoidHom := Subgroup.mem_subgroupOf.1 dd.2
    rw [Subgroup.mem_map] at hdm
    obtain ⟨e', he', hde⟩ := hdm
    rw [hd, Subgroup.coe_mul, ← hde]
    simpa using he'
  · intro c _
    have s := (hex c).choose_spec.2
    set y := (hex c).choose
    have e1 := congrArg (fun v => (v : NormFunctor.HSetFunctionStatements.kernelInvariantFunctions D Z' T Y).1 ((D.j y)⁻¹ • x)) (hf _ s)
    simp only [NormFunctor.HSetFunctionStatements.kernelInvariantFunctionsRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Module.End.one_apply] at e1
    simp only [NormFunctor.HSetFunctionStatements.kernelInvariantFunctionsRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, mul_one]
    rw [← e1, ← mul_smul]
    simp only [map_mul, map_inv]
    group
end dc

end NormFunctor.DoubleCosetFunctionSum

end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx)
open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi HyperspecialFactorData)

noncomputable section
namespace NormFunctor.TameIndexCoprime

section prin
variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}

theorem ent_lt {v : HeightOneSpectrum (𝓞 F)} {A B : Matrix (Fin m) (Fin m) (Fv v)}
    (hA : ∀ i j, Valued.v (A i j) ≤ 1) (hB : ∀ i j, Valued.v (B i j) < 1) (i j : Fin m) :
    Valued.v ((A * B) i j) < 1 := by
  rw [Matrix.mul_apply]
  exact Valuation.map_sum_lt _ one_ne_zero fun k _ => FixedSubmoduleDiagonalResidue.valuation_mul_lt_one_of_le_of_lt (hA i k) (hB k j)

theorem ent_lt' {v : HeightOneSpectrum (𝓞 F)} {A B : Matrix (Fin m) (Fin m) (Fv v)}
    (hA : ∀ i j, Valued.v (A i j) < 1) (hB : ∀ i j, Valued.v (B i j) ≤ 1) (i j : Fin m) :
    Valued.v ((A * B) i j) < 1 := by
  rw [Matrix.mul_apply]
  exact Valuation.map_sum_lt _ one_ne_zero fun k _ => FixedSubmoduleDiagonalResidue.valuation_mul_lt_one_of_lt_of_le (hA i k) (hB k j)

theorem valuation_entry_le_one_of_mem_Kx₂ {v : HeightOneSpectrum (𝓞 F)} {t : Gv v m} (ht : t ∈ Kx v m) (i j : Fin m) :
    Valued.v (t.val i j) ≤ 1 ∧ Valued.v ((t⁻¹).val i j) ≤ 1 := by
  rw [ParahoricBruhatDecomposition.maximalCompact_eq_blockParahoric_zero, TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb'] at ht
  exact ht.1 i j

theorem prin_conj_of_mem_KQ {k t : GQ w m} (hk : Classicality.IsPrincipalCongruence k) (ht : t ∈ MaximalCompactAtQ w m) : Classicality.IsPrincipalCongruence (t * k * t⁻¹) := by
  intro i a b
  have hti : t i ∈ Kx (w i) m := ht i (Set.mem_univ _)
  have e : ((t * k * t⁻¹) i).val - 1 = (t i).val * ((k i).val - 1) * ((t i)⁻¹).val := by
    simp only [Pi.mul_apply, Pi.inv_apply, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Units.mul_inv]
  have hB : ∀ a b, Valued.v (((k i).val - 1) a b) < 1 := fun a b => by rw [Matrix.sub_apply]; exact hk i a b
  have h1 := ent_lt' (ent_lt (A := (t i).val) (fun a b => (valuation_entry_le_one_of_mem_Kx₂ hti a b).1) hB) (B := ((t i)⁻¹).val)
    (fun a b => (valuation_entry_le_one_of_mem_Kx₂ hti a b).2) a b
  rw [← e, Matrix.sub_apply] at h1
  exact h1

theorem mem_iwahoriPowerSubgroupPi_of_prin {k : GQ w m} (hk : Classicality.IsPrincipalCongruence k) (M : ℕ) : k ∈ IwahoriPowerSubgroupPi w m M :=
  fun i _ => FixedSubmoduleDiagonalResidue.mem_iwahoriPowerSubgroup_of_sub_one (fun a b => by rw [Matrix.sub_apply]; exact hk i a b)

theorem conj_mem_iwahoriPowerSubgroupPi_of_prin {U : Subgroup (GQ w m)} (hU : U ≤ MaximalCompactAtQ w m) (M : ℕ) :
    ∀ k ∈ MaximalCompactAtQ w m, Classicality.IsPrincipalCongruence k → ∀ u ∈ U, u⁻¹ * k * u ∈ IwahoriPowerSubgroupPi w m M := fun k _ hk u hu => by
  have := prin_conj_of_mem_KQ hk ((MaximalCompactAtQ w m).inv_mem (hU hu))
  rw [inv_inv] at this
  exact mem_iwahoriPowerSubgroupPi_of_prin this M
end prin

section orb
theorem orbit_coprime {G Ω : Type} [Group G] [MulAction G Ω] [Finite Ω] {l : ℕ} (hl : l.Prime)
    (h : ∀ g : G, ∃ e : ℕ, e.Coprime l ∧ ∀ ω : Ω, g ^ e • ω = ω) (b : Ω) :
    (Nat.card (MulAction.orbit G b)).Coprime l := by
  have := Fact.mk hl
  let φ := MulAction.toPermHom G Ω
  let H := φ.range
  have eo : MulAction.orbit H b = MulAction.orbit G b := by
    ext ω; constructor
    · rintro ⟨⟨_, g, rfl⟩, rfl⟩; exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩; exact ⟨⟨φ g, g, rfl⟩, rfl⟩
  rw [← eo, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hl]
  intro hd
  have hH : l ∣ Nat.card H := by
    rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer] at hd
    exact hd.trans (Subgroup.index_dvd_card _)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' l hH
  obtain ⟨g, hg⟩ := x.2
  obtain ⟨e, he, hge⟩ := h g
  have h1 : x ^ e = 1 := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, ← hg, ← map_pow]
    ext ω
    simp [φ, hge]
  have h2 := orderOf_dvd_of_pow_eq_one h1
  rw [hx] at h2
  exact hl.one_lt.ne' (Nat.Coprime.eq_one_of_dvd he.symm h2)

theorem unit_of {T : Type} [CommRing T] {l n e : ℕ} (hn : (l : T) ^ n = 0) (he : e.Coprime l) : IsUnit (e : T) := by
  have h : IsCoprime (e : ℤ) ((l ^ n : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_right n he)
  obtain ⟨a, b, hab⟩ := h
  have := congrArg (Int.cast : ℤ → T) hab
  push_cast at this
  rw [hn, mul_zero, add_zero, mul_comm] at this
  exact ⟨⟨_, _, this, by rw [mul_comm]; exact this⟩, rfl⟩
end orb

section tame
variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}
  {ℋ : Type} [Group ℋ] {K : Subgroup ℋ} (D : HyperspecialFactorData w m ℋ K) {Z : Type} [MulAction ℋ Z]

theorem lev_bot {x : ℋ} : x ∈ D.lev ⊥ ↔ x ∈ K ∧ D.p x = 1 := by
  simp [HyperspecialFactorData.lev, Subgroup.mem_inf]

theorem comm_smul {x : ℋ} (hx : x ∈ D.lev ⊥) (g : GQ w m) (z : Z) : D.j g • x • z = x • D.j g • z := by
  rw [← mul_smul, ← mul_smul, (D.cm x g ((lev_bot D).1 hx).2).eq]

def stab (U : Subgroup (GQ w m)) (z : Z) : Subgroup U where
  carrier := {u | ∃ x ∈ D.lev ⊥, D.j u • z = x • z}
  one_mem' := ⟨1, one_mem _, by simp⟩
  mul_mem' := by
    rintro a b ⟨x, hx, ha⟩ ⟨y, hy, hb⟩
    refine ⟨y * x, mul_mem hy hx, ?_⟩
    rw [Subgroup.coe_mul, map_mul, mul_smul, hb, comm_smul D hy, ha, mul_smul]
  inv_mem' := by
    rintro a ⟨x, hx, ha⟩
    refine ⟨x⁻¹, inv_mem hx, ?_⟩
    show D.j ((a⁻¹ : U) : GQ w m) • z = x⁻¹ • z
    rw [InvMemClass.coe_inv, map_inv, inv_smul_eq_iff, comm_smul D (inv_mem hx), ha, inv_smul_smul]

def orbitModBotLevel (V : Subgroup (GQ w m)) (z : Z) : Set Z := {z' | ∃ v ∈ V, ∃ x ∈ D.lev ⊥, z' = x • D.j v • z}

theorem inv_stab {g : GQ w m} {x : ℋ} (hx : x ∈ D.lev ⊥) {z : Z} (h : D.j g • z = x • z) :
    (D.j g)⁻¹ • z = x⁻¹ • z := by
  rw [inv_smul_eq_iff, comm_smul D (inv_mem hx), h, inv_smul_smul]

theorem idx_eq {U V : Subgroup (GQ w m)} (hVU : V ≤ U) (z : Z) :
    {c : U ⧸ TameTaylorWilesSystems.cap U V 1 | (D.j (c.out : GQ w m))⁻¹ • z ∈ orbitModBotLevel D V z} =
      MulAction.orbit (stab D U z) (QuotientGroup.mk 1 : U ⧸ TameTaylorWilesSystems.cap U V 1) := by
  ext c
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, x, hx, e⟩
    have hs : (c.out * ⟨v, hVU hv⟩ : U) ∈ stab D U z := by
      rw [← inv_inv (c.out * _)]
      refine inv_mem ⟨x, hx, ?_⟩
      show D.j (((c.out * ⟨v, hVU hv⟩)⁻¹ : U) : GQ w m) • z = x • z
      have key : ∀ y : GQ w m, D.j y⁻¹ • D.j y • z = z := fun y => by
        rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
      rw [InvMemClass.coe_inv, Subgroup.coe_mul, mul_inv_rev, map_mul, mul_smul, map_inv D.j (c.out : GQ w m), e,
        comm_smul D hx]
      exact congrArg (x • ·) (key v)
    refine ⟨⟨_, hs⟩, ?_⟩
    change (c.out * ⟨v, hVU hv⟩ : U) • (QuotientGroup.mk 1 : U ⧸ TameTaylorWilesSystems.cap U V 1) = c
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    conv_rhs => rw [← QuotientGroup.out_eq' c]
    refine (QuotientGroup.eq.2 (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.2 ?_)).symm
    simp [hv]
  · rintro ⟨s, hs⟩
    obtain ⟨x, hx, hjx⟩ := s.2
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (TameTaylorWilesSystems.cap U V 1) (s : U)
    have e1 : c = QuotientGroup.mk (s : U) := by
      rw [← hs]
      change ((s : U)) • (QuotientGroup.mk 1 : U ⧸ TameTaylorWilesSystems.cap U V 1) = _
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    rw [e1, hh]
    have hv : ((h : U) : GQ w m) ∈ V := by simpa using TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.1 h.2
    refine ⟨((h : U) : GQ w m)⁻¹, V.inv_mem hv, x⁻¹, inv_mem hx, ?_⟩
    rw [Subgroup.coe_mul, map_mul, mul_inv_rev, mul_smul, inv_stab D hx hjx, ← map_inv, comm_smul D (inv_mem hx)]

theorem idx_coprime {l : ℕ} (hl : l.Prime) (ht : HSetFunctionStatements.HasTameStabilizers D Z l) {U V : Subgroup (GQ w m)} (hUK : U ≤ MaximalCompactAtQ w m)
    (hVU : V ≤ U) [Finite (U ⧸ TameTaylorWilesSystems.cap U V 1)] (hcore : ∀ k ∈ MaximalCompactAtQ w m, Classicality.IsPrincipalCongruence k → ∀ u ∈ U, u⁻¹ * k * u ∈ V) (z : Z) :
    (Nat.card {c : U ⧸ TameTaylorWilesSystems.cap U V 1 // (D.j (c.out : GQ w m))⁻¹ • z ∈ orbitModBotLevel D V z}).Coprime l := by
  have h := orbit_coprime hl (G := stab D U z) ?_ (QuotientGroup.mk 1 : U ⧸ TameTaylorWilesSystems.cap U V 1)
  · rw [← idx_eq D hVU z] at h
    exact h
  intro s
  obtain ⟨x, hx, hjx⟩ := s.2
  obtain ⟨e, he, hp⟩ := ht z ((s : U) : GQ w m) (hUK (s : U).2) x hx hjx
  refine ⟨e, he, fun ω => ?_⟩
  induction ω using QuotientGroup.induction_on with | H g => ?_
  change ((s ^ e : stab D U z) : U) • (QuotientGroup.mk g : U ⧸ TameTaylorWilesSystems.cap U V 1) = _
  rw [MulAction.Quotient.smul_mk]
  refine (QuotientGroup.eq.2 (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.2 ?_)).symm
  simp only [inv_one, one_mul, mul_one, smul_eq_mul, Subgroup.coe_mul, InvMemClass.coe_inv, SubgroupClass.coe_pow]
  rw [← mul_assoc]
  exact hcore _ (pow_mem (hUK (s : U).2) e) hp g g.2
end tame
end NormFunctor.TameIndexCoprime

end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi HyperspecialFactorData fixedVectors₂ hkG)

noncomputable section
namespace NormFunctor.TraceOnOrbitFunctions
open NormFunctor.TameIndexCoprime

variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}
  {ℋ : Type} [Group ℋ] {K : Subgroup ℋ} (D : HyperspecialFactorData w m ℋ K) {Z : Type} [MulAction ℋ Z]
  {T Y : Type} [CommRing T] [AddCommGroup Y] [Module T Y]

theorem rho_apply (g : GQ w m) (f : HSetFunctionStatements.kernelInvariantFunctions D Z T Y) (z : Z) :
    ((HSetFunctionStatements.kernelInvariantFunctionsRep D Z T Y g f : HSetFunctionStatements.kernelInvariantFunctions D Z T Y) : Z → Y) z = f.1 ((D.j g)⁻¹ • z) := rfl

theorem fn_inv (f : HSetFunctionStatements.kernelInvariantFunctions D Z T Y) {x : ℋ} (hx : x ∈ D.lev ⊥) (z : Z) : f.1 (x • z) = f.1 z :=
  f.2 x ((lev_bot D).1 hx).1 ((lev_bot D).1 hx).2 z

def mkFn (f : Z → Y) (hf : ∀ x ∈ D.lev ⊥, ∀ z, f (x • z) = f z) : HSetFunctionStatements.kernelInvariantFunctions D Z T Y :=
  ⟨f, fun k hk hp z => hf k ((lev_bot D).2 ⟨hk, hp⟩) z⟩

theorem mem_fix {J : Subgroup (GQ w m)} {f : HSetFunctionStatements.kernelInvariantFunctions D Z T Y} :
    f ∈ fixedVectors₂ (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T Y) J ↔ ∀ k ∈ J, ∀ z, f.1 (D.j k • z) = f.1 z := by
  rw [FixedSubmoduleDiagonalResidue.mem_fixedSubmodule_iff₂]
  constructor
  · intro h k hk z
    have := congrArg (fun g : HSetFunctionStatements.kernelInvariantFunctions D Z T Y => g.1 z) (h k⁻¹ (J.inv_mem hk))
    simpa only [rho_apply, map_inv, inv_inv] using this
  · intro h u hu
    apply Subtype.ext; funext z
    rw [rho_apply, ← map_inv]; exact h _ (J.inv_mem hu) z

theorem mem_smul [Finite T] (𝔠 : Ideal T) {J : Subgroup (GQ w m)} {f : HSetFunctionStatements.kernelInvariantFunctions D Z T Y}
    (hf : f ∈ fixedVectors₂ (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T Y) J) :
    f ∈ 𝔠 • fixedVectors₂ (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T Y) J ↔ ∀ z, f.1 z ∈ (𝔠 • ⊤ : Submodule T Y) := by
  constructor
  · intro h
    refine Submodule.smul_induction_on (p := fun g : HSetFunctionStatements.kernelInvariantFunctions D Z T Y => ∀ z, g.1 z ∈ (𝔠 • ⊤ : Submodule T Y)) h
      (fun c hc g _ z => Submodule.smul_mem_smul hc trivial) (fun a b ha hb z => Submodule.add_mem _ (ha z) (hb z))
  · intro h
    obtain ⟨S, hS⟩ : 𝔠.FG := ⟨(Set.toFinite (𝔠 : Set T)).toFinset, by simp⟩
    subst hS
    let C : Y → T → Y := fun y => if hy : y ∈ (Ideal.span (S : Set T) • ⊤ : Submodule T Y) then
      Classical.choose (IdealFunctionSpaces.ex_sum S hy) else 0
    have hC : ∀ z, f.1 z = ∑ g ∈ S, g • C (f.1 z) g := fun z => by
      simp only [C, dif_pos (h z)]
      exact Classical.choose_spec (IdealFunctionSpaces.ex_sum S (h z))
    let G : T → HSetFunctionStatements.kernelInvariantFunctions D Z T Y := fun g => mkFn D (fun z => C (f.1 z) g) fun x hx z => by
      simp only [fn_inv D f hx]
    have hG : ∀ g, G g ∈ fixedVectors₂ (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T Y) J := fun g => (mem_fix D).2 fun k hk z => by
      show C (f.1 (D.j k • z)) g = C (f.1 z) g
      rw [(mem_fix D).1 hf k hk z]
    have e : f = ∑ g ∈ S, g • G g := by
      apply Subtype.ext; funext z
      rw [Submodule.coe_sum, Finset.sum_apply, hC z]
      simp only [Submodule.coe_smul, Pi.smul_apply]
      rfl
    rw [e]
    exact Submodule.sum_mem _ fun g hg => Submodule.smul_mem_smul (Ideal.subset_span hg) (hG g)

theorem tr_apply {U V : Subgroup (GQ w m)} [Fintype (U ⧸ TameTaylorWilesSystems.cap U V 1)] (f : HSetFunctionStatements.kernelInvariantFunctions D Z T Y) (z : Z) :
    ((hkG (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T Y) U V 1 f : HSetFunctionStatements.kernelInvariantFunctions D Z T Y) : Z → Y) z =
      ∑ c : U ⧸ TameTaylorWilesSystems.cap U V 1, f.1 ((D.j (c.out : GQ w m))⁻¹ • z) := by
  rw [FixedSubmoduleDiagonalResidue.heckeOperator_eq_sum_quotient, Submodule.coe_sum, Finset.sum_apply]
  simp only [mul_one, rho_apply]

section rel
theorem rel_self (U : Subgroup (GQ w m)) (z : Z) : z ∈ orbitModBotLevel D U z := ⟨1, U.one_mem, 1, one_mem _, by simp⟩

theorem rel_symm {U : Subgroup (GQ w m)} {z z' : Z} (h : z' ∈ orbitModBotLevel D U z) : z ∈ orbitModBotLevel D U z' := by
  obtain ⟨u, hu, x, hx, rfl⟩ := h
  refine ⟨u⁻¹, U.inv_mem hu, x⁻¹, inv_mem hx, ?_⟩
  rw [comm_smul D hx, inv_smul_smul, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]

theorem rel_trans {U : Subgroup (GQ w m)} {z z' z'' : Z} (h : z' ∈ orbitModBotLevel D U z) (h' : z'' ∈ orbitModBotLevel D U z') :
    z'' ∈ orbitModBotLevel D U z := by
  obtain ⟨u, hu, x, hx, rfl⟩ := h
  obtain ⟨u', hu', x', hx', rfl⟩ := h'
  refine ⟨u' * u, U.mul_mem hu' hu, x' * x, mul_mem hx' hx, ?_⟩
  rw [map_mul, mul_smul x' x, mul_smul (D.j u') (D.j u), comm_smul D hx]

def orbitModBotLevelSetoid (U : Subgroup (GQ w m)) : Setoid Z := ⟨fun z z' => z' ∈ orbitModBotLevel D U z, ⟨rel_self D U, rel_symm D, rel_trans D⟩⟩

def orbitRepresentativePoint (U : Subgroup (GQ w m)) (z : Z) : Z := Quotient.out (s := orbitModBotLevelSetoid D U) (Quotient.mk (orbitModBotLevelSetoid D U) z)

theorem rep_rel (U : Subgroup (GQ w m)) (z : Z) : z ∈ orbitModBotLevel D U (orbitRepresentativePoint D U z) := Quotient.mk_out (s := orbitModBotLevelSetoid D U) z

theorem rep_eq {U : Subgroup (GQ w m)} {z z' : Z} (h : z' ∈ orbitModBotLevel D U z) : orbitRepresentativePoint D U z' = orbitRepresentativePoint D U z := by
  unfold orbitRepresentativePoint; rw [Quotient.sound (s := orbitModBotLevelSetoid D U) h]

theorem mem_iff {V : Subgroup (GQ w m)} {r y y' : Z} (h : y' ∈ orbitModBotLevel D V y) : y' ∈ orbitModBotLevel D V r ↔ y ∈ orbitModBotLevel D V r :=
  ⟨fun h' => rel_trans D h' (rel_symm D h), fun h' => rel_trans D h' h⟩

theorem smul_x (V : Subgroup (GQ w m)) {x : ℋ} (hx : x ∈ D.lev ⊥) (y : Z) : x • y ∈ orbitModBotLevel D V y :=
  ⟨1, V.one_mem, x, hx, by simp⟩

theorem smul_j {V : Subgroup (GQ w m)} {v : GQ w m} (hv : v ∈ V) (y : Z) : D.j v • y ∈ orbitModBotLevel D V y :=
  ⟨v, hv, 1, one_mem _, by simp⟩

theorem cnt_eq {U V : Subgroup (GQ w m)} [Fintype (U ⧸ TameTaylorWilesSystems.cap U V 1)] {r z : Z} (hz : z ∈ orbitModBotLevel D U r) :
    Fintype.card {c : U ⧸ TameTaylorWilesSystems.cap U V 1 // (D.j (c.out : GQ w m))⁻¹ • z ∈ orbitModBotLevel D V r} =
      Fintype.card {c : U ⧸ TameTaylorWilesSystems.cap U V 1 // (D.j (c.out : GQ w m))⁻¹ • r ∈ orbitModBotLevel D V r} := by
  obtain ⟨u, hu, x, hx, rfl⟩ := hz
  refine Fintype.card_congr (Equiv.subtypeEquiv (MulAction.toPerm ((⟨u, hu⟩ : U)⁻¹)) fun c => ?_)
  rw [MulAction.toPerm_apply]
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (TameTaylorWilesSystems.cap U V 1) ((⟨u, hu⟩ : U)⁻¹ * c.out)
  have e1 : (⟨u, hu⟩ : U)⁻¹ • c = QuotientGroup.mk ((⟨u, hu⟩ : U)⁻¹ * c.out) := by
    conv_lhs => rw [← QuotientGroup.out_eq' c]
    rfl
  have hv : ((h : U) : GQ w m) ∈ V := by simpa using TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.1 h.2
  rw [e1, hh]
  have e2 : (D.j ((((⟨u, hu⟩ : U)⁻¹ * c.out * h : U)) : GQ w m))⁻¹ • r =
      D.j (((h : U) : GQ w m)⁻¹) • ((D.j (c.out : GQ w m))⁻¹ • D.j u • r) := by
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_inv, mul_inv_rev, inv_inv, mul_smul]
  have e3 : (D.j (c.out : GQ w m))⁻¹ • x • D.j u • r = x • ((D.j (c.out : GQ w m))⁻¹ • D.j u • r) := by
    rw [← map_inv, comm_smul D hx]
  rw [e2, e3, mem_iff D (smul_x D V hx _), mem_iff D (smul_j D (V.inv_mem hv) _)]
end rel

section cut
variable (U V : Subgroup (GQ w m)) [Fintype (U ⧸ TameTaylorWilesSystems.cap U V 1)]

def tameIndex (z : Z) : ℕ := Fintype.card {c : U ⧸ TameTaylorWilesSystems.cap U V 1 // (D.j (c.out : GQ w m))⁻¹ • z ∈ orbitModBotLevel D V z}

def tameIndexInverse (T : Type) [CommRing T] (z : Z) : T :=
  if h : IsUnit (tameIndex D U V z : T) then ((h.unit⁻¹ : Tˣ) : T) else 0

theorem tameIndexInverse_mul_tameIndex {z : Z} (h : IsUnit (tameIndex D U V z : T)) : tameIndexInverse D U V T z * (tameIndex D U V z : T) = 1 := by
  rw [tameIndexInverse, dif_pos h]; exact h.val_inv_mul

theorem idx_unit {l n : ℕ} (hl : l.Prime) (hn : (l : T) ^ n = 0) (ht : HSetFunctionStatements.HasTameStabilizers D Z l) (hUK : U ≤ MaximalCompactAtQ w m)
    (hVU : V ≤ U) (hcore : ∀ k ∈ MaximalCompactAtQ w m, Classicality.IsPrincipalCongruence k → ∀ u ∈ U, u⁻¹ * k * u ∈ V) (z : Z) :
    IsUnit (tameIndex D U V z : T) :=
  unit_of hn (by rw [tameIndex, ← Nat.card_eq_fintype_card]; exact idx_coprime D hl ht hUK hVU hcore z)

def orbitRestrictionDivIndex : HSetFunctionStatements.kernelInvariantFunctions D Z T Y →ₗ[T] HSetFunctionStatements.kernelInvariantFunctions D Z T Y where
  toFun f := mkFn D (fun z => if z ∈ orbitModBotLevel D V (orbitRepresentativePoint D U z) then tameIndexInverse D U V T (orbitRepresentativePoint D U z) • f.1 z else 0)
    fun x hx z => by rw [rep_eq D (smul_x D U hx z), mem_iff D (smul_x D V hx z), fn_inv D f hx]
  map_add' f g := by
    apply Subtype.ext; funext z
    show (if z ∈ orbitModBotLevel D V (orbitRepresentativePoint D U z) then tameIndexInverse D U V T (orbitRepresentativePoint D U z) • (f.1 z + g.1 z) else 0) =
      (if z ∈ orbitModBotLevel D V (orbitRepresentativePoint D U z) then tameIndexInverse D U V T (orbitRepresentativePoint D U z) • f.1 z else 0) +
        (if z ∈ orbitModBotLevel D V (orbitRepresentativePoint D U z) then tameIndexInverse D U V T (orbitRepresentativePoint D U z) • g.1 z else 0)
    split_ifs <;> simp [smul_add]
  map_smul' c f := by
    apply Subtype.ext; funext z
    show (if z ∈ orbitModBotLevel D V (orbitRepresentativePoint D U z) then tameIndexInverse D U V T (orbitRepresentativePoint D U z) • (c • f.1 z) else 0) =
      c • (if z ∈ orbitModBotLevel D V (orbitRepresentativePoint D U z) then tameIndexInverse D U V T (orbitRepresentativePoint D U z) • f.1 z else 0)
    split_ifs <;> simp [smul_comm c]

theorem cut_apply (f : HSetFunctionStatements.kernelInvariantFunctions D Z T Y) (z : Z) :
    (orbitRestrictionDivIndex D U V f).1 z = if z ∈ orbitModBotLevel D V (orbitRepresentativePoint D U z) then tameIndexInverse D U V T (orbitRepresentativePoint D U z) • f.1 z else 0 := rfl

theorem cut_fix (hVU : V ≤ U) {f : HSetFunctionStatements.kernelInvariantFunctions D Z T Y} (hf : f ∈ fixedVectors₂ (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T Y) V) :
    orbitRestrictionDivIndex D U V f ∈ fixedVectors₂ (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T Y) V :=
  (mem_fix D).2 fun v hv z => by
    rw [cut_apply, cut_apply, rep_eq D (smul_j D (hVU hv) z), mem_iff D (smul_j D hv z), (mem_fix D).1 hf v hv z]

theorem fin_sum {l n : ℕ} (hl : l.Prime) (hn : (l : T) ^ n = 0) (ht : HSetFunctionStatements.HasTameStabilizers D Z l) (hUK : U ≤ MaximalCompactAtQ w m)
    (hVU : V ≤ U) (hcore : ∀ k ∈ MaximalCompactAtQ w m, Classicality.IsPrincipalCongruence k → ∀ u ∈ U, u⁻¹ * k * u ∈ V) (z : Z) (a : Y) :
    ∑ c : U ⧸ TameTaylorWilesSystems.cap U V 1, (if (D.j (c.out : GQ w m))⁻¹ • z ∈ orbitModBotLevel D V (orbitRepresentativePoint D U z) then
      tameIndexInverse D U V T (orbitRepresentativePoint D U z) • a else 0) = a := by
  rw [← Finset.sum_filter, Finset.sum_const, ← Fintype.card_subtype, cnt_eq D (rep_rel D U z),
    ← Nat.cast_smul_eq_nsmul T, smul_smul]
  have : ((tameIndex D U V (orbitRepresentativePoint D U z) : ℕ) : T) * tameIndexInverse D U V T (orbitRepresentativePoint D U z) = 1 := by
    rw [mul_comm]; exact tameIndexInverse_mul_tameIndex D U V (idx_unit D U V hl hn ht hUK hVU hcore _)
  rw [tameIndex] at this
  rw [this, one_smul]

theorem tr_cut {l n : ℕ} (hl : l.Prime) (hn : (l : T) ^ n = 0) (ht : HSetFunctionStatements.HasTameStabilizers D Z l) (hUK : U ≤ MaximalCompactAtQ w m)
    (hVU : V ≤ U) (hcore : ∀ k ∈ MaximalCompactAtQ w m, Classicality.IsPrincipalCongruence k → ∀ u ∈ U, u⁻¹ * k * u ∈ V) {y : HSetFunctionStatements.kernelInvariantFunctions D Z T Y}
    (hy : y ∈ fixedVectors₂ (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T Y) U) : hkG (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T Y) U V 1 (orbitRestrictionDivIndex D U V y) = y := by
  apply Subtype.ext; funext z
  rw [tr_apply]
  have e1 : ∀ c : U ⧸ TameTaylorWilesSystems.cap U V 1, (orbitRestrictionDivIndex D U V y).1 ((D.j (c.out : GQ w m))⁻¹ • z) =
      if (D.j (c.out : GQ w m))⁻¹ • z ∈ orbitModBotLevel D V (orbitRepresentativePoint D U z) then tameIndexInverse D U V T (orbitRepresentativePoint D U z) • y.1 z else 0 := by
    intro c
    have hc : (D.j (c.out : GQ w m))⁻¹ • z ∈ orbitModBotLevel D U z := by
      rw [← map_inv]; exact smul_j D (U.inv_mem c.out.2) z
    have hyc : y.1 ((D.j (c.out : GQ w m))⁻¹ • z) = y.1 z := by
      rw [← map_inv]; exact (mem_fix D).1 hy _ (U.inv_mem c.out.2) z
    rw [cut_apply, rep_eq D hc, hyc]
  rw [Finset.sum_congr rfl fun c _ => e1 c]
  exact fin_sum D U V hl hn ht hUK hVU hcore z _

end cut
end NormFunctor.TraceOnOrbitFunctions

end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi HyperspecialFactorData fixedVectors₂ hkG diamondElementPi)

noncomputable section
namespace NormFunctor.TameTraceKernel₂
open NormFunctor.TameIndexCoprime NormFunctor.TraceOnOrbitFunctions NormFunctor.CharacterTraceInvariance

section ker
variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}
  {ℋ : Type} [Group ℋ] {K : Subgroup ℋ} (D : HyperspecialFactorData w m ℋ K) {Z : Type} [MulAction ℋ Z]
  {T Y : Type} [CommRing T] [AddCommGroup Y] [Module T Y]
  {Δ : Type} [AddCommGroup Δ] [Fintype Δ] {I K1 : Subgroup (GQ w m)} [Fintype (I ⧸ TameTaylorWilesSystems.cap I K1 1)]
  {χ : GQ w m → Δ} (hχ : IsSurjectiveHomWithKernel I K1 χ)
include hχ

theorem ker_tr {l n : ℕ} (hl : l.Prime) (hn : (l : T) ^ n = 0) (ht : HSetFunctionStatements.HasTameStabilizers D Z l) (hIK : I ≤ MaximalCompactAtQ w m)
    (hcore : ∀ k ∈ MaximalCompactAtQ w m, Classicality.IsPrincipalCongruence k → ∀ u ∈ I, u⁻¹ * k * u ∈ K1) {ι : Type} {d : ι → GQ w m}
    (hd : ∀ z, d z ∈ I) (hgen : ∀ δ, δ ∈ AddSubmonoid.closure (Set.range fun z => χ (d z)))
    {f : HSetFunctionStatements.kernelInvariantFunctions D Z T Y} (hf : f ∈ fixedVectors₂ (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T Y) K1) (h0 : hkG (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T Y) I K1 1 f = 0) :
    f ∈ ⨆ z, (fixedVectors₂ (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T Y) K1).map (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T Y (d z) - 1) := by
  set ρ := HSetFunctionStatements.kernelInvariantFunctionsRep D Z T Y
  have hVU : K1 ≤ I := hχ.subI
  let hδ : Δ → HSetFunctionStatements.kernelInvariantFunctions D Z T Y := fun δ => orbitRestrictionDivIndex D I K1 (ρ (quotientHomSection hχ δ) f)
  have hmem : ∀ δ, hδ δ ∈ fixedVectors₂ ρ K1 := fun δ => cut_fix D I K1 hVU (TameQuotientSums.fix_conj ρ hχ (sec_mem hχ δ) hf)
  have hA : ∑ δ, hδ δ = 0 := by
    simp only [hδ]
    rw [← map_sum, ← TameQuotientSums.tr_sum ρ hχ hf, h0, map_zero]
  have hB : ∑ δ, ρ (quotientHomSection hχ δ)⁻¹ (hδ δ) = f := by
    apply Subtype.ext; funext z
    rw [Submodule.coe_sum, Finset.sum_apply]
    let Fn : GQ w m → Y := fun g => if (D.j g)⁻¹ • z ∈ orbitModBotLevel D K1 (orbitRepresentativePoint D I z) then tameIndexInverse D I K1 T (orbitRepresentativePoint D I z) • f.1 z else 0
    have hF : ∀ g ∈ I, ∀ h ∈ K1, Fn (g * h) = Fn g := fun g _ h hh => by
      simp only [Fn]
      rw [map_mul, mul_inv_rev, mul_smul, ← map_inv, mem_iff D (smul_j D (K1.inv_mem hh) _)]
    have eδ : ∀ δ, (ρ (quotientHomSection hχ δ)⁻¹ (hδ δ)).1 z = Fn (quotientHomSection hχ δ)⁻¹ := by
      intro δ
      rw [rho_apply, cut_apply]
      have e1 : (D.j (quotientHomSection hχ δ)⁻¹)⁻¹ • z = D.j (quotientHomSection hχ δ) • z := by rw [map_inv, inv_inv]
      rw [e1, rep_eq D (smul_j D (sec_mem hχ δ) z), rho_apply, inv_smul_smul]
      simp only [Fn, map_inv, inv_inv]
    rw [Finset.sum_congr rfl fun δ _ => eδ δ, TameQuotientSums.sum_inv hχ Fn hF, ← TameQuotientSums.sum_sec hχ Fn hF]
    exact fin_sum D I K1 hl hn ht hIK hVU hcore z _
  have e : f = ∑ δ, (ρ (quotientHomSection hχ δ)⁻¹ (hδ δ) - hδ δ) := by
    rw [Finset.sum_sub_distrib, hA, sub_zero, hB]
  rw [e]
  exact Submodule.sum_mem _ fun δ _ => TameQuotientSums.all_I ρ hχ hd hgen (I.inv_mem (sec_mem hχ δ)) (hmem δ)

end ker
end NormFunctor.TameTraceKernel₂

namespace NormFunctor.C
open NormFunctor.TameIndexCoprime NormFunctor.TraceOnOrbitFunctions NormFunctor.FixedSubmoduleDiagonalResidue

theorem first_tame_condition_holds : NormFunctor.HSetFunctionStatements.TameC1 := by
  intro F _ _ q m w l n ϖ u ℋ Z _ _ K D T Y _ _ _ _ hl hT hm hn ht
  set ρ := HSetFunctionStatements.kernelInvariantFunctionsRep D Z T Y
  obtain ⟨hfin, hdia, -⟩ := NormFunctor.C.hExactM F q w m (l ^ n) ϖ u T (HSetFunctionStatements.kernelInvariantFunctions D Z T Y) ρ hT hm
  have mK : MaximalCompactAtQ w m ∈ ({MaximalCompactAtQ w m, IwQ w m, IwahoriPowerSubgroupPi w m (l ^ n)} : Set _) := Set.mem_insert _ _
  have m1 : IwahoriPowerSubgroupPi w m (l ^ n) ∈ ({MaximalCompactAtQ w m, IwQ w m, IwahoriPowerSubgroupPi w m (l ^ n)} : Set _) :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  have hIK : IwQ w m ≤ MaximalCompactAtQ w m := fun g hg i _ => ParahoricBruhatDecomposition.iwahori_le_Kx (hg i (Set.mem_univ _))
  have hχ := DiamondGroupGenerators.chiH_chiQ_of_diamondElementPi_mem hT (fun z => (hdia z).2)
  have hK1 : IwahoriPowerSubgroupPi w m (l ^ n) ≤ IwQ w m := hχ.subI
  have := DiamondGroupGenerators.finite_zmod_functions_of_taylorWilesLocalData (m := m) hT
  have := Fintype.ofFinite (Fin q × Fin m → ZMod (l ^ n))
  have := CharacterTraceInvariance.fin_quot hχ
  have := Fintype.ofFinite (IwQ w m ⧸ TameTaylorWilesSystems.cap (IwQ w m) (IwahoriPowerSubgroupPi w m (l ^ n)) 1)
  have : Finite (MaximalCompactAtQ w m ⧸ TameTaylorWilesSystems.cap (MaximalCompactAtQ w m) (IwahoriPowerSubgroupPi w m (l ^ n)) 1) := (hfin _ mK _ m1 1).1
  have := Fintype.ofFinite (MaximalCompactAtQ w m ⧸ TameTaylorWilesSystems.cap (MaximalCompactAtQ w m) (IwahoriPowerSubgroupPi w m (l ^ n)) 1)
  have cI := conj_mem_iwahoriPowerSubgroupPi_of_prin hIK (l ^ n)
  have cK := conj_mem_iwahoriPowerSubgroupPi_of_prin (le_refl (MaximalCompactAtQ w m)) (l ^ n)
  refine ⟨fun y hy => ⟨_, cut_fix D _ _ hK1 (fixedSubmodule_antitone ρ hK1 hy), tr_cut D _ _ hl hn ht hIK hK1 cI hy⟩,
    fun y hy => ⟨_, cut_fix D _ _ (hK1.trans hIK) (fixedSubmodule_antitone ρ (hK1.trans hIK) hy),
      tr_cut D _ _ hl hn ht le_rfl (hK1.trans hIK) cK hy⟩, fun 𝔠 x hx => ⟨fun h => ?_, fun h => ?_⟩,
    fun 𝔠 y hy hy' => (mem_smul D 𝔠 hy).2 ((mem_smul D 𝔠 (fixedSubmodule_antitone ρ hIK hy)).1 hy')⟩
  · have htr : hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m (l ^ n)) 1 x ∈ fixedVectors₂ ρ (IwQ w m) := heckeOperator_mem_fixedSubmodule ρ hx
    set x' := orbitRestrictionDivIndex D (IwQ w m) (IwahoriPowerSubgroupPi w m (l ^ n)) (hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m (l ^ n)) 1 x)
    have hx'f : x' ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m (l ^ n)) := cut_fix D _ _ hK1 (fixedSubmodule_antitone ρ hK1 htr)
    have hx' : x' ∈ 𝔠 • fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m (l ^ n)) := by
      refine (mem_smul D 𝔠 hx'f).2 fun z => ?_
      rw [cut_apply]
      split_ifs
      · exact Submodule.smul_mem _ _ ((mem_smul D 𝔠 htr).1 h z)
      · exact Submodule.zero_mem _
    have hwf : x - x' ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m (l ^ n)) := sub_mem hx hx'f
    have h0 : hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m (l ^ n)) 1 (x - x') = 0 := by
      rw [map_sub, tr_cut D _ _ hl hn ht hIK hK1 cI htr, sub_self]
    have hk := TameTraceKernel₂.ker_tr D hχ hl hn ht hIK cI (d := diamondElementPi u) (fun z => (hdia z).2) (DiamondGroupGenerators.mem_closure_range_chiQ_diamondElementPi hT) hwf h0
    exact Submodule.mem_sup.2 ⟨x', hx', x - x', hk, add_sub_cancel _ _⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
    have hb0 : hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m (l ^ n)) 1 b = 0 := by
      refine Submodule.iSup_induction _ (motive := fun b => hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m (l ^ n)) 1 b = 0) hb
        (fun z b hb => ?_) (map_zero _) (fun b b' h1 h2 => by rw [map_add, h1, h2, add_zero])
      obtain ⟨g, hg, rfl⟩ := hb
      rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, TameQuotientSums.tr_inv ρ hχ (hdia z).2 hg, sub_self]
    have haf : a ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m (l ^ n)) := Submodule.smul_le_right ha
    have htr : hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m (l ^ n)) 1 a ∈ fixedVectors₂ ρ (IwQ w m) := heckeOperator_mem_fixedSubmodule ρ haf
    rw [map_add, hb0, add_zero]
    refine (mem_smul D 𝔠 htr).2 fun z => ?_
    rw [tr_apply]
    exact Submodule.sum_mem _ fun c _ => (mem_smul D 𝔠 haf).1 ha _

end NormFunctor.C

end
end
section

open NormFunctor (GQ MaximalCompactAtQ IwQ fixedVectors₂ hkG HyperspecialFactorData)
open scoped Classical

noncomputable section
namespace NormFunctor.PointwiseLineSum
open NormFunctor.FixedSubmoduleDiagonalResidue

section gen
variable {T 𝒢 N : Type} [CommRing T] [Group 𝒢] [AddCommGroup N] [Module T N] (ρ : Representation T 𝒢 N)
  {KK I P : Subgroup 𝒢} {s : 𝒢}

theorem out_eq {x : N} (hx : x ∈ fixedVectors₂ ρ I) (g : P) :
    ρ (((QuotientGroup.mk g : P ⧸ I.subgroupOf P).out : P) : 𝒢) x = ρ (g : 𝒢) x := by
  obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul (I.subgroupOf P) g
  have hjI : ((j : P) : 𝒢) ∈ I := Subgroup.mem_subgroupOf.1 j.2
  rw [hj, Subgroup.coe_mul, map_mul, Module.End.mul_apply, (mem_fixedSubmodule_iff₂ ρ).1 hx _ hjI]

theorem line_sum (hL : ParahoricLineConstancy.IsRankOneBruhatDecomposition KK I P s) [Fintype (I ⧸ TameTaylorWilesSystems.cap I I s)] [Fintype (P ⧸ I.subgroupOf P)] {x : N}
    (hx : x ∈ fixedVectors₂ ρ I) : ∑ p : P ⧸ I.subgroupOf P, ρ ((p.out : P) : 𝒢) x = x + hkG ρ I I s x := by
  rw [heckeOperator_eq_sum_quotient, ← (ParahoricLineConstancy.bruhatCellCosetMap_bijective hL).sum_comp, Fintype.sum_option]
  congr 1
  · show ρ (((QuotientGroup.mk (1 : P) : P ⧸ I.subgroupOf P).out : P) : 𝒢) x = x
    rw [out_eq ρ hx]; simp
  · refine Finset.sum_congr rfl fun c _ => ?_
    show ρ (((QuotientGroup.mk (⟨(c.out : 𝒢) * s, P.mul_mem (hL.iwahori_le_parahoric c.out.2) hL.memP⟩ : P) :
      P ⧸ I.subgroupOf P).out : P) : 𝒢) x = _
    rw [out_eq ρ hx]

theorem line_inv [Fintype (P ⧸ I.subgroupOf P)] {x : N} (hx : x ∈ fixedVectors₂ ρ I) {q : 𝒢} (hq : q ∈ P) :
    ρ q (∑ p : P ⧸ I.subgroupOf P, ρ ((p.out : P) : 𝒢) x) = ∑ p : P ⧸ I.subgroupOf P, ρ ((p.out : P) : 𝒢) x := by
  rw [map_sum]
  refine Fintype.sum_equiv (MulAction.toPerm (⟨q, hq⟩ : P)) _ _ fun p => ?_
  rw [MulAction.toPerm_apply]
  conv_rhs => rw [← QuotientGroup.out_eq' p]
  have e : ((⟨q, hq⟩ : P) • (QuotientGroup.mk p.out : P ⧸ I.subgroupOf P)) = QuotientGroup.mk (⟨q, hq⟩ * p.out) := rfl
  rw [e, out_eq ρ hx, Subgroup.coe_mul, map_mul, Module.End.mul_apply]
end gen

section fn
variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {ℋ : Type} [Group ℋ] {K : Subgroup ℋ} (D : HyperspecialFactorData w m ℋ K) (Z : Type) [MulAction ℋ Z] (T κ : Type) [CommRing T]

def ValIn (𝔠 : Ideal T) (f : HSetFunctionStatements.kernelInvariantFunctions D Z T (κ → T)) : Prop := ∀ z k, f.1 z k ∈ 𝔠

variable {D Z T κ} {𝔠 : Ideal T}

theorem rho_val (g : GQ w m) (f : HSetFunctionStatements.kernelInvariantFunctions D Z T (κ → T)) (z : Z) :
    (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T) g f).1 z = f.1 ((D.j g)⁻¹ • z) := rfl

theorem valIn_add {f f' : HSetFunctionStatements.kernelInvariantFunctions D Z T (κ → T)} (h : ValIn D Z T κ 𝔠 f) (h' : ValIn D Z T κ 𝔠 f') : ValIn D Z T κ 𝔠 (f + f') :=
  fun z k => by simpa using 𝔠.add_mem (h z k) (h' z k)

theorem valIn_sub {f f' : HSetFunctionStatements.kernelInvariantFunctions D Z T (κ → T)} (h : ValIn D Z T κ 𝔠 f) (h' : ValIn D Z T κ 𝔠 f') : ValIn D Z T κ 𝔠 (f - f') :=
  fun z k => by simpa using 𝔠.sub_mem (h z k) (h' z k)

theorem valIn_neg {f : HSetFunctionStatements.kernelInvariantFunctions D Z T (κ → T)} (h : ValIn D Z T κ 𝔠 f) : ValIn D Z T κ 𝔠 (-f) :=
  fun z k => by simpa using 𝔠.neg_mem (h z k)

theorem valIn_kernelInvariantFunctionsRep {f : HSetFunctionStatements.kernelInvariantFunctions D Z T (κ → T)} (h : ValIn D Z T κ 𝔠 f) (g : GQ w m) :
    ValIn D Z T κ 𝔠 (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T) g f) := fun z k => by rw [rho_val]; exact h _ k

theorem valIn_of_mem_smul {S : Submodule T (HSetFunctionStatements.kernelInvariantFunctions D Z T (κ → T))} {f : HSetFunctionStatements.kernelInvariantFunctions D Z T (κ → T)} (h : f ∈ 𝔠 • S) :
    ValIn D Z T κ 𝔠 f :=
  Submodule.smul_induction_on h (fun c hc s _ z k => by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; exact 𝔠.mul_mem_right _ hc)
    fun _ _ hx hy => valIn_add hx hy

theorem mem_smul_fixS_of_valIn [Finite T] {J : Subgroup (GQ w m)} {f : HSetFunctionStatements.kernelInvariantFunctions D Z T (κ → T)}
    (hf : f ∈ fixedVectors₂ (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T)) J) (hp : ValIn D Z T κ 𝔠 f) :
    f ∈ 𝔠 • fixedVectors₂ (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T)) J := by
  have := Fintype.ofFinite T
  let g : T → HSetFunctionStatements.kernelInvariantFunctions D Z T (κ → T) := fun c =>
    ⟨fun z k => if f.1 z k = c then 1 else 0, fun u hu hp' z => by
      have e : f.1 (u • z) = f.1 z := f.2 u hu hp' z
      funext k; simp only [e]⟩
  have hg : ∀ c, g c ∈ fixedVectors₂ (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T)) J := by
    intro c
    refine (mem_fixedSubmodule_iff₂ _).2 fun u hu => ?_
    have e := (mem_fixedSubmodule_iff₂ _).1 hf u hu
    apply Subtype.ext; funext z k
    have e' : f.1 ((D.j u)⁻¹ • z) = f.1 z := by rw [← rho_val, e]
    show (if f.1 ((D.j u)⁻¹ • z) k = c then (1 : T) else 0) = _
    rw [e']
  have e : f = ∑ c ∈ Finset.univ.filter (· ∈ 𝔠), c • g c := by
    apply Subtype.ext; funext z k
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    show f.1 z k = ∑ c ∈ _, c * (if f.1 z k = c then (1 : T) else 0)
    simp [mul_ite, hp z k]
  rw [e]
  exact Submodule.sum_mem _ fun c hc => Submodule.smul_mem_smul (Finset.mem_filter.1 hc).2 (hg c)

end fn
end NormFunctor.PointwiseLineSum
end
end
section

open NormFunctor (GQ MaximalCompactAtQ IwQ fixedVectors₂ hkG HyperspecialFactorData)
open scoped Classical

noncomputable section
namespace NormFunctor.PointwiseOrbitClosure
open NormFunctor.FixedSubmoduleDiagonalResidue NormFunctor.PointwiseLineSum

variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {ℋ : Type} [Group ℋ] {K : Subgroup ℋ} {D : HyperspecialFactorData w m ℋ K} {Z : Type} [MulAction ℋ Z] {T κ : Type} [CommRing T]

theorem valIn_rep_sub_self_of_mem_of_mem_fixS {KK I P : Subgroup (GQ w m)} {s : GQ w m} (hL : ParahoricLineConstancy.IsRankOneBruhatDecomposition KK I P s) [Finite (I ⧸ TameTaylorWilesSystems.cap I I s)]
    {𝔠 𝔠' : Ideal T} (h2 : ∀ c, 2 * c ∈ 𝔠 → c ∈ 𝔠') {x : HSetFunctionStatements.kernelInvariantFunctions D Z T (κ → T)}
    (hx : x ∈ fixedVectors₂ (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T)) I)
    (hyp : hkG (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T)) I I s x - x ∈ 𝔠 • fixedVectors₂ (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T)) I) {g : GQ w m} (hg : g ∈ P) :
    ValIn D Z T κ 𝔠' (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T) g x - x) := by
  have := Fintype.ofFinite (I ⧸ TameTaylorWilesSystems.cap I I s)
  have : Finite (P ⧸ I.subgroupOf P) := ParahoricLineConstancy.fin_P hL
  have := Fintype.ofFinite (P ⧸ I.subgroupOf P)
  set S := ∑ p : P ⧸ I.subgroupOf P, HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T) ((p.out : P) : GQ w m) x with hSdef
  have hS : hkG (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T)) I I s x = S - x := by
    rw [hSdef, line_sum _ hL hx]; abel
  have hqS : HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T) g S = S := line_inv _ hx hg
  have a1 := valIn_of_mem_smul hyp
  have a2 := valIn_kernelInvariantFunctionsRep a1 g
  have key : HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T) g (hkG (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T)) I I s x - x) -
      (hkG (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T)) I I s x - x) = (2 : T) • (x - HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T) g x) := by
    rw [hS, map_sub, map_sub, hqS, two_smul]; abel
  have a3 := valIn_sub a2 a1
  rw [key] at a3
  intro z k
  have := h2 _ (by simpa using a3 z k)
  simpa using 𝔠'.neg_mem this

theorem valIn_rep_sub_self_of_mem_closure {𝔠 : Ideal T} {x : HSetFunctionStatements.kernelInvariantFunctions D Z T (κ → T)} {S0 : Set (GQ w m)}
    (h : ∀ g ∈ S0, ValIn D Z T κ 𝔠 (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T) g x - x)) {g : GQ w m} (hg : g ∈ Subgroup.closure S0) :
    ValIn D Z T κ 𝔠 (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T) g x - x) := by
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one => intro z k; simp
  | mul a b _ _ h1 h2 =>
    have e : HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T) (a * b) x - x = HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T) a (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T) b x - x) +
        (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T) a x - x) := by
      rw [map_mul, Module.End.mul_apply, map_sub]; abel
    rw [e]; exact valIn_add (valIn_kernelInvariantFunctionsRep h2 a) h1
  | inv a _ h1 =>
    have e : HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T) a⁻¹ x - x = -HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T) a⁻¹ (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T) a x - x) := by
      rw [map_sub, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]; abel
    rw [e]; exact valIn_neg (valIn_kernelInvariantFunctionsRep h1 _)

variable (D) in
def botLevelMaximalCompactClosure : Subgroup ℋ := Subgroup.closure ((D.lev ⊥ : Set ℋ) ∪ D.j '' (MaximalCompactAtQ w m : Set (GQ w m)))

theorem lev_bot {u : ℋ} (hu : u ∈ K) (hp : D.p u = 1) : u ∈ D.lev ⊥ :=
  Subgroup.mem_inf.2 ⟨hu, Subgroup.mem_comap.2 (Subgroup.mem_bot.2 hp)⟩

theorem apply_smul_sub_apply_mem_of_valIn {𝔠 : Ideal T} {x : HSetFunctionStatements.kernelInvariantFunctions D Z T (κ → T)}
    (h : ∀ g ∈ MaximalCompactAtQ w m, ValIn D Z T κ 𝔠 (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T) g x - x)) {u : ℋ} (hu : u ∈ botLevelMaximalCompactClosure D) :
    ∀ z k, x.1 (u • z) k - x.1 z k ∈ 𝔠 := by
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    rcases hu with hl | ⟨g, hg, rfl⟩
    · obtain ⟨hK, hp⟩ := Subgroup.mem_inf.1 (SetLike.mem_coe.1 hl)
      intro z k
      have e : x.1 (u • z) = x.1 z := x.2 u hK (Subgroup.mem_bot.1 (Subgroup.mem_comap.1 hp)) z
      rw [e, sub_self]; exact 𝔠.zero_mem
    · intro z k
      have e : x.1 (D.j g • z) = (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T) g⁻¹ x).1 z := by rw [rho_val, map_inv, inv_inv]
      rw [e]
      simpa using h g⁻¹ ((MaximalCompactAtQ w m).inv_mem hg) z k
  | one => intro z k; simp
  | mul a b _ _ h1 h2 =>
    intro z k
    have := 𝔠.add_mem (h1 (b • z) k) (h2 z k)
    rw [mul_smul]
    convert this using 1; abel
  | inv a _ h1 =>
    intro z k
    have := 𝔠.neg_mem (h1 (a⁻¹ • z) k)
    rw [smul_inv_smul] at this
    convert this using 1; abel

theorem near_fix {𝔠 : Ideal T} {x : HSetFunctionStatements.kernelInvariantFunctions D Z T (κ → T)}
    (h : ∀ g ∈ MaximalCompactAtQ w m, ValIn D Z T κ 𝔠 (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T) g x - x)) :
    ∃ y ∈ fixedVectors₂ (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T)) (MaximalCompactAtQ w m), ValIn D Z T κ 𝔠 (x - y) := by
  let r : Z → Z := fun z => (Quotient.mk (MulAction.orbitRel (botLevelMaximalCompactClosure D) Z) z).out
  have hr : ∀ z, ∃ u ∈ botLevelMaximalCompactClosure D, r z = u • z := by
    intro z
    obtain ⟨⟨u, hu⟩, e⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel (botLevelMaximalCompactClosure D) Z) z))
    exact ⟨u, hu, e.symm⟩
  have hrr : ∀ u ∈ botLevelMaximalCompactClosure D, ∀ z, r (u • z) = r z := fun u hu z =>
    congrArg Quotient.out (Quotient.sound ⟨⟨u, hu⟩, rfl⟩)
  let y : HSetFunctionStatements.kernelInvariantFunctions D Z T (κ → T) := ⟨fun z => x.1 (r z), fun u hu hp z => by
    show x.1 (r (u • z)) = x.1 (r z)
    rw [hrr u (Subgroup.subset_closure (Or.inl (lev_bot hu hp))) z]⟩
  refine ⟨y, (mem_fixedSubmodule_iff₂ _).2 fun g hg => Subtype.ext (funext fun z => ?_), fun z k => ?_⟩
  · show x.1 (r ((D.j g)⁻¹ • z)) = x.1 (r z)
    rw [hrr _ ((botLevelMaximalCompactClosure D).inv_mem (Subgroup.subset_closure (Or.inr ⟨g, hg, rfl⟩))) z]
  · obtain ⟨u, hu, e⟩ := hr z
    have := 𝔠.neg_mem (apply_smul_sub_apply_mem_of_valIn h hu z k)
    show x.1 z k - x.1 (r z) k ∈ 𝔠
    rw [e]; convert this using 1; abel

end NormFunctor.PointwiseOrbitClosure
end
end
section

open NormFunctor (GQ MaximalCompactAtQ IwQ fixedVectors₂ hkG HyperspecialFactorData)
open scoped Classical

noncomputable section
namespace NormFunctor.C
open NormFunctor.FixedSubmoduleDiagonalResidue NormFunctor.PointwiseLineSum NormFunctor.PointwiseOrbitClosure

theorem second_tame_condition_holds : NormFunctor.HSetFunctionStatements.TameC2 := by
  intro F _ _ q m w l n ϖ u ℋ Z _ _ K D T κ _ _ _ hT hm _ _ 𝔠 𝔠' h2 x hx hyp
  obtain ⟨n', rfl⟩ : ∃ n', m = n' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨hfin, -, -⟩ := hExactM F q w (n' + 1) (l ^ n) ϖ u T (HSetFunctionStatements.kernelInvariantFunctions D Z T (κ → T)) (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T)) hT hm
  have mI : IwQ w (n' + 1) ∈ ({MaximalCompactAtQ w (n' + 1), IwQ w (n' + 1), IwahoriPowerSubgroupPi w (n' + 1) (l ^ n)} : Set _) :=
    Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hIK : IwQ w (n' + 1) ≤ MaximalCompactAtQ w (n' + 1) := fun g hg i _ => ParahoricBruhatDecomposition.iwahori_le_Kx (hg i (Set.mem_univ _))
  have hnear : ∀ g ∈ MaximalCompactAtQ w (n' + 1), ValIn D Z T κ 𝔠' (HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T) g x - x) := by
    intro g hg
    refine valIn_rep_sub_self_of_mem_closure ?_ (ParahoricSwapGeneration.closure_iwahori_union_simple_transpositions n' hg)
    rintro g (hg | ⟨⟨i, j⟩, rfl⟩)
    · have e : HSetFunctionStatements.kernelInvariantFunctionsRep D Z T (κ → T) g x = x := (mem_fixedSubmodule_iff₂ _).1 hx g hg
      rw [e, sub_self]; intro z k; simp
    · have hj : (j.succ : Fin (n' + 1)).val = (j.castSucc : Fin (n' + 1)).val + 1 := by simp
      have hL := ParahoricSwapGeneration.lineQ (w := w) i hj
      have : Finite (IwQ w (n' + 1) ⧸ TameTaylorWilesSystems.cap (IwQ w (n' + 1)) (IwQ w (n' + 1)) (ParahoricSwapGeneration.transpositionElementAt i j.castSucc j.succ)) :=
        (hfin _ mI _ mI _).1
      exact valIn_rep_sub_self_of_mem_of_mem_fixS hL h2 hx (hyp (Pi.mulSingle i (Equiv.swap j.castSucc j.succ))) hL.memP
  obtain ⟨y, hy, hxy⟩ := near_fix hnear
  refine ⟨y, hy, mem_smul_fixS_of_valIn (sub_mem hx (fixedSubmodule_antitone _ hIK hy)) hxy⟩

end NormFunctor.C
end
end
