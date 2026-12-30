import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.GeometricData
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
section
open CategoryTheory
open ArithmeticGroupCohomology (funRep Induces IsCoc IsCob headProd)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
section
variable {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T] {𝒜 ℬ : InvariantDownwardFamily Γ Y} {M : Rep.{0} T Γ}
def IsCls {n : ℕ} (f : coch 𝒜 ℬ M n) (x : Hy 𝒜 ℬ M n) : Prop :=
  ∃ z : (EquivariantCochainComplex 𝒜 ℬ M).cycles n, ((EquivariantCochainComplex 𝒜 ℬ M).iCycles n).hom z = f ∧ ((EquivariantCochainComplex 𝒜 ℬ M).homologyπ n).hom z = x
variable (𝒜 ℬ M) in
def boundary₂ : ∀ n, Submodule T (coch 𝒜 ℬ M n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (dCo 𝒜 ℬ M n)
def InvariantDownwardFamily.FamilyLe (𝒜 ℬ : InvariantDownwardFamily Γ Y) : Prop := ∀ A, 𝒜.mem A → ℬ.mem A
abbrev coefMap (𝒜 ℬ : InvariantDownwardFamily Γ Y) {M M' : Rep.{0} T Γ} (u : M ⟶ M') (n : ℕ) : Hrel 𝒜 ℬ M n →ₗ[T] Hrel 𝒜 ℬ M' n :=
  (Mor.ofLe (fun _ h => h) fun _ _ h => h).fr.map u n
def Kills {T : Type} [CommRing T] (I : Ideal T) (H : Type) [AddCommGroup H] [Module T H] : Prop := ∀ t ∈ I, ∀ x : H, t • x = 0
end
def ForallFamilyPairs (P : ∀ (Γ Y T : Type) [Group Γ] [MulAction Γ Y] [CommRing T], InvariantDownwardFamily Γ Y → InvariantDownwardFamily Γ Y → Rep.{0} T Γ → Prop) : Prop :=
  ∀ (Γ Y T : Type) [Group Γ] [MulAction Γ Y] [CommRing T] (𝒜 ℬ : InvariantDownwardFamily Γ Y) (M : Rep.{0} T Γ), P Γ Y T 𝒜 ℬ M
def ForallFamilyMorphisms (P : ∀ (Γ Γ' Y Y' T : Type) [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] [CommRing T] (𝒜 ℬ : InvariantDownwardFamily Γ Y)
    (𝒜' ℬ' : InvariantDownwardFamily Γ' Y') (M : Rep.{0} T Γ) (M' : Rep.{0} T Γ') (m : Mor 𝒜' ℬ' 𝒜 ℬ), (Rep.res m.φ M ⟶ M') → Prop) : Prop :=
  ∀ (Γ Γ' Y Y' T : Type) [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] [CommRing T] (𝒜 ℬ : InvariantDownwardFamily Γ Y)
    (𝒜' ℬ' : InvariantDownwardFamily Γ' Y') (M : Rep.{0} T Γ) (M' : Rep.{0} T Γ') (m : Mor 𝒜' ℬ' 𝒜 ℬ) (u : Rep.res m.φ M ⟶ M'),
    P Γ Γ' Y Y' T 𝒜 ℬ 𝒜' ℬ' M M' m u
def Elem : Prop := (ForallFamilyPairs fun _ _ T _ _ _ 𝒜 ℬ M => ∀ n,
    (∀ f : coch 𝒜 ℬ M n, dCo 𝒜 ℬ M n f = 0 ↔ ∃ x, IsCls f x) ∧ (∀ x : Hy 𝒜 ℬ M n, ∃ f, IsCls f x) ∧
    (∀ (f f' : coch 𝒜 ℬ M n) x x', IsCls f x → IsCls f' x' → (x = x' ↔ f - f' ∈ boundary₂ 𝒜 ℬ M n) ∧ IsCls (f + f') (x + x') ∧
      ∀ t : T, IsCls (t • f) (t • x)) ∧
    ∀ z : groupCohomology.cocycles M n, IsCls (homog 𝒜 M n (groupCohomology.iCocycles M n z)) (toBd 𝒜 M n (groupCohomology.π M n z))) ∧
  ForallFamilyMorphisms fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m u => ∀ n f x, IsCls f x → IsCls (m.pull u n f) (m.map u n x)
def MapLaw : Prop := (ForallFamilyPairs fun _ _ _ _ _ _ 𝒜 ℬ M => ∀ (m : Mor 𝒜 ℬ 𝒜 ℬ) (u : Rep.res m.φ M ⟶ M) n x,
    (∀ y, m.ψ y = y) → (∀ v : M.V, u.hom v = v) → m.map u n x = x) ∧
  (ForallFamilyMorphisms fun Γ Γ' Y Y' T _ _ _ _ _ 𝒜 ℬ 𝒜' ℬ' M M' m u => ∀ (Γ'' Y'' : Type) [Group Γ''] [MulAction Γ'' Y''] (𝒜'' ℬ'' : InvariantDownwardFamily Γ'' Y'')
    (M'' : Rep.{0} T Γ'') (m' : Mor 𝒜'' ℬ'' 𝒜' ℬ') (u' : Rep.res m'.φ M' ⟶ M'') (m'' : Mor 𝒜'' ℬ'' 𝒜 ℬ) (u'' : Rep.res m''.φ M ⟶ M''),
    (∀ y, m''.ψ y = m.ψ (m'.ψ y)) → (∀ v : M.V, u''.hom v = u'.hom (u.hom v)) → ∀ n x, m''.map u'' n x = m'.map u' n (m.map u n x)) ∧
  ∀ (Γ Γ' Y Y' T : Type) [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] [CommRing T] (𝒜 : InvariantDownwardFamily Γ Y) (𝒜' : InvariantDownwardFamily Γ' Y')
    (M : Rep.{0} T Γ) (M' : Rep.{0} T Γ') (m : Mor 𝒜' InvariantDownwardFamily.emp 𝒜 InvariantDownwardFamily.emp) (u : Rep.res m.φ M ⟶ M') n x,
    m.fr.map u n (toBd 𝒜 M n x) = toBd 𝒜' M' n (groupCohomology.map m.φ u n x)
def TripleLongExactSequence : Prop := ForallFamilyPairs fun Γ Y T _ _ _ 𝒜 ℬ M => ∀ (𝒞 : InvariantDownwardFamily Γ Y) (h : ℬ.FamilyLe 𝒜) (h' : 𝒞.FamilyLe ℬ),
  ∃ δ : ∀ n, Hy ℬ 𝒞 M n →ₗ[T] Hy 𝒜 ℬ M (n + 1),
    Function.Injective ((Mor.ofLe (𝒜 := 𝒜) (ℬ := ℬ) (𝒜' := 𝒜) (ℬ' := 𝒞) (fun _ a => a) fun A _ a => h' A a).map (𝟙 M) 0) ∧ ∀ n,
    Function.Exact ((Mor.ofLe (𝒜 := 𝒜) (ℬ := ℬ) (𝒜' := 𝒜) (ℬ' := 𝒞) (fun _ a => a) fun A _ a => h' A a).map (𝟙 M) n)
      ((Mor.ofLe (𝒜 := 𝒜) (ℬ := 𝒞) (𝒜' := ℬ) (ℬ' := 𝒞) h fun _ _ a => a).map (𝟙 M) n) ∧
    Function.Exact ((Mor.ofLe (𝒜 := 𝒜) (ℬ := 𝒞) (𝒜' := ℬ) (ℬ' := 𝒞) h fun _ _ a => a).map (𝟙 M) n) (δ n) ∧
    Function.Exact (δ n)
      ((Mor.ofLe (𝒜 := 𝒜) (ℬ := ℬ) (𝒜' := 𝒜) (ℬ' := 𝒞) (fun _ a => a) fun A _ a => h' A a).map (𝟙 M) (n + 1)) ∧
    ∀ (f : coch ℬ 𝒞 M n) x (g : coch 𝒜 𝒞 M n) (k : coch 𝒜 ℬ M (n + 1)), IsCls f x →
      (∀ y, ℬ.mem (Set.range y) → g.1 y = f.1 y) → k.1 = (dCo 𝒜 𝒞 M n g).1 → IsCls k (δ n x)
def RelativeLongExactSequence : Prop := ForallFamilyPairs fun Γ Y T _ _ _ 𝒜 ℬ M => (∀ (𝒞 : InvariantDownwardFamily Γ Y) (h : ℬ.FamilyLe 𝒜) (h' : 𝒞.FamilyLe ℬ),
    ∃ δ : ∀ n, Hrel ℬ 𝒞 M n →ₗ[T] Hrel 𝒜 ℬ M (n + 1), ∀ n,
    Function.Exact (relMap (𝒜 := 𝒜) (ℬ := ℬ) (𝒜' := 𝒜) (ℬ' := 𝒞) (fun _ a => a) (fun A _ a => h' A a) M n)
      (relMap (𝒜 := 𝒜) (ℬ := 𝒞) (𝒜' := ℬ) (ℬ' := 𝒞) h (fun _ _ a => a) M n) ∧
    Function.Exact (relMap (𝒜 := 𝒜) (ℬ := 𝒞) (𝒜' := ℬ) (ℬ' := 𝒞) h (fun _ _ a => a) M n) (δ n) ∧
    Function.Exact (δ n) (relMap (𝒜 := 𝒜) (ℬ := ℬ) (𝒜' := 𝒜) (ℬ' := 𝒞) (fun _ a => a) (fun A _ a => h' A a) M (n + 1))) ∧
  (Nonempty Y → ∃ (i : ∀ n, Hcs 𝒜 M n →ₗ[T] groupCohomology M n) (δ : ∀ n, Hbd 𝒜 M n →ₗ[T] Hcs 𝒜 M (n + 1)), ∀ n,
    Function.Exact (i n) (toBd 𝒜 M n) ∧ Function.Exact (toBd 𝒜 M n) (δ n) ∧ Function.Exact (δ n) (i (n + 1)) ∧
    ∀ x, toBd InvariantDownwardFamily.all M n (i n x) = relMap (𝒜 := InvariantDownwardFamily.all) (ℬ := 𝒜) (𝒜' := InvariantDownwardFamily.all) (ℬ' := InvariantDownwardFamily.emp) (fun _ a => a) (fun _ _ a => False.elim a) M n x)
def CoefficientLongExactSequence : Prop := ∀ (Γ Y T : Type) [Group Γ] [MulAction Γ Y] [CommRing T] (𝒜 ℬ : InvariantDownwardFamily Γ Y) (X : ShortComplex (Rep.{0} T Γ)),
  X.ShortExact → ∃ δ : ∀ n, Hrel 𝒜 ℬ X.X₃ n →ₗ[T] Hrel 𝒜 ℬ X.X₁ (n + 1), Function.Injective (coefMap 𝒜 ℬ X.f 0) ∧ ∀ n,
    Function.Exact (coefMap 𝒜 ℬ X.f n) (coefMap 𝒜 ℬ X.g n) ∧ Function.Exact (coefMap 𝒜 ℬ X.g n) (δ n) ∧
    Function.Exact (δ n) (coefMap 𝒜 ℬ X.f (n + 1)) ∧
    ∀ (f : coch 𝒜.fr ℬ.fr X.X₃ n) x (g : coch 𝒜.fr ℬ.fr X.X₂ n) (k : coch 𝒜.fr ℬ.fr X.X₁ (n + 1)), IsCls f x →
      (∀ y, X.g.hom (g.1 y) = f.1 y) → (∀ y, X.f.hom (k.1 y) = (dCo _ _ _ n g).1 y) → IsCls k (δ n x)
def ContiguousMapsAgree : Prop := ForallFamilyMorphisms fun _ _ _ _ _ _ _ _ _ _ 𝒜 ℬ 𝒜' ℬ' M M' m u => ∀ (m' : Mor 𝒜' ℬ' 𝒜 ℬ) (u' : Rep.res m'.φ M ⟶ M'),
  m'.φ = m.φ → (∀ v : M.V, u'.hom v = u.hom v) → (∀ A, 𝒜'.mem A → 𝒜.mem (m.ψ '' A ∪ m'.ψ '' A)) →
  (∀ A, 𝒜'.mem A → ℬ'.mem A → ℬ.mem (m.ψ '' A ∪ m'.ψ '' A)) → ∀ n x, m.map u n x = m'.map u' n x
def Cmp : Prop := ForallFamilyPairs fun _ Y _ _ _ _ _ _ M => Nonempty Y → ∀ n, Function.Bijective (toBd (Y := Y) InvariantDownwardFamily.all M n)
structure Mor.Strat {Γ Γ' Y Y' : Type} [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] {𝒜 ℬ : InvariantDownwardFamily Γ Y}
    {𝒜' ℬ' : InvariantDownwardFamily Γ' Y'} (m : Mor 𝒜' ℬ' 𝒜 ℬ) : Prop where
  injG : Function.Injective m.φ
  injY : Function.Injective m.ψ
  iffA : ∀ A, 𝒜.mem (m.ψ '' A) → 𝒜'.mem A
  iffB : ∀ A, ℬ.mem (m.ψ '' A) → ℬ'.mem A
  sep : ∀ (A : Set Y') (γ : Γ), A.Nonempty → 𝒜'.mem A → ¬ ℬ'.mem A → (γ • ·) '' (m.ψ '' A) ⊆ Set.range m.ψ → γ ∈ m.φ.range
  coh : ∀ (A : Set Y') (B : Set Y), A.Nonempty → ¬ ℬ'.mem A → m.ψ '' A ⊆ B → 𝒜.mem B → B ⊆ Set.range m.ψ
def StratumRestrictionSurjective : Prop := ForallFamilyPairs fun Γ Y _ _ _ _ 𝒜 ℬ M => ∀ (Γ' Y' : Type) [Group Γ'] [MulAction Γ' Y'] (𝒜' ℬ' : InvariantDownwardFamily Γ' Y')
  (m : Mor 𝒜' ℬ' 𝒜 ℬ), m.Strat → ∀ n, Function.Surjective (m.fr.map (𝟙 (Rep.res m.φ M)) n)
def StrataRestrictionInjective : Prop := ForallFamilyPairs fun Γ Y _ _ _ _ 𝒜 ℬ M => ∀ (J : Type) (Γ' Y' : J → Type) [∀ j, Group (Γ' j)] [∀ j, MulAction (Γ' j) (Y' j)]
  (𝒜' ℬ' : ∀ j, InvariantDownwardFamily (Γ' j) (Y' j)) (m : ∀ j, Mor (𝒜' j) (ℬ' j) 𝒜 ℬ), (∀ j, (m j).Strat) →
  (∀ A : Set Y, A.Finite → A.Nonempty → 𝒜.mem A → ¬ ℬ.mem A → ∃ (j : J) (γ : Γ), (γ • ·) '' A ⊆ Set.range (m j).ψ) →
  ∀ n x, (∀ j, (m j).fr.map (𝟙 (Rep.res (m j).φ M)) n x = 0) → x = 0
def Semi : Prop := ∀ (Γ Γ' Y Y' T T' : Type) [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] [CommRing T] [CommRing T']
  (𝒜 ℬ : InvariantDownwardFamily Γ Y) (𝒜' ℬ' : InvariantDownwardFamily Γ' Y') (M : Rep.{0} T Γ) (M' : Rep.{0} T' Γ') (m : Mor 𝒜' ℬ' 𝒜 ℬ) (b : M.V →+ M'.V) (n : ℕ),
  (∀ γ v, b (M.ρ (m.φ γ) v) = M'.ρ γ (b v)) → ∃ β : Hy 𝒜 ℬ M n →+ Hy 𝒜' ℬ' M' n,
    (∀ f x (f' : coch 𝒜' ℬ' M' n), IsCls f x → (∀ y, 𝒜'.mem (Set.range y) → f'.1 y = b (f.1 fun i => m.ψ (y i))) → IsCls f' (β x)) ∧
    (∀ (t : T) (t' : T'), (∀ v, b (t • v) = t' • b v) → ∀ x, β (t • x) = t' • β x) ∧
    (Function.Bijective b → Function.Bijective m.φ → Function.Bijective m.ψ → (∀ A, 𝒜.mem (m.ψ '' A) → 𝒜'.mem A) →
      (∀ A, ℬ.mem (m.ψ '' A) → ℬ'.mem A) → Function.Bijective β)
def PiH : Prop := ForallFamilyPairs fun Γ _ T _ _ _ 𝒜 ℬ M => ∀ (J : Type) (M' : J → Rep.{0} T Γ) (p : ∀ j, M ⟶ M' j),
  (Function.Bijective fun x j => (p j).hom x) → ∀ n, Function.Bijective fun (x : Hrel 𝒜 ℬ M n) j => coefMap 𝒜 ℬ (p j) n x
def InteriorMapNaturality : Prop := ∀ (Γ Γ' Y Y' T T' : Type) [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] [CommRing T] [CommRing T']
  (𝒜 : InvariantDownwardFamily Γ Y) (𝒜' : InvariantDownwardFamily Γ' Y') (M : Rep.{0} T Γ) (M' : Rep.{0} T' Γ') (m : Mor 𝒜' InvariantDownwardFamily.emp 𝒜 InvariantDownwardFamily.emp) (b : M.V →+ M'.V) (n : ℕ) β,
  (∀ γ v, b (M.ρ (m.φ γ) v) = M'.ρ γ (b v)) → Induces m.φ M M' b n β → ∀ x ∈ InteriorCohomology 𝒜 M n, β x ∈ InteriorCohomology 𝒜' M' n
def InteriorConnectingNaturality : Prop := ∀ (Γ Y T : Type) [Group Γ] [MulAction Γ Y] [CommRing T] (𝒜 : InvariantDownwardFamily Γ Y) (X : ShortComplex (Rep.{0} T Γ))
  (hX : X.ShortExact) (n : ℕ), ∀ x ∈ InteriorCohomology 𝒜 X.X₃ n, groupCohomology.δ hX n (n + 1) rfl x ∈ InteriorCohomology 𝒜 X.X₁ (n + 1)
def InteriorCupNaturality : Prop := ∀ (Γ Γ' Y Y' T T' R : Type) [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] [CommRing T] [CommRing T']
  [CommRing R] (𝒜 : InvariantDownwardFamily Γ Y) (𝒜' : InvariantDownwardFamily Γ' Y') (M : Rep.{0} T Γ) (M' : Rep.{0} T' Γ') (W : Rep.{0} R Γ')
  (m : Mor 𝒜' InvariantDownwardFamily.emp 𝒜 InvariantDownwardFamily.emp) (B : W.V →+ M.V →+ M'.V) (b q : ℕ) (ω : (Fin b → Γ') → W.V)
  (z : groupCohomology.cocycles M q) (z' : groupCohomology.cocycles M' (b + q)),
  (∀ γ w v, B (W.ρ γ w) (M.ρ (m.φ γ) v) = M'.ρ γ (B w v)) → IsCoc W b ω →
  (∀ γ, (groupCohomology.iCocycles M' (b + q) z' : (Fin (b + q) → Γ') → M'.V) γ = B (ω fun j => γ (Fin.castAdd q j))
    (M.ρ (m.φ (headProd γ b)) ((groupCohomology.iCocycles M q z : (Fin q → Γ) → M.V) fun i => m.φ (γ (Fin.natAdd b i))))) →
  groupCohomology.π M q z ∈ InteriorCohomology 𝒜 M q → groupCohomology.π M' (b + q) z' ∈ InteriorCohomology 𝒜' M' (b + q)
def InteriorCorestrictionNaturality : Prop := ForallFamilyPairs fun Γ Y T _ _ _ 𝒜 _ M => ∀ (H : Subgroup Γ) (n : ℕ), H.FiniteIndex →
  ∃ c : groupCohomology (Rep.res H.subtype M) n →ₗ[T] groupCohomology M n,
    (∀ x, c (groupCohomology.map H.subtype (𝟙 _) n x) = H.index • x) ∧
    ∀ x ∈ InteriorCohomology (𝒜.comap H.subtype id fun _ _ => rfl) (Rep.res H.subtype M) n, c x ∈ InteriorCohomology 𝒜 M n
end IntegralDuality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level Fn cosetCoef coh)
open AutomorphicCohomology (coefficientCohomology coefficientModule)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
section defs
variable {𝒢 Λ Λ' T T' : Type} [Group 𝒢] [CommRing Λ] [CommRing Λ'] [CommRing T] [CommRing T'] [Algebra Λ T] [Algebra Λ' T']
def SameOp {K K' : Subgroup 𝒢} (a : (Level.triv Λ K).Act T) (a' : (Level.triv Λ' K').Act T') (G : Set T) (I' : Ideal T')
    (tr : Bool) : Prop :=
  ∀ t ∈ G, ∃ t' ∈ I', ∃ c : 𝒢 → ℤ, ∀ g, cosetCoef K (a.op t) g = (c g : Λ) ∧
    cosetCoef K' (a'.op t') g = ((if tr then c g⁻¹ else c g : ℤ) : Λ')
def Coh (Λ : Type) [CommRing Λ] : Prop := ∀ (m m' : ℕ) (A : Matrix (Fin m) (Fin m') Λ), (LinearMap.ker (Matrix.mulVecLin A)).FG
def FGSubmodulesAdicallyClosed (Λ : Type) [CommRing Λ] (p : Λ) : Prop := ∀ (m m' : ℕ) (A : Matrix (Fin m) (Fin m') Λ),
  ⨅ k : ℕ, (LinearMap.range (Matrix.mulVecLin A) ⊔ (Ideal.span {p ^ k} : Ideal Λ) • ⊤) = LinearMap.range (Matrix.mulVecLin A)
def powerTorsionSubmodule {T : Type} [CommRing T] (p : T) (H : Type) [AddCommGroup H] [Module T H] : Submodule T H where
  carrier := {x | ∃ k : ℕ, p ^ k • x = 0}
  add_mem' := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    exact ⟨k + l, by rw [smul_add, pow_add, mul_comm, mul_smul, hk, smul_zero, mul_comm, mul_smul, hl, smul_zero, add_zero]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' c x := by rintro ⟨k, hk⟩; exact ⟨k, by rw [smul_comm, hk, smul_zero]⟩
end defs
def TorsionCoefficientVanishing₂ : Prop := ∀ (Λ T Γ 𝒢 N : Type) [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup N]
  [Module Λ N] (K : Subgroup 𝒢) (a : (Level.triv Λ K).Act T) (ρ : Representation Λ Γ N) (ι : Γ →* 𝒢) (p k q : ℕ)
  (Γ'' : Subgroup Γ) (T' : Type) [CommRing T'] [Algebra (ZMod (p ^ k)) T'] (a' : (Level.triv (ZMod (p ^ k)) K).Act T')
  (G : Set T) (I' : Ideal T'), Γ''.Normal → Γ''.FiniteIndex → (∀ γ ∈ Γ'', ∀ v, ρ γ v = v) → 0 < p → (∀ v : N, (p ^ k : ℕ) • v = 0) →
  SameOp a a' G I' false → (∀ b ≤ q, Kills I' (coh a' (ZMod (p ^ k)) (ι.comp Γ''.subtype) b)) →
  ∀ b ≤ q, Kills (Ideal.span G ^ (b + 1)) (coefficientCohomology a ρ ι b)
def CompactSupportVanishingAboveMiddle : Prop := ∀ (Λ T Γ 𝒢 N Y : Type) [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup N]
  [Module Λ N] [MulAction Γ Y] (K : Subgroup 𝒢) (a : (Level.triv Λ K).Act T) (ρ : Representation Λ Γ N) (ι : Γ →* 𝒢)
  (𝒮 : InvariantDownwardFamily Γ Y) (n p k q : ℕ) (Γ'' : Subgroup Γ) (T' : Type) [CommRing T'] [Algebra (ZMod (p ^ k)) T']
  (a' : (Level.triv (ZMod (p ^ k)) K).Act T') (G : Set T) (I' : Ideal T'), HasGeo ι K 𝒮 n → Γ''.Normal → Γ''.FiniteIndex →
  (∀ γ ∈ Γ'', ∀ v, ρ γ v = v) → 0 < p → (∀ v : N, (p ^ k : ℕ) • v = 0) → SameOp a a' G I' true →
  (∀ b ≤ q, Kills I' (coh a' (ZMod (p ^ k)) (ι.comp Γ''.subtype) b)) →
  ∀ j, n ≤ j + q → Kills (Ideal.span G ^ (q + 1)) (Hcs 𝒮 (coefficientModule a ρ ι) j)
def TorsionFreeCoefficientVanishing : Prop := ∀ (Λ T Γ 𝒢 N Y : Type) [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup N]
  [Module Λ N] [MulAction Γ Y] (K : Subgroup 𝒢) (a : (Level.triv Λ K).Act T) (ρ : Representation Λ Γ N) (ι : Γ →* 𝒢)
  (𝒮 : InvariantDownwardFamily Γ Y) (n : ℕ) (p : Λ) (I : Ideal T) (j e : ℕ), HasGeo ι K 𝒮 n → Module.Free Λ N → Module.Finite Λ N → FGSubmodulesAdicallyClosed Λ p →
  Coh Λ → (∀ v : N, p • v = 0 → v = 0) →
  (∀ k : ℕ, ∀ (ρk : Representation Λ Γ (N ⧸ ((Ideal.span {p ^ k} : Ideal Λ) • ⊤ : Submodule Λ N))),
    (∀ γ v, ρk γ (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ γ v)) →
    Kills I (Hcs 𝒮 (coefficientModule a ρk ι) j) ∧ Kills I (coefficientCohomology a ρk ι (e - 1))) →
  Kills I (Hcs 𝒮 (coefficientModule a ρ ι) j) ∧ ∀ x ∈ powerTorsionSubmodule (algebraMap Λ T p) (coefficientCohomology a ρ ι e), ∀ t ∈ I, t • x = 0
def SiegelStratumInteriorClassExtends : Prop := ∀ (Γ Γ' Y Y' T : Type) [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] [CommRing T] (𝒮 ℬ : InvariantDownwardFamily Γ Y)
  (ℬ' : InvariantDownwardFamily Γ' Y') (M : Rep.{0} T Γ) (m : Mor InvariantDownwardFamily.all ℬ' 𝒮 ℬ) (I : Ideal T) (n : ℕ), m.Strat → ℬ.FamilyLe 𝒮 → Nonempty Y' → Nonempty Y →
  Kills I (Hcs 𝒮 M (n + 1)) → ∀ x ∈ InteriorCohomology ℬ' (Rep.res m.φ M) n, ∀ t ∈ I,
    t • x ∈ LinearMap.range (groupCohomology.map m.φ (𝟙 (Rep.res m.φ M)) n).hom
def UnitarySiegelStratum₂ : Prop := ∀ (E Γ Γ' V V' : Type) [Field E] [StarRing E] [Group Γ] [Group Γ'] [AddCommGroup V] [Module E V] [AddCommGroup V']
  [Module E V'] [FiniteDimensional E V] (σ : Representation E Γ V) (σ' : Representation E Γ' V') (𝒮 : InvariantSubspaceFamily σ) (φ : Γ' →* Γ)
  (j : V' →ₗ[E] V) (r : ℕ), Function.Injective φ → Function.Injective j → Module.finrank E V' = r →
  (∀ γ v, j (σ' γ v) = σ (φ γ) (j v)) → 𝒮.mem (LinearMap.range j) → (∀ W, 𝒮.mem W → Module.finrank E W ≤ r) →
  (∀ γ, (LinearMap.range j).map (σ γ) = LinearMap.range j → γ ∈ φ.range) →
  ∃ m : Mor (Γ := Γ) (Γ' := Γ') (Y := RepresentationLines σ) (Y' := RepresentationLines σ') InvariantDownwardFamily.all (InvariantSubspaceFamily.prop σ').spanDownwardFamily 𝒮.spanDownwardFamily (𝒮.lt r).spanDownwardFamily, m.φ = φ ∧ m.Strat
def BdK : Prop := ∀ (E Γ V T : Type) [Field E] [Group Γ] [AddCommGroup V] [Module E V] [FiniteDimensional E V] [CommRing T]
  (σ : Representation E Γ V) (𝒮 : InvariantSubspaceFamily σ) (M : Rep.{0} T Γ) (I : Ideal T) (r n : ℕ), (∀ W, 𝒮.mem W → Module.finrank E W ≤ r) →
  (∀ F : Finset (Submodule E V), F.Nonempty → (∀ W ∈ F, 𝒮.mem W ∧ W ≠ ⊥) → (∀ W ∈ F, ∀ W' ∈ F, W ≤ W' ∨ W' ≤ W) →
    ∀ j ≤ n, Kills I (groupCohomology (Rep.res (subspaceFamilyStabilizer σ F).subtype M) j)) →
  Kills (I ^ (2 ^ r)) (Hbd 𝒮.spanDownwardFamily M n) ∧ Kills (I ^ (2 ^ r)) (groupCohomology M n ⧸ InteriorCohomology 𝒮.spanDownwardFamily M n)
def AllF (P : ∀ (Λ T Γ 𝒢 N Y : Type) [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup N]
    [Module Λ N] [MulAction Γ Y] (L : Level Λ 𝒢), L.Act T → Representation Λ Γ N → (Γ →* 𝒢) → InvariantDownwardFamily Γ Y → ℕ → Prop) : Prop :=
  ∀ (Λ T Γ 𝒢 N Y : Type) [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup N] [Module Λ N]
    [MulAction Γ Y] (L : Level Λ 𝒢) (a : L.Act T) (ρ : Representation Λ Γ N) (ι : Γ →* 𝒢) (𝒮 : InvariantDownwardFamily Γ Y) (n : ℕ),
    HasGeo ι L.K 𝒮 n → L.χ = 1 → P Λ T Γ 𝒢 N Y L a ρ ι 𝒮 n
def FinTop : Prop := AllF fun Λ T Γ 𝒢 N Y _ _ _ _ _ _ _ _ L a ρ ι 𝒮 n => ∀ j,
  (n < j → Subsingleton (coefficientCohomology a ρ ι j) ∧ Subsingleton (Hcs 𝒮 (coefficientModule a ρ ι) j)) ∧
  (Finite N → Finite (coefficientCohomology a ρ ι j) ∧ Finite (Hcs 𝒮 (coefficientModule a ρ ι) j)) ∧
  (Coh Λ → Module.Free Λ N → Module.Finite Λ N →
    Module.Finite Λ (RestrictScalars Λ T (coefficientCohomology a ρ ι j)) ∧ Module.Finite Λ (RestrictScalars Λ T (Hcs 𝒮 (coefficientModule a ρ ι) j)))
def IsInducedCohomologyMap {Λ Λ' T T' Γ 𝒢 N N' : Type} [CommRing Λ] [CommRing Λ'] [CommRing T] [CommRing T'] [Algebra Λ T] [Algebra Λ' T']
    [Group Γ] [Group 𝒢] [AddCommGroup N] [Module Λ N] [AddCommGroup N'] [Module Λ' N'] {L : Level Λ 𝒢} {L' : Level Λ' 𝒢}
    (a : L.Act T) (a' : L'.Act T') (ρ : Representation Λ Γ N) (ρ' : Representation Λ' Γ N') (ι : Γ →* 𝒢) (u : N →+ N')
    (j : ℕ) (β : coefficientCohomology a ρ ι j →+ coefficientCohomology a' ρ' ι j) : Prop :=
  ∀ (b : ArithmeticGroupCohomology.Fn a N →+ ArithmeticGroupCohomology.Fn a' N'), (∀ f g, (b f).val g = u (f.val g)) → ArithmeticGroupCohomology.Induces (MonoidHom.id Γ) (coefficientModule a ρ ι)
    (coefficientModule a' ρ' ι) b j β
def BaseCh : Prop := AllF fun Λ T Γ 𝒢 N Y _ _ _ _ _ _ _ _ L a ρ ι 𝒮 n => ∀ (Λ' T' N' : Type) [CommRing Λ'] [CommRing T'] [Algebra Λ' T']
  [Algebra Λ Λ'] [AddCommGroup N'] [Module Λ' N'] [Module Λ N'] [IsScalarTower Λ Λ' N'] (L' : Level Λ' 𝒢) (a' : L'.Act T')
  (ρ' : Representation Λ' Γ N') (u : N →ₗ[Λ] N') (j : ℕ) (β : coefficientCohomology a ρ ι j →+ coefficientCohomology a' ρ' ι j),
  Module.Flat Λ Λ' → IsBaseChange Λ' u → Module.Free Λ N → Module.Finite Λ N → L'.K = L.K →
  (∀ k (h : k ∈ L.K) (h' : k ∈ L'.K), (L'.χ ⟨k, h'⟩ : Λ') = algebraMap Λ Λ' (L.χ ⟨k, h⟩)) → (∀ γ v, ρ' γ (u v) = u (ρ γ v)) → IsInducedCohomologyMap a a' ρ ρ' ι u.toAddMonoidHom j β →
  (∀ y, ∃ (m : ℕ) (c : Fin m → Λ') (x : Fin m → coefficientCohomology a ρ ι j), y = ∑ i, algebraMap Λ' T' (c i) • β (x i)) ∧
  ∀ (m : ℕ) (c : Fin m → Λ') (x : Fin m → coefficientCohomology a ρ ι j), ∑ i, algebraMap Λ' T' (c i) • β (x i) = 0 →
    ∃ (m' : ℕ) (A : Fin m → Fin m' → Λ) (d : Fin m' → Λ'), (∀ i, c i = ∑ l, algebraMap Λ Λ' (A i l) * d l) ∧
      ∀ l, ∑ i, algebraMap Λ T (A i l) • x i = 0
def CohomologyInvertingP : Prop := AllF fun Λ T Γ 𝒢 N Y _ _ _ _ _ _ _ _ L a ρ ι 𝒮 n => ∀ (N' : Type) [AddCommGroup N'] [Module Λ N']
  (ρ' : Representation Λ Γ N') (u : N →ₗ[Λ] N') (p : Λ) (j : ℕ) (β : coefficientCohomology a ρ ι j →+ coefficientCohomology a ρ' ι j),
  IsLocalizedModule (Submonoid.powers p) u → Module.Free Λ N → Module.Finite Λ N → (∀ γ v, ρ' γ (u v) = u (ρ γ v)) →
  IsInducedCohomologyMap a a ρ ρ' ι u.toAddMonoidHom j β → (∀ x, β x = 0 → ∃ s : ℕ, algebraMap Λ T (p ^ s) • x = 0) ∧
    ∀ y, ∃ (s : ℕ) (x : coefficientCohomology a ρ ι j), β x = algebraMap Λ T (p ^ s) • y
def ShP : Prop := ∀ (Λ T Γ 𝒢 N : Type) [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup N] [Module Λ N]
  (ι : Γ →* 𝒢) (L L' : Level Λ 𝒢) (Γ' : Subgroup Γ) (e : 𝒢 →* 𝒢) (a : L.Act T) (a' : L'.Act T) (ρ : Representation Λ Γ N)
  (ρ' : Representation Λ Γ' N) (hS : SPartProjection ι L.K L'.K Γ' e), (∀ g, ∃ γ, e (ι γ * g) ∈ L.K) →
  (∀ k (h : k ∈ L'.K), L'.χ ⟨k, h⟩ = L.χ ⟨(e k)⁻¹ * k, (hS.memP k).1 h⟩) →
  (∀ (γ : Γ') v (h : e (ι γ) ∈ L.K), ρ' γ v = ((L.χ ⟨e (ι γ), h⟩)⁻¹ : Λˣ) • ρ γ v) →
  (∀ t, ∃ x : MonoidAlgebra Λ 𝒢, (∀ g ∈ x.coeff.support, e g = 1) ∧ a.op t - x ∈ L.ideal ∧ a'.op t - x ∈ L'.ideal) →
  ∀ j, Nonempty (coefficientCohomology a ρ ι j ≃ₗ[T] coefficientCohomology a' ρ' (ι.comp Γ'.subtype) j)
end IntegralDuality
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
def ValuationNoetherianCoherent : Prop := (∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [ValuationRing Λ], Coh Λ) ∧
  ∀ (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ], Coh Λ
def ValuationAdicallyClosedSubmodules : Prop := (∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [ValuationRing Λ] (p : Λ), p ≠ 0 → ¬ IsUnit p →
    (∀ x : Λ, x ≠ 0 → ∃ k : ℕ, x ∣ p ^ k) → FGSubmodulesAdicallyClosed Λ p) ∧
  ∀ (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] (p : Λ), p ∈ IsLocalRing.maximalIdeal Λ → FGSubmodulesAdicallyClosed Λ p
def FinPres : Prop := AllF fun Λ T Γ 𝒢 N Y _ _ _ _ _ _ _ _ L a ρ ι 𝒮 n => ∀ j, Coh Λ → Module.Free Λ N → Module.Finite Λ N →
  Module.FinitePresentation Λ (RestrictScalars Λ T (AutomorphicCohomology.coefficientCohomology a ρ ι j)) ∧
    Module.FinitePresentation Λ (RestrictScalars Λ T (Hcs 𝒮 (AutomorphicCohomology.coefficientModule a ρ ι) j))
def CohomologySeparatedness : Prop := ∀ (Λ T Γ 𝒢 N Y : Type) [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup N]
  [Module Λ N] [MulAction Γ Y] (K : Subgroup 𝒢) (a : (ArithmeticGroupCohomology.Level.triv Λ K).Act T) (ρ : Representation Λ Γ N) (ι : Γ →* 𝒢)
  (𝒮 : InvariantDownwardFamily Γ Y) (n : ℕ) (p : Λ) (I : Ideal T) (e : ℕ), HasGeo ι K 𝒮 n → Module.Free Λ N → Module.Finite Λ N → FGSubmodulesAdicallyClosed Λ p →
  Coh Λ → (∀ v : N, p • v = 0 → v = 0) →
  (∀ k : ℕ, ∀ (ρk : Representation Λ Γ (N ⧸ ((Ideal.span {p ^ k} : Ideal Λ) • ⊤ : Submodule Λ N))),
    (∀ γ v, ρk γ (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ γ v)) → Kills I (AutomorphicCohomology.coefficientCohomology a ρk ι e)) →
  Kills I (AutomorphicCohomology.coefficientCohomology a ρ ι e)
def FixedLevelDuality : Prop := ∀ (Λ T Γ 𝒢 N N' Y : Type) [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup N]
  [Module Λ N] [AddCommGroup N'] [MulAction Γ Y] (K : Subgroup 𝒢) (a : (ArithmeticGroupCohomology.Level.triv Λ K).Act T) (ρ : Representation Λ Γ N)
  (ι : Γ →* 𝒢) (𝒮 : InvariantDownwardFamily Γ Y) (n p k : ℕ) [Module (ZMod (p ^ k)) N'] (ρ' : Representation (ZMod (p ^ k)) Γ N') (T' : Type) [CommRing T']
  [Algebra (ZMod (p ^ k)) T'] (a' : (ArithmeticGroupCohomology.Level.triv (ZMod (p ^ k)) K).Act T') (B : N →+ N' →+ ZMod (p ^ k)) (G : Set T)
  (I' : Ideal T'), HasGeo ι K 𝒮 n → 0 < p → (∀ v : N, (p ^ k : ℕ) • v = 0) →
  (∀ γ v w, B (ρ γ v) (ρ' γ w) = B v w) → Function.Bijective (fun w : N' => B.flip w) → SameOp a a' G I' true →
  ∀ j ≤ n, Kills I' (AutomorphicCohomology.coefficientCohomology a' ρ' ι (n - j)) → Kills (Ideal.span G) (Hcs 𝒮 (AutomorphicCohomology.coefficientModule a ρ ι) j)
end IntegralDuality
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
abbrev HqL {Λ A B D : Type} [CommRing Λ] [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B] [AddCommGroup D]
    [Module Λ D] (f : A →ₗ[Λ] B) (g : B →ₗ[Λ] D) : Type :=
  LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype
def KerImFinite : Prop := ∀ (Λ A B D : Type) [CommRing Λ] [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B]
  [AddCommGroup D] [Module Λ D] (f : A →ₗ[Λ] B) (g : B →ₗ[Λ] D), Finite B → Finite (HqL f g)
def KerImFinitePresentation : Prop := ∀ (Λ A B D : Type) [CommRing Λ] [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B]
  [AddCommGroup D] [Module Λ D] (f : A →ₗ[Λ] B) (g : B →ₗ[Λ] D), Coh Λ → g ∘ₗ f = 0 →
  Module.Free Λ A → Module.Finite Λ A → Module.Free Λ B → Module.Finite Λ B → Module.Free Λ D → Module.Finite Λ D →
  Module.FinitePresentation Λ (HqL f g)
def KerImFlatBaseChange : Prop := ∀ (Λ Λ' A B D A' B' D' : Type) [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] [AddCommGroup A] [Module Λ A]
  [AddCommGroup B] [Module Λ B] [AddCommGroup D] [Module Λ D] [AddCommGroup A'] [Module Λ' A'] [Module Λ A']
  [IsScalarTower Λ Λ' A'] [AddCommGroup B'] [Module Λ' B'] [Module Λ B'] [IsScalarTower Λ Λ' B'] [AddCommGroup D']
  [Module Λ' D'] [Module Λ D'] [IsScalarTower Λ Λ' D'] (f : A →ₗ[Λ] B) (g : B →ₗ[Λ] D) (f' : A' →ₗ[Λ'] B')
  (g' : B' →ₗ[Λ'] D') (uA : A →ₗ[Λ] A') (uB : B →ₗ[Λ] B') (uD : D →ₗ[Λ] D') (β : HqL f g →+ HqL f' g'),
  Module.Flat Λ Λ' → IsBaseChange Λ' uA → IsBaseChange Λ' uB → IsBaseChange Λ' uD → g ∘ₗ f = 0 →
  (∀ a, f' (uA a) = uB (f a)) → (∀ b, g' (uB b) = uD (g b)) →
  (∀ (x : B) (hx : g x = 0) (hx' : g' (uB x) = 0), β (Submodule.Quotient.mk ⟨x, hx⟩) = Submodule.Quotient.mk ⟨uB x, hx'⟩) →
  (∀ y, ∃ (m : ℕ) (c : Fin m → Λ') (x : Fin m → HqL f g), y = ∑ i, c i • β (x i)) ∧
  ∀ (m : ℕ) (c : Fin m → Λ') (x : Fin m → HqL f g), ∑ i, c i • β (x i) = 0 →
    ∃ (m' : ℕ) (A : Fin m → Fin m' → Λ) (d : Fin m' → Λ'), (∀ i, c i = ∑ l, algebraMap Λ Λ' (A i l) * d l) ∧
      ∀ l, ∑ i, A i l • x i = 0
def KerImLocalization : Prop := ∀ (Λ A B D A' B' D' : Type) [CommRing Λ] [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B]
  [AddCommGroup D] [Module Λ D] [AddCommGroup A'] [Module Λ A'] [AddCommGroup B'] [Module Λ B'] [AddCommGroup D']
  [Module Λ D'] (f : A →ₗ[Λ] B) (g : B →ₗ[Λ] D) (f' : A' →ₗ[Λ] B') (g' : B' →ₗ[Λ] D') (uA : A →ₗ[Λ] A')
  (uB : B →ₗ[Λ] B') (uD : D →ₗ[Λ] D') (p : Λ) (β : HqL f g →+ HqL f' g'),
  IsLocalizedModule (Submonoid.powers p) uA → IsLocalizedModule (Submonoid.powers p) uB →
  IsLocalizedModule (Submonoid.powers p) uD → g ∘ₗ f = 0 → (∀ a, f' (uA a) = uB (f a)) → (∀ b, g' (uB b) = uD (g b)) →
  (∀ (x : B) (hx : g x = 0) (hx' : g' (uB x) = 0), β (Submodule.Quotient.mk ⟨x, hx⟩) = Submodule.Quotient.mk ⟨uB x, hx'⟩) →
  (∀ x, β x = 0 → ∃ s : ℕ, p ^ s • x = 0) ∧ ∀ y, ∃ (s : ℕ) (x : HqL f g), β x = p ^ s • y
end IntegralDuality
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
def IntDual : Prop := ∀ (Λ T Γ 𝒢 N N' Y : Type) [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup N]
  [Module Λ N] [AddCommGroup N'] [MulAction Γ Y] (K : Subgroup 𝒢) (a : (ArithmeticGroupCohomology.Level.triv Λ K).Act T) (ρ : Representation Λ Γ N)
  (ι : Γ →* 𝒢) (𝒮 : InvariantDownwardFamily Γ Y) (n p k : ℕ) [Module (ZMod (p ^ k)) N'] (ρ' : Representation (ZMod (p ^ k)) Γ N') (T' : Type) [CommRing T']
  [Algebra (ZMod (p ^ k)) T'] (a' : (ArithmeticGroupCohomology.Level.triv (ZMod (p ^ k)) K).Act T') (B : N →+ N' →+ ZMod (p ^ k)) (G : Set T)
  (I' : Ideal T'), HasGeo ι K 𝒮 n → 0 < p → Finite N → (∀ v : N, (p ^ k : ℕ) • v = 0) →
  (∀ γ v w, B (ρ γ v) (ρ' γ w) = B v w) → Function.Bijective (fun w : N' => B.flip w) → SameOp a a' G I' true →
  ∀ q ≤ n, Kills I' (InteriorCohomology 𝒮 (AutomorphicCohomology.coefficientModule a' ρ' ι) (n - q)) → Kills (Ideal.span G) (InteriorCohomology 𝒮 (AutomorphicCohomology.coefficientModule a ρ ι) q)
end IntegralDuality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (funRep)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
section cup
variable {Γ Y S Λ : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S] [CommRing Λ]
abbrev dualRep (A : Rep.{0} Λ Γ) : Rep.{0} Λ Γ := Rep.of A.ρ.dual
def tupleCupProduct {A A' C : Type} (β : A → A' → C) {a b : ℕ} (f : (Fin (a + 1) → Γ × Y) → S → A)
    (g : (Fin (b + 1) → Γ × Y) → S → A') : (Fin (a + b + 1) → Γ × Y) → S → C :=
  fun y σ => β (f (fun i => y ⟨i, by omega⟩) σ) (g (fun i => y ⟨a + i, by omega⟩) σ)
end cup
def CupLaw : Prop := ∀ (Γ Y S Λ : Type) [Group Γ] [MulAction Γ Y] [MulAction Γ S] [CommRing Λ] (A A' C : Rep.{0} Λ Γ)
  (β : A.V →ₗ[Λ] A'.V →ₗ[Λ] C.V) (ℬ ℬ' ℬ'' : InvariantDownwardFamily Γ Y) (a b : ℕ), (∀ γ v w, β (A.ρ γ v) (A'.ρ γ w) = C.ρ γ (β v w)) →
  ((∀ B, ℬ''.mem B → ℬ.mem B) ∨ (∀ B, ℬ''.mem B → ℬ'.mem B)) →
  ∀ (f : coch InvariantDownwardFamily.all.fr ℬ.fr (funRep S A) a) (g : coch InvariantDownwardFamily.all.fr ℬ'.fr (funRep S A') b),
    (tupleCupProduct (fun v w => β v w) f.1 g.1 ∈ coch InvariantDownwardFamily.all.fr ℬ''.fr (funRep S C) (a + b)) ∧
    ∀ (y : Fin (a + b + 2) → Γ × Y) (σ : S), alternatingFaceSum (a + b + 1) (tupleCupProduct (fun v w => β v w) f.1 g.1) y σ =
      tupleCupProduct (S := S) (fun v w => β v w) (a := a + 1) (dCo _ _ _ a f).1 g.1 (fun i => y (Fin.cast (by omega) i)) σ +
        (-1 : Λ) ^ a • tupleCupProduct (S := S) (fun v w => β v w) (b := b + 1) f.1 (dCo _ _ _ b g).1 (fun i => y (Fin.cast (by omega) i)) σ
variable {Γ Y S : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S]
abbrev trivialZModPowRep (Γ : Type) [Group Γ] (p k : ℕ) : Rep.{0} (ZMod (p ^ k)) Γ := Rep.trivial (ZMod (p ^ k)) Γ (ZMod (p ^ k))
def Pairs {𝒮 : InvariantDownwardFamily Γ Y} {n q p k : ℕ} (hq : q ≤ n) (A : Rep.{0} (ZMod (p ^ k)) Γ)
    (z : Hrel (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y) (funRep S (dualRep A)) q) (y : Hcs 𝒮 (funRep S A) (n - q)) (x : Hcs 𝒮 (funRep S (trivialZModPowRep Γ p k)) n) :
    Prop :=
  ∃ (f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y).fr (funRep S (dualRep A)) q) (g : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep S A) (n - q))
    (h : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep S (trivialZModPowRep Γ p k)) n), IsCls f z ∧ IsCls g y ∧ IsCls h x ∧
    ∀ u σ, h.1 u σ = tupleCupProduct (S := S) (fun (φ : Module.Dual (ZMod (p ^ k)) A.V) v => φ v) f.1 g.1 (fun i => u (Fin.cast (by omega) i)) σ
def TrOne {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ} (X : HoroballGeometricDatum S 𝒮 n) (p k : ℕ)
    (tr : Hcs 𝒮 (funRep S (trivialZModPowRep Γ p k)) n →ₗ[ZMod (p ^ k)] ZMod (p ^ k)) : Prop :=
  ∀ A : Rep.{0} (ZMod (p ^ k)) Γ,
    (∀ z : Hrel (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y) (funRep S (dualRep A)) 0,
      (∀ y x, Pairs (Nat.zero_le n) A z y x → tr x = 0) → z = 0) ∧
    ∀ ψ : Module.Dual (ZMod (p ^ k)) (Hcs 𝒮 (funRep S A) (n - 0)),
      ∃ z : Hrel (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y) (funRep S (dualRep A)) 0, ∀ y x, Pairs (Nat.zero_le n) A z y x → tr x = ψ y
def TrTwo {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ} (X : HoroballGeometricDatum S 𝒮 n) (p k : ℕ)
    (tr : Hcs 𝒮 (funRep S (trivialZModPowRep Γ p k)) n →ₗ[ZMod (p ^ k)] ZMod (p ^ k)) (c : S → S → ℤ) : Prop :=
  ∀ (h : (Fin (n + 1) → Γ × Y) → S → S → ZMod (p ^ k)),
    (∀ (γ : Γ) u σ τ, h (γ • u) (γ • σ) (γ • τ) = h u σ τ) → (∀ u, 𝒮.fr.mem (Set.range u) → h u = 0) →
    (∀ u' : Fin (n + 2) → Γ × Y, ∀ σ τ, alternatingFaceSum (n + 1) (fun u => h u σ τ) u' = 0) →
    ∀ (v v' : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep S (trivialZModPowRep Γ p k)) n) (x x' : Hcs 𝒮 (funRep S (trivialZModPowRep Γ p k)) n),
      (∀ u σ, v.1 u σ = ∑ᶠ τ, c σ τ • h u σ τ) → (∀ u σ, v'.1 u σ = ∑ᶠ τ, c τ σ • h u τ σ) → IsCls v x → IsCls v' x' →
      tr x = tr x'
def TrEx : Prop := ∀ (Γ Y S : Type) [Group Γ] [MulAction Γ Y] [MulAction Γ S] (𝒮 : InvariantDownwardFamily Γ Y) (n : ℕ) (X : HoroballGeometricDatum S 𝒮 n) (p k : ℕ),
  0 < p → ∀ (c : S → S → ℤ), (∀ (γ : Γ) σ τ, c (γ • σ) (γ • τ) = c σ τ) → (∀ σ, {τ | c σ τ ≠ 0}.Finite) →
    (∀ τ, {σ | c σ τ ≠ 0}.Finite) → X.Bd c → X.Bd (fun σ τ => c τ σ) → ∃ tr, TrOne X p k tr ∧ TrTwo X p k tr c
def PsiBij : Prop := ∀ (Γ Y S : Type) [Group Γ] [MulAction Γ Y] [MulAction Γ S] (𝒮 : InvariantDownwardFamily Γ Y) (n : ℕ) (X : HoroballGeometricDatum S 𝒮 n) (p k : ℕ)
  (tr : Hcs 𝒮 (funRep S (trivialZModPowRep Γ p k)) n →ₗ[ZMod (p ^ k)] ZMod (p ^ k)), 0 < p → TrOne X p k tr →
  ∀ (A : Rep.{0} (ZMod (p ^ k)) Γ) (q : ℕ) (hq : q ≤ n),
    ∀ z : Hrel (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y) (funRep S (dualRep A)) q, (∀ y x, Pairs hq A z y x → tr x = 0) → z = 0
end IntegralDuality
end
end
