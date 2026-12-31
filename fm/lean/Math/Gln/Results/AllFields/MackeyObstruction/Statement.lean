import Gln.Results.AllFields.Descent.Statement
import Gln.Results.AllFields.NonUnitaryPairs.Statement
import Gln.Results.AllFields.Covers.Statement
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

set_option autoImplicit false

open NumberField Matrix groupCohomology
open scoped Classical Pointwise

noncomputable section
namespace SectionsAndComplements.Close.Gu
open MainClauses.ArithmeticGeometry.DescentOverNumberFields
open NonUnitaryPairs (IsAbs Contra)

section
variable (G : Type) [Group G]
abbrev Scalars : Rep ℤ G := Rep.trivial ℤ G (Additive ℂˣ)
abbrev Multiplier : Type := H2 (Scalars G)
variable {G}
def HasClass (c : G → G → ℂˣ) (x : Multiplier G) : Prop := ∃ z : cocycles₂ (Scalars G), (∀ g h, z (g, h) = Additive.ofMul (c g h)) ∧ H2π _ z = x
def IsProjective {m : ℕ} (P : G → GL (Fin m) ℂ) (x : Multiplier G) : Prop := ∃ c, HasClass c x ∧ ∀ g h, (P g * P h).val = (c g h : ℂ) • (P (g * h)).val
end

section
variable (rec : LocalCorrespondence.Rec) (F : Type) {K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
def Descends (B : Sum K) : Prop := ∃ A : Sum F, IsBaseChange rec A B
def orbit (π : CuspidalRepresentation K) : Set (CuspidalRepresentation K) := {π' | ∃ g : Gal(K/F), IsConjugate rec g {π} {π'}}
variable {F}
def IsStabiliser (π : CuspidalRepresentation K) (M : IntermediateField F K) : Prop := ∀ g : Gal(K/F), IsConjugate rec g {π} {π} ↔ g ∈ M.fixingSubgroup
def IsFinite (χ : CuspidalRepresentation K) : Prop := ∃ r : Galois K ℂ 1, IsArtin rec {χ} r
def IsTransgression (r : Galois K ℂ 1) (x : Multiplier Gal(K/F)) : Prop :=
  ∃ (s : Gal(K/F) → Gal(AlgebraicClosure K/F)) (n : Gal(K/F) → Gal(K/F) → Gal(AlgebraicClosure K/K)), (∀ g a, s g (algebraMap K _ a) = algebraMap K _ (g a)) ∧
    (∀ g h z, s g (s h z) = n g h (s (g * h) z)) ∧ HasClass (fun g h => GeneralLinearGroup.det (r (n g h))) x

structure IsObstruction (o : CuspidalRepresentation K → Multiplier Gal(K/F)) : Prop where
  character (χ r x) : IsArtin rec {χ} r → IsInvariant rec F {χ} → (IsTransgression r x ↔ x = o χ)
  onto (x) : ∃ χ, IsFinite rec χ ∧ IsInvariant rec F {χ} ∧ o χ = x
  product (π π' ρ) : IsInvariant rec F {π} → IsInvariant rec F {π'} → IsProduct rec {π} {π'} {ρ} → IsInvariant rec F {ρ} ∧ o ρ = o π + o π'
  descends (π) : IsInvariant rec F {π} → (Descends rec F {π} ↔ o π = 0) ∧ ∀ m : ℕ, (Descends rec F (m • {π}) ↔ ∃ P : _ → GL (Fin m) ℂ, IsProjective P (o π)) ∧
    ((∃ τ : CuspidalRepresentation F, IsBaseChange rec {τ} (m • {π})) ↔ ∃ P : _ → GL (Fin m) ℂ, IsProjective P (o π) ∧ MainClauses.ArithmeticGeometry.IsIrreducible (Subgroup.closure (Set.range P)).subtype)
  single (B : Sum K) : B.Nodup → (∀ π ∈ B, IsInvariant rec F {π}) →
    ((∃ χ Y, IsFinite rec χ ∧ IsInvariant rec F {χ} ∧ IsProduct rec B {χ} Y ∧ Descends rec F Y) ↔ ∀ π ∈ B, ∀ π' ∈ B, o π = o π')

variable (F K)
structure Descent : Prop where
  obstruction : ∃ o, IsObstruction rec (F := F) (K := K) o
  stabiliser (π : CuspidalRepresentation K) : ∃ M : IntermediateField F K, (∀ M', IsStabiliser rec π M' ↔ M' = M) ∧ IsInvariant rec M {π} ∧ (orbit rec F π).ncard = Module.finrank F M
  additive (A A' : Sum F) (B B' : Sum K) : IsBaseChange rec A B → IsBaseChange rec A' B' → IsBaseChange rec (A + A') (B + B')
  criterion (B : Sum K) : Descends rec F B ↔ IsInvariant rec F B ∧ ∀ π (M : IntermediateField F K), IsStabiliser rec π M → Descends rec M (B.count π • {π})
  correspondence (π : CuspidalRepresentation K) (M : IntermediateField F K) (m : ℕ) (B : Sum K) : IsStabiliser rec π M → (∀ π', B.count π' = if π' ∈ orbit rec F π then m else 0) →
    ∃ e : {A : Sum M // IsBaseChange rec A (m • {π})} ≃ {A : Sum F // IsBaseChange rec A B}, ∀ A, IsInduction rec A.1 (e A).1 ∧ (e A).1.card = A.1.card
  gallagher (τ : CuspidalRepresentation F) (π₀ χ π : CuspidalRepresentation K) (m : ℕ) : IsBaseChange rec {τ} {π₀} → IsInvariant rec F {χ} → IsProduct rec {π₀} {χ} {π} →
    ∃ e : {A : Sum F // IsBaseChange rec A (m • {χ})} ≃ {A : Sum F // IsBaseChange rec A (m • {π})}, ∀ A, IsProduct rec {τ} A.1 (e A).1 ∧ (e A).1.card = A.1.card
  degree (τ : CuspidalRepresentation F) (B : Sum K) : IsBaseChange rec {τ} B → B.card ∣ Module.finrank F K
  twisted : ∃ χ t : CuspidalRepresentation K → CuspidalRepresentation K, (∀ π, IsFinite rec (χ π) ∧ IsProduct rec {π} {χ π} {t π} ∧ ∀ (g : Gal(K/F)) π', IsConjugate rec g {π} {π'} → IsConjugate rec g {χ π} {χ π'}) ∧
    ∀ B, IsInvariant rec F B → Descends rec F (B.map t)
  converse (χ : CuspidalRepresentation K) (B Y) : χ.1.1 = 1 → IsInvariant rec F {χ} → IsProduct rec B {χ} Y → Descends rec F Y → IsInvariant rec F B
end

open MainClauses.ArithmeticGeometry AllSums in
def Extension : Prop := ∀ D : LocalLanglandsTheory.Datum, D.IsLanglands → GeneralLinearForms.Langlands.Compact D → Transfer.ForAll fun k K _ _ h => ∀ B n (τ : AllSums.Rep D K n), IsParameter B τ →
  ((∃ A, Transfer.IsBaseChange h A B) ↔ ∃ ρ : AllSums.Rep D k n, ∀ z : Transfer.Grp D K, mat ρ z = mat τ z) ∧
    ∀ ρ : AllSums.Rep D k n, (∀ z : Transfer.Grp D K, mat ρ z = mat τ z) → ∃ A, IsParameter A ρ ∧ Transfer.IsBaseChange h A B

section
variable (rec : LocalCorrespondence.Rec) {F : Type} [Field F] [NumberField F] (A B : Sum F)
def IsDual : Prop := ∃ (n : ℕ) (φ ψ : AutomorphicRepresentation.Fam F n), IsFamily rec A φ ∧ IsFamily rec B ψ ∧ CompletedLFunctionResults.IsDualParameterFamily φ ψ
def IsAdjoint : Prop := ∃ (A' : Sum F) (ν : CuspidalRepresentation F), IsDual rec A A' ∧ IsAbs ν.1.2 0 ∧ IsProduct rec A A' (ν ::ₘ B)
def pairing : ℕ := (A ×ˢ B).countP fun p => p.1 = p.2
def exponents : Set ℝ := {x | ∃ π ∈ A, π.1.2.HasCentralExponent₃ x}
def powers (z : ℂ) : ℕ := A.countP (IsAbs ·.1.2 z)
def IsComplete (Λ : ℂ → ℂ) : Prop := Meromorphic Λ ∧ ∃ (n : ℕ) (ψ : AutomorphicRepresentation.Fam F n) (X : CompletedLFunctionResults.Aux F), IsFamily rec A ψ ∧ ∀ s : ℂ, (∀ x ∈ exponents A, 1 - x < s.re) → CompletedLFunctionResults.HasCompletedEulerProduct X ψ s (Λ s)

structure IsOrder (ord : Sum F → ℂ → ℤ) : Prop where
  order (A : Sum F) : (∃ Λ, IsComplete rec A Λ) ∧ ∀ Λ, IsComplete rec A Λ → ∀ s, meromorphicOrderAt Λ s = ord A s
  members (A : Sum F) (s) : ord A s = (A.map fun π => ord {π} s).sum
  dual (A : Sum F) : (∃! B, IsDual rec A B) ∧ (A ≠ 0 → ∃! B, IsAdjoint rec A B) ∧ ∀ B s, IsDual rec A B → ord B (1 - s) = ord A s
  formula (A : Sum F) (s : ℂ) : let Z := A.filter (·.1.2.HasCentralExponent₃ (1 / 2 - s.re)); 0 ≤ ord Z s ∧ ord A s = ord Z s - powers A s - powers A (s - 1)
  zeros (A : Sum F) (x : ℝ) : x ∈ exponents A ↔ {s | s.re = 1 / 2 - x ∧ 0 < ord A s}.Infinite
  cancel (π : CuspidalRepresentation F) : {s | ∃ ν : CuspidalRepresentation F, IsAbs ν.1.2 (s - 1) ∧ ord {ν} s = -1 ∧ 0 ≤ ord {π, ν} s}.Infinite
  poles (A B Y : Sum F) : IsProduct rec A B Y → exponents Y = exponents A + exponents B ∧ ∀ z, powers Y z = (A ×ˢ B).countP fun p => Contra p.1.1.2 p.2.1.2 z
  multiplicity (A B B' Y : Sum F) : IsDual rec B B' → IsProduct rec A B Y → (∀ C Z, IsProduct rec C B' Z → pairing Y C = pairing A Z) ∧ (IsUnitary Y → ord Y 1 = -pairing A B')
  cuspidal (A B X Z Y W : Sum F) : IsAdjoint rec A X → IsAdjoint rec B Z → IsProduct rec A B Y → IsProduct rec X Z W →
    (Y.card = 1 ↔ A.card = 1 ∧ B.card = 1 ∧ Disjoint X Z) ∧ (A.card = 1 → B.card = 1 → (Y.card = 1 ↔ 0 ≤ ord W 1) ∧ ord W 1 = 1 - pairing Y Y)
end

def Descents : Prop := Extension ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], IsGalois F K → Descent rec F K
def Products : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], Sums rec F ∧ ∃ ord, IsOrder (F := F) rec ord

end SectionsAndComplements.Close.Gu
