import Gln.Results.AllFields.MackeyObstruction.Statement

set_option autoImplicit false

open NumberField Matrix
open Matrix.GeneralLinearGroup (det)
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gu
open MainClauses.ArithmeticGeometry.DescentOverNumberFields
open MainClauses.ArithmeticGeometry (IsIrreducible)

section
variable (rec : LocalCorrespondence.Rec) {F : Type} [Field F] [NumberField F]
def rank (A : Sum F) : ℕ := (A.map (·.1.1)).sum
def mul (A B : Sum F) : Sum F := Classical.epsilon (IsProduct rec A B)
def bc (K : Type) [Field K] [NumberField K] [Algebra F K] (A : Sum F) : Sum K := Classical.epsilon (IsBaseChange rec A)
def ai (E : Type) [Field E] [NumberField E] [Algebra E F] (B : Sum F) : Sum E := Classical.epsilon (IsInduction rec B)

variable (F)
structure FieldLaws : Prop where
  pos (π : CuspidalRepresentation F) : 0 < π.1.1
  mul_iff (A B Y : Sum F) : IsProduct rec A B Y ↔ Y = mul rec A B
  comm (A B : Sum F) : mul rec A B = mul rec B A
  assoc (A B C : Sum F) : mul rec (mul rec A B) C = mul rec A (mul rec B C)
  add_mul (A B C : Sum F) : mul rec (A + B) C = mul rec A C + mul rec B C
  rank_mul (A B : Sum F) : rank (mul rec A B) = rank A * rank B
  one : ∃ ν : CuspidalRepresentation F, IsArtin rec {ν} (1 : Galois F ℂ 1) ∧ (∀ A, mul rec A {ν} = A) ∧ ∀ χ : CuspidalRepresentation F, χ.1.1 = 1 → ∃ χ' : CuspidalRepresentation F, χ'.1.1 = 1 ∧ mul rec {χ} {χ'} = {ν}
  twist (π χ : CuspidalRepresentation F) : χ.1.1 = 1 → ∃ π', mul rec {π} {χ} = {π'}
  artin (n) (r : Galois F ℂ n) : Continuous r → ∃! A, IsArtin rec A r
  pair (n) (r : Galois F ℂ n) (A) : IsArtin rec A r → rank A = n ∧ (A.card = 1 ↔ IsIrreducible r) ∧ (Set.range r).Finite ∧
    ∀ r' : Galois F ℂ n, IsArtin rec A r' ↔ ∃ a, ∀ g, r' g = a * r g * a⁻¹
  scalar (χ) (r : Galois F ℂ 1) (m) : IsArtin rec {χ} r → ∃ ρ : Galois F ℂ m, (∀ g, (ρ g).val = (det (r g) : ℂ) • 1) ∧ IsArtin rec (m • {χ}) ρ
  characters (χ χ') (r r' t : Galois F ℂ 1) : IsArtin rec {χ} r → IsArtin rec {χ'} r' → (∀ g, t g = r g * r' g) → IsArtin rec (mul rec {χ} {χ'}) t

variable (K : Type) [Field K] [NumberField K] [Algebra F K]
structure ExtensionLaws : Prop where
  bc_iff (A : Sum F) (B) : IsBaseChange rec A B ↔ B = bc rec K A
  predicate_iff_characterization (B : Sum K) (A) : IsInduction rec B A ↔ A = ai rec F B
  baseChange_map_add (A A' : Sum F) : bc rec K (A + A') = bc rec K A + bc rec K A'
  compatible_with_add (B B' : Sum K) : ai rec F (B + B') = ai rec F B + ai rec F B'
  rank_base_change (A : Sum F) : rank (bc rec K A) = rank A
  rank_automorphicInduction₂ (B : Sum K) : rank (ai rec F B) = rank B * Module.finrank F K
  mul_compatibility (A A' : Sum F) : bc rec K (mul rec A A') = mul rec (bc rec K A) (bc rec K A')
  projection (A : Sum F) (B : Sum K) : ai rec F (mul rec (bc rec K A) B) = mul rec A (ai rec F B)
  frobenius (τ : CuspidalRepresentation F) (π : CuspidalRepresentation K) : (bc rec K {τ}).count π = (ai rec F {π}).count τ
  restriction (n) (r : Galois F ℂ n) (A res) : IsRestriction (K := K) res → IsArtin rec A r → IsArtin rec (bc rec K A) (r.comp res)
  down (n) (r : Galois K ℂ n) (A : Sum F) : IsArtin rec (bc rec K A) r → ∃ ρ : Galois F ℂ n, IsArtin rec A ρ
  tower (M : Type) [Field M] [NumberField M] [Algebra F M] [Algebra M K] : (∀ x, algebraMap F K x = algebraMap M K (algebraMap F M x)) →
    (∀ A : Sum F, bc rec K (bc rec M A) = bc rec K A) ∧ ∀ B : Sum K, ai rec F (ai rec M B) = ai rec F B
  action : ∃ c : Gal(K/F) →* Equiv.Perm (CuspidalRepresentation K), ∀ g, (∀ B B', IsConjugate rec g B B' ↔ B' = B.map (c g)) ∧ (∀ B B', mul rec (B.map (c g)) (B'.map (c g)) = (mul rec B B').map (c g)) ∧
    ∀ π, (c g π).1.1 = π.1.1 ∧ (IsFinite rec π → IsFinite rec (c g π))
end

structure Laws (rec : LocalCorrespondence.Rec) : Prop where
  field (F : Type) [Field F] [NumberField F] : FieldLaws rec F
  extension (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] : ExtensionLaws rec F K
  descents (F : Type) [Field F] [NumberField F] : MainClauses.ArithmeticGeometry.DescentOverNumberFields.Descents rec F

def ForGalois (P : ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], Prop) : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], IsGalois F K → P F K

def Inv (F : Type) {K : Type} [Field F] [Field K] [Algebra F K] (r : Galois K ℂ 1) : Prop :=
  ∀ (s : Gal(AlgebraicClosure K/F)) (n n' : Gal(AlgebraicClosure K/K)), (∀ z, s (n z) = n' (s z)) → r n = r n'
abbrev Irr {G : Type} {m : ℕ} (P : G → GL (Fin m) ℂ) : Prop := IsIrreducible (Subgroup.closure (Set.range P)).subtype

def St_field : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], FieldLaws rec F
def St_extension : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], ExtensionLaws rec F K
def St_schur : Prop := ∀ (G : Type) [Group G] (x : Multiplier G), ((∃ P : G → GL (Fin 1) ℂ, IsProjective P x) ↔ x = 0) ∧
  ∀ [Finite G] (m : ℕ) (P : G → GL (Fin m) ℂ), IsProjective P x → Irr P → m ∣ Nat.card G
def St_group : Prop := ForGalois fun F K _ _ _ _ _ => ∀ r : Galois K ℂ 1, Inv F r → (∃! x, IsTransgression (F := F) r x) ∧ ∀ x, IsTransgression (F := F) r x →
  (∀ r' t x', Inv F r' → IsTransgression r' x' → (∀ g, t g = r g * r' g) → IsTransgression t (x + x')) ∧ ∀ res, IsRestriction (F := F) res → ∀ m,
    (∀ ρ : Galois F ℂ m, (∀ g, (ρ (res g)).val = (det (r g) : ℂ) • 1) → ∃ P : _ → GL (Fin m) ℂ, IsProjective P x ∧ (IsIrreducible ρ ↔ Irr P)) ∧
    ∀ P : _ → GL (Fin m) ℂ, IsProjective P x → Continuous r → ∃ ρ : Galois F ℂ m, Continuous ρ ∧ (∀ g, (ρ (res g)).val = (det (r g) : ℂ) • 1) ∧ (IsIrreducible ρ ↔ Irr P)
def St_onto : Prop := MainClauses.ArithmeticGeometry.Twist.Tate → ForGalois fun F K _ _ _ _ _ => ∀ x, ∃ r : Galois K ℂ 1, Continuous r ∧ Inv F r ∧ IsTransgression (F := F) r x

section
variable (rec : LocalCorrespondence.Rec) (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
structure Clifford : Prop where
  stabiliser (π : CuspidalRepresentation K) : ∃ M : IntermediateField F K, (∀ M', IsStabiliser rec π M' ↔ M' = M) ∧ IsInvariant rec M {π} ∧ (orbit rec F π).ncard = Module.finrank F M
  correspondence (π : CuspidalRepresentation K) (M : IntermediateField F K) (m : ℕ) (B : Sum K) : IsStabiliser rec π M → (∀ π', B.count π' = if π' ∈ orbit rec F π then m else 0) →
    ∃ e : {A : Sum M // IsBaseChange rec A (m • {π})} ≃ {A : Sum F // IsBaseChange rec A B}, ∀ A, IsInduction rec A.1 (e A).1 ∧ (e A).1.card = A.1.card
  gallagher (τ : CuspidalRepresentation F) (π₀ χ π : CuspidalRepresentation K) (m : ℕ) : IsBaseChange rec {τ} {π₀} → IsInvariant rec F {χ} → IsProduct rec {π₀} {χ} {π} →
    ∃ e : {A : Sum F // IsBaseChange rec A (m • {χ})} ≃ {A : Sum F // IsBaseChange rec A (m • {π})}, ∀ A, IsProduct rec {τ} A.1 (e A).1 ∧ (e A).1.card = A.1.card
structure OnSums : Prop where
  criterion (B : Sum K) : Descends rec F B ↔ IsInvariant rec F B ∧ ∀ π (M : IntermediateField F K), IsStabiliser rec π M → Descends rec M (B.count π • {π})
  twisted : ∃ χ t : CuspidalRepresentation K → CuspidalRepresentation K, (∀ π, IsFinite rec (χ π) ∧ IsProduct rec {π} {χ π} {t π} ∧ ∀ (g : Gal(K/F)) π', IsConjugate rec g {π} {π'} → IsConjugate rec g {χ π} {χ π'}) ∧
    ∀ B, IsInvariant rec F B → Descends rec F (B.map t)
  converse (χ : CuspidalRepresentation K) (B Y) : χ.1.1 = 1 → IsInvariant rec F {χ} → IsProduct rec B {χ} Y → Descends rec F Y → IsInvariant rec F B
end

def St_clifford : Prop := ∀ rec, Laws rec → ForGalois (Clifford rec)
def St_onSums : Prop := ∀ rec, Laws rec → ForGalois (Clifford rec) → ForGalois (OnSums rec)
def St_obstruction : Prop := St_schur → St_group → St_onto → MainClauses.ArithmeticGeometry.Twist.Tate → ∀ rec, Laws rec → ForGalois (Clifford rec) → ForGalois fun F K _ _ _ _ _ =>
  (∃ o, IsObstruction rec (F := F) (K := K) o) ∧ ∀ (τ : CuspidalRepresentation F) (B : Sum K), IsBaseChange rec {τ} B → B.card ∣ Module.finrank F K

theorem glue (R : MainClauses.ArithmeticGeometry.DescentOverNumberFields.Result) (T : MainClauses.ArithmeticGeometry.Twist.Tate) (e : Extension) (f : St_field) (x : St_extension) (s : St_schur) (g : St_group) (t : St_onto)
    (c : St_clifford) (u : St_onSums) (o : St_obstruction) : Descents := ⟨e, fun a ε rec l F K _ _ _ _ _ N =>
  have L : Laws rec := ⟨f a ε rec l, x a ε rec l, fun F _ _ => (R.2 a ε rec l F).1⟩
  have C := c rec L F K N
  have U := u rec L (c rec L) F K N
  have O := o s g t T rec L (c rec L) F K N
  have E := L.extension F K
  ⟨O.1, C.stabiliser, fun A A' B B' p q => (E.bc_iff _ _).2 (by rw [E.baseChange_map_add, ← (E.bc_iff _ _).1 p, ← (E.bc_iff _ _).1 q]), U.criterion, C.correspondence, C.gallagher, O.2, U.twisted, U.converse⟩⟩

end SectionsAndComplements.Close.Gu
