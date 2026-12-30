import Gln.Results.Clauses.Motives.Correspondences.CohomologicalSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TensorProduct DirectSum ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Chow

section

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : Type} [Field κ] (h : Hyper ℓ κ) {X Y Z : Scheme.{0}}

def integral (d : ℕ) (z : Z ⟶ Spec (.of κ)) : H ℓ Z (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ] :=
  Classical.epsilon fun t => ∀ x, trace ℓ d z x = t x • prod d fun _ => h.h d

def IsPush (e d : ℕ) (y : Y ⟶ Spec (.of κ)) (b : Z ⟶ Y) {i i' : ℕ} (G : H ℓ Z i →ₗ[ℚ_[ℓ]] H ℓ Y i') : Prop :=
  ∀ (j : ℕ) (h₁ : i' + j = 2 * d) (h₂ : i + j = 2 * e) x w, integral h d y (adicCupProduct _ h₁ (G x) w) = integral h e (b ≫ y) (adicCupProduct _ h₂ x (pull b j w))

def push (e d : ℕ) (y : Y ⟶ Spec (.of κ)) (b : Z ⟶ Y) (i i' : ℕ) : H ℓ Z i →ₗ[ℚ_[ℓ]] H ℓ Y i' := Classical.epsilon (IsPush h e d y b)

variable (ℓ X) in
abbrev Total : Type := ⨁ i, H ℓ X i

def totalPushPull (e d : ℕ) (y : Y ⟶ Spec (.of κ)) (a : Z ⟶ X) (b : Z ⟶ Y) : Total ℓ X →ₗ[ℚ_[ℓ]] Total ℓ Y :=
  toModule ℚ_[ℓ] ℕ _ fun i => if 2 * e ≤ i + 2 * d then lof ℚ_[ℓ] ℕ (H ℓ Y) _ ∘ₗ push h e d y b i (i + 2 * d - 2 * e) ∘ₗ pull a i else 0

variable (ℓ) in
def pullTotal (a : Z ⟶ X) : Total ℓ X →ₗ[ℚ_[ℓ]] Total ℓ Z := toModule ℚ_[ℓ] ℕ _ fun i => lof ℚ_[ℓ] ℕ (H ℓ Z) i ∘ₗ pull a i

end

structure Variety (k : CharactersWithLocalConditions.Fld) where
  X : Scheme.{0}
  f : X ⟶ Spec (.of k)
  d : ℕ
  variety : IsVariety d f

variable {k : CharactersWithLocalConditions.Fld}

abbrev Variety.bar (X : Variety k) : Scheme.{0} := UnitarySimilitudeShimura.bc X.f (algebraMap k CharactersWithLocalConditions.Qb)

structure Roof (X Y : Variety k) (r : ℤ) where
  Z : Scheme.{0}
  g : Z ⟶ Spec (.of k)
  a : Z ⟶ X.X
  b : Z ⟶ Y.X
  ha : a ≫ X.f = g
  hb : b ≫ Y.f = g
  e : ℕ
  pure : IsPure e g
  degree : e + r = Y.d

def Roof.act {X Y : Variety k} {r : ℤ} (c : Roof X Y r) {ℓ : ℕ} [Fact ℓ.Prime] (h : Hyper ℓ CharactersWithLocalConditions.Qb) : Total ℓ X.bar →ₗ[ℚ_[ℓ]] Total ℓ Y.bar :=
  totalPushPull h c.e Y.d (Limits.pullback.snd Y.f _) (UnitarySimilitudeShimura.bcMap _ c.a c.ha) (UnitarySimilitudeShimura.bcMap _ c.b c.hb)

def Variety.galois (X : Variety k) (ℓ : ℕ) [Fact ℓ.Prime] (g : Gal(CharactersWithLocalConditions.Qb/k)) : Module.End ℚ_[ℓ] (Total ℓ X.bar) :=
  pullTotal ℓ (UnitarySimilitudeShimura.galMap X.f (algebraMap k CharactersWithLocalConditions.Qb) (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb))

variable (E : Type) [Field E]

structure Place where
  ℓ : ℕ
  [prime : Fact ℓ.Prime]
  j : E →+* PadicAlgCl ℓ
  h : Hyper ℓ CharactersWithLocalConditions.Qb

variable {E}

attribute [local instance] Place.prime

abbrev Variety.V (X : Variety k) (v : Place E) : Type := PadicAlgCl v.ℓ ⊗[ℚ_[v.ℓ]] Total v.ℓ X.bar

variable (E) in
abbrev Family (X Y : Variety k) : Type := ∀ v : Place E, X.V v →ₗ[PadicAlgCl v.ℓ] Y.V v

def Family.IsAlgebraic {X Y : Variety k} (r : ℤ) (u : Family E X Y) : Prop :=
  ∃ p : Roof X Y r →₀ E, ∀ v, u v = p.sum fun c a => v.j a • (c.act v.h).baseChange (PadicAlgCl v.ℓ)

variable (k E) in
structure Motive where
  X : Variety k
  p : Family E X X
  m : ℤ
  algebraic : p.IsAlgebraic 0
  projector : ∀ v, p v ∘ₗ p v = p v

def Motive.Hom (M N : Motive k E) : Type := {u : Family E M.X N.X // u.IsAlgebraic (M.m - N.m) ∧ ∀ v, N.p v ∘ₗ u v ∘ₗ M.p v = u v}

def Motive.galois (M : Motive k E) (v : Place E) (g : Gal(CharactersWithLocalConditions.Qb/k)) : Module.End (PadicAlgCl v.ℓ) (M.X.V v) :=
  (ReciprocityAllWeights.LocalGlobalCompatibility.kappa v.ℓ (g.restrictScalars ℚ))⁻¹ ^ M.m • (M.X.galois v.ℓ g).baseChange (PadicAlgCl v.ℓ)

end MainClauses.ArithmeticGeometry.Chow
