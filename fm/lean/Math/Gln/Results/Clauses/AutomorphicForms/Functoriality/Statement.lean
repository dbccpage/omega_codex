import Gln.Results.Clauses.AutomorphicForms.Functoriality.AlgebraicRepresentations
import Gln.Results.Clauses.AutomorphicForms.Transfer.Statement
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.InductionStatement
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Statement

set_option autoImplicit false

open NumberField Filter Matrix Complex Kronecker
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.FunctorialOperations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob dualI twI satI)
open ReciprocityAllWeights.LocalGlobalCompatibility (HasWeights)

abbrev ComplexWeilDeligne (x : Pt) (n : ℕ) : Type := WeilDeligneRep₂ x.k x.P ℂ n

section
variable {x y : Pt} {n m : ℕ}
def IsWeilDeligneTensor (V : ComplexWeilDeligne x n) (V' : ComplexWeilDeligne x m) (T : ComplexWeilDeligne x (n * m)) : Prop := (∀ w, T.ρ w = reindex finProdFinEquiv finProdFinEquiv (V.ρ w ⊗ₖ V'.ρ w)) ∧
  T.N = reindex finProdFinEquiv finProdFinEquiv (V.N ⊗ₖ 1 + 1 ⊗ₖ V'.N)
def IsWeilDeligneDual (V T : ComplexWeilDeligne x n) : Prop := (∀ w, T.ρ w = (V.ρ w⁻¹)ᵀ) ∧ T.N = -V.Nᵀ
def IsWeilDeligneRestriction (s : GQ) (V : ComplexWeilDeligne x n) (T : ComplexWeilDeligne y n) : Prop := (∀ w : y.W, ∃ w' : x.W, (w' : GQ) = s⁻¹ * w * s ∧ T.ρ w = V.ρ w') ∧ T.N = V.N
def IsWeilDeligneComposite (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) (V : ComplexWeilDeligne x n) (T : ComplexWeilDeligne x m) : Prop := (∀ w g, g.val = V.ρ w → (r g).val = T.ρ w) ∧
  ∀ (t : ℂ) g, g.val = NormedSpace.exp (t • V.N) → (r g).val = NormedSpace.exp (t • T.N)
variable (x) in
def character (φ : Par x) (σ : GQ) (c : LocalLanglandsTheory.Mat 2) : ℂ := (φ.map fun a => a.1.1.1 σ * nrm x.k x.P a.2 σ * (TotallyRealAndCMFunctoriality.symPowerMatrix a.1.2 c).trace).sum
end

section
variable {k : Fld} [NumberField k] {n m : ℕ} (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) (A B Y : Isob k)
def characterAt (P : Ideal (𝓞 Qb)) (σ : GQ) (c : SU2) : ℂ :=
  if hP : P.IsMaximal then character (ptP k inferInstance P hP) (finiteParameter (ptP k inferInstance P hP) A) σ c.val else 0
structure IsProduct : Prop where
  fin : ∀ v, finiteParameter (ptV k v) Y = tensorParameterFinite A B v
  real : ∀ w, realParameter Y w = tensorParameterReal A B w
  complex : ∀ w, complexParameter Y w = tensorParameterComplex A B w
def IsLocalReciprocityFinite (v : AutomorphicTensorProduct.Pl k) (V : ComplexWeilDeligne (ptV k v) n) : Prop := V.IsFrobeniusSemisimple ∧ V.par = finiteParameter (ptV k v) A
def IsLocalReciprocityComplex (w : InfinitePlace k) (l : ℂˣ →* GL (Fin n) ℂ) : Prop := ∀ u, (l u).val.trace = characterOnComplexUnits A w.embedding u
def IsLocalReciprocityReal (w : RP k) (l : ℂˣ →* GL (Fin n) ℂ) (J : GL (Fin n) ℂ) : Prop := IsLocalReciprocityComplex A w.1 l ∧ J * J = l (-1) ∧
  (∀ u u' : ℂˣ, (u' : ℂ) = conj (u : ℂ) → J * l u = l u' * J) ∧ ∀ u, (J * l u).val.trace = characterOnNontrivialCoset A w.1.embedding u
structure IsLift : Prop where
  fin : ∀ v V T, IsLocalReciprocityFinite A v V → IsWeilDeligneComposite r V T → IsLocalReciprocityFinite Y v T
  real : ∀ w l J, IsLocalReciprocityReal A w l J → IsLocalReciprocityReal Y w (r.comp l) (r J)
  complex : ∀ w l, IsLocalReciprocityComplex A w l → IsLocalReciprocityComplex Y w (r.comp l)
def IsWeakLift : Prop := ∀ᶠ v in cofinite, ∀ g, g.val.charpoly.roots = satI A v → (r g).val.charpoly.roots = satI Y v
end

def Characters : Prop := (∀ (x : Pt) φ ψ, (∀ σ ∈ x.W, ∀ c : SU2, character x φ σ c.val = character x ψ σ c.val) → φ = ψ) ∧
  ∀ (k : Fld) [NumberField k] (A B : Isob k), (∀ w : CP k, characterOnComplexUnits A w.1.embedding = characterOnComplexUnits B w.1.embedding → complexParameter A w = complexParameter B w) ∧
    ∀ w : RP k, characterOnComplexUnits A w.1.embedding = characterOnComplexUnits B w.1.embedding → characterOnNontrivialCoset A w.1.embedding = characterOnNontrivialCoset B w.1.embedding → realParameter A w = realParameter B w

def Products : Prop := ∀ (k : Fld) [NumberField k] (A : Isob k),
  (∀ B, (∃! Y, IsProduct A B Y) ∧ ∀ Y, (IsProduct A B Y ↔ AutomorphicTensorProduct.IsWeakTensorProduct₂ A B Y) ∧ (IsProduct A B Y → AutomorphicTensorProduct.rank Y = AutomorphicTensorProduct.rank A * AutomorphicTensorProduct.rank B ∧ (AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B → AutomorphicTensorProduct.Unit Y))) ∧
  (∀ η : Hecke k, IsProduct A (isobaricOfHecke η) (twI η A)) ∧
  (∀ v, finiteParameter (ptV k v) (dualI A) = dualP (finiteParameter (ptV k v) A)) ∧ (∀ w, realParameter (dualI A) w = dualP (l := locR) (realParameter A w)) ∧ ∀ w, complexParameter (dualI A) w = (complexParameter A w).map fun a => (-a.1, -a.2)

def AlgebraicLifts : Prop := ∀ (k : Fld) [NumberField k] (n m : ℕ) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) (A : Isob k), IsAlgebraic r → AutomorphicTensorProduct.rank A = n →
  (∀ v, (∃ V : ComplexWeilDeligne (ptV k v) n, IsLocalReciprocityFinite A v V) ∧ ∀ V, IsLocalReciprocityFinite A v V → ∃! T, IsWeilDeligneComposite r V T) ∧
  (∀ w, ∃ l : ℂˣ →* GL (Fin n) ℂ, IsLocalReciprocityComplex A w l) ∧ (∀ w, ∃ (l : ℂˣ →* GL (Fin n) ℂ) (J : _), IsLocalReciprocityReal A w l J) ∧
  (∃! Y, IsLift r A Y) ∧ ∀ Y, (IsLift r A Y ↔ IsWeakLift r A Y) ∧ (IsLift r A Y → AutomorphicTensorProduct.rank Y = m ∧ (AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit Y ∧ Riemann Y 0 (poles Y) ∧
    ∀ (x : ℝ) (d : ℤ), HasDegree r d → IsLift r (A.map (normTwist x)) (Y.map (normTwist (d * x : ℝ))) ∧ Riemann (Y.map (normTwist (d * x : ℝ))) (d * x) (poles Y)))

section
variable (k : Fld) {s : ℕ} (E : Fin s → Fld) (n : Fin s → ℕ)
abbrev ComplexDualGroup : Type := ∀ i, Emb k (E i) → GL (Fin (n i)) ℂ
def galoisPermuteComplexDual : Gal k →* MulAut (ComplexDualGroup k E n) where
  toFun σ := ⟨⟨fun U i x => U i (σ⁻¹ • x), fun U i x => U i (σ • x), fun U => by funext i x; simp, fun U => by funext i x; simp⟩, fun _ _ => rfl⟩
  map_one' := by ext U i x; simp
  map_mul' _ _ := by ext U i x; simp [mul_smul]
abbrev ComplexLGroup : Type := ComplexDualGroup k E n ⋊[galoisPermuteComplexDual k E n] Gal k
variable {k E n} {m : ℕ}
def compact : LGroup k E n →* ComplexLGroup k E n where
  toFun a := ⟨fun i t => Unitary.toUnits (a.left i t), a.right⟩
  map_one' := SemidirectProduct.ext (funext₂ fun _ _ => map_one Unitary.toUnits) rfl
  map_mul' _ _ := SemidirectProduct.ext (funext₂ fun _ _ => map_mul Unitary.toUnits _ _) rfl
def central (x : Fin s → ℝ) (z : ℂ) : ComplexLGroup k E n :=
  ⟨fun i _ => Units.map (algebraMap ℂ (LocalLanglandsTheory.Mat (n i))).toMonoidHom (Units.mk0 (exp (z * x i)) (exp_ne_zero _)), 1⟩
def IsHolomorphic (r : ComplexLGroup k E n →* GL (Fin m) ℂ) : Prop := (Continuous fun a : ComplexDualGroup k E n × Gal k => r ⟨a.1, a.2⟩) ∧
  ∀ p q, ∃ φ : (∀ i, Emb k (E i) → Fin (n i) → Fin (n i) → ℂ) → ℂ, ∀ a : ComplexDualGroup k E n,
    DifferentiableAt ℂ φ (fun i t => (a i t).val) ∧ (r ⟨a, 1⟩).val p q = φ fun i t => (a i t).val
def IsUnitaryForm (r : ComplexLGroup k E n →* GL (Fin m) ℂ) (r₀ : LGroup k E n →* Lift.U m) : Prop := (Continuous fun a : Dual k E n × Gal k => r₀ ⟨a.1, a.2⟩) ∧
  ∃ T, ∀ a, r (compact a) = T * Unitary.toUnits (r₀ a) * T⁻¹
def IsStandard (β : ComplexLGroup k (fun _ => k) n →* GL (Fin m) ℂ) : Prop :=
  ∃ e : (Σ i, Fin (n i)) ≃ Fin m, ∀ a, (β a).val = reindex e e (blockDiagonal' fun i => (a.left i (1 : Gal k)).val)
end

section
variable {k : Fld} [NumberField k] {s m : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)] {f : ∀ i, Isob (E i)} (x : Fin s → ℝ) (l : Lift.Parameters k f)
def normTwistFinite (v : AutomorphicTensorProduct.Pl k) (g : WW k (ptV k v).P × SU2) : ComplexLGroup k E fun i => AutomorphicTensorProduct.rank (f i) :=
  compact (l.fin v g) * central x (deg k (ptV k v).P g.1 * Real.log (ptV k v).q)
def normTwistComplex (w : InfinitePlace k) (u : ℂˣ) : ComplexLGroup k E fun i => AutomorphicTensorProduct.rank (f i) := compact (l.inf w u) * central x (2 * Real.log ‖(u : ℂ)‖)
def normTwistReal (w : RP k) (u : ℂˣ) : ComplexLGroup k E fun i => AutomorphicTensorProduct.rank (f i) := compact (l.J w) * normTwistComplex x l w.1 u
structure IsParameter : Prop where
  fin : ∀ v g i (t : Gal k), (t : GQ)⁻¹ * g.1 * t ∈ Gal (E i) →
    ((normTwistFinite x l v g).left i t).val.trace = characterAt ((f i).map (normTwist (x i))) ((t : GQ)⁻¹ • (ptV k v).P) ((t : GQ)⁻¹ * g.1 * t) g.2
  real : ∀ w u i (t : Gal k), (t : GQ)⁻¹ * (l.J w).right * t ∈ Gal (E i) →
    ((normTwistReal x l w u).left i t).val.trace = characterOnNontrivialCoset ((f i).map (normTwist (x i))) (along (l.e w.1) t (E i)) u
  complex : ∀ w u i (t : Gal k), ((normTwistComplex x l w u).left i t).val.trace = characterOnComplexUnits ((f i).map (normTwist (x i))) (along (l.e w) t (E i)) u
variable (f) in
def IsComplexLift (r : ComplexLGroup k E (fun i => AutomorphicTensorProduct.rank (f i)) →* GL (Fin m) ℂ) (Y : Isob k) : Prop := ∀ l : Lift.Parameters k f,
  (∀ v g, (r (normTwistFinite x l v g)).val.trace = characterAt Y (ptV k v).P g.1 g.2) ∧ (∀ w u, (r (normTwistReal x l w u)).val.trace = characterOnNontrivialCoset Y w.1.embedding u) ∧
  ∀ w u, (r (normTwistComplex x l w u)).val.trace = characterOnComplexUnits Y w.embedding u
end

def ComplexLifts : Prop := ∀ (k : Fld) [NumberField k] (s : ℕ) (E : Fin s → Fld) [∀ i, NumberField (E i)] (f : ∀ i, Isob (E i)), (∀ i, k ≤ E i ∧ AutomorphicTensorProduct.Unit (f i)) →
  (∀ i, TemperedFin (f i) ∧ TemperedInf (f i)) ∧ Lift.LocalParameters k f ∧ Nonempty (Lift.Parameters k f) ∧ ∀ x : Fin s → ℝ, (∀ l : Lift.Parameters k f, IsParameter x l) ∧
  ∀ (m : ℕ) (r : ComplexLGroup k E (fun i => AutomorphicTensorProduct.rank (f i)) →* GL (Fin m) ℂ), IsHolomorphic r → (∃! Y, IsComplexLift f x r Y) ∧ (∃ r₀, IsUnitaryForm r r₀) ∧
    (IsIrreducible r → ∃ y : ℝ, ∀ z, (r (central x z)).val = exp (z * y) • 1) ∧ ∀ Y, IsComplexLift f x r Y → AutomorphicTensorProduct.rank Y = m ∧
      ∀ r₀ (y : ℝ), IsUnitaryForm r r₀ → (∀ z, (r (central x z)).val = exp (z * y) • 1) →
        ∃ Y₀, Transfer.IsLift r₀ Y₀ ∧ TemperedFin Y₀ ∧ TemperedInf Y₀ ∧ Y = Y₀.map (normTwist y) ∧ Riemann Y y (poles Y₀)

def Agreement : Prop := ∀ (k : Fld) [NumberField k],
  (∀ A : Isob k, ∃ (s : ℕ) (f : Fin s → Isob k) (x : Fin s → ℝ), (∀ i, AutomorphicTensorProduct.Unit (f i)) ∧ A = ∑ i, (f i).map (normTwist (x i))) ∧
  ∀ (s n : ℕ) (f : Fin s → Isob k), (∀ i, AutomorphicTensorProduct.Unit (f i)) → ∑ i, AutomorphicTensorProduct.rank (f i) = n → (∃ β : ComplexLGroup k (fun _ => k) (fun i => AutomorphicTensorProduct.rank (f i)) →* GL (Fin n) ℂ, IsStandard β) ∧
    ∀ (m : ℕ) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) β, IsAlgebraic r → IsStandard β → IsHolomorphic (r.comp β) ∧
      ∀ x Y, IsComplexLift (E := fun _ => k) f x (r.comp β) Y ↔ IsLift r (∑ i, (f i).map (normTwist (x i))) Y

abbrev Rep (F : Fld) (ℓ n : ℕ) [Fact ℓ.Prime] : Type := Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)

section
variable {F : Fld} [NumberField F] (i : Qb ≃ₐ[F] AlgebraicClosure F) {ℓ n : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (ρ : Rep F ℓ n) (A : Isob F)
def IsComplexWeilDeligneOf (v : AutomorphicTensorProduct.Pl F) (V : ComplexWeilDeligne (ptV F v) n) : Prop := ∃ V₀, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne (ρ.comp i.autCongr.toMonoidHom) v V₀ ∧ V = V₀.map σ.toRingHom
abbrev Weights (e : Qb →+* PadicAlgCl ℓ) (h : Multiset ℤ) : Prop := HasWeights (ρ.comp i.autCongr.toMonoidHom) e h
structure Corresponds : Prop where
  geometric : IsGeometric ρ
  semisimple : IsSemisimple ρ
  algebraic : IsLAlgebraic A
  weak : MainClauses.ArithmeticGeometry.Matches σ ρ A
  exact : ∃ wt, IsExact σ (ρ.comp i.autCongr.toMonoidHom) A wt
  weilDeligne : ∀ v, (∃ V, IsComplexWeilDeligneOf i σ ρ v V) ∧ ∀ V, IsComplexWeilDeligneOf i σ ρ v V → IsLocalReciprocityFinite A v V

def Tensor : Prop := ∀ (n' : ℕ) (ρ' : Rep F ℓ n') B, Corresponds i σ ρ' B → (∃ τ, IsTensor ρ ρ' τ) ∧ ∀ τ, IsTensor ρ ρ' τ →
  (∀ Y, Corresponds i σ τ Y ↔ IsProduct A B Y) ∧
  (∀ v V V' U, IsComplexWeilDeligneOf i σ ρ v V → IsComplexWeilDeligneOf i σ ρ' v V' → IsComplexWeilDeligneOf i σ τ v U → ∃ T, IsWeilDeligneTensor V V' T ∧ U.Iso T) ∧
  ∀ e h h', Weights i ρ e h → Weights i ρ' e h' → Weights i τ e (h.bind fun a => h'.map (a + ·))
def DualIsContragredient : Prop := Corresponds i σ (dual ρ) (dualI A) ∧
  (∀ v V U, IsComplexWeilDeligneOf i σ ρ v V → IsComplexWeilDeligneOf i σ (dual ρ) v U → ∃ T, IsWeilDeligneDual V T ∧ U.Iso T) ∧ ∀ e h, Weights i ρ e h → Weights i (dual ρ) e (h.map Neg.neg)
def Twist : Prop := (∀ χ : Rep F ℓ 1, IsGeometric χ → ∃ η : Hecke F, Corresponds i σ χ (isobaricOfHecke η) ∧
    ∃ τ : Rep F ℓ n, (∀ g, (τ g).val = (χ g).val 0 0 • (ρ g).val) ∧ Corresponds i σ τ (twI η A)) ∧
  ∀ j : ℤ, ∃ τ : Rep F ℓ n, (∀ g, (τ g).val = tateCharacter F ℓ j g • (ρ g).val) ∧ Corresponds i σ τ (A.map (normTwist (-j)))
def Restriction : Prop := ∀ (K : Fld) [NumberField K] (j : Qb ≃ₐ[K] AlgebraicClosure K) (h : F ≤ K), (∃ res, IsRestriction h res) ∧ ∀ res, IsRestriction h res →
  (∀ B, Corresponds j σ (ρ.comp res) B ↔ Transfer.IsBaseChange h A B) ∧
  (∀ v w V U, PlaceLiesOver₆ h v w → IsComplexWeilDeligneOf i σ ρ v V → IsComplexWeilDeligneOf j σ (ρ.comp res) w U → ∃ T, IsWeilDeligneRestriction (mv (ptV F v) (ptV K w)) V T ∧ U.Iso T) ∧
  ∀ e a, Weights i ρ e a → Weights j (ρ.comp res) e a
def Induction : Prop := ∀ (k : Fld) [NumberField k] (j : Qb ≃ₐ[k] AlgebraicClosure k) (h : k ≤ F), (∃ res, IsRestriction h res) ∧ ∀ res, IsRestriction h res →
  (∃ (m : ℕ) (τ : Rep k ℓ m), IsInduced res ρ τ) ∧ ∀ (m : ℕ) (τ : Rep k ℓ m), IsInduced res ρ τ → m = n * k.relfinrank F ∧
    (∀ B, Corresponds j σ τ B ↔ Transfer.IsInduction h A B) ∧
    (∀ v U (V : ∀ w, ComplexWeilDeligne (ptV F w) n), (∀ w, IsComplexWeilDeligneOf i σ ρ w (V w)) → IsComplexWeilDeligneOf j σ τ v U → U.par = indFin h (fun w => (V w).par) v) ∧
    ∀ (e : Qb →+* PadicAlgCl ℓ) (a : Emb k F → Multiset ℤ), (∀ t, Weights i ρ (e.comp ((t.out : GQ) : Qb →+* Qb)) (a t)) → Weights j τ e (∑ᶠ t, a t)
def Composite : Prop := ∀ (m : ℕ) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ), IsAlgebraic r →
  ∃ τ : Rep F ℓ m, (∀ g, GeneralLinearGroup.map σ.toRingHom (τ g) = r (GeneralLinearGroup.map σ.toRingHom (ρ g))) ∧
    (∀ Y, Corresponds i σ τ Y ↔ IsLift r A Y) ∧ (∀ v V U, IsComplexWeilDeligneOf i σ ρ v V → IsComplexWeilDeligneOf i σ τ v U → ∃ T, IsWeilDeligneComposite r V T ∧ U.Iso T) ∧
    ∀ e (a : Fin n → ℤ) h, Weights i ρ e (Finset.univ.val.map a) → Weights i τ e h →
      ∀ (z : ℂˣ) g, g.val = diagonal (fun b => (z : ℂ) ^ a b) → (r g).val.trace = (h.map fun b => (z : ℂ) ^ b).sum
end

def ForPairs (C : ∀ {F : Fld} [NumberField F] (_ : Qb ≃ₐ[F] AlgebraicClosure F) {ℓ n : ℕ} [Fact ℓ.Prime], (PadicAlgCl ℓ ≃+* ℂ) → Rep F ℓ n → Isob F → Prop) : Prop :=
  ∀ (F : Fld) [NumberField F] (i : Qb ≃ₐ[F] AlgebraicClosure F) (ℓ n : ℕ) [Fact ℓ.Prime] σ (ρ : Rep F ℓ n) A, Corresponds i σ ρ A → C i σ ρ A

def Existence : Prop := ∀ (F : Fld) [NumberField F] (i : Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ),
  (∀ A : Isob F, IsLAlgebraic A → ∃ ρ : Rep F ℓ (AutomorphicTensorProduct.rank A), Corresponds i σ ρ A) ∧
  ∀ (n : ℕ) (ρ : Rep F ℓ n), IsGeometric ρ → IsSemisimple ρ → (∃! A, Corresponds i σ ρ A) ∧ ∀ A, Corresponds i σ ρ A ↔ MainClauses.ArithmeticGeometry.Matches σ ρ A

def ExactOperations : Prop := IsRecs rec' ∧ Existence ∧ Products ∧ Transfer.Embeddings ∧ Transfer.BaseChange ∧ Transfer.Induction ∧
  ForPairs Tensor ∧ ForPairs DualIsContragredient ∧ ForPairs Twist ∧ ForPairs Restriction ∧ ForPairs Induction

def ExactLifts : Prop := IsRecs rec' ∧ Existence ∧ Characters ∧ Examples ∧ AlgebraicLifts ∧ ComplexLifts ∧ Agreement ∧ ForPairs Composite

end MainClauses.ArithmeticGeometry.FunctorialOperations
