import Gln.Results.Clauses.GaloisRepresentations.LGroup.DescentStatement
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.ComparisonStatement

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace SectionsAndComplements.Close.WeilForm
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate IdeleClass atPlace modulus)
open MainClauses.ArithmeticGeometry.Lift (U Constituents IsArtinFactor IsSum IsRealWeilSum IsComplexWeilSum)
open MainClauses.ArithmeticGeometry.FunctorialOperations (ComplexDualGroup galoisPermuteComplexDual ComplexLGroup characterAt)
open MainClauses.ArithmeticGeometry.Transfer (Grp)
open SemidirectProduct (rightHom)

def AtInfinity {K : Type} [Field K] [NumberField K] (τ : K →+* ℂ) (z : ℂ) (c : IdeleClass K) : Prop :=
  ∃ (t : (InfinitePlace.mk τ).Completion →+* ℂ) (y : (InfinitePlace.mk τ).Completionˣ), Continuous t ∧ (∀ a : K, t (algebraMap K _ a) = τ a) ∧ t y = z ∧
    c = IdeleClassGroup.ofCompletion (𝓞 K) K (InfinitePlace.mk τ) y

section
variable (F : Candidate) (k : Fld)
abbrev Weil : Type := (Gal k).comap F.gal.toMonoidHom
def toGal : Weil F k →* Gal k := F.gal.toMonoidHom.subgroupComap (Gal k)
variable {F k}
def logNorm [NumberField k] (w : Weil F k) : ℝ := -Real.log (modulus (F.artin (inc k) w).out)
structure IsFinMap (P : Ideal (𝓞 Qb)) (ι : WW k P →* Weil F k) : Prop where
  cont : ContinuousOn ι {σ | (σ : GQ) ∈ LocalInertiaGroup k P}
  gal (σ) : F.gal (ι σ) = σ
  artin (y : Pt) (σ : WW k P) (σ' : y.W) : k ≤ y.k → y.P = P → (σ : GQ) = σ' → (F.artin (inc y.k) (ι σ))⁻¹ = atPlace y.v (weilReciprocityMap y σ')
structure IsInfMap (e : Qb →+* ℂ) (ι : ℂˣ →* Weil F k) : Prop where
  cont : Continuous ι
  gal (u) : F.gal (ι u) = 1
  artin (K : Fld) [NumberField K] (u : ℂˣ) : k ≤ K →
    AtInfinity (along e 1 K) (if ComplexEmbedding.IsReal (along e 1 K) then u * conj (u : ℂ) else u) (F.artin (inc K) (ι u))⁻¹
structure IsRealMap (e : Qb →+* ℂ) (ι : ℂˣ →* Weil F k) (j : Weil F k) : Prop where
  inf : IsInfMap e ι
  gal (a) : e (F.gal j a) = conj (e a)
  sq : j * j = ι (-1)
  move (u u' : ℂˣ) : (u' : ℂ) = conj (u : ℂ) → j * ι u = ι u' * j
  artin (K : Fld) [NumberField K] : k ≤ K → ComplexEmbedding.IsReal (along e 1 K) → AtInfinity (along e 1 K) (-1) (F.artin (inc K) j)⁻¹
structure IsTied (D : Datum) (w : Grp D k →* Weil F k) : Prop where
  cont : Continuous w
  gal (z) : F.gal (w z) = D.gal z
  fin (p x) : ∃ ι, IsFinMap (D.prime p x) ι ∧ ∀ (σ : WW k (D.prime p x)) c (z : Grp D k), z = D.loc p x σ c → w z = ι σ
  inf (x) : ∃ ι, IsInfMap (D.e.comp (D.gal x : Qb →+* Qb)) ι ∧ (∀ u (z : Grp D k), z = x⁻¹ * D.ι u * x → w z = ι u) ∧
    ∀ z : Grp D k, z = x⁻¹ * D.j * x → IsRealMap (D.e.comp (D.gal x : Qb →+* Qb)) ι (w z)
end

section
variable (F : Candidate) (k : Fld) {s : ℕ} (E : Fin s → Fld) (n : Fin s → ℕ)
abbrev Form : Type := Dual k E n ⋊[(permute k E n).comp (toGal F k)] Weil F k
abbrev ComplexWeilForm : Type := ComplexDualGroup k E n ⋊[(galoisPermuteComplexDual k E n).comp (toGal F k)] Weil F k
variable {F k E n} {m : ℕ}
def galois : Form F k E n →* LGroup k E n where
  toFun a := ⟨a.left, toGal F k a.right⟩
  map_one' := SemidirectProduct.ext rfl (map_one (toGal F k))
  map_mul' _ _ := SemidirectProduct.ext rfl (map_mul (toGal F k) _ _)
def complexWeilFormToGalois : ComplexWeilForm F k E n →* ComplexLGroup k E n where
  toFun a := ⟨a.left, toGal F k a.right⟩
  map_one' := SemidirectProduct.ext rfl (map_one (toGal F k))
  map_mul' _ _ := SemidirectProduct.ext rfl (map_mul (toGal F k) _ _)
def twist [NumberField k] (x : Fin s → ℝ) (a : Form F k E n) : ComplexWeilForm F k E n := ⟨(FunctorialOperations.compact (galois a) * FunctorialOperations.central x (logNorm a.right)).left, a.right⟩
def IsContinuous {A Γ X : Type} [Group A] [Group Γ] [TopologicalSpace A] [TopologicalSpace Γ] [TopologicalSpace X] {φ : Γ →* MulAut A} (r : A ⋊[φ] Γ → X) : Prop :=
  Continuous fun a : A × Γ => r ⟨a.1, a.2⟩
def IsHolomorphic (r : ComplexWeilForm F k E n →* GL (Fin m) ℂ) : Prop := IsContinuous r ∧
  ∀ p q, ∃ φ : (∀ i, Emb k (E i) → Fin (n i) → Fin (n i) → ℂ) → ℂ, ∀ a : ComplexDualGroup k E n,
    DifferentiableAt ℂ φ (fun i t => (a i t).val) ∧ (r ⟨a, 1⟩).val p q = φ fun i t => (a i t).val
end

section
variable (F : Candidate) (k : Fld) [NumberField k] {s m : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)] (f : ∀ i, Isob (E i))
abbrev L : Type := Form F k E fun i => AutomorphicTensorProduct.rank (f i)
abbrev LC : Type := ComplexWeilForm F k E fun i => AutomorphicTensorProduct.rank (f i)
variable {F k f}
def IsFin (P : Ideal (𝓞 Qb)) (l : WW k P × SU2 →* L F k f) : Prop := Lift.IsFin k f P (galois.comp l) ∧ ∃ ι, IsFinMap P ι ∧ ∀ g, (l g).right = ι g.1
def IsInf (e : Qb →+* ℂ) (l : ℂˣ →* L F k f) : Prop := Lift.IsInf k f e (galois.comp l) ∧ IsInfMap e (rightHom.comp l)
def IsReal (e : Qb →+* ℂ) (l : ℂˣ →* L F k f) (J : L F k f) : Prop := Lift.IsReal k f e (galois.comp l) (galois J) ∧ IsRealMap e (rightHom.comp l) J.right
def IsGlobal (D : Datum) (Φ : Grp D k →* L F k f) : Prop := Transfer.IsGlobal D k f (galois.comp Φ) ∧ IsTied D (rightHom.comp Φ)

variable (F k f)
structure LocalParameters : Prop where
  fin (P : Ideal (𝓞 Qb)) : P.IsMaximal → (∀ ι, IsFinMap P ι → ∃ l : _ →* L F k f, IsFin P l ∧ ∀ g, (l g).right = ι g.1) ∧
    ∀ l l' : _ →* L F k f, IsFin P l → IsFin P l' → (∀ g, (l g).right = (l' g).right) → ∃ a : L F k f, a.right = 1 ∧ ∀ g, l' g = a * l g * a⁻¹
  inf (e) : (∃ l : _ →* L F k f, IsInf e l) ∧ ∀ l : _ →* L F k f, IsInf e l → (∀ j, IsRealMap e (rightHom.comp l) j → ∃ J, IsReal e l J ∧ J.right = j) ∧
    ∀ l', IsInf e l' → ∃ a : L F k f, a.right = 1 ∧ ∀ u, l' u = a * l u * a⁻¹
  real (e) (l l' : _ →* L F k f) (J J') : IsReal e l J → IsReal e l' J' → J.right = J'.right → ∃ a : L F k f, a.right = 1 ∧ J' = a * J * a⁻¹ ∧ ∀ u, l' u = a * l u * a⁻¹

structure Parameters : Type where
  fin : ∀ v : AutomorphicTensorProduct.Pl k, WW k (ptV k v).P × SU2 →* L F k f
  isFin : ∀ v, IsFin _ (fin v)
  e : InfinitePlace k → Qb →+* ℂ
  lies : ∀ w, along (e w) 1 k = w.embedding
  inf : InfinitePlace k → ℂˣ →* L F k f
  isInf : ∀ w, IsInf (e w) (inf w)
  J : RP k → L F k f
  isReal : ∀ w : RP k, IsReal (e w.1) (inf w.1) (J w)

variable {F k f}
def Parameters.toGalois (l : Parameters F k f) : Lift.Parameters k f :=
  ⟨fun v => galois.comp (l.fin v), fun v => (l.isFin v).1, l.e, l.lies, fun w => galois.comp (l.inf w), fun w => (l.isInf w).1, fun w => galois (l.J w), fun w => (l.isReal w).1⟩
def Lists (c : Constituents k) (r : L F k f →* U m) (l : Parameters F k f) : Prop :=
  (∀ v, IsArtinFactor (ptV k v) (r.comp (l.fin v)) (c.artin v) ∧ IsSum (ptV k v) (r.comp (l.fin v)) (c.fin v)) ∧
  (∀ w, IsRealWeilSum (r.comp (l.inf w.1)) (r (l.J w)) (c.real w)) ∧ ∀ w, IsComplexWeilSum (r.comp (l.inf w.1)) (c.complex w)
structure IsLift (R : L F k f → LocalLanglandsTheory.Mat m) (Y : Isob k) : Prop where
  fin (P : Ideal (𝓞 Qb)) (l g) : P.IsMaximal → IsFin P l → (R (l g)).trace = characterAt Y P g.1 g.2
  complex (e l u) : IsInf e l → (R (l u)).trace = characterOnComplexUnits Y (along e 1 k) u
  real (e l J u) : IsReal e l J → (R (J * l u)).trace = characterOnNontrivialCoset Y (along e 1 k) u
end

def Places : Prop := (∃ F : Candidate, F.IsWeil) ∧ ∀ F : Candidate, F.IsWeil → (∀ F' : Candidate, F'.IsWeil → ∃ θ : F.W ≃ₜ* F'.W, F.Keeps F' θ) ∧ ∀ (k : Fld) [NumberField k],
  Function.Surjective (toGal F k) ∧ Continuous (logNorm : Weil F k → ℝ) ∧ (∀ w w' : Weil F k, logNorm (w * w') = logNorm w + logNorm w') ∧
  (∀ P : Ideal (𝓞 Qb), P.IsMaximal → (∃ ι : _ →* Weil F k, IsFinMap P ι) ∧ ∀ ι : _ →* Weil F k, IsFinMap P ι → ∀ σ (z : ℂ), exp (z * logNorm (ι σ)) = nrm k P z σ) ∧
  ∀ e, (∃! ι : _ →* Weil F k, IsInfMap e ι) ∧ ∀ ι : _ →* Weil F k, IsInfMap e ι → (∀ u, logNorm (ι u) = 2 * Real.log ‖(u : ℂ)‖) ∧
    (ComplexEmbedding.IsReal (along e 1 k) → ∃ j, IsRealMap e ι j) ∧ ∀ j, IsRealMap e ι j → logNorm j = 0

def LanglandsGroupOverWeilGroup : Prop := ∀ F : Candidate, F.IsWeil →
  (∃ Λ D θ q, (∀ (K : Type) [Field K] [NumberField K], Λ.Laws K) ∧ Param.Identifies Λ D θ ∧ F.IsQuotient Λ q) ∧
  ∀ Λ D θ q, (∀ (K : Type) [Field K] [NumberField K], Λ.Laws K) → Param.Identifies Λ D θ → F.IsQuotient Λ q → D.IsLanglands ∧
    ∀ (k : Fld) [NumberField k], ∃ w : Grp D k →* Weil F k, (∀ z, (w z : F.W) = q (θ.symm z)) ∧ Function.Surjective w ∧ IsTied D w

def ForFamilies (P : ∀ (_ : Candidate) (k : Fld) [NumberField k] {s : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)], (∀ i, Isob (E i)) → Prop) : Prop :=
  ∀ F : Candidate, F.IsWeil → ∀ (k : Fld) [NumberField k] (s : ℕ) (E : Fin s → Fld) [∀ i, NumberField (E i)] (f : ∀ i, Isob (E i)), (∀ i, k ≤ E i ∧ AutomorphicTensorProduct.Unit (f i)) → P F k f

def GrandRiemann : Prop := ForFamilies fun F k _ _ _ _ f => LocalParameters F k f ∧ Nonempty (Parameters F k f) ∧
  (∀ (m : ℕ) (r : L F k f →* U m), IsContinuous r → ∃ (c : Constituents k) (Y : Isob k) (μ : Multiset ℂ) (C : ℝ) (η : ℂ) (Λ : ℂ → ℂ),
    (∀ (l : Parameters F k f) (c' : Constituents k), Lists c' r l ↔ c' = c) ∧
    Completes (fun v => euler (RamanujanSelberg.q v) (c.artin v)) μ (poles Y) C η Λ ∧ (∀ z, (μ.map fun x => (Gammaℝ (z + x))⁻¹).prod = c.archimedeanLFactorInv z) ∧ (∀ z, Λ z = 0 → z.re = 1 / 2) ∧
    (∀ᶠ v in cofinite, c.deligneLanglandsEpsilonFactor v = 1) ∧ (∀ z, η * (C : ℂ) ^ (1 / 2 - z) = c.epsInf * ∏ᶠ v, c.deligneLanglandsEpsilonFactor v z) ∧ (∀ v z, euler (RamanujanSelberg.q v) (c.artin v) z = ParameterLFactorInv (c.fin v) z) ∧
    AutomorphicTensorProduct.Unit Y ∧ AutomorphicTensorProduct.rank Y = m ∧ (∀ v, finiteParameter (ptV k v) Y = c.fin v) ∧ realParameter Y = c.real ∧ complexParameter Y = c.complex ∧ Riemann Y 0 (poles Y) ∧
    (∀ Y' : Isob k, AutomorphicTensorProduct.Unit Y' → (∀ᶠ v in cofinite, finiteParameter (ptV k v) Y' = c.fin v) → Y' = Y) ∧ ∀ Y', IsLift (fun a => (r a).val) Y' ↔ Y' = Y) ∧
  ∀ (m : ℕ) (r : Lift.L k f →* U m), IsContinuous r → IsContinuous (fun a : L F k f => r (galois a)) ∧ ∀ Y, IsLift (fun a : L F k f => (r (galois a)).val) Y ↔ Transfer.IsLift r Y

def ComplexLifts : Prop := ForFamilies fun F k _ s _ _ f =>
  (∀ (m : ℕ) (r₀ : L F k f →* U m), IsContinuous r₀ → ∃! r : LC F k f →* GL (Fin m) ℂ, IsHolomorphic r ∧ ∀ a, r (twist 0 a) = Unitary.toUnits (r₀ a)) ∧ ∀ x : Fin s → ℝ,
  (∀ a b : L F k f, twist x (a * b) = twist x a * twist x b) ∧ IsContinuous (fun a : L F k f => (twist x a).left) ∧
  (∀ l : Parameters F k f, (∀ v g, complexWeilFormToGalois (twist x (l.fin v g)) = FunctorialOperations.normTwistFinite x l.toGalois v g) ∧ (∀ w u, complexWeilFormToGalois (twist x (l.inf w u)) = FunctorialOperations.normTwistComplex x l.toGalois w u) ∧
    ∀ w u, complexWeilFormToGalois (twist x (l.J w * l.inf w.1 u)) = FunctorialOperations.normTwistReal x l.toGalois w u) ∧
  (∀ (m : ℕ) (r : LC F k f →* GL (Fin m) ℂ), IsContinuous r → ∃ Y, AutomorphicTensorProduct.rank Y = m ∧ (∀ Y', IsLift (fun a => (r (twist x a)).val) Y' ↔ Y' = Y) ∧
    let Is (r₀ : L F k f →* U m) (y : ℝ) := IsContinuous r₀ ∧ ∃ T : GL (Fin m) ℂ, ∀ a, (T⁻¹ * r (twist x a) * T).val = exp (y * logNorm a.right) • (r₀ a).val
    (IsIrreducible r → ∃ r₀ y, Is r₀ y) ∧ ∀ r₀ y, Is r₀ y → ∃ Y₀, IsLift (fun a => (r₀ a).val) Y₀ ∧ Y = Y₀.map (normTwist y) ∧ Riemann Y y (poles Y₀)) ∧
  ∀ (m : ℕ) (r : ComplexLGroup .. →* GL (Fin m) ℂ), FunctorialOperations.IsHolomorphic r → IsHolomorphic (r.comp complexWeilFormToGalois : LC F k f →* _) ∧
    ∀ Y, IsLift (fun a : L F k f => (r (complexWeilFormToGalois (twist x a))).val) Y ↔ FunctorialOperations.IsComplexLift f x r Y

def GlobalParameters : Prop := ForFamilies fun F k _ _ _ _ f => ∀ D : Datum, D.IsLanglands →
  (∀ w, IsTied D w → ∃ Φ : _ →* L F k f, IsGlobal D Φ ∧ ∀ z, (Φ z).right = w z) ∧ ∀ Φ : _ →* L F k f, IsGlobal D Φ →
  (∀ Φ', IsGlobal D Φ' → (∀ z, (Φ z).right = (Φ' z).right) → ∃ a : L F k f, a.right = 1 ∧ ∀ z, Φ' z = a * Φ z * a⁻¹) ∧
  (∀ (m : ℕ) (r : L F k f →* U m) (ρ : D.Z → LocalLanglandsTheory.Mat m), IsContinuous r → (∀ z : Grp D k, ρ z = (r (Φ z)).val) → D.IsRep (inc k) ρ ∧ ∀ Y,
    (IsLift (fun a => (r a).val) Y ↔ AutomorphicTensorProduct.Unit Y ∧ Compatible Y D ρ) ∧ (IsLift (fun a => (r a).val) Y → (Y.card = 1 ↔ LocalLanglandsTheory.Irreducible k D ρ) ∧
      ∀ τ : ℝ, (poles Y).count τ = Transfer.multiplicity (r.comp Φ) fun z => exp (-(τ * I) * logNorm (Φ z).right))) ∧
  ∀ x (m : ℕ) (r : LC F k f →* GL (Fin m) ℂ) (R : Grp D k →* GL (Fin m) ℂ) Y, IsContinuous r → (∀ z, R z = r (twist x (Φ z))) →
    IsLift (fun a => (r (twist x a)).val) Y → (Y.card = 1 ↔ IsIrreducible R)

def Result : Prop := Places ∧ LanglandsGroupOverWeilGroup ∧ GrandRiemann ∧ ComplexLifts ∧ GlobalParameters

end SectionsAndComplements.Close.WeilForm
