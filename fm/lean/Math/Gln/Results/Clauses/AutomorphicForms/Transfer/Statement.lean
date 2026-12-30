import Gln.Results.Clauses.LFunctions.GrandRiemannHypothesis.Statement

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Transfer
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal GalOver)
open AutomorphicTensorProduct (CF Isob dualI twI cf)
open BaseChangeAndInduction (pE ipI cjI twistOrbitSum ov)

section
variable {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K)
structure IsBaseChange (A : Isob k) (B : Isob K) : Prop where
  fin : ∀ v w, PlaceLiesOver₆ h v w → finiteParameter (ptV K w) B = resP (ptV k v) (ptV K w) (mv (ptV k v) (ptV K w)) (finiteParameter (ptV k v) A)
  real : ∀ (v : RP k) (w : RP K), w.1.comap (incl h) = v.1 → realParameter B w = realParameter A v
  complex : ∀ τ : K →+* ℂ, pE B τ = pE A (τ.comp (incl h))
structure IsInduction (B : Isob K) (A : Isob k) : Prop where
  fin : ∀ v, finiteParameter (ptV k v) A = indFin h (fun w => finiteParameter (ptV K w) B) v
  real : ∀ v : RP k, realParameter A v = ∑ w : RP K with w.1.comap (incl h) = v.1, realParameter B w + ∑ w : CP K with w.1.comap (incl h) = v.1, weilInductionComplexReal (complexParameter B w)
  complex : ∀ τ : k →+* ℂ, pE A τ = ∑ τ' : K →+* ℂ with τ'.comp (incl h) = τ, pE B τ'
def aut : Finset (K ≃ₐ[ℚ] K) := {σ | ∀ a, σ (incl h a) = incl h a}
end

def ForAll (P : ∀ (k K : Fld) [NumberField k] [NumberField K], k ≤ K → Prop) : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K), P k K h

def Embeddings : Prop := ∀ (k : Fld) [NumberField k] (A : Isob k), (∀ w : RP k, pE A w.1.embedding = restrictRealParameterToComplex (realParameter A w)) ∧
  ∀ w : CP k, pE A w.1.embedding = complexParameter A w ∧ pE A (ComplexEmbedding.conjugate w.1.embedding) = (complexParameter A w).map fun a => (-a.1, a.2)

def BaseChange : Prop := ForAll fun k K _ _ h => ∀ A : Isob k, (∃! B : Isob K, IsBaseChange h A B) ∧
  ∀ B, (IsBaseChange h A B ↔ AutomorphicTensorProduct.WBC h A B) ∧ (IsBaseChange h A B → AutomorphicTensorProduct.rank B = AutomorphicTensorProduct.rank A ∧ (AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B))

def Induction : Prop := ForAll fun k K _ _ h => ∀ B : Isob K, (∃! A : Isob k, IsInduction h B A) ∧
  ∀ A, (IsInduction h B A ↔ AutomorphicTensorProduct.IsWeakAutomorphicInduction h B A) ∧ (IsInduction h B A → AutomorphicTensorProduct.rank A = AutomorphicTensorProduct.rank B * k.relfinrank K ∧ (AutomorphicTensorProduct.Unit B → AutomorphicTensorProduct.Unit A))

def InductivityOfLAndEpsilon : Prop := ForAll fun k K _ _ h => ∀ (B : Isob K) (A : Isob k), IsInduction h B A →
  (∀ v, (∀ w, w ∈ ov h v ↔ PlaceLiesOver₆ h v w) ∧ ∀ s, localLFactorInv A v s = ∏ w ∈ ov h v, localLFactorInv B w s ∧ localEpsilonFactor A v s = ∏ w ∈ ov h v, localLambdaFactor (ptV k v) (ptV K w) ^ AutomorphicTensorProduct.rank B * localEpsilonFactor B w s) ∧
  shifts A = shifts B ∧ inverseArchimedeanLFactor A = inverseArchimedeanLFactor B ∧ epsInf A = I ^ (Nat.card {w : CP K // (w.1.comap (incl h)).IsReal} * AutomorphicTensorProduct.rank B) * epsInf B ∧
  (AutomorphicTensorProduct.Unit B → poles A = poles B ∧ (∃ Ξ, IsEntireCompletedLFunction A 0 (poles A) Ξ ∧ IsEntireCompletedLFunction B 0 (poles B) Ξ) ∧ epsilon A = epsilon B ∧ ∃ C, IsConductor A C ∧ IsConductor B C)

def Reciprocity : Prop := ForAll fun k K _ _ h => ∀ (A B' : Isob k) (A' B : Isob K), IsBaseChange h A A' → IsInduction h B B' →
  (∀ v, tensorParameterFinite A B' v = indFin h (tensorParameterFinite A' B) v) ∧ (AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B → (∀ Y Z, AutomorphicTensorProduct.IsWeakTensorProduct₂ A' B Y → AutomorphicTensorProduct.IsWeakTensorProduct₂ A B' Z → IsInduction h Y Z) ∧
    (∀ t, ((A ×ˢ B').countP fun p => RankinSelbergTheory.Du p.1.f p.2.f t) = (A' ×ˢ B).countP fun p => RankinSelbergTheory.Du p.1.f p.2.f t) ∧ ipI A B' = ipI A' B)

def CuspidalityCriterion : Prop := ForAll fun k K _ _ h =>
  (∀ (A X : Isob k) (A' : Isob K), AutomorphicTensorProduct.Unit A → IsBaseChange h A A' → IsInduction h A' X → (A'.card = 1 ↔ ∃ π, A = {π} ∧ X.count π = 1)) ∧
  ∀ (B X : Isob K) (B' : Isob k), AutomorphicTensorProduct.Unit B → IsInduction h B B' → IsBaseChange h B' X → (B'.card = 1 ↔ ∃ π, B = {π} ∧ X.count π = 1)

def Mackey : Prop := (∀ (K K' : Fld) [NumberField K] [NumberField K'] (σ : K ≃+* K') (n : ℕ) (π : Cusp K (Fin n)), ∃ π', IsConj σ π π') ∧
  ForAll fun k K _ _ h => ∀ (π : CF K) (A : Isob k), π.f.Unitary → IsInduction h {π} A → (A.card = 1 ↔
    ∀ (K' L : Fld) [NumberField K'] [NumberField L] (σ : K ≃+* K') (π' : Cusp K' (Fin π.rk)) (i : K ≤ L) (i' : K' ≤ L), L = K ⊔ K' →
      (∀ a : k, (σ (incl h a) : Qb) = a) → (∃ a, (σ a : Qb) ≠ a) → IsConj σ π.f π' → ∀ X X', IsBaseChange i {π} X → IsBaseChange i' {cf π' π.2} X' → Disjoint X X')

def Galois : Prop := ForAll fun k K _ _ h => (∀ (π : CF K) σ, IsConj σ (π.f.cj σ) π.f) ∧ (∀ (A : Isob k) A', IsBaseChange h A A' → ∀ σ ∈ aut h, cjI σ.toRingEquiv A' = A') ∧
  (GalOver k K → ∀ (B : Isob K) (B' : Isob k), AutomorphicTensorProduct.Unit B → IsInduction h B B' → IsBaseChange h B' (∑ σ ∈ aut h, cjI σ.toRingEquiv B) ∧
    (B'.card = 1 ↔ B.card = 1 ∧ ∀ σ ∈ aut h, cjI σ.toRingEquiv B = B → σ = 1))

def Cyclic : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] d s σ η (C : CycExt k K d s σ η) (A : Isob k) (A' : Isob K), AutomorphicTensorProduct.Unit A → IsBaseChange C.le A A' →
  IsInduction C.le A' (twistOrbitSum η d A) ∧ (A'.card = 1 ↔ A.card = 1 ∧ ∀ j : ℕ, j < d → twI (η.pow j) A = A → j = 0) ∧
  ∀ X : Isob k, AutomorphicTensorProduct.Unit X → A.card = 1 → X.card = 1 → (IsBaseChange C.le X A' ↔ ∃ j : ℕ, j < d ∧ X = twI (η.pow j) A)

def Existence : Prop := ForAll fun k K _ _ _ => (∀ A A' : Isob k, AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → ∃ Y, AutomorphicTensorProduct.IsWeakTensorProduct₂ A A' Y) ∧
  ∀ (d : ℕ) (ξ : Gal k →* Multiplicative (ZMod d)), Function.Surjective ξ → (∀ g, ξ g = 1 ↔ (g : GQ) ∈ Gal K) → ∃ s σ η, CycExt k K d s σ η

def Descent : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] d s σ η (C : CycExt k K d s σ η),
  (∀ π : CF K, π.f.Unitary → ((∃ τ : CF k, τ.f.Unitary ∧ IsBaseChange C.le {τ} {π}) ↔ π.f.cj σ = π.f)) ∧
  ∀ τ : CF k, τ.f.Unitary → ((∃ π : CF K, π.f.Unitary ∧ IsInduction C.le {π} {τ}) ↔ τ.f.tw η = τ.f)

def TransferOnLanglandsGroup (D : Datum) : Prop := ForAll fun k K _ _ h => ∀ (A : Isob k) (B : Isob K) (n : ℕ) (ρ : D.Z → LocalLanglandsTheory.Mat n), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B → D.IsRep (inc k) ρ → Compatible A D ρ →
  (IsBaseChange h A B ↔ Compatible B D ρ) ∧ ∀ (m : ℕ) (r : D.Z → LocalLanglandsTheory.Mat m) (y : Emb k K → D.Z), D.IsRep (inc K) r → Compatible B D r → (∀ t, D.gal (y t) = t.out) →
    (IsInduction h B A ↔ ∀ g, D.H (inc k) g → (ρ g).trace = ∑ᶠ t, if D.H (inc K) ((y t)⁻¹ * g * y t) then (r ((y t)⁻¹ * g * y t)).trace else 0)

section
variable (D : Datum) (k : Fld) [NumberField k] {s : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)] (f : ∀ i, Isob (E i))
abbrev Grp : Type := (Gal k).comap D.gal
structure IsGlobal (φ : Grp D k →* Lift.L k f) : Prop where
  galois : ∀ z, ((φ z).right : GQ) = D.gal z
  cont : Continuous fun z => (φ z).left
  fin : ∀ p x, ∃ l, Lift.IsFin k f (D.prime p x) l ∧ ∀ g, ∃ z : Grp D k, z = D.loc p x g.1 g.2 ∧ l g = φ z
  inf : ∀ x, ∃ l, Lift.IsInf k f (D.e.comp (D.gal x : Qb →+* Qb)) l ∧ (∀ u, ∃ z : Grp D k, z = x⁻¹ * D.ι u * x ∧ l u = φ z) ∧
    ∀ z : Grp D k, z = x⁻¹ * D.j * x → Lift.IsReal k f (D.e.comp (D.gal x : Qb →+* Qb)) l (φ z)
def IsNorm (c : ℂ) (ν : Grp D k →* ℂ) : Prop := Continuous ν ∧ (∀ z, ‖ν z‖ = 1) ∧
  ∀ p x a (z : Grp D k), ∀ σ ∈ WW k (D.prime p x), z = D.loc p x σ a → ν z = nrm k (D.prime p x) c σ
variable {k f} in
def IsLift {m : ℕ} (r : Lift.L k f →* Lift.U m) (Y : Isob k) : Prop := AutomorphicTensorProduct.Unit Y ∧ ∃ F : Lift.Constituents k, (∀ (l : Lift.Parameters k f) F', F'.ListsConstituents r l ↔ F' = F) ∧
  (∀ v, finiteParameter (ptV k v) Y = F.fin v) ∧ realParameter Y = F.real ∧ complexParameter Y = F.complex
end
def multiplicity {G : Type} [Group G] {m : ℕ} (ρ : G →* Lift.U m) (ν : G → ℂ) : ℕ :=
  Module.finrank ℂ (⨅ g, LinearMap.ker ((ρ g).val - ν g • 1).mulVecLin : Submodule ℂ (Fin m → ℂ))

def GlobalParameters (D : Datum) : Prop := ∀ (k : Fld) [NumberField k], (∀ τ : ℝ, ∃! ν, IsNorm D k (-(τ * I)) ν) ∧
  ∀ (s : ℕ) (E : Fin s → Fld) [∀ i, NumberField (E i)] (f : ∀ i, Isob (E i)), (∀ i, k ≤ E i ∧ AutomorphicTensorProduct.Unit (f i)) → Nonempty (Lift.Parameters k f) ∧
  (∃ φ, IsGlobal D k f φ) ∧ (∀ φ φ', IsGlobal D k f φ → IsGlobal D k f φ' → ∃ a : Lift.L k f, a.right = 1 ∧ ∀ z, φ' z = a * φ z * a⁻¹) ∧
  ∀ (m : ℕ) (r : Lift.L k f →* Lift.U m), (Continuous fun a : Dual k E (fun i => AutomorphicTensorProduct.rank (f i)) × Gal k => r ⟨a.1, a.2⟩) → (∃! Y, IsLift r Y) ∧ ∀ Y, IsLift r Y →
    TemperedFin Y ∧ TemperedInf Y ∧
    (∀ φ, IsGlobal D k f φ → (∀ ρ : D.Z → LocalLanglandsTheory.Mat m, (∀ z : Grp D k, ρ z = (r (φ z)).val) → D.IsRep (inc k) ρ ∧ Compatible Y D ρ) ∧
      (Y.card = 1 ↔ Irred ((Submonoid.subtype _).comp (r.comp φ))) ∧ ∀ (τ : ℝ) ν, IsNorm D k (-(τ * I)) ν → (poles Y).count τ = multiplicity (r.comp φ) ν) ∧
    ∃ r' : Lift.L k f →* Lift.U m, (∀ a, (r' a).val = (r a⁻¹).valᵀ) ∧ (Continuous fun a : Dual k E (fun i => AutomorphicTensorProduct.rank (f i)) × Gal k => r' ⟨a.1, a.2⟩) ∧ IsLift r' (dualI Y)

end MainClauses.ArithmeticGeometry.Transfer

open MainClauses.ArithmeticGeometry.Transfer in
def MainClauses.ArithmeticGeometry.Transfers : Prop := AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ Embeddings ∧ BaseChange ∧ Induction ∧ InductivityOfLAndEpsilon ∧ Reciprocity ∧ CuspidalityCriterion ∧ Mackey ∧ Galois ∧ Cyclic ∧ Descent ∧ Existence ∧
  LocalLanglandsTheory.LanglandsGroup ∧ ∀ D : LocalLanglandsTheory.Datum, D.IsLanglands → TransferOnLanglandsGroup D ∧ GlobalParameters D
