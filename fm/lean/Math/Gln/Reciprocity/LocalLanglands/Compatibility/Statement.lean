import Gln.Reciprocity.LocalLanglands.Compatibility.Interface
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.Statements.Functoriality.MainTheorems

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob satI)

def boundedParameterCharacter (x : Pt) (φ : Par x) (σ : GQ) (c : SU2) : ℂ := (φ.map fun a => a.1.1.1 σ * (TotallyRealAndCMFunctoriality.symPowerMatrix a.1.2 c.val).trace).sum
def finiteParameter (x : Pt) (A : Isob x.k) : Par x := A.bind fun π => π.f.par x

section
variable {k : Fld} [NumberField k] (A : Isob k) {n : ℕ}
def finiteParameterCharacter (P : Ideal (𝓞 Qb)) (σ : GQ) (c : SU2) : ℂ :=
  if hP : P.IsMaximal then boundedParameterCharacter (ptP k inferInstance P hP) (finiteParameter (ptP k inferInstance P hP) A) σ c else 0
def realParameter (w : RP k) : Multiset (SymmetricPowerDeduction.RI × ℝ) := A.bind fun π => π.f.parR w
def complexParameter (w : CP k) : Multiset (ℤ × ℂ) := A.bind fun π => π.f.parC w
def characterOnComplexUnits (τ : k →+* ℂ) (u : ℂˣ) : ℂ := ((BaseChangeAndInduction.pE A τ).map fun a => chC a.1 a.2 u).sum
def characterOnNontrivialCoset (τ : k →+* ℂ) (u : ℂˣ) : ℂ := if h : (InfinitePlace.mk τ).IsReal then
  ((realParameter A ⟨_, h⟩).map fun a => a.1.elim (fun c => (-1) ^ c.1.toNat * (‖(u : ℂ)‖ : ℂ) ^ (2 * (a.2 + c.2 * I))) fun _ => 0).sum else 0
def TemperedFin : Prop := ∀ P hP, ∀ a ∈ finiteParameter (ptP k inferInstance P hP) A, a.2 = 0
def TemperedInf : Prop := (∀ w, ∀ a ∈ realParameter A w, a.2 = 0) ∧ ∀ w, ∀ a ∈ complexParameter A w, a.2.re = 0
def shifts : Multiset ℂ :=
  ∑ w, ((realParameter A w).bind fun a => a.1.elim (fun c => {(c.1.toNat : ℂ) + (a.2 + c.2 * I)})
    fun c => {((c.1 : ℕ) : ℂ) / 2 + (a.2 + c.2 * I), ((c.1 : ℕ) : ℂ) / 2 + 1 + (a.2 + c.2 * I)}) +
  ∑ w, (complexParameter A w).bind fun a => {(a.1.natAbs : ℂ) / 2 + a.2, (a.1.natAbs : ℂ) / 2 + 1 + a.2}
def inverseArchimedeanLFactor (s : ℂ) : ℂ := (∏ w, ParameterLFactorInv (l := locR) (realParameter A w) s) * ∏ w, ((complexParameter A w).map fun a => (Gammaℂ (s + a.2 + (a.1.natAbs : ℂ) / 2))⁻¹).prod
def epsInf : ℂ := (∏ w, ((realParameter A w).map fun a => realEpsilon a.1 0).prod) * ∏ w, ((complexParameter A w).map fun a => I ^ a.1.natAbs).prod
def localLFactorInv (v : AutomorphicTensorProduct.Pl k) (s : ℂ) : ℂ := ParameterLFactorInv (finiteParameter (ptV k v) A) s
def localEpsilonFactor (v : AutomorphicTensorProduct.Pl k) (s : ℂ) : ℂ := epsPsi (ptV k v) (psi (ptV k v)) (finiteParameter (ptV k v) A) s

variable (D : Datum) (ρ : D.Z → Mat n)
abbrev inc (k : Fld) : k →+* Qb := algebraMap k Qb
def IsAttachedParameter : Prop := AutomorphicTensorProduct.Unit A ∧ D.IsRep (inc k) ρ ∧ ∀ᶠ v in cofinite, D.Unr (inc k) ρ v (satI A v)
structure Compatible : Prop where
  temperedFin : TemperedFin A
  temperedInf : TemperedInf A
  fin : ∀ p x c, ∀ σ ∈ WW k (D.prime p x), (ρ (D.loc p x σ c)).trace = finiteParameterCharacter A (D.prime p x) σ c
  complex : ∀ x u, (ρ (x⁻¹ * D.ι u * x)).trace = characterOnComplexUnits A (D.emb (inc k) x) u
  real : ∀ x u, D.H (inc k) (x⁻¹ * D.j * x) → (ρ (x⁻¹ * (D.j * D.ι u) * x)).trace = characterOnNontrivialCoset A (D.emb (inc k) x) u
variable (k) in
def Irreducible : Prop := 0 < n ∧ ∀ V : Submodule ℂ (Fin n → ℂ), (∀ g, D.H (inc k) g → ∀ y ∈ V, ρ g *ᵥ y ∈ V) → V = ⊥ ∨ V = ⊤
end

def Compatibility (D : Datum) : Prop := ∀ (k : Fld) [NumberField k] (A : Isob k) (n : ℕ) (ρ : D.Z → Mat n), IsAttachedParameter A D ρ → Compatible A D ρ
def Correspondence (D : Datum) : Prop := ∀ (k : Fld) [NumberField k],
  (∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∃ ρ : D.Z → Mat (AutomorphicTensorProduct.rank A), D.IsRep (inc k) ρ ∧ Compatible A D ρ) ∧
  ∀ (n : ℕ) (ρ : D.Z → Mat n), D.IsRep (inc k) ρ → (∃! A : Isob k, AutomorphicTensorProduct.Unit A ∧ Compatible A D ρ) ∧ ∀ A : Isob k, AutomorphicTensorProduct.Unit A → Compatible A D ρ →
    (A.card = 1 ↔ Irreducible k D ρ) ∧
    ∀ (n' : ℕ) (ρ' : D.Z → Mat n'), D.IsRep (inc k) ρ' → Compatible A D ρ' → ∀ g, D.H (inc k) g → (ρ g).trace = (ρ' g).trace
def Locality : Prop := ∀ (k : Fld) [NumberField k] (n : ℕ) (hn : 0 < n) (π π' : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k), π.Unitary → π'.Unitary →
  (IsIsomorphicRep (π.loc v) (π'.loc v) ↔ finiteParameterCharacter {AutomorphicTensorProduct.cf π hn} (ptV k v).P = finiteParameterCharacter {AutomorphicTensorProduct.cf π' hn} (ptV k v).P)
def Ramanujan : Prop := ∀ (k : Fld) [NumberField k] (π : UC k), TotallyRealAndCMFunctoriality.Tempered π

section
variable (k : Fld) {s : ℕ} (E : Fin s → Fld) (n : Fin s → ℕ)
abbrev Emb (k K : Fld) : Type := Gal k ⧸ (Gal K).subgroupOf (Gal k)
abbrev Dual : Type := ∀ i, Emb k (E i) → unitaryGroup (Fin (n i)) ℂ
def permute : Gal k →* MulAut (Dual k E n) where
  toFun σ := ⟨⟨fun U i x => U i (σ⁻¹ • x), fun U i x => U i (σ • x), fun U => by funext i x; simp, fun U => by funext i x; simp⟩, fun _ _ => rfl⟩
  map_one' := by ext U i x; simp
  map_mul' _ _ := by ext U i x; simp [mul_smul]
abbrev LGroup : Type := Dual k E n ⋊[permute k E n] Gal k
end
def along (e : Qb →+* ℂ) (t : GQ) (K : Fld) : K →+* ℂ := (e.comp (t : Qb →+* Qb)).comp (inc K)
def Functoriality : Prop := ∀ (k : Fld) [NumberField k] (s : ℕ) (E : Fin s → Fld) [∀ i, NumberField (E i)] (f : ∀ i, Isob (E i)), (∀ i, k ≤ E i ∧ AutomorphicTensorProduct.Unit (f i)) →
  ∀ (m : ℕ) (r : LGroup k E (fun i => AutomorphicTensorProduct.rank (f i)) →* unitaryGroup (Fin m) ℂ), (Continuous fun a : Dual k E (fun i => AutomorphicTensorProduct.rank (f i)) × Gal k => r ⟨a.1, a.2⟩) →
  ∃ Y : Isob k, AutomorphicTensorProduct.Unit Y ∧ AutomorphicTensorProduct.rank Y = m ∧
    (∀ P : Ideal (𝓞 Qb), P.IsMaximal → ∃ l : WW k P × SU2 →* LGroup k E fun i => AutomorphicTensorProduct.rank (f i), ∀ g, ((l g).right : GQ) = g.1 ∧
      (∀ i (t : Gal k), (t : GQ)⁻¹ * g.1 * t ∈ Gal (E i) → ((l g).left i t).val.trace = finiteParameterCharacter (f i) ((t : GQ)⁻¹ • P) ((t : GQ)⁻¹ * g.1 * t) g.2) ∧
      (r (l g)).val.trace = finiteParameterCharacter Y P g.1 g.2) ∧
    ∀ e : Qb →+* ℂ, ∃ l : ℂˣ →* LGroup k E fun i => AutomorphicTensorProduct.rank (f i),
      (∀ u, (l u).right = 1 ∧ (∀ i (t : Gal k), ((l u).left i t).val.trace = characterOnComplexUnits (f i) (along e t (E i)) u) ∧ (r (l u)).val.trace = characterOnComplexUnits Y (along e 1 k) u) ∧
      ∀ c : Gal k, (∀ a, e ((c : GQ) a) = conj (e a)) → ∃ J, J.right = c ∧ J * J = l (-1) ∧ (∀ u u' : ℂˣ, (u' : ℂ) = conj (u : ℂ) → J * l u = l u' * J) ∧ ∀ u,
        (∀ i (t : Gal k), (t : GQ)⁻¹ * c * t ∈ Gal (E i) → ((J * l u).left i t).val.trace = characterOnNontrivialCoset (f i) (along e t (E i)) u) ∧ (r (J * l u)).val.trace = characterOnNontrivialCoset Y (along e 1 k) u
def BaseChange : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K], k ≤ K → ∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∃ B : Isob K, AutomorphicTensorProduct.Unit B ∧
  (∀ (P : Ideal (𝓞 Qb)) c, ∀ σ ∈ WW K P, finiteParameterCharacter B P σ c = finiteParameterCharacter A P σ c) ∧ ∀ (e : Qb →+* ℂ) u, characterOnComplexUnits B (along e 1 K) u = characterOnComplexUnits A (along e 1 k) u ∧
    (ComplexEmbedding.IsReal (along e 1 K) → characterOnNontrivialCoset B (along e 1 K) u = characterOnNontrivialCoset A (along e 1 k) u)
def Induction : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K], k ≤ K → ∀ B : Isob K, AutomorphicTensorProduct.Unit B → ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧
  (∀ (P : Ideal (𝓞 Qb)) c, ∀ σ ∈ WW k P, finiteParameterCharacter A P σ c = ∑ᶠ t : Emb k K, finiteParameterCharacter B ((t.out : GQ)⁻¹ • P) ((t.out : GQ)⁻¹ * σ * t.out) c) ∧ ∀ (e : Qb →+* ℂ) u,
    characterOnComplexUnits A (along e 1 k) u = ∑ᶠ t : Emb k K, characterOnComplexUnits B (along e t.out K) u ∧ characterOnNontrivialCoset A (along e 1 k) u = ∑ᶠ t : Emb k K, characterOnNontrivialCoset B (along e t.out K) u
def IsArtin {k : Fld} {n : ℕ} (r : Gal k →* Mat n) : Prop := (∀ g, (r g)ᴴ * r g = 1) ∧ ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal k, (g : GQ) ∈ Gal N → r g = 1
def Matches {k : Fld} [NumberField k] {n : ℕ} (r : Gal k →* Mat n) (A : Isob k) : Prop :=
  (∀ (P : Ideal (𝓞 Qb)) c (g : Gal k), P.IsMaximal → (g : GQ) ∈ WW k P → finiteParameterCharacter A P g c = (r g).trace) ∧ ∀ (e : Qb →+* ℂ) u, characterOnComplexUnits A (along e 1 k) u = n ∧
    ∀ c : Gal k, (∀ a, e ((c : GQ) a) = conj (e a)) → characterOnNontrivialCoset A (along e 1 k) u = (r c).trace
def ArtinType : Prop := ∀ (k : Fld) [NumberField k] (π : CF k), π.f.Unitary → (∀ τ, π.f.inf τ = Multiset.replicate π.rk 0) →
  ∃ r : Gal k →* Mat π.rk, IsArtin r ∧ Irred r ∧ Matches r {π}
def StrongArtin : Prop := ∀ (k : Fld) [NumberField k] (n : ℕ) (r : Gal k →* Mat n), IsArtin r → ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ Matches r A ∧ (Irred r → A.card = 1)
def RootNumber : Prop := ∀ (k : Fld) [NumberField k] (A : Isob k), AutomorphicTensorProduct.Unit A → (∀ᶠ v in cofinite, localEpsilonFactor A v = 1) ∧
  (∀ s, ((shifts A).map fun x => (Gammaℝ (s + x))⁻¹).prod = inverseArchimedeanLFactor A s) ∧
  ∀ μ T C η Λ, Completes (localLFactorInv A) μ T C η Λ → μ = shifts A ∧ ∀ s, η * (C : ℂ) ^ (1 / 2 - s) = epsInf A * ∏ᶠ v, localEpsilonFactor A v s
def GrandRiemann : Prop := ∀ (k : Fld) [NumberField k] (A : Isob k), AutomorphicTensorProduct.Unit A → ∃ T C η Λ, Completes (localLFactorInv A) (shifts A) T C η Λ ∧ ∀ s, Λ s = 0 → s.re = 1 / 2

structure Consequences : Prop where
  ramanujan : Ramanujan
  locality : Locality
  functoriality : Functoriality
  baseChange : BaseChange
  induction : Induction
  strongArtin : StrongArtin
  artinType : ArtinType
  rootNumber : RootNumber
  grandRiemann : GrandRiemann

def LocalGlobal : Prop := IsRecs rec' ∧ ∀ D : Datum, D.IsLanglands → Compatibility D ∧ Correspondence D ∧ Consequences

end LocalLanglandsTheory
