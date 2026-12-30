import Gln.Reciprocity.LocalLanglands.Compatibility.Statement

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Lift
open LocalLanglandsTheory AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)

abbrev U (m : ℕ) : Type := unitaryGroup (Fin m) ℂ

section
variable {m : ℕ} (x : Pt) (ρ : WW x.k x.P × SU2 →* U m) (χ : ℂˣ →* U m) (J : U m)
def invariants : Submodule ℂ (Fin m → ℂ) := ⨅ σ : WW x.k x.P, ⨅ _ : (σ : GQ) ∈ LocalInertiaGroup x.k x.P, LinearMap.ker ((ρ (σ, 1)).val - 1).mulVecLin
def IsArtinFactor (b : Multiset (ℂ × ℕ)) : Prop := (∀ y ∈ b, ‖y.1‖ = 1) ∧
  ∀ g, trOn (ρ g).val (invariants x ρ) = (b.map fun y => y.1 ^ (-deg x.k x.P g.1) * (TotallyRealAndCMFunctoriality.symPowerMatrix y.2 g.2.val).trace).sum
def IsSum (φ : Par x) : Prop := (∀ a ∈ φ, a.2 = 0) ∧ ∀ g, (ρ g).val.trace = boundedParameterCharacter x φ g.1 g.2
def IsComplexWeilSum (φ : Multiset (ℤ × ℂ)) : Prop := (∀ a ∈ φ, a.2.re = 0) ∧ ∀ u, (χ u).val.trace = (φ.map fun a => chC a.1 a.2 u).sum
def IsRealWeilSum (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Prop := IsComplexWeilSum χ (restrictRealParameterToComplex φ) ∧
  ∀ u, (J * χ u).val.trace = (φ.map fun a => a.1.elim (fun c => (-1) ^ c.1.toNat * (‖(u : ℂ)‖ : ℂ) ^ (2 * (a.2 + c.2 * I))) fun _ => 0).sum
end

variable (k : Fld) [NumberField k] {s : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)] (f : ∀ i, Isob (E i))
abbrev L : Type := LGroup k E fun i => AutomorphicTensorProduct.rank (f i)
def IsFin (P : Ideal (𝓞 Qb)) (l : WW k P × SU2 →* L k f) : Prop := ∀ g, ((l g).right : GQ) = g.1 ∧
  ∀ i (t : Gal k), (t : GQ)⁻¹ * g.1 * t ∈ Gal (E i) → ((l g).left i t).val.trace = finiteParameterCharacter (f i) ((t : GQ)⁻¹ • P) ((t : GQ)⁻¹ * g.1 * t) g.2
def IsInf (e : Qb →+* ℂ) (l : ℂˣ →* L k f) : Prop := ∀ u, (l u).right = 1 ∧ ∀ i (t : Gal k), ((l u).left i t).val.trace = characterOnComplexUnits (f i) (along e t (E i)) u
def IsReal (e : Qb →+* ℂ) (l : ℂˣ →* L k f) (J : L k f) : Prop := IsInf k f e l ∧ (∀ a, e ((J.right : GQ) a) = conj (e a)) ∧ J * J = l (-1) ∧
  (∀ u u' : ℂˣ, (u' : ℂ) = conj (u : ℂ) → J * l u = l u' * J) ∧
  ∀ u i (t : Gal k), (t : GQ)⁻¹ * J.right * t ∈ Gal (E i) → ((J * l u).left i t).val.trace = characterOnNontrivialCoset (f i) (along e t (E i)) u

structure LocalParameters : Prop where
  fin : ∀ P : Ideal (𝓞 Qb), P.IsMaximal → (∃ l, IsFin k f P l) ∧ ∀ l, IsFin k f P l → ContinuousOn (fun g => (l g).left) {g | (g.1 : GQ) ∈ LocalInertiaGroup k P} ∧
    ∀ l', IsFin k f P l' → ∃ a : L k f, a.right = 1 ∧ ∀ g, l' g = a * l g * a⁻¹
  inf : ∀ e, (∃ l, IsInf k f e l) ∧ ∀ l, IsInf k f e l → (Continuous fun u => (l u).left) ∧
    (ComplexEmbedding.IsReal (along e 1 k) → ∃ J, IsReal k f e l J) ∧ ∀ l', IsInf k f e l' → ∃ a : L k f, a.right = 1 ∧ ∀ u, l' u = a * l u * a⁻¹
  real : ∀ e l J l' J', IsReal k f e l J → IsReal k f e l' J' → ∃ a : L k f, a.right = 1 ∧ J' = a * J * a⁻¹ ∧ ∀ u, l' u = a * l u * a⁻¹

structure Parameters : Type where
  fin : ∀ v : AutomorphicTensorProduct.Pl k, WW k (ptV k v).P × SU2 →* L k f
  isFin : ∀ v, IsFin k f _ (fin v)
  e : InfinitePlace k → Qb →+* ℂ
  lies : ∀ w, along (e w) 1 k = w.embedding
  inf : InfinitePlace k → ℂˣ →* L k f
  isInf : ∀ w, IsInf k f (e w) (inf w)
  J : RP k → L k f
  isReal : ∀ w : RP k, IsReal k f (e w.1) (inf w.1) (J w)

structure Constituents : Type where
  artin : AutomorphicTensorProduct.Pl k → Multiset (ℂ × ℕ)
  fin : ∀ v : AutomorphicTensorProduct.Pl k, Par (ptV k v)
  real : RP k → Multiset (SymmetricPowerDeduction.RI × ℝ)
  complex : CP k → Multiset (ℤ × ℂ)

namespace Constituents
variable {k f} (F : Constituents k)
def ListsConstituents {m : ℕ} (r : L k f →* U m) (l : Parameters k f) : Prop :=
  (∀ v, IsArtinFactor (ptV k v) (r.comp (l.fin v)) (F.artin v) ∧ IsSum (ptV k v) (r.comp (l.fin v)) (F.fin v)) ∧
  (∀ w, IsRealWeilSum (r.comp (l.inf w.1)) (r (l.J w)) (F.real w)) ∧ ∀ w, IsComplexWeilSum (r.comp (l.inf w.1)) (F.complex w)
def archimedeanLFactorInv (z : ℂ) : ℂ := (∏ w, ParameterLFactorInv (l := locR) (F.real w) z) * ∏ w, ((F.complex w).map fun a => (Gammaℂ (z + a.2 + (a.1.natAbs : ℂ) / 2))⁻¹).prod
def epsInf : ℂ := (∏ w, ((F.real w).map fun a => realEpsilon a.1 0).prod) * ∏ w, ((F.complex w).map fun a => I ^ a.1.natAbs).prod
def deligneLanglandsEpsilonFactor (v : AutomorphicTensorProduct.Pl k) : ℂ → ℂ := epsPsi (ptV k v) (psi (ptV k v)) (F.fin v)
end Constituents

end MainClauses.ArithmeticGeometry.Lift
