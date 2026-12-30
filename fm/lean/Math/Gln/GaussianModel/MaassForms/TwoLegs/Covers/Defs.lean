import Gln.GaussianModel.Foundations.Integers.Defs
import Gln.GaussianModel.Foundations.Integers.PrimeIntervals
import Gln.GaussianModel.Foundations.Ideles.Defs
import Gln.GaussianModel.Foundations.Nullstellensatz.Ultraproducts

noncomputable section
namespace Maass.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology NumberField
open GaussianFoundations.Ideles (Place pnorm primeClass Idele)
open GaussianFoundations.Nullstellensatz (SitedUltraproduct)

variable (F : Type) [Field F] [NumberField F] {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {ι : Type}

abbrev Cl := Ideles.Class F

def fine : Filter (Cl F) := comap Ideles.pos atTop

def Splits (p : ℕ) : Prop := ∃ 𝔭 𝔮 : Place F, 𝔭 ≠ 𝔮 ∧ pnorm 𝔭 = p ∧ pnorm 𝔮 = p

def unitsAt (p : ℕ) : Set (Cl F) := (↑) '' {x : Idele F | x ∈ Ideles.level F 1 ∧ ∀ v : Place F, (p : 𝓞 F) ∉ v.asIdeal → Ideles.fin v x = 1}

variable {F}

structure Factors (D : PrimeDivisors L Nat.Primes) (div : Place F → L.Div) : Prop where
  nonneg (𝔭) : 0 ≤ div 𝔭
  divisorDegree_div (𝔭) : ddeg (div 𝔭) = (Module.finrank ℚ F : ℝ)⁻¹
  div_inf {𝔭 𝔮} : 𝔭 ≠ 𝔮 → div 𝔭 ⊓ div 𝔮 = 0
  sum : ∀ᶠ p : Nat.Primes in cofinite, ddeg |D.div p - ∑ᶠ (𝔭 : Place F) (_ : (p.1 : 𝓞 F) ∈ 𝔭.asIdeal), Real.logb p (pnorm 𝔭) • div 𝔭| = 0

structure IsBox (div : Place F → L.Div) (V : Cl F → ℝ → L.Sub Unit) : Prop where
  on : ∃ R : Set Site, R.Countable ∧ ∀ c, ∀ s > 0, On R (V c s)
  level : ∃ M ≠ 0, ∀ u ∈ Ideles.U F M, ∀ c, ∀ s > 0, V (c * u) s = V c s
  near : ∀ ε > 0, ∃ O ∈ 𝓝 (1 : Cl F), ∀ᶠ c in fine F, ∀ u ∈ O, ∀ s > 0, dist (V (c * u) s) (V c s) ≤ ε
  cheap : ∀ ε > 0, ∃ C, ∀ᶠ c in fine F, ∀ s > 0, ∃ X, Bdl X ∧ dist X (V c s) ≤ ε ∧ ht X ≤ C * (s * Real.exp (Ideles.pos c))
  congruent : ∀ ε > 0, ∃ h > 0, ∃ S ∈ (cofinite : Filter (Place F)), ∀ᶠ c in fine F, ∀ s > 0, ∀ 𝔭 ∈ S, ∀ j : ℕ,
    distAt ((h * (s * Real.exp (Ideles.pos c)) * Real.log (pnorm 𝔭)) • div 𝔭) (V (c * primeClass 𝔭 ^ j) s) (V c s) ≤ ε

variable (Θ) in
def covers : Filter (Σ Z, Cover Θ Z) := ⨅ M : Σ Z, Cover Θ Z, 𝓟 {N | M.2.field ≤ N.2.field}

variable [Sheaves L] [Places L]

variable (F) in
structure Flows (N : Cover Θ Z) (Z₁ : Subgroup Z) (V : ι → ℝ → L.Sub Unit) : Prop where
  mem (i) : ∀ s > 0, N.field (V i s)
  closed : IsClosed (Z₁ : Set Z)
  index : Z₁.index ∣ 2
  act : ∀ z ∈ Z₁, ∀ i, ∀ s > 0, N.act z (V i s) = V i (Z.exp z * s)
  frob : ∀ᶠ x in Integers.likely Θ.primes, ∀ z ∈ N.act.periods x.2, Z.pos z = Real.log x.1 → (z ∈ Z₁ ↔ Splits F x.1 ∨ Z₁ = ⊤)

variable (F) in
structure Artin (N : Cover Θ Z) (ℓ : ℕ) where
  rel : Subgroup (Z × Cl F)
  group : Subgroup Z
  closed : IsClosed (rel : Set (Z × Cl F))
  pos_eq {z c} : (z, c) ∈ rel → Z.pos z = Ideles.pos c
  surjective (c) : ∃ z, (z, c) ∈ rel
  mem_group {z} : z ∈ group ↔ ∃ c, (z, c) ∈ rel
  index : group.index = 2
  ker {c} : (1, c) ∈ rel ↔ c ∈ unitsAt F ℓ
  frob {M : ℕ} : M ≠ 0 → ∀ᶠ 𝔭 : Place F in cofinite, ∃ (p : Nat.Primes) (f : ℕ) (v : L.Place), pnorm 𝔭 = p.1 ^ f ∧
    (¬∀ t, ∃ u ∈ N.act.periods v, Z.pos u = t) ∧
    ∃ z ∈ N.act.periods v, Z.pos z = Real.log p ∧ (z ∈ group ↔ f = 1) ∧ ∃ u ∈ Ideles.U F M, (z ^ f, primeClass 𝔭 * u) ∈ rel

def TwoLegs (N : Cover Θ Z) (H : Subgroup (Z × Cl F)) (𝒱 : Ultrafilter ℕ) (π : ℕ → Cl F) (V : ι → Cl F → L.Sub Unit) : Prop :=
  ∀ (I : Finset ι) (R : Set Site), R.Countable → ∀ ε > 0, ∃ (S : ι → L.Sub Unit) (K : L.Sub Unit), (∀ i, N.field (S i)) ∧ N.field K ∧ K ≠ ⊤ ∧ On Rᶜ K ∧
    ∀ c, ∀ᶠ m in 𝒱, ∀ z, (z, c * π m) ∈ H → ∀ i ∈ I, dist (S i ⊔ N.act z K) (V i (c * π m) ⊔ N.act z K) ≤ ε * (1 - rk K)

class Squares : Prop where
  out {F : Type} [Field F] [NumberField F] {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {Θ : Integers.Theta L} {div : Place F → L.Div}
    {ι : Type} [Countable ι] {V : ι → Cl F → ℝ → L.Sub Unit} {𝒱 : Ultrafilter ℕ} {π : ℕ → Cl F} {ℓ : ℕ} :
    Module.finrank ℚ F = 2 → IsTotallyComplex F → Factors Θ.primes div → (𝒱 : Filter ℕ) ≤ atTop → Tendsto π atTop (fine F) → (∀ i, IsBox div (V i)) →
    (∀ᶠ N in covers Θ, ∃ Z₁, Flows F N.2 Z₁ fun p : ι × Cl F => V p.1 p.2) → ℓ.Prime →
    (∀ u ∈ unitsAt F ℓ, ∀ i c, ∀ s > 0, V i (c * u) s = V i c s) →
    (∀ u, Ideles.pos u = 0 → (∀ i c, Tendsto (fun m => dist (V i (c * u * π m) 1) (V i (c * π m) 1)) 𝒱 (𝓝 0)) → u ∈ unitsAt F ℓ) →
      ∀ᶠ N in covers Θ, ∃ A : Artin F N.2 ℓ, Flows F N.2 A.group (fun p : ι × Cl F => V p.1 p.2) ∧ TwoLegs N.2 A.rel 𝒱 π fun i c => V i c 1

inductive IsFormula {Ω : Lin} : ((ι → Ω.Sub Unit) → Ω.Sub Unit) → Prop
  | const (Y) : IsFormula fun _ => Y
  | var (i) : IsFormula fun A => A i
  | inf {Φ Ψ} : IsFormula Φ → IsFormula Ψ → IsFormula fun A => Φ A ⊓ Ψ A
  | sup {Φ Ψ} : IsFormula Φ → IsFormula Ψ → IsFormula fun A => Φ A ⊔ Ψ A

class Frozen : Prop where
  out {F : Type} [Field F] [NumberField F] {L Ω k : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow}
    {N : Cover Θ Z} {ℓ : ℕ} (A : Artin F N ℓ) {ι : Type} {V : ι → Cl F → L.Sub Unit} {𝒱 : Ultrafilter ℕ} {π : ℕ → Cl F} [Tensor Ω] [Complete Ω]
    (Λ : SitedUltraproduct 𝒱 (fun _ => L) Ω) [Λ.Termwise] [Tensor k] [Complete k] (hat : Point Ω k) (emb : SitedFieldEmbedding L k) {R : Set Site} :
    (∀ (α : Type) [Finite α] (X : L.Sub α), hat (Λ.lim fun _ => X) = emb X) → (𝒱 : Filter ℕ) ≤ atTop → Tendsto π atTop (fine F) →
    R.Countable → (∀ i c, On R (V i c) ∧ N.field (V i c)) → TwoLegs N A.rel 𝒱 π V →
      (∀ i, ∃ X, N.field X ∧ ∀ z c, (z, c) ∈ A.rel → hat (Λ.lim fun m => N.act z (V i (c⁻¹ * π m))) = emb (N.act z X)) ∨
      ∃ t ∉ unitsAt F ℓ, (Ideles.pos t = 0 ∨ ∃ p : ℕ, p.Prime ∧ Ideles.pos t = Real.log p) ∧ ∀ Φ, IsFormula Φ → Tendsto (fun c =>
        rk (Φ fun i => hat (Λ.lim fun m => V i (c * t * π m))) - rk (Φ fun i => hat (Λ.lim fun m => V i (c * π m)))) (fine F) (𝓝 0)

end Maass.Legs
