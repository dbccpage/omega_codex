import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement

open NumberField Filter Matrix Complex RamanujanSelberg
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace LocalLanglandsTheory

abbrev Qb : Type := AlgebraicClosure ℚ
abbrev GQ : Type := Qb ≃ₐ[ℚ] Qb
abbrev SU2 : Type := Matrix.specialUnitaryGroup (Fin 2) ℂ
abbrev Mat (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ

def Deg (P : Ideal (𝓞 Qb)) (q : ℕ) (σ : GQ) (n : ℤ) : Prop :=
  ∃ a b : ℕ, n = (a : ℤ) - b ∧ ∀ x : 𝓞 Qb, (σ • x) ^ q ^ b - x ^ q ^ a ∈ P

structure Datum : Type 1 where
  Z : Type
  [grp : Group Z]
  [top : TopologicalSpace Z]
  [tg : IsTopologicalGroup Z]
  gal : Z →* GQ
  onto : Function.Surjective gal
  isOpen : ∀ a, IsOpen {z | gal z a = a}
  P : Nat.Primes → Ideal (𝓞 Qb)
  max : ∀ p, (P p).IsMaximal ∧ ((p : ℕ) : 𝓞 Qb) ∈ P p
  w : Nat.Primes → GQ → Z
  w_mul : ∀ p σ τ m n, Deg (P p) p σ m → Deg (P p) p τ n → w p (σ * τ) = w p σ * w p τ
  w_gal : ∀ p σ n, Deg (P p) p σ n → gal (w p σ) = σ
  w_cont : ∀ p, ∀ U ∈ 𝓝 (1 : Z), ∃ A : Finset Qb, ∀ σ, Deg (P p) p σ 0 → (∀ a ∈ A, σ a = a) → w p σ ∈ U
  s : Nat.Primes → SU2 →* Z
  s_cont : ∀ p, Continuous (s p)
  s_gal : ∀ p c, gal (s p c) = 1
  comm : ∀ p σ n c, Deg (P p) p σ n → w p σ * s p c = s p c * w p σ
  e : Qb →+* ℂ
  ι : ℂˣ →* Z
  ι_cont : Continuous ι
  ι_gal : ∀ u, gal (ι u) = 1
  j : Z
  j_sq : j * j = ι (-1)
  j_conj : ∀ u u' : ℂˣ, (u' : ℂ) = conj (u : ℂ) → j * ι u = ι u' * j
  j_gal : ∀ a, e (gal j a) = conj (e a)
attribute [instance] Datum.grp Datum.top Datum.tg

def Completes {K : Type} [Field K] [NumberField K] (L : Pl K → ℂ → ℂ) (μ : Multiset ℂ) (T : Multiset ℝ) (C : ℝ) (η : ℂ) (Λ : ℂ → ℂ) : Prop :=
  (∀ x ∈ μ, 0 ≤ x.re) ∧ 0 < C ∧ ‖η‖ = 1 ∧ Differentiable ℂ Λ ∧ (∀ s, Λ s = η * conj (Λ (1 - conj s))) ∧ ∀ s : ℂ, 1 < s.re →
    HasProd (fun v => (L v s)⁻¹)
      (Λ s * (μ.map fun x => (Gammaℝ (s + x))⁻¹).prod / ((C : ℂ) ^ (s / 2) * (T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod))
def euler (q : ℝ) (b : Multiset (ℂ × ℕ)) (s : ℂ) : ℂ := (b.map fun y => 1 - y.1 * (q : ℂ) ^ (-(s + (y.2 : ℂ) / 2))).prod

namespace Datum
variable (D : Datum) {K : Type} [Field K] [NumberField K] (ε : K →+* Qb) {n : ℕ}
def H (z : D.Z) : Prop := ∀ a, D.gal z (ε a) = ε a
def prime (p : Nat.Primes) (x : D.Z) : Ideal (𝓞 Qb) := (D.P p).comap (MulSemiringAction.toRingHom GQ (𝓞 Qb) (D.gal x))
def loc (p : Nat.Primes) (x : D.Z) (σ : GQ) (c : SU2) : D.Z := x⁻¹ * (D.w p (D.gal x * σ * (D.gal x)⁻¹) * D.s p c) * x
def Weil (v : Pl K) (p : Nat.Primes) (x : D.Z) (σ : GQ) (m : ℤ) : Prop :=
  (∀ a : 𝓞 K, a ∈ v.asIdeal ↔ RingOfIntegers.mapRingHom ε a ∈ D.prime p x) ∧ (∀ a, σ (ε a) = ε a) ∧ Deg (D.prime p x) (Ideal.absNorm v.asIdeal) σ m
def emb (x : D.Z) : K →+* ℂ := (D.e.comp (D.gal x : Qb →+* Qb)).comp ε
variable (ρ : D.Z → Mat n)
structure IsRep : Prop where
  one : ρ 1 = 1
  mul : ∀ g h, D.H ε g → D.H ε h → ρ (g * h) = ρ g * ρ h
  unitary : ∀ g, D.H ε g → (ρ g)ᴴ * ρ g = 1
  cont : ContinuousOn ρ {g | D.H ε g}
def Unr (v : Pl K) (a : Multiset ℂ) : Prop := ∀ p x σ (m : ℕ) c, D.Weil ε v p x σ (-m) → (ρ (D.loc p x σ c)).trace = (a.map (· ^ m)).sum
def Attached (Y : RealIsobaricSum K) : Prop := Y.Unitary ∧ D.IsRep ε ρ ∧ ∀ᶠ v in cofinite, ∃ a, Y.HasIsobaricSatakeParameters v a ∧ D.Unr ε ρ v a
def Factor (v : Pl K) (b : Multiset (ℂ × ℕ)) : Prop := (∀ y ∈ b, ‖y.1‖ = 1) ∧ ∀ p x (E : Mat n), Eᴴ = E → E * E = E →
  (∀ X : Mat n, E * X = X ↔ ∀ τ, D.Weil ε v p x τ 0 → ρ (D.loc p x τ 1) * X = X) →
  ∀ σ (m : ℕ) (c : SU2) (t : ℂ), D.Weil ε v p x σ (-(m + 1 : ℕ)) → c.val = !![t, 0; 0, conj t] →
    (ρ (D.loc p x σ c) * E).trace = (b.map fun y => y.1 ^ (m + 1) * ∑ i ∈ Finset.range (y.2 + 1), t ^ i * conj t ^ (y.2 - i)).sum
def Signs (μ : Multiset ℂ) : Prop := ∀ (r : ℕ) (x : Fin r → D.Z), (∀ i, D.H ε ((x i)⁻¹ * D.j * x i)) →
  (∀ y, D.H ε (y⁻¹ * D.j * y) → ∃! i, D.H ε ((x i)⁻¹ * y)) → ∀ (u : ℂˣ) (t : ℝ), ‖(u : ℂ)‖ = Real.exp t →
    ∑ i, (ρ ((x i)⁻¹ * (D.j * D.ι u) * x i)).trace = (μ.map fun y => exp ((Real.pi * y.re + 2 * t * y.im : ℝ) * I)).sum

structure Laws : Prop where
  par : ∀ Y : RealIsobaricSum K, Y.Unitary → (∀ᶠ v in cofinite, ∃ a, Y.HasIsobaricSatakeParameters v a) → ∃ ρ : D.Z → Mat Y.rank, D.Attached ε ρ Y
  aut : ∀ n (ρ : D.Z → Mat n), D.IsRep ε ρ → ∃ Y, D.Attached ε ρ Y
  unique : ∀ n n' (ρ : D.Z → Mat n) (ρ' : D.Z → Mat n'), D.IsRep ε ρ → D.IsRep ε ρ' → (∀ᶠ v in cofinite, ∃ a, D.Unr ε ρ v a ∧ D.Unr ε ρ' v a) →
    ∀ g, D.H ε g → (ρ g).trace = (ρ' g).trace
  good : ∀ n (ρ : D.Z → Mat n) Y, D.Attached ε ρ Y → ∀ v a, Y.HasIsobaricSatakeParameters v a → D.Unr ε ρ v a
  inf : ∀ n (ρ : D.Z → Mat n) Y (l : (K →+* ℂ) → Multiset ℂ), D.Attached ε ρ Y → (∀ τ, Y.HasIsobaricInfinitesimalCharacter τ (l τ)) → ∀ x (u : ℂˣ) ζ, (u : ℂ) = exp ζ →
    (ρ (x⁻¹ * D.ι u * x)).trace = ((l (D.emb ε x)).map fun z => exp (z * ζ - conj z * conj ζ)).sum
  equation : ∀ n (ρ : D.Z → Mat n), D.IsRep ε ρ → ∃ (b : Pl K → Multiset (ℂ × ℕ)) (μ : Multiset ℂ) (T : Multiset ℝ) (C : ℝ) (η : ℂ) (Λ : ℂ → ℂ),
    (∀ v, D.Factor ε ρ v (b v)) ∧ D.Signs ε ρ μ ∧ Completes (fun v => euler (q v) (b v)) μ T C η Λ ∧ ∀ s, Λ s = 0 → s.re = 1 / 2
  artin : ∀ n (ρ : D.Z → Mat n) Y, D.Attached ε ρ Y → Y.r = 1 → (∀ τ, Y.HasIsobaricInfinitesimalCharacter τ (Multiset.replicate n 0)) →
    ∃ A : Finset Qb, ∀ g, D.H ε g → (∀ a ∈ A, D.gal g a = a) → ρ g = 1
  sep : ∃ (f : Form K) (z : (K →+* ℂ) → ℂ), f.n = 1 ∧ (∀ᶠ v in cofinite, ∃ a, Sat v f.φ a) ∧ Function.Injective z ∧ ∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ {z τ}

def IsLanglands : Prop := ∀ (K : Type) [Field K] [NumberField K] (ε : K →+* Qb), D.Laws ε
end Datum

def LanglandsGroup : Prop := ∃ D : Datum, D.IsLanglands

end LocalLanglandsTheory
