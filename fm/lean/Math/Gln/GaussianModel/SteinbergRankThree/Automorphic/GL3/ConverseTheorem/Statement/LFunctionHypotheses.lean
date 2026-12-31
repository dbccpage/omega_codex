import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.CuspForms
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.RegularForms

noncomputable section
namespace AutomorphicGLn.Statement
open NumberField Complex ComplexConjugate Filter Topology

namespace Forms
variable {k : Type} [Field k] [NumberField k] (F : Forms k)

def IsNormalised (σ : F.Form) : Prop := ((F.arch σ).map Prod.snd).sum = 0

def small (K : ℕ) (Y : ℝ) : Set F.Form := {σ | F.IsNormalised σ ∧ F.rank σ ≤ K ∧ F.conductor σ ≤ Y}

structure IsRankinSelberg (σ τ : F.Form) (θ : ℝ) (β : Place k → Multiset ℂ) (L : ℂ → ℂ) : Prop where
  card (v) : (β v).card = F.rank σ * F.rank τ
  unramified (v : Place k) : ¬v.asIdeal ∣ F.cond τ → β v = tensor (F.α σ v) ((F.α τ v).map conj)
  bound (v) : ∀ z ∈ β v, ‖z‖ ≤ (ResidueFieldSize v : ℝ) ^ θ
  summable (s : ℂ) : 1 < s.re → Summable fun n => powerSums β n / ((n.2 : ℕ) * (size n : ℂ) ^ s)
  eq (s : ℂ) : 1 < s.re → L s = euler (powerSums β) s
  analytic (s : ℂ) : σ ≠ τ ∨ s ≠ 1 → AnalyticAt ℂ L s
  pole : σ = τ → meromorphicOrderAt L 1 = (-1 : ℤ)
  equation : ∃ μ f Λ, IsCompleted β μ f Λ ∧ μ.card = 2 * (F.rank σ * F.rank τ) ∧ ∀ m ∈ μ, -θ ≤ m.re

open Classical in
structure ImaginaryQuadraticCuspFormHypotheses where
  rank_pos (σ) : 0 < F.rank σ
  card_α (σ v) : (F.α σ v).card = F.rank σ
  card_arch (σ) : (F.arch σ).card = F.rank σ
  cond_ne (σ) : F.cond σ ≠ ⊥
  ramified (σ) (v : Place k) : 0 ∈ F.α σ v ↔ v.asIdeal ∣ F.cond σ
  unitary (σ) : ((F.arch σ).map Prod.snd).sum.re = 0
  dual (σ) : ∃ σ', F.cond σ' = F.cond σ ∧ (∀ v, F.α σ' v = (F.α σ v).map conj) ∧
    F.arch σ' = (F.arch σ).map fun x => (-x.1, conj x.2)
  twist (σ) (t : ℝ) : ∃ σ', F.cond σ' = F.cond σ ∧ (∀ v, F.α σ' v = (F.α σ v).map (· * (ResidueFieldSize v : ℂ) ^ (-(t * I)))) ∧
    F.arch σ' = (F.arch σ).map fun x => (x.1, x.2 + 2 * t * I)
  θ : F.Form → ℝ
  bound (σ v) : ∀ z ∈ F.α σ v, ‖z‖ ≤ (ResidueFieldSize v : ℝ) ^ θ σ
  θ_le (σ) : θ σ ≤ 1 / 2 - 1 / (F.rank σ ^ 2 + 1)
  tempered (σ) : F.IsRegular σ → θ σ = 0
  regular (σ) : F.IsRegular σ → ∃ T : Twist k (F.rank σ),
    T.α = F.α σ ∧ T.f = Ideal.absNorm (F.cond σ) ∧ F.arch σ = T.m.map fun a => (2 * a, 0)
  L (σ τ : F.Form) : ℂ → ℂ
  rankinSelberg (σ τ) : F.IsNormalised σ → F.IsNormalised τ → ∃ β, F.IsRankinSelberg σ τ (θ σ + θ τ) β (L σ τ)
  convexity (m r : ℕ) : ∃ c : ℝ, ∀ σ τ, F.IsNormalised σ → F.IsNormalised τ → F.rank σ = m → F.rank τ = r →
    ∀ s : ℂ, 0 ≤ s.re → ‖(if σ = τ then (s - 1) / (s + 1) else 1) * L σ τ s‖ ≤
      c * F.conductor σ ^ r * F.conductor τ ^ m * (1 + ‖s‖) ^ (2 * m * r)
  count (K) : ∃ c : ℝ, ∀ᶠ Y in atTop, (F.small K Y).Finite ∧ (F.small K Y).ncard ≤ Y ^ c
  zeroFree (K) : ∃ c : ℝ, ∀ᶠ Y in atTop, ∀ σ ∈ F.small K Y, ∀ τ ∈ F.small K Y, ∀ s : ℂ,
    1 - Y ^ (-c) ≤ s.re → |s.im| ≤ Y → σ ≠ τ ∨ s ≠ 1 → L σ τ s ≠ 0

end Forms

structure RationalCuspForms where
  Form : Type
  rank : Form → ℕ
  α : Form → ℕ → Multiset ℂ
  cond : Form → ℕ
  μ : Form → Multiset ℂ
  Λ : Form → ℂ → ℂ

def quadChar (k : Type) [Field k] [NumberField k] (p : ℕ) : ℂ := Nat.card {v : Place k // ResidueFieldSize v = p} - 1

namespace RationalCuspForms
variable (Q : RationalCuspForms)

def params (l : Multiset Q.Form) (p : ℕ) : Multiset ℂ := l.bind (Q.α · p)

open Classical in
structure RationalCuspFormHypotheses : Prop where
  rank_pos (π) : 0 < Q.rank π
  card_α (π) (p : ℕ) : p.Prime → (Q.α π p).card = Q.rank π
  card_μ (π) : (Q.μ π).card = Q.rank π
  cond_pos (π) : 0 < Q.cond π
  ramified (π) (p : ℕ) : p.Prime → (0 ∈ Q.α π p ↔ p ∣ Q.cond π)
  dual (π) : ∃ π', Q.cond π' = Q.cond π ∧ Q.μ π' = (Q.μ π).map conj ∧ ∀ p : ℕ, p.Prime → Q.α π' p = (Q.α π p).map conj
  bound (π) : (∀ p : ℕ, p.Prime → ∀ z ∈ Q.α π p, ‖z‖ < √p) ∧ ∀ m ∈ Q.μ π, -1 / 2 ≤ m.re
  completed (π) (s : ℂ) : 2 < s.re → Q.Λ π s =
    (Q.cond π : ℂ) ^ (s / 2) * ((Q.μ π).map fun m => Gammaℝ (s + m)).prod * ∏' p : Nat.Primes, Cover.Statement.factor (Q.α π) p s
  meromorphic (π) : Meromorphic (Q.Λ π)
  poles (π s) : meromorphicOrderAt (Q.Λ π) s < 0 → s.re = 0 ∨ s.re = 1
  equation (π) : ∃ ε : ℂ, Q.Λ π =ᶠ[codiscrete ℂ] fun s => ε * conj (Q.Λ π (1 - conj s))
  rankinSelberg (π π') : ∃ (S : Finset ℕ) (R : ℝ → ℂ) (c : ℂ), c ≠ 0 ∧
    (∀ s : ℝ, 1 < s → HasSum (fun n : {p : ℕ // p.Prime ∧ p ∉ S} × ℕ+ =>
      ((tensor (Q.α π n.1) ((Q.α π' n.1).map conj)).map (· ^ (n.2 : ℕ))).sum / ((n.2 : ℕ) * (n.1 : ℝ) ^ ((n.2 : ℕ) * s) : ℝ)) (R s)) ∧
    Tendsto (fun s : ℝ => (if π = π' then (s - 1 : ℂ) else 1) * exp (R s)) (𝓝[>] 1) (𝓝 c)

structure BaseChange {k : Type} [Field k] [NumberField k] (F : Forms k) : Prop where
  twist (π) : ∃ π', ∀ p : ℕ, p.Prime → ¬p ∣ Q.cond π ∨ quadChar k p ≠ 0 → Q.α π' p = (Q.α π p).map (quadChar k p * ·)
  induction (σ : F.Form) : ∃ (l : Multiset Q.Form) (S : Finset ℕ), ∀ p : ℕ, p.Prime → quadChar k p = 1 ∨ p ∉ S → ∀ s : ℂ,
    ((Q.params l p).map fun z => 1 - z * (p : ℂ) ^ (-s)).prod =
      ∏ᶠ (v : Place k) (_ : below v = p), ((F.α σ v).map fun z => 1 - z * (ResidueFieldSize v : ℂ) ^ (-s)).prod

end RationalCuspForms
end AutomorphicGLn.Statement
