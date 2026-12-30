import Gln.ZilberPink.Khovanskii.IndexedPointStatements

set_option autoImplicit false
noncomputable section
namespace SiegelEffective
open KhovanskiiBound

abbrev RealDomainComplexFunction (ι : Type) := (ι → ℝ) → ℂ
section
variable {I : Type} [Fintype I] [DecidableEq I]
def HasComplexDegreeLe (L : List (Fn I)) (D : ℕ) (f : RealDomainComplexFunction I) : Prop :=
  (fun x => (f x).re) ∈ W L ^ D ∧ (fun x => (f x).im) ∈ W L ^ D
def Ext {ν : Type} (L : List (Fn I)) (F : ν → RealDomainComplexFunction I) (L' : List (Fn I)) : Prop :=
  ∀ f ∈ L', f ∈ L ∨ ∃ a, f = (fun x => (F a x).re) ∨ f = fun x => (F a x).im
def cop {κ : Type} {n : ℕ} (e : Fin n × I ↪ κ) (L : List (Fn I)) : List (Fn κ) :=
  (List.finRange n).flatMap fun i => L.map (pull fun j => e (i, j))
def RegularZeroBoundWithCopies (L : List (Fn I)) (c b : ℕ) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (n : ℕ) (e : Fin n × I ↪ κ) (S : ℕ) (H : κ → Fn κ) (P : Finset (κ → ℝ)),
    b ≤ S → Fintype.card κ ≤ S → n ≤ S → (∀ i, H i ∈ W (cop e L) ^ S) →
    (∀ p ∈ P, (∀ i, H i p = 0) ∧ HasInvertibleJacobian H p) → P.card ≤ tw c S
def SmC (f : RealDomainComplexFunction I) : Prop := ∀ k : ℕ, ContDiff ℝ k f
def pdC (j : I) (f : RealDomainComplexFunction I) : RealDomainComplexFunction I := fun x => fderiv ℝ f x (Pi.single j 1)
end

def ChainRegularZeroBound : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L : List (Fn I)) (b : ℕ), 16 ≤ b → L.length ≤ b →
  Chain b L → RegularZeroBoundWithCopies L 4 b
def RegularZeroBoundAdjoinAlgebraic : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L L' : List (Fn I)) (c b : ℕ) (ν : Type) [Fintype ν]
  (φ : ν → RealDomainComplexFunction I) (q : ν → ℕ → RealDomainComplexFunction I), 16 ≤ b → RegularZeroBoundWithCopies L c b → (∀ f ∈ L, IsSmoothOfAllOrders f) → Fintype.card ν ≤ b → (∀ a, SmC (φ a)) →
  (∀ a k, HasComplexDegreeLe L b (q a k)) → (∀ a x, ∑ k ∈ Finset.range (b + 1), q a k x * φ a x ^ k = 0) →
  (∀ a, Dense {x | ∑ k ∈ Finset.range b, (k + 1) * q a (k + 1) x * φ a x ^ k ≠ 0}) → Ext L φ L' → RegularZeroBoundWithCopies L' (c + 1) b
def RegularZeroBoundLinearSystem : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L L' : List (Fn I)) (c b : ℕ) (r μ : Type) [Fintype r]
  [DecidableEq r] [Fintype μ] (G G' : (I → ℝ) → Matrix r r ℂ) (Ω : I → (I → ℝ) → Matrix r r ℂ) (ψ : μ → Fn I),
  16 ≤ b → 2 ≤ c → RegularZeroBoundWithCopies L c b → Noe b L → Fintype.card r ≤ b → Fintype.card μ ≤ b →
  (∀ a a', SmC fun x => G x a a') → (∀ j a a', HasComplexDegreeLe L b fun x => Ω j x a a') →
  (∀ j x a a', pdC j (fun y => G y a a') x = (G x * Ω j x) a a') →
  (∀ x, G x * G' x = 1 ∧ ∀ a a', ‖G x a a'‖ ≤ b ∧ ‖G' x a a'‖ ≤ b) →
  (∀ l, ψ l ∈ W L ^ b ∧ ∀ x, |ψ l x| ≤ b) →
  (∀ x ξ a a', ‖fderiv ℝ (fun y => G y a a') x ξ‖ ≤ b * ∑ l, |fderiv ℝ (ψ l) x ξ|) →
  Ext L (fun (p : r × r) x => G x p.1 p.2) L' → RegularZeroBoundWithCopies L' (c + 4) b
def RegularZeroBoundForClass : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L : List (Fn I)) (c b : ℕ), 16 ≤ b → 2 ≤ c → Noe b L →
  RegularZeroBoundWithCopies L c b → ∃ K : Cls c, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : I ↪ κ) (S : ℕ), b ≤ S → Fintype.card κ ≤ S →
    K.ok S (L.map (pull e))
def ComplexFunctionCalculus : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L : List (Fn I)) (D D' : ℕ) (f f' : RealDomainComplexFunction I),
  (∀ z : ℂ, HasComplexDegreeLe L D fun _ => z) ∧ (∀ u ∈ W L ^ D, HasComplexDegreeLe L D fun x => (u x : ℂ)) ∧
  (HasComplexDegreeLe L D f → (D ≤ D' → HasComplexDegreeLe L D' f) ∧ (HasComplexDegreeLe L D f' → HasComplexDegreeLe L D (f + f')) ∧ (HasComplexDegreeLe L D' f' → HasComplexDegreeLe L (D + D') (f * f')) ∧
    (fun x => ‖f x‖ ^ 2) ∈ W L ^ (2 * D) ∧ (∀ L', (∀ u ∈ L, u ∈ L') → HasComplexDegreeLe L' D f) ∧
    ∀ α, Noe α L → SmC f ∧ ∀ j, HasComplexDegreeLe L (D + α) (pdC j f)) ∧
  (∀ (ν : Type) (F : ν → RealDomainComplexFunction I) (P : MvPolynomial ν ℂ), (∀ a, HasComplexDegreeLe L D (F a)) → P.totalDegree ≤ D' →
    HasComplexDegreeLe L (D' * D) fun x => MvPolynomial.eval (fun a => F a x) P) ∧
  ∀ (ν : Type) [Fintype ν] (F : ν → RealDomainComplexFunction I), ∃ L', Ext L F L' ∧ (∀ u ∈ L, u ∈ L') ∧ (∀ a, HasComplexDegreeLe L' 1 (F a)) ∧
    (Noe D L → (∀ a, SmC (F a) ∧ ∀ j, HasComplexDegreeLe L' D (pdC j (F a))) → Noe D L')

end SiegelEffective
