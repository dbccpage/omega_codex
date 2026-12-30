import Mathlib
import Gln.ZilberPink.Khovanskii.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace KhovanskiiBound

open Filter Topology Set

noncomputable section

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def dv (v : ι → Fn ι) (f : Fn ι) : Fn ι := ∑ j, v j * coordinatePartialDeriv₃ j f
def IsSmoothOfAllOrders (f : Fn ι) : Prop := ∀ k : ℕ, ContDiff ℝ k f
def Tr (v : ι → Fn ι) (s : Fn ι) (γ : ℝ → ι → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, s (γ t) ≠ 0 ∧ HasDerivAt γ (fun j => v j (γ t) / s (γ t)) t
def Noe (α : ℕ) (L : List (Fn ι)) : Prop := ∀ φ ∈ L, IsSmoothOfAllOrders φ ∧ ∀ j, coordinatePartialDeriv₃ j φ ∈ W L ^ α
end
def pull {ι κ : Type} (e : ι → κ) (f : Fn ι) : Fn κ := fun x => f (x ∘ e)

structure Cls (c : ℕ) where
  ok : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ℕ → List (Fn ι) → Prop
  two : 2 ≤ c
  out : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {S : ℕ} {L : List (Fn ι)}, ok S L →
    16 ≤ S ∧ Fintype.card ι ≤ S ∧ Noe S L ∧ (∀ S', S ≤ S' → ok S' L) ∧
    ok (ι := Option (ι ⊕ ι)) (2 * S + 1) (L.map (pull (some ∘ .inl)) ++ L.map (pull (some ∘ .inr))) ∧
    ∀ (H : ι → Fn ι) (P : Finset (ι → ℝ)), (∀ i, H i ∈ W L ^ S) → (∀ p ∈ P, (∀ i, H i p = 0) ∧ HasInvertibleJacobian H p) →
      P.card ≤ tw c S

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def Sys {c : ℕ} (K : Cls c) {A : Type} (S : ℕ) (L : List (Fn ι)) (H : ι → Fn ι) (Par : Finset ι) (pt : A → ι → ℝ) (P : Finset A) : Prop :=
  K.ok S L ∧ (∀ i, H i ∈ W L ^ S) ∧ ∀ a ∈ P, (∀ i, i ∉ Par → H i (pt a) = 0) ∧ HasInvertibleJacobian H (pt a)
def Bd {A μ : Type} [Fintype μ] (S : ℕ) (L : List (Fn ι)) (F : μ → Fn ι) (pt : A → ι → ℝ) (P : Finset A) : Prop :=
  Fintype.card μ ≤ S ∧ (∀ l, F l ∈ W L ^ S) ∧ ∀ a ∈ P, ∀ l, |F l (pt a)| < 1
end
def Part {A : Type} (K : ℝ) (P P' : Finset A) : Prop := P' ⊆ P ∧ (P.card : ℝ) ≤ K * P'.card
def IsNearLowDimSubspace {A μ : Type} (r : ℕ) (ε : ℝ) (y : A → μ → ℝ) (P : Finset A) : Prop :=
  ∃ V : Submodule ℝ (μ → ℝ), Module.finrank ℝ V ≤ r ∧ ∀ a ∈ P, ∃ v ∈ V, ∀ l, |y a l - v l| ≤ ε

def PfaffianCalculusFacts : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : List (Fn ι)) (α D : ℕ),
    (∀ D', D ≤ D' → W L ^ D ≤ W L ^ D') ∧ (∀ L', W L ^ D ≤ W (L ++ L') ^ D ∧ W L' ^ D ≤ W (L ++ L') ^ D) ∧
    (∀ (κ : Type) (e : ι → κ), ∀ f ∈ W L ^ D, pull e f ∈ W (L.map (pull e)) ^ D) ∧
    (∀ φ, ∀ f ∈ W (φ :: L) ^ D, ∃ f' ∈ W (L.map (pull some)) ^ D, ∀ x, f x = f' fun o => o.elim (φ x) x) ∧
    (∀ G : MvPolynomial ι ℝ, G.totalDegree ≤ D → (fun x => MvPolynomial.eval x G) ∈ W L ^ D) ∧
    (∀ (v : ι → Fn ι) (f : Fn ι) x, dv v f x = fderiv ℝ f x fun j => v j x) ∧
    (Chain α L → Noe α L ∧ (∀ α', α ≤ α' → Chain α' L) ∧ (∀ L', Chain α L' → Chain α (L ++ L')) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : ι → κ), Chain α (L.map (pull e))) ∧
    (Noe α L → (∀ f ∈ W L ^ D, IsSmoothOfAllOrders f ∧ ∀ j, coordinatePartialDeriv₃ j f ∈ W L ^ (D + α)) ∧
      ∀ (H : ι → Fn ι) (a : ι), (∀ i, i ≠ a → H i ∈ W L ^ D) → ∃ v : ι → Fn ι,
        (∀ j, v j ∈ W L ^ (Fintype.card ι * (D + α))) ∧ (∀ i, i ≠ a → dv v (H i) = 0) ∧
        ∀ f x, (HasInvertibleJacobian (Function.update H a f) x ↔ dv v f x ≠ 0))) ∧
  (∀ (A B : Type) (P : Finset A) (Q : Finset B) (r : A → B → Prop), (∀ a ∈ P, ∃ b ∈ Q, r a b) → P.Nonempty →
    ∃ b ∈ Q, ∃ P', Part Q.card P P' ∧ ∀ a ∈ P', r a b) ∧
  ∀ a b x y : ℕ, tw a (tw b x) = tw (a + b) x ∧ (a ≤ b → x ≤ y → tw a x ≤ tw b y) ∧ (16 ≤ x → x ^ 4 ≤ 2 ^ x)

def TransversalCurveExit : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → Fn ι), (∀ j, IsSmoothOfAllOrders (v j)) →
    (∀ (s : Fn ι) (γ γ' : ℝ → ι → ℝ) (a b : ℝ), IsSmoothOfAllOrders s → Tr v s γ a b → Tr v s γ' a b → γ b = γ' b → a ≤ b → γ a = γ' a) ∧
    ∀ (κ : Type) [Fintype κ] (h : κ → Fn ι) (f : Fn ι) (P : Finset (ι → ℝ)), (∀ k, IsSmoothOfAllOrders (h k)) → IsSmoothOfAllOrders f →
      Bornology.IsBounded {x | ∀ k, 0 < h k x} → (∀ x, (∀ k, 0 < h k x) → dv v f x ≠ 0) → (∀ p ∈ P, ∀ k, 0 < h k p) →
      ∃ η, 0 < η ∧ ∀ p ∈ P, ∃ (γ : ℝ → ι → ℝ) (a b : ℝ), a < 0 ∧ 0 < b ∧ γ 0 = p ∧ Tr v (dv v f) γ a b ∧
        (∀ t ∈ Ioo a b, ∀ k, η < h k (γ t)) ∧ ∀ t, t = a ∨ t = b → ∃ k, h k (γ t) = η ∧ dv v (h k) (γ t) ≠ 0

def KhovanskiiChainBound (N q D B : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : List (Fn ι)) (H : ι → Fn ι) (P : Finset (ι → ℝ)),
    Fintype.card ι = N → L.length = q → Chain D L → (∀ i, H i ∈ W L ^ D) →
      (∀ p ∈ P, (∀ i, H i p = 0) ∧ HasInvertibleJacobian H p) → P.card ≤ B
def BezoutBound : Prop := ∀ N D : ℕ, KhovanskiiChainBound N 0 D ((2 * (N + 1) * (D + 1)) ^ ((N + 1) * N))
def RolleStep : Prop := ∀ N q D B : ℕ, KhovanskiiChainBound (N + 1) q (4 * (N + 2) * (D + 1)) B → KhovanskiiChainBound N (q + 1) D (6 * (N + 1) * B)

def LandauDerivativeBound : Prop :=
  ∀ (κ : ℕ) (φ : ℕ → ℝ → ℝ) (lam : ℝ), 0 < lam → lam ≤ 1 → (∀ i, ∀ t ∈ Ioo (-lam) lam, HasDerivAt (φ i) (φ (i + 1) t) t) →
    (∀ t ∈ Ioo (-lam) lam, |φ 0 t| ≤ 1) →
    ((∀ t ∈ Ioo (-lam) lam, -1 ≤ φ (κ + 2) t) ∨ ∀ t ∈ Ioo (-lam) lam, φ (κ + 2) t ≤ 1) → ∀ t, |t| ≤ lam / 2 →
      (∀ i ≤ κ + 1, |φ i t| * lam ^ i ≤ 2 ^ ((κ + 5) ^ 2)) ∧
      |φ 0 0 - ∑ i ∈ Finset.range (κ + 1), φ i t * (-t) ^ i / i.factorial| ≤ 2 ^ ((κ + 5) ^ 2) * (|t| / lam) ^ (κ + 1)

def ParameterReductionStep : Prop :=
  ∀ (c : ℕ) (K : Cls c) (ι A μ : Type) [Fintype ι] [DecidableEq ι] [Fintype μ] (S κ : ℕ) (ρ : ℝ) (L : List (Fn ι)) (H : ι → Fn ι)
    (Par : Finset ι) (F : μ → Fn ι) (pt : A → ι → ℝ) (P : Finset A), Sys K S L H Par pt P → Bd S L F pt P →
    Par.Nonempty → κ < S → 0 < ρ → ρ ≤ 1 / 2 → P.Nonempty →
    ∃ (L' : List (Fn (Option (ι ⊕ ι)))) (H' : Option (ι ⊕ ι) → Fn (Option (ι ⊕ ι))) (Par' : Finset (Option (ι ⊕ ι)))
      (F' : Fin (κ + 1) × μ → Fn (Option (ι ⊕ ι))) (pt' : A → Option (ι ⊕ ι) → ℝ) (P' : Finset A),
      Part (tw 2 S / ρ ^ 2) P P' ∧ Sys K (2 ^ S) L' H' Par' pt' P' ∧ Bd (2 ^ S) L' F' pt' P' ∧ Par'.card + 1 = Par.card ∧
      ∀ a ∈ P', ∃ b : Fin (κ + 1) → ℝ, ∑ i, |b i| ≤ tw 2 S ∧
        ∀ l, |F l (pt a) - ∑ i, b i * F' (i, l) (pt' a)| ≤ tw 2 S * ρ ^ (κ + 1)

def LowDimApproximation : Prop :=
  ∀ (c : ℕ) (K : Cls c) (m : ℕ) (ι A μ : Type) [Fintype ι] [DecidableEq ι] [Fintype μ] (S κ : ℕ) (ρ : ℝ) (L : List (Fn ι)) (H : ι → Fn ι)
    (Par : Finset ι) (F : μ → Fn ι) (pt : A → ι → ℝ) (P : Finset A), Sys K S L H Par pt P → Bd S L F pt P →
    Par.card = m → κ < S → 0 < ρ → ρ ≤ 1 / 2 → ∃ P', Part (tw (m + c) S ^ (m + 1) / ρ ^ (2 * m)) P P' ∧
      IsNearLowDimSubspace ((κ + 1) ^ m) ((2 * tw (m + c) S) ^ m * ρ ^ (κ + 1)) (fun a l => F l (pt a)) P'

def RationalVectorsInHyperplane : Prop :=
  ∀ (A μ : Type) [Fintype μ] (r : ℕ) (ε U : ℝ) (y : A → μ → ℝ) (w : μ → ℝ) (P : Finset A), IsNearLowDimSubspace r ε y P →
    2 * r ≤ Fintype.card μ → 0 < Fintype.card μ → (∀ l, 1 ≤ w l ∧ w l ≤ U) →
    (∀ a ∈ P, ∀ l, |y a l| ≤ 1 ∧ ∃ k : ℤ, y a l * w l = k) → ε * (4 * Fintype.card μ * U) ^ 2 < 1 →
      ∃ c : μ → ℝ, c ≠ 0 ∧ ∀ a ∈ P, ∑ l, c l * y a l = 0

def RegularCriticalPointLimit : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (g : Fn ι) (Par : Finset ι) (P : Finset (ι → ℝ)) (δ : ℝ), IsSmoothOfAllOrders g →
    (∀ x, 0 ≤ g x) → 0 < δ → (∀ p ∈ P, g p = 0 ∧ ∀ᶠ x in 𝓝 p, g x = 0 → (∀ i ∈ Par, x i = p i) → x = p) →
      ∃ (c : ι → ℝ) (pt : (ι → ℝ) → ι → ℝ), ∀ p ∈ P, dist (pt p) p < δ ∧ (∀ i, i ∉ Par → coordinatePartialDeriv₃ i g (pt p) = c i) ∧
        HasInvertibleJacobian (fun i x => if i ∈ Par then x i else coordinatePartialDeriv₃ i g x - c i) (pt p)

def RelOn {ι : Type} (D : ℕ) (J : Finset ι) (P : Finset (ι → ℝ)) : Prop :=
  ∃ G : MvPolynomial ι ℝ, G ≠ 0 ∧ G.totalDegree ≤ D ∧ (∀ i ∈ G.vars, i ∈ J) ∧ ∀ p ∈ P, MvPolynomial.eval p G = 0

def BombieriPilaHypersurface : Prop :=
  ∀ (c : ℕ) (K : Cls c) (ι : Type) [Fintype ι] [DecidableEq ι] (S e : ℕ) (L : List (Fn ι)) (g : Fn ι) (Par : Finset ι) (l : ι) (T : ℝ)
    (P : Finset (ι → ℝ)), K.ok S L → g ∈ W L ^ S → (∀ x, 0 ≤ g x) → 1 ≤ T → l ∉ Par → 1 ≤ e →
    (2 * e) ^ (Par.card + 1) ^ 2 ≤ S →
    (∀ p ∈ P, g p = 0 ∧ (∀ᶠ x in 𝓝 p, g x = 0 → (∀ i ∈ Par, x i = p i) → x = p) ∧
      ∀ i ∈ insert l Par, |p i| ≤ T ∧ ∃ k : ℤ, p i = k) →
      ∃ P', Part (tw (Par.card + c + 3) S * T ^ (8 * (Par.card + 1 : ℝ) ^ 2 / e)) P P' ∧
        RelOn ((2 * e) ^ (Par.card + 1)) (insert l Par) P'

def ClassCountBound : Prop :=
  ∀ (c : ℕ) (K : Cls c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (Fn ι)) (g : Fn ι) (Λ : Finset ι) (T : ℝ)
    (P : Finset (ι → ℝ)), K.ok S L → g ∈ W L ^ S → 1 ≤ T →
    (∀ p ∈ P, g p = 0 ∧ Iso g Λ p ∧ ∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) →
      (P.card : ℝ) ≤ tw (Λ.card + c + 9) S * T ^ (1 / (S : ℝ))

structure Leaves : Prop where
  alg : PfaffianCalculusFacts
  exit : TransversalCurveExit
  bez : PfaffianCalculusFacts → BezoutBound
  auxiliaryAssignment : PfaffianCalculusFacts → TransversalCurveExit → RolleStep
  kh : PfaffianCalculusFacts → BezoutBound → RolleStep → KhovanskiiPfaffianBound
  lan : LandauDerivativeBound
  step : PfaffianCalculusFacts → TransversalCurveExit → LandauDerivativeBound → ParameterReductionStep
  lowDimApproximation₂ : PfaffianCalculusFacts → ParameterReductionStep → LowDimApproximation
  det : RationalVectorsInHyperplane
  reg : RegularCriticalPointLimit
  hyp : PfaffianCalculusFacts → LowDimApproximation → RationalVectorsInHyperplane → RegularCriticalPointLimit → BombieriPilaHypersurface
  classCountBound_of_facts : PfaffianCalculusFacts → RegularCriticalPointLimit → BombieriPilaHypersurface → ClassCountBound
  cnt : PfaffianCalculusFacts → KhovanskiiPfaffianBound → ClassCountBound → PilaWilkieHabeggerPilaCount

theorem khovanskii_pilaWilkie_classCount_of_leaves (l : Leaves) : KhovanskiiPfaffianBound ∧ PilaWilkieHabeggerPilaCount ∧ ClassCountBound :=
  have k := l.kh l.alg (l.bez l.alg) (l.auxiliaryAssignment l.alg l.exit)
  have c := l.classCountBound_of_facts l.alg l.reg (l.hyp l.alg (l.lowDimApproximation₂ l.alg (l.step l.alg l.exit l.lan)) l.det l.reg)
  ⟨k, l.cnt l.alg k c, c⟩

end

end KhovanskiiBound
