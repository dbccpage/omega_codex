import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.GradedModules

namespace SteinbergRankThree.Picard
open GaussianFoundations Filter Finset MvPolynomial

structure Cox (Λ S : Type) [AddCommMonoid Λ] [CommRing S] where
  sec : Λ → AddSubgroup S
  one_mem : 1 ∈ sec 0
  mul_mem {μ ν s t} : s ∈ sec μ → t ∈ sec ν → s * t ∈ sec (μ + ν)
  ϖ : S
  ϖ_mem : ϖ ∈ sec 0
  IsNet {n : ℕ} : Λ → (Fin n → S) → Prop
  net_mem {n μ} {x : Fin n → S} : IsNet μ x → ∀ c, x c ∈ sec μ
  exists_net : ∃ ν, ∀ μ, ∃ (n : ℕ) (x : Fin n → S), IsNet (ν + μ) x
  generates {κ : Type} [Fintype κ] {l : κ → Λ} {n : κ → ℕ} {x : ∀ j, Fin (n j) → S} : (∀ j, IsNet (l j) (x j)) → ∀ᶠ a : κ → ℕ in atTop, ∀ j,
    ∀ s ∈ sec (∑ i, a i • l i + l j), ∃ t : Fin (n j) → S, (∀ c, t c ∈ sec (∑ i, a i • l i)) ∧
      ∃ r ∈ sec (∑ i, a i • l i + l j), s = ∑ c, x j c * t c + ϖ * r

namespace Cox

variable {Λ S : Type} [AddCommMonoid Λ] [CommRing S] (C : Cox Λ S)

structure Point where
  zero : Λ → AddSubgroup S
  le (μ) : zero μ ≤ C.sec μ
  mul {μ ν s t} : s ∈ C.sec μ → t ∈ C.sec ν → (s * t ∈ zero (μ + ν) ↔ s ∈ zero μ ∨ t ∈ zero ν)
  ϖ_mem : C.ϖ ∈ zero 0
  net {n μ} {x : Fin n → S} : C.IsNet μ x → ∃ c, x c ∉ zero μ

def zeros (J : Finset (Λ × S)) : Set C.Point := {p | ∀ s ∈ J, s.2 ∈ p.zero s.1}

def Apart (Z : Set C.Point) {ι : Type} (a b : ι → Λ) : Prop := ∃ (n : ι → ℕ) (x y : ∀ i, Fin (n i) → S),
  (∀ i, C.IsNet (b i) (x i)) ∧ (∀ i c, y i c ∈ C.sec (a i)) ∧
    ∀ p ∈ Z, (∀ i c c', x i c * y i c' - x i c' * y i c ∈ p.zero (b i + a i)) ∧ ∃ i c, y i c ∉ p.zero (a i)

noncomputable def relations (Z : Set C.Point) : Ideal (MvPolynomial Λ ℝ) := .span <| {r | ∃ μ ν, X (μ + ν) - X μ - X ν = r} ∪
  {r | ∃ (ι : Type) (_ : Fintype ι) (a b : ι → Λ), C.Apart Z a b ∧ ∏ i, (X (a i) - X (b i)) = r}

def IsHilbert (P : Λ → ℝ) : Prop := ∀ ⦃κ : Type⦄ [Fintype κ] [DecidableEq κ] ⦃l : κ → Λ⦄ ⦃n : κ → ℕ⦄ ⦃x : ∀ j, Fin (n j) → S⦄,
  (∀ j, C.IsNet (l j) (x j)) → ∀ N : κ → ℕ, ∀ ε > 0, ∃ᶠ v : ℕ in atTop, ∀ η > 0,
    ∃ (E : Graded (fun a => C.sec (∑ j, a j • l j)) (v • N)) (A B : E.Sub) (h : B.obj ≤ A.obj), E.Regular x ∧ (∃ M, E.Kills 0 (C.ϖ ^ M)) ∧
      ∃ u > 0, A.graded.Regular x (u * η) ∧ (A.quot B h).Regular x (u * η) ∧
        ∀ a ≤ N, |(rk (A.obj (v • a)) - rk (B.obj (v • a))) / u - P (∑ j, a j • l j)| ≤ ε

structure IsTop (χ : MvPolynomial Λ ℝ →ₗ[ℝ] ℝ) : Prop where
  add (μ ν r) : χ (X (μ + ν) * r) = χ (X μ * r) + χ (X ν * r)
  out : ∃ N, (∀ a, ∀ k ≥ N, χ (X a ^ k) = 0) ∧ (fun a => ∑ k ∈ range N, χ (X a ^ k) / k.factorial) ∈ Submodule.span ℝ {P | C.IsHilbert P}

def IsLocal (χ : MvPolynomial Λ ℝ →ₗ[ℝ] ℝ) : Prop := ∀ T : Finset (MvPolynomial Λ ℝ), ∃ K, ∀ r,
  (∀ p, ∃ J, p ∈ C.zeros J ∧ ∃ c : MvPolynomial Λ ℝ → ℝ, (∀ t, |c t| ≤ 1) ∧ r - ∑ t ∈ T, c t • t ∈ C.relations (C.zeros J)) → |χ r| ≤ K

end Cox

end SteinbergRankThree.Picard
