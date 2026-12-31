import Gln.Results.Clauses.IntegralRepresentations.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open NumberField IsDedekindDomain Polynomial Filter Topology Matrix
open scoped Classical ComplexConjugate

def Growth (F : ℂ → ℂ) (c : ℝ) : Prop := ∀ δ > (0 : ℝ), ∃ C : ℝ, ∀ s : ℂ, c ≤ s.re → ‖F s‖ ≤ C * Real.exp (‖s‖ ^ (1 + δ))

def St_gamma_growth : Prop := Growth Complex.Gammaℝ (1 / 2)

def St_infinity_bound : Prop := ∀ (a : ℝ → ℂ) (B : ℝ), Measurable a → (∀ ξ, ‖a ξ‖ ≤ B) → ∃ C : ℝ, ∀ s : ℂ, 1 / 2 ≤ s.re →
  ‖∫ ξ in Set.Ioi (0 : ℝ), a ξ * ((s - 1) * Complex.exp (-ξ) + (Complex.exp (-s * ξ) - Complex.exp (-ξ)) / ξ) / (1 - Complex.exp (-2 * ξ))‖ ≤
    C * (2 + ‖s‖) * Real.log (2 + ‖s‖)

def Datum.Growth (D : Datum) : Prop := ∀ (ℓ r d : ℕ) [Fact ℓ.Prime] (R : D.G →ₜ* Mat r ℚ_[ℓ]) (ι) (T : D.G →* Mat d ℂ) (S : Set D.P)
  (α : D.P → Multiset ℂ) (F : ℂ → ℂ), D.Admissible R → D.Occurs R ι T → S.Finite → (∀ v ∉ S, D.Good R v) →
  (∀ v ∉ S, ∀ σ, D.Frob v σ → α v = (T σ).charpoly.roots.map fun z : ℂ => z / (‖z‖ : ℂ)) →
  IsPartialLForFactors (fun v => factorOf (α v) (D.norm v)) S 0 (if ∃ j : ℤ, ∀ σ, T σ = ι (D.cyc ℓ σ) ^ j • 1 then 1 else 0) F →
  IntegralRep.Growth F (1 / 2)

def AdicLFunctionGrowth : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k], (ofSub k).Growth

def St_growth : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ n d w : ℕ) [Fact ℓ.Prime] (ρ : Rep K ℓ n) (U : Rep K ℓ d) (ι)
  (S : Set (Place K)), ρ.IsIntegral → U.IsConstituent ρ → ρ.HasWeight U w → S.Finite → (∀ v ∉ S, ρ.IsGood v) →
  ∃ F, IsPartialLForFactors (U.eulerFactor ι) S w (if Even w ∧ ∀ σ, U.mat σ = cyclotomic ℓ σ ^ (w / 2) • 1 then 1 else 0) F ∧ Growth F (((w : ℝ) + 1) / 2)

def St_order : Prop := ∀ (D : CompletionData) (w m : ℕ) (ξ Φ : ℂ → ℂ), (Odd w → m = 0) → (∀ h ∈ D.H, 2 * h < w) → 0 < D.Q →
  (∀ e ∈ D.R.num + D.R.den, ‖e.2‖ ≤ (e.1 : ℝ) ^ ((w : ℝ) / 2)) → Differentiable ℂ ξ → (∀ s, ξ s = D.η * conj (ξ (w + 1 - conj s))) →
  DifferentiableOn ℂ Φ {s | (w : ℝ) / 2 < s.re} → Growth Φ (((w : ℝ) + 1) / 2) →
  (∀ s : ℂ, (w : ℝ) / 2 + 1 < s.re → ξ s = ((s - w / 2) * (s - w / 2 - 1)) ^ m *
    ((D.Q : ℂ) ^ s * D.gamma w s * D.R.eval s * (Φ s / (s - (w / 2 : ℕ) - 1) ^ m))) →
  ∀ δ > (0 : ℝ), ∃ C : ℝ, ∀ s, ‖ξ s‖ ≤ C * Real.exp (‖s‖ ^ (1 + δ))

def St_induce_closed : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) [H.FiniteIndex]
  (ℓ r : ℕ) [Fact ℓ.Prime] (R : H →ₜ* Mat r (PadicAlgCl ℓ)), IsOpen (H : Set G) → ∃ R' : G →ₜ* Mat (r * H.index) (PadicAlgCl ℓ),
    (∀ g, (R' g).trace = induced H (fun h => (R h).trace) g) ∧ ∀ g, (∀ x : G, ∃ h : x⁻¹ * g * x ∈ H, R ⟨_, h⟩ = 1) → R' g = 1

def St_induced_charpoly : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (A : Type) [Field A] [CharZero A] (d N p : ℕ)
  (T : k.fixingSubgroup →* Mat d A) (R' : AbsoluteGaloisRat →* Mat N A) (P : Place k → A[X]) (τ : AbsoluteGaloisRat), p.Prime → (ofSub k).Unram p → IsFrobeniusRat p τ →
  (∀ g, (R' g).trace = induced k.fixingSubgroup (fun h => (T h).trace) g) →
  (∀ v σ, LiesOver v p → (ofSub k).Frob v σ → (T σ).charpoly = P v) →
  (R' τ).charpoly = ∏ᶠ v ∈ {v : Place k | LiesOver v p}, expand A (Nat.log p (norm v)) (P v)

def Rep.inducedPolynomial {K : Type} [Field K] [NumberField K] {ℓ d : ℕ} [Fact ℓ.Prime] (U : Rep K ℓ d) (ι : PadicAlgCl ℓ →+* ℂ)
    (p : ℕ) : ℂ[X] := ∏ᶠ v ∈ {v : Place K | LiesOver v p}, expand ℂ (Nat.log p (norm v)) ((U.localPolynomial v).map ι)

def IsAdicFamily (ℓ : ℕ) [Fact ℓ.Prime] (P : ℕ → ℂ[X]) (N w : ℕ) : Prop := ∃ (E : Subfield ℂ) (P' : Place ℚ → E[X]), NumberField E ∧
  (∀ᶠ u in cofinite, (P' u).map E.subtype = P (norm u) ∧ (P (norm u)).Monic ∧ ∀ z ∈ (P (norm u)).roots,
    IsIntegral ℤ z ∧ ∀ z' ∈ (minpoly ℚ z).aroots ℂ, ‖z'‖ = (norm u : ℝ) ^ ((w : ℝ) / 2)) ∧
  ∀ μ : E →+* PadicAlgCl ℓ, ∃ r : Rep ℚ ℓ N, ∀ᶠ u in cofinite, ∀ σ, IsFrobenius u σ → (r.mat σ).charpoly = (P' u).map μ

def St_adic : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ n d w : ℕ) [Fact ℓ.Prime] (ρ : Rep K ℓ n) (U : Rep K ℓ d) (ι),
  ρ.IsIntegral → U.IsConstituent ρ → ρ.HasWeight U w → IsAdicFamily ℓ (U.inducedPolynomial ι) (d * Module.finrank ℚ K) w

def weilShifts (A B : Multiset ℝ) (C : Multiset (ℝ × ℕ)) : Multiset ℂ :=
  (A.map fun β : ℝ => -(β : ℂ) * .I) + (B.map fun β : ℝ => 1 - (β : ℂ) * .I) +
    C.bind fun e => {(e.2 : ℂ) / 2 - e.1 * .I, (e.2 : ℂ) / 2 + 1 - e.1 * .I}

def HasTypes (A B : Multiset ℝ) (C : Multiset (ℝ × ℕ)) (N w : ℕ) : Prop := (∀ e ∈ C, 0 < e.2) ∧ ∃ h : Fin N → ℕ, (∀ i, h i ≤ w) ∧
  ∀ u : ℂ, u ≠ 0 → (‖u‖ : ℂ) ^ w * (((A + B).map fun β : ℝ => Complex.exp (β * Real.log (‖u‖ ^ 2) * .I)).sum +
    (C.map fun e => Complex.exp (e.1 * Real.log (‖u‖ ^ 2) * .I) * (2 * ((u / ‖u‖) ^ e.2).re)).sum) = ∑ i, u ^ h i * conj u ^ (w - h i)

def St_shifts : Prop := ∀ (A B C) (N w : ℕ), HasTypes A B C N w → ∃ (a b : ℕ) (H : Multiset ℕ), (Odd w → a = 0 ∧ b = 0) ∧
  (∀ h ∈ H, 2 * h < w) ∧ a + b + 2 * H.card = N ∧ ∀ Q η R, weilShifts A B C = CompletionData.shifts ⟨a, b, H, Q, η, R⟩ w

structure IsUnitaryCompletion (β : Nat.Primes → Multiset ℂ) (μ : Multiset ℂ) (R : FiniteProduct) (poles : Multiset ℝ) (Q : ℝ) (η : ℂ)
    (Ξ : ℂ → ℂ) : Prop where
  norm_R : ∀ e ∈ R.num + R.den, ‖e.2‖ ≤ 1
  Q_pos : 0 < Q
  norm_η : ‖η‖ = 1
  entire : Differentiable ℂ Ξ
  riemann (s) : Ξ s = 0 → s.re = 1 / 2
  equation (s) : Ξ s = η * conj (Ξ (1 - conj s))
  product (s : ℂ) : 1 < s.re → ∃ L, HasProd (fun p : Nat.Primes => factorOf (β p) p s) L ∧
    Ξ s = (poles.map fun τ : ℝ => (s - τ * .I) * (s - τ * .I - 1)).prod * (Q : ℂ) ^ s * (μ.map fun m => Complex.Gammaℝ (s + m)).prod *
      R.eval s * L

def AdicFamilyCompletion : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (P : ℕ → ℂ[X]) (N w : ℕ), IsAdicFamily ℓ P N w →
  ∃ (β : Nat.Primes → Multiset ℂ) (A B : Multiset ℝ) (C : Multiset (ℝ × ℕ)) (R : FiniteProduct) (poles : Multiset ℝ) (Q : ℝ) (η : ℂ)
    (Ξ : ℂ → ℂ), (∀ p, ∀ z ∈ β p, ‖z‖ = 1) ∧
    (∀ᶠ p : Nat.Primes in cofinite, β p = (P p).roots.map fun z => z / (((p : ℝ) ^ ((w : ℝ) / 2) : ℝ) : ℂ)) ∧ HasTypes A B C N w ∧
    IsUnitaryCompletion β (weilShifts A B C) R poles Q η Ξ

def St_poles : Prop := ∀ (poles : Multiset ℝ) (Ξ Φ u : ℂ → ℂ) (r : ℕ), Differentiable ℂ Ξ → (∀ s, Ξ s = 0 → s.re = 1 / 2) →
  DifferentiableOn ℂ Φ {s | 0 < s.re} → (∀ s : ℂ, 0 < s.re → Φ s = 0 → s.re = 1 / 2) → DifferentiableOn ℂ u {s | 0 < s.re} →
  (∀ s : ℂ, 0 < s.re → u s ≠ 0) →
  (∀ s : ℂ, 1 < s.re → Ξ s = (poles.map fun τ : ℝ => (s - τ * .I) * (s - τ * .I - 1)).prod * u s * (Φ s / (s - 1) ^ r)) →
  poles = Multiset.replicate r 0

def EulerProductRegrouping : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ n d w : ℕ) [Fact ℓ.Prime] (ρ : Rep K ℓ n) (U : Rep K ℓ d) (ι)
  (S : Set (Place K)) (β : Nat.Primes → Multiset ℂ), U.IsConstituent ρ → ρ.HasWeight U w → S.Finite → (∀ v ∉ S, ρ.IsGood v) →
  (∀ p, ∀ z ∈ β p, ‖z‖ = 1) →
  (∀ᶠ p : Nat.Primes in cofinite, β p = (U.inducedPolynomial ι p).roots.map fun z => z / (((p : ℝ) ^ ((w : ℝ) / 2) : ℝ) : ℂ)) →
  ∃ R : FiniteProduct, (∀ e ∈ R.num + R.den, ‖e.2‖ ≤ 1) ∧ ∀ (s L L' : ℂ), 1 < s.re → U.HasEulerProduct ι S (s + w / 2) L →
    HasProd (fun p : Nat.Primes => factorOf (β p) p s) L' → L' = R.eval s * L

def St_completion_one : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ n d w : ℕ) [Fact ℓ.Prime] (ρ : Rep K ℓ n) (U : Rep K ℓ d) (ι)
  (S : Set (Place K)), ρ.IsIntegral → U.IsConstituent ρ → ρ.HasWeight U w → S.Finite → (∀ v ∉ S, ρ.IsGood v) →
  ∃ D ξ, IsCompletion U ι S w (if Even w ∧ ∀ σ, U.mat σ = cyclotomic ℓ σ ^ (w / 2) • 1 then 1 else 0) D ξ

def St_completion : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ n d w : ℕ) [Fact ℓ.Prime] (ρ : Rep K ℓ n) (U : Rep K ℓ d),
  ρ.IsIntegral → U.IsPiece ρ w → ∀ (c : U.Series) (ι S), ρ.IsOmitted U S → ∃ D ξ, IsCompletion U ι S w (c.count (w / 2)) D ξ

def St_divisors : Prop := ∀ (μ μ' : Multiset ℂ) (R R' : FiniteProduct),
  (∀ s, meromorphicOrderAt (fun s => (μ.map fun m => Complex.Gammaℝ (s + m)).prod * R.eval s) s =
    meromorphicOrderAt (fun s => (μ'.map fun m => Complex.Gammaℝ (s + m)).prod * R'.eval s) s) →
  μ = μ' ∧ ∀ᶠ s in codiscrete ℂ, R.eval s = R'.eval s

def St_unique : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ d w : ℕ) [Fact ℓ.Prime] (U : Rep K ℓ d) (ι S Q μ η R Q' μ' η' R'),
  (∀ s L : ℂ, (w : ℝ) / 2 + 1 < s.re → U.HasEulerProduct ι S s L → L ≠ 0) → IsWeakCompletion U ι S w Q μ η R →
  IsWeakCompletion U ι S w Q' μ' η' R' → Q = Q' ∧ μ = μ' ∧ η = η' ∧ ∀ s : ℂ, ((w : ℝ) + 1) / 2 ≤ s.re → R.eval s = R'.eval s

def St_weak : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ d w m : ℕ) [Fact ℓ.Prime] (U : Rep K ℓ d) (ι S D ξ),
  IsCompletion U ι S w m D ξ → IsWeakCompletion U ι S w D.Q (D.shifts w) D.η D.R

def St_shifts_inj : Prop := ∀ (D D' : CompletionData) (w : ℕ), (∀ h ∈ D.H, 2 * h < w) → (∀ h ∈ D'.H, 2 * h < w) →
  D.shifts w = D'.shifts w → D.a = D'.a ∧ D.b = D'.b ∧ D.H = D'.H

def St_functional_equation : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime], FunctionalEquation K ℓ
def St_continuation : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime], MeromorphicContinuation K ℓ

end MainClauses.IntegralRep
