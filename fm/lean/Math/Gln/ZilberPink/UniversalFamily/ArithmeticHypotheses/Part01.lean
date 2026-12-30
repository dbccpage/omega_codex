import Gln.ZilberPink.UniversalFamily.Arithmetic.Part02
import Gln.ZilberPink.UniversalFamily.Hypotheses.Part02
import Gln.ZilberPink.UniversalFamily.ArithmeticHypotheses.Part02

set_option autoImplicit false
noncomputable section
namespace HypothesesPart1.AR
open Matrix Complex SiegelZilberPink NumberField Filter Topology IsDedekindDomain
open Real (posLog)

structure Sq0 where
  𝒰 : Ultrafilter ℕ
  k : ℕ → Fld
  nf : ∀ m, NumberField (k m)
  h : ℕ → ℝ
  pos : ∀ m, 0 < h m
  big : Tendsto (fun m => (@lrd (k m) (nf m) + Module.finrank ℚ (k m)) / h m) 𝒰 (𝓝 0)
abbrev Sq0.G (S : Sq0) := Germ (S.𝒰 : Filter ℕ) ℂ
def Sq0.ht (S : Sq0) (x : ∀ m, S.k m) (m : ℕ) : ℝ :=
  haveI := S.nf m; Height.logHeight₁ (x m) / Module.finrank ℚ (S.k m) / S.h m
def Sq0.gm (S : Sq0) (x : ∀ m, S.k m) : S.G := (fun m => (x m : ℂ) : ℕ → ℂ)
def Sq0.o (S : Sq0) : Set S.G := {a | ∃ x, a = S.gm x ∧ Tendsto (S.ht x) S.𝒰 (𝓝 0)}
def Sq0.O (S : Sq0) : Set S.G := {a | ∃ x C, a = S.gm x ∧ ∀ᶠ m in (S.𝒰 : Filter ℕ), S.ht x m ≤ C}
def U1 : Prop := ∀ S : Sq0, ∃ k₀ k₁ : Subfield S.G, ↑k₀ = S.o ∧ ↑k₁ = S.O ∧ k₀ ≤ k₁ ∧
  ∀ x, IsAlgebraic k₀ (S.gm x) → S.gm x ∈ k₀
def FRU : Prop := ∀ (S : Sq0) (k₀ : Subfield S.G) (ν β : Type) [Fintype ν] [Fintype β] (κ : β → Type) [∀ b, Fintype (κ b)]
  (ρ a n : ℕ) (ξ : ν → ∀ m, S.k m) (δ : Fin ρ → Derivation k₀ S.G S.G) (dξ : Fin ρ → ν → ∀ m, S.k m)
  (x : ∀ m b, κ b → S.k m) (e : β → ℤ) (bad : ℕ → ValuationSubring ℂ → Prop) (w : ℕ → ℝ), ↑k₀ ⊆ S.o →
  (∀ j, S.gm (ξ j) ∈ S.O) → Algebra.trdeg k₀ (IntermediateField.adjoin k₀ (Set.range fun j => S.gm (ξ j))) = ρ →
  (∀ i j, δ i (S.gm (ξ j)) = S.gm (dξ i j)) → (∀ m, @Wt (S.k m) (S.nf m) (bad m) (w m)) →
  Tendsto (fun m => w m / S.h m) S.𝒰 (𝓝 0) →
  (∀ᶠ m in (S.𝒰 : Filter ℕ), (∀ b, x m b ≠ 0) ∧ ∀ (v : AbsoluteValue (S.k m) ℝ) (s : ℝ), 0 ≤ s →
    (∀ p q, v (p + q) ≤ Real.exp s * max (v p) (v q)) → ∃ (I : Fin ρ → ν) (lg : Fin ρ → Bool),
      (Matrix.of fun i j => dξ i (I j) m).det ≠ 0 ∧ (∀ j, lg j = true → ξ (I j) m ≠ 0 ∧ ∀ O : ValuationSubring ℂ,
        (∀ p : S.k m, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ bad m O → v (ξ (I j) m) = 1) ∧
      ∑ b, e b * Real.log (⨆ i, v (x m b i)) ≤ a * (Real.log (v (Matrix.of fun i j => dξ i (I j) m).det) -
        ∑ j, if lg j then Real.log (v (ξ (I j) m)) else 2 * posLog (v (ξ (I j) m))) + n * s) →
  ∀ ε > 0, ∀ᶠ m in (S.𝒰 : Filter ℕ), ∑ b, e b * pht (fun i => (x m b i : ℂ)) ≤ ε * S.h m
def ARC : Prop := ∀ (𝒰 : Ultrafilter ℕ) (ν : Type) [Fintype ν] (ξ dξ : ℕ → ν → ℂ)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) (c : Set ν) (𝓔 : Finset (MvPolynomial ν ℤ)),
  (∀ j, δ (fun m => ξ m j : ℕ → ℂ) = (fun m => dξ m j : ℕ → ℂ)) → (∀ j ∈ c, ∀ m, dξ m j = 0) →
  (∀ f ∈ 𝓔, ∀ m, MvPolynomial.aeval (ξ m) f = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∃ x : ℂ → ν → ℂ, AnalyticAt ℂ x 0 ∧
    x 0 = ξ m ∧ HasDerivAt x (dξ m) 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), (∀ j ∈ c, x s j = ξ m j) ∧ ∀ f ∈ 𝓔, MvPolynomial.aeval (x s) f = 0
def ArithmeticHypothesesDef1 : Prop := ∀ (𝒰 : Ultrafilter ℕ) (K : Subfield ℂ) (ν : Type) [Fintype ν] (ξ : ℕ → ν → ℂ) (𝒟 : ν → MvPolynomial ν K)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) (𝒢 : Set (MvPolynomial ν K)),
  (∀ a ∈ K, δ (fun _ => a : ℕ → ℂ) = 0) →
  (∀ j, δ (fun m => ξ m j : ℕ → ℂ) = (fun m => MvPolynomial.aeval (ξ m) (𝒟 j) : ℕ → ℂ)) →
  (∀ f ∈ 𝒢, ∀ m, MvPolynomial.aeval (ξ m) f = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∀ x : ℂ → ν → ℂ, AnalyticAt ℂ x 0 → x 0 = ξ m →
    (∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt x (fun j => MvPolynomial.aeval (x s) (𝒟 j)) s) →
      ∀ f ∈ 𝒢, ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.aeval (x s) f = 0

variable {g : ℕ}
def tz (M : ℕ) (τ : Pt g) (c : LevelCharacteristic g M) (z : Fin g → ℂ) : ℂ := thz τ (fun i => ((c i : ℕ) : ℚ) / M) z
def dq (M : ℕ) (τ : Pt g) (c₁ : LevelCharacteristic g M) (z v : Fin g → ℂ) (c : LevelCharacteristic g M) : ℂ :=
  deriv (fun s : ℂ => tz M τ c (z + s • v) / tz M τ c₁ (z + s • v)) 0
def d2 (M : ℕ) (τ : Pt g) (c : LevelCharacteristic g M) (z v : Fin g → ℂ) : ℂ := deriv (logDeriv fun s : ℂ => tz M τ c (z + s • v)) 0
def jv (M : ℕ) (τ : Pt g) (c₀ : LevelCharacteristic g M) (p q : LevelCharacteristic g M → ℂ) : Option (Fin 4 × LevelCharacteristic g M) → ℂ :=
  fun o => o.elim (zt M) fun i => ![ratio M c₀ τ, fun c => (ratio M c₀ τ c)⁻¹, p, q] i.1 i.2
def ADD : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∀ a b c c' : LevelCharacteristic g M, (∀ i, 2 ∣ (a i : ℕ) + b i + c i + c' i) →
  ∃ (n : (SymplecticIndex g → Fin 2) → ℕ) (p : (SymplecticIndex g → Fin 2) → Fin 4 → LevelCharacteristic g M), ∀ τ ∈ siegel g, ∀ z w,
    2 ^ g * (tz M τ a (z + w) * tz M τ b (z - w) * thetaNull₂ M τ c * thetaNull₂ M τ c') = ∑ η, zt M ^ n η *
      (tz M τ (p η 0) z * tz M τ (p η 1) z * tz M τ (p η 2) w * tz M τ (p η 3) w)
def JET : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∀ (Z : Set (LevelCharacteristic g M)) (c₀ c₁ : LevelCharacteristic g M),
  ∃ (𝒟 : LevelCharacteristic g M → LevelCharacteristic g M → MvPolynomial (Option (Fin 4 × LevelCharacteristic g M)) ℚ) (W : MvPolynomial (Option (Fin 4 × LevelCharacteristic g M)) ℚ),
    ∀ τ ∈ siegel g, {c | thetaNull₂ M τ c = 0} = Z → c₀ ∉ Z → ∀ z v, tz M τ c₁ z ≠ 0 →
      (∀ c, dq M τ c₁ z v c = ∑ b, MvPolynomial.aeval (jv M τ c₀ 0 fun e => tz M τ e z / tz M τ c₁ z) (𝒟 c b) *
        dq M τ c₀ 0 v b) ∧ d2 M τ c₁ z v - d2 M τ c₀ 0 v =
        MvPolynomial.aeval (jv M τ c₀ (dq M τ c₀ 0 v) fun e => tz M τ e z / tz M τ c₁ z) W
def OMB : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∃ n : ℕ, ∀ τ ∈ siegel g, ∀ (k : Fld) (c₀ c₁ : LevelCharacteristic g M) (z : Fin g → ℂ)
  (u x : LevelCharacteristic g M → k) (v : AbsoluteValue k ℝ) (κ : ℝ), zt M ∈ k → thetaNull₂ M τ c₀ ≠ 0 → tz M τ c₁ z ≠ 0 →
  (∀ c, (u c : ℂ) = ratio M c₀ τ c ∧ (x c : ℂ) = tz M τ c z / tz M τ c₁ z ∧ v (x c) ≤ 1) → 0 ≤ κ →
  (∀ p q, v (p + q) ≤ Real.exp κ * max (v p) (v q)) → ∃ A : Matrix (LevelCharacteristic g M) (LevelCharacteristic g M) k,
    (∀ b c, v (A b c) ≤ Real.exp (n * (κ + posLog (v 2⁻¹) + ∑ e, (posLog (v (u e)) + posLog (v (u e)⁻¹))))) ∧
    ∀ w b, dq M τ c₀ 0 w b = ∑ c, (A b c : ℂ) * dq M τ c₁ z w c
def TAN : Prop := ∀ g, Lev fun M => ∀ r (𝒰 : Ultrafilter ℕ) (T : ℕ → Pt (g + r)) (dξ : ℕ → Kx g r M × Kx g r M → ℂ)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)), (∀ m, T m ∈ mixed g r) →
  (∀ j, δ (fun m => rt (HypothesesPart1.co M (T m)) j : ℕ → ℂ) = (fun m => dξ m j : ℕ → ℂ)) →
  (∀ c c' m, dξ m ((none, c), (none, c')) = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∃ Δ : Pt (g + r), Δ.IsSymm ∧ tau Δ = 0 ∧
    ∀ j, HypothesesPart1.co M (T m) j.2 ≠ 0 → HasDerivAt (fun s : ℂ => rt (HypothesesPart1.co M (T m + s • Δ)) j) (dξ m j) 0
def ArithmeticHypothesesDef3 : Prop := Ev fun g r M 𝔲 D => (∀ T ∈ mixed g r, ∀ (k : Fld) (e : Kx g r M → ℤ), zt M ∈ k →
    (∀ i, rt (D.θ T) i ∈ k) → ∑ j, e j = 0 → (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (qm S) = 0) →
      ∏ j, HypothesesPart1.co M T j ^ e j ∈ k) ∧
  ∀ i i', (∃ T ∈ mixed g r, D.θ T i * D.θ T i' ≠ 0) → ∑ j, D.α i j = ∑ j, D.α i' j ∧
    ∀ S ∈ 𝔲, ∑ j, ((D.α i j : ℚ) - D.α i' j) * j.1.elim 0 (qm S) = 0
def GaussArithmeticHypothesesDef2 : Prop := ∀ (F : Type) [Field F] (k₀ : Subfield F) (ρ a : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (Ω : α → Fin ρ → F) (l : β → Fin ρ → F), (Matrix.of Ω).rank = a → (Matrix.of (Sum.elim Ω l)).rank = ρ → 0 < ρ →
  (∀ I I' : Fin ρ → α ⊕ β, (∀ j, ((I j).isLeft = true ↔ (j : ℕ) < a) ∧ ((I' j).isLeft = true ↔ (j : ℕ) < a)) →
    (Matrix.of fun j => Sum.elim Ω l (I j)).det / (Matrix.of fun j => Sum.elim Ω l (I' j)).det ∈ k₀) →
  (∃ x : Fin ρ → F, x ≠ 0 ∧ (∀ b, Ω b ⬝ᵥ x = 0) ∧ ∀ b, l b ⬝ᵥ x ∈ k₀) ∨ ∃ (X : Matrix (Fin ρ) (Fin ρ) F) (I : Fin ρ → α),
    Matrix.of (fun j => Ω (I j)) * X = 1 ∧ ∀ b j, (Matrix.of Ω * X) b j ∈ k₀
def pk (N : ℕ) (τ : Pt g) (z : Fin g → ℂ) (I : Option (Fin g) → LevelCharacteristic g N) : ℂ :=
  (Matrix.of fun i j : Option (Fin g) => j.elim (tz N τ (I i) z) fun l =>
    deriv (fun s : ℂ => tz N τ (I i) (z + s • Pi.single l 1)) 0).det
def ArithmeticHypothesesDef5 : Prop := ∀ g, ∃ N : ℕ, 0 < N ∧ 8 ∣ N ∧ (∀ τ ∈ siegel g, ∀ z, pk N τ z ≠ 0) ∧
  (∀ M, 0 < M → N ∣ M → ∃ c : ℝ, ∀ τ ∈ siegel g, ∀ l : SymplecticIndex g → ℤ, Alg (thetaNull₂ M τ) → Alg (pk N τ (per τ fun i => l i / M)) →
    (g + 2) * pht (thetaNull₂ M τ) ≤ pht (pk N τ (per τ fun i => l i / M)) + c) ∧
  ∀ (M k r : ℕ) (𝒮 : Finset (MvPolynomial (Fin r × LevelCharacteristic g N) ℂ)), ∀ τ ∈ siegel g, 0 < M → N * k.factorial ∣ M →
    ∑ H ∈ 𝒮, H.totalDegree ≤ k → (∀ H ∈ 𝒮, (∃ d : Fin r → ℕ, H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) ∧
      ∃ p : Fin r → SymplecticIndex g → ℝ, MvPolynomial.eval (fun v => xc N τ (p v.1) v.2) H ≠ 0) →
    ∃ l : Fin r → SymplecticIndex g → ℤ, ∀ H ∈ 𝒮, MvPolynomial.eval (fun v => xc N τ (fun i => l v.1 i / M) v.2) H ≠ 0
def SZ1_of : Prop := H0 → N1 → U1 → FRU → TAN → ArithmeticHypothesesDef5 → SZ1
def HBm_of : Prop := H0 → SZ1 → U1 → FRU → ArithmeticHypothesesDef1 → JET → OMB → TAN → ArithmeticHypothesesDef3 → GaussArithmeticHypothesesDef2 → ML5 → HBm

end HypothesesPart1.AR
