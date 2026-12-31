import Gln.ZilberPink.SiegelEffective.IntermediateStatements

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.P
open SiegelZilberPink Matrix Complex
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace UpperTriangleIndex sym upperTriangleCoords HS thetaFirstMoment thT)
variable {g : ℕ}

abbrev ComplexVec (g : ℕ) := Fin g → ℂ
def IsExpGrowthTestFunction (F : ComplexVec g → ℂ) : Prop := ∃ C : ℝ, ∀ u : Fin g → ℝ, ‖F fun i => u i‖ ≤ C * Real.exp (C * ‖u‖)
def sm (Λ : ℕ) (a b : Fin g → ℝ) (F : ComplexVec g → ℂ) (v : SymmetricCoordinateSpace g) : ℂ :=
  ∑' n : Fin g → ℤ, let u : ComplexVec g := fun j => a j + Λ * n j
    F u * ex (u ⬝ᵥ sym v *ᵥ u / 2 + u ⬝ᵥ fun j => (b j : ℂ))
def WeightedThetaChar (M : ℕ) (c : LevelCharacteristic g M) (F : ComplexVec g → ℂ) (v : SymmetricCoordinateSpace g) : ℂ :=
  ex ((∑ j, ((c (.inr j) : ℕ) : ℂ) * (c (.inl j) : ℕ)) / (2 * M ^ 2)) *
    sm 1 (fun j => -((c (.inr j) : ℕ) : ℝ) / M) (fun j => ((c (.inl j) : ℕ) : ℝ) / M) F v
def WeightedThetaHalfLevel (M : ℕ) (k : Fin g → ℤ) (c : SymplecticIndex g → ℕ) (F : ComplexVec g → ℂ) (v : SymmetricCoordinateSpace g) : ℂ :=
  sm (M / 2) (fun j => k j - (c (.inr j) % 2 : ℕ) / M) (fun j => (c (.inl j) % 2 : ℕ) / M) F v
structure IsHeatFunctional (μ : (ComplexVec g → ℂ) → SymmetricCoordinateSpace g → ℂ) : Prop where
  add : ∀ F F', IsExpGrowthTestFunction F → IsExpGrowthTestFunction F' → ∀ v ∈ HS g, μ (F + F') v = μ F v + μ F' v
  smul : ∀ (z : ℂ) F v, μ (z • F) v = z * μ F v
  an : ∀ F, IsExpGrowthTestFunction F → AnalyticOnNhd ℂ (μ F) (HS g)
  heatEquation : ∀ F, IsExpGrowthTestFunction F → ∀ v ∈ HS g, ∀ Δ, fderiv ℂ (μ F) v Δ = Real.pi * I * μ (fun u => u ⬝ᵥ sym Δ *ᵥ u * F u) v
  gen : ∀ (w : ComplexVec g) (k : ℕ), ∀ v ∈ HS g, ∀ x : ℂ, HasDerivAt (fun x => μ (fun u => (u ⬝ᵥ w) ^ k * exp (u ⬝ᵥ x • w)) v)
    (μ (fun u => (u ⬝ᵥ w) ^ (k + 1) * exp (u ⬝ᵥ x • w)) v) x
def ee (i : Option (Fin g)) : Fin g → ℤ := i.elim 0 fun i => Pi.single i 1
variable (M : ℕ)
def T0 (v : SymmetricCoordinateSpace g) : ℂ := WeightedThetaHalfLevel M 0 0 1 v
def BB (v : SymmetricCoordinateSpace g) : Pt g := of fun i j => WeightedThetaHalfLevel M (ee (some i)) 0 (fun u => u j) v / WeightedThetaHalfLevel M (ee (some i)) 0 1 v
def mm (v : SymmetricCoordinateSpace g) : Pt g := of fun i j => WeightedThetaHalfLevel M 0 0 (fun u => u i * u j) v / T0 M v
def hh (v : SymmetricCoordinateSpace g) : Pt g := (BB M v)⁻¹ᵀ * mm M v * (BB M v)⁻¹
def lg (k : Fin g → ℤ) (v : SymmetricCoordinateSpace g) : ℂ :=
  log (WeightedThetaHalfLevel M k 0 1 v / ex ((fun j => (k j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (k j : ℂ)) / 2)) / (2 * Real.pi * I)
def psi (v : SymmetricCoordinateSpace g) : SymmetricCoordinateSpace g := fun p => lg M (ee (some p.1.1) + ee (some p.1.2)) v - lg M (ee (some p.1.1)) v -
  lg M (ee (some p.1.2)) v + lg M 0 v
def GG (v : SymmetricCoordinateSpace g) : Mat g ℂ := (fromBlocks 1 (sym v) 0 1 : Mat g ℂ) *
  (fromBlocks 1 0 ((2 * Real.pi * I : ℂ) • mm M v) 1 : Mat g ℂ) *
  fromBlocks (BB M v)⁻¹ 0 0 (BB M v)ᵀ
def XX (p : UpperTriangleIndex g) (v : SymmetricCoordinateSpace g) : SymmetricCoordinateSpace g := upperTriangleCoords ((BB M v)⁻¹ * sym (Pi.single p 1) * (BB M v)⁻¹ᵀ)
def VectorFieldJacobian (v : SymmetricCoordinateSpace g) : Matrix (UpperTriangleIndex g) (UpperTriangleIndex g) ℂ := of fun p k => (XX M p v + fderiv ℂ (psi M) v (XX M p v)) k
def ut (v : SymmetricCoordinateSpace g) (i : Fin g) (u : ComplexVec g) : ℂ := (u ᵥ* (BB M v)⁻¹) i
abbrev N0 (g M : ℕ) := LevelCharacteristic g M ⊕ LevelCharacteristic g M × Fin g ⊕ (Option (Fin g) × Option (Fin g)) × LevelCharacteristic g M
def ph : N0 g M → SymmetricCoordinateSpace g → ℂ
  | .inl c => fun v => WeightedThetaChar M c 1 v / T0 M v
  | .inr (.inl (c, i)) => fun v => WeightedThetaChar M c (ut M v i) v / T0 M v
  | .inr (.inr (k, c)) => fun v => T0 M v / WeightedThetaHalfLevel M (ee k.1 + ee k.2) (fun i => c i) 1 v
def w2 (v : SymmetricCoordinateSpace g) (i j : Fin g) (u : ComplexVec g) : ℂ := ut M v i u * ut M v j u - hh M v i j
def w3 (v : SymmetricCoordinateSpace g) (i j k : Fin g) (u : ComplexVec g) : ℂ := ut M v i u * ut M v j u * ut M v k u -
  (hh M v i j * ut M v k u + hh M v i k * ut M v j u + hh M v j k * ut M v i u)
def w4 (v : SymmetricCoordinateSpace g) (i j k l : Fin g) (u : ComplexVec g) : ℂ := w2 M v i j u * w2 M v k l u -
  (hh M v i k * w2 M v j l u + hh M v i l * w2 M v j k u + hh M v j k * w2 M v i l u + hh M v j l * w2 M v i k u) -
  (hh M v i k * hh M v j l + hh M v i l * hh M v j k)
def IsLargeLevel (g M : ℕ) : Prop := powerTower 3 (g + 8) ≤ M ∧ 4 ∣ M

def GaussianMomentCalculus : Prop := ∀ g, (∀ z : ℂ, IsExpGrowthTestFunction fun _ : ComplexVec g => z) ∧ (∀ w : ComplexVec g, IsExpGrowthTestFunction (fun u => u ⬝ᵥ w) ∧ IsExpGrowthTestFunction fun u => exp (u ⬝ᵥ w)) ∧
  (∀ F F' : ComplexVec g → ℂ, IsExpGrowthTestFunction F → IsExpGrowthTestFunction F' → IsExpGrowthTestFunction (F + F') ∧ IsExpGrowthTestFunction (F * F')) ∧ SiegelReducedSet g ⊆ HS g ∧ IsOpen (SiegelReducedSet g) ∧ Convex ℝ (SiegelReducedSet g) ∧
  (∀ Λ (a b : Fin g → ℝ), 0 < Λ → IsHeatFunctional (sm Λ a b)) ∧ ∀ M (c : LevelCharacteristic g M) (v : SymmetricCoordinateSpace g), IsHeatFunctional (WeightedThetaChar M c) ∧
    WeightedThetaChar M c 1 v = thetaNull₂ M (sym v) c ∧ ∀ j, WeightedThetaChar M c (fun u => u j) v = thetaFirstMoment (sym v) (fun i => ((c i : ℕ) : ℂ) / M) j
def CongruenceCharacterExpansion : Prop := ∀ g M (k : Fin g → ℤ) (c : SymplecticIndex g → ℕ), 0 < M → 2 ∣ M → ∃ z : LevelCharacteristic g M → ℂ,
  (∀ d, z d ≠ 0 → ∀ i, (d i : ℕ) % 2 = c i % 2) ∧ ∀ F, IsExpGrowthTestFunction F → ∀ v ∈ HS g, WeightedThetaHalfLevel M k c F v = ∑ d, z d * WeightedThetaChar M d F v
def ez (z u : ComplexVec g) : ℂ := exp (u ⬝ᵥ z)
def ThetaQuarticRelation : Prop := ∀ g M (c : Fin 4 → LevelCharacteristic g M), 0 < M → 2 ∣ M → (∀ i, 2 ∣ ∑ r, (c r i : ℕ)) → ∃ z : (Fin 4 → LevelCharacteristic g M) → ℂ,
  ∀ v ∈ HS g, ∀ s t : ComplexVec g, WeightedThetaChar M (c 0) (ez s) v * WeightedThetaChar M (c 1) (ez t) v * WeightedThetaChar M (c 2) 1 v * WeightedThetaChar M (c 3) 1 v =
    ∑ d, z d * (WeightedThetaChar M (d 0) (ez ((1 / 2 : ℂ) • (s + t))) v * WeightedThetaChar M (d 1) (ez ((1 / 2 : ℂ) • (s + t))) v *
      (WeightedThetaChar M (d 2) (ez ((1 / 2 : ℂ) • (s - t))) v * WeightedThetaChar M (d 3) (ez ((1 / 2 : ℂ) • (s - t))) v))
def TM : Prop := ∀ g (w w' : SymmetricCoordinateSpace g → ℝ) (f f' : SymmetricCoordinateSpace g → ℂ), (∀ z : ℂ, Tm (fun _ : SymmetricCoordinateSpace g => ‖z‖) fun _ => z) ∧
  (∀ i j, Tm (fun v : SymmetricCoordinateSpace g => 3 * nn g ^ 2 * yy v j j ^ 2) fun v => sym v i j) ∧ (Tm w f → ((∀ v ∈ SiegelReducedSet g, w v ≤ w' v) → Tm w' f) ∧
    (Set.EqOn f f' (SiegelReducedSet g) → Tm w f') ∧ (Tm w' f' → Tm (w + w') (f + f') ∧ Tm (2 * (w * w')) (f * f')) ∧
    ((∀ v ∈ SiegelReducedSet g, w v ≤ 1 / 2) → Tm 2 (fun v => (1 + f v)⁻¹) ∧ Tm (2 * w) fun v => log (1 + f v))) ∧
  ∀ D : SymmetricCoordinateSpace g → Pt g, (∀ i j, Tm (fun _ => 1 / (nn g : ℝ)) fun v => D v i j) →
    (∀ v ∈ SiegelReducedSet g, (1 + D v).det ≠ 0) ∧ ∀ i j, Tm 2 fun v => (1 + D v)⁻¹ i j
def GaussianTailEstimate : Prop := ∀ g Λ (a b : Fin g → ℝ) (l : List (Fin g)), powerTower 2 (g + 8) ≤ Λ → (∀ j, |a j| ≤ 3) → l.length ≤ 2 →
  Tm (fun v => (l.map fun j => (yy v j j ^ 2)⁻¹).prod / Λ) fun v => sm Λ a b (fun u => (l.map fun j => u j - a j).prod) v /
    ex ((fun j => (a j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (a j : ℂ)) / 2 + ∑ j, (a j : ℂ) * b j) - if l = [] then 1 else 0
def ThetaQuotientEstimate : Prop := ∀ g M, IsLargeLevel g M → (∀ p, Tm (fun _ => 1 / (nn g : ℝ) ^ 4) fun v : SymmetricCoordinateSpace g => psi M v p) ∧
  (∀ i j, Tm (fun _ => 4) fun v : SymmetricCoordinateSpace g => (GG M v * (fromBlocks 1 (-sym (v + psi M v)) 0 1 : Mat g ℂ)) i j) ∧ ∀ v ∈ SiegelReducedSet g,
    (∀ i j c, WeightedThetaHalfLevel M (ee i + ee j) c 1 v ≠ 0) ∧ (BB M v).det ≠ 0 ∧ (VectorFieldJacobian M v).det ≠ 0 ∧
    (∀ p, ex (v p + psi M v p) = WeightedThetaHalfLevel M (ee (some p.1.1) + ee (some p.1.2)) 0 1 v * T0 M v /
      (WeightedThetaHalfLevel M (ee (some p.1.1)) 0 1 v * WeightedThetaHalfLevel M (ee (some p.1.2)) 0 1 v))
def ThetaQuotientEstimateOfInputs : Prop := GaussianMomentCalculus → TM → GaussianTailEstimate → ThetaQuotientEstimate
def ThetaJetPolynomial : Prop := ∀ g M, IsLargeLevel g M → ∀ (c : LevelCharacteristic g M) i j k l, IsPolynomialOnReducedSet (ph M) 90 (fun v => WeightedThetaChar M c (w2 M v i j) v / T0 M v) ∧
  IsPolynomialOnReducedSet (ph M) 90 (fun v => WeightedThetaChar M c (w3 M v i j k) v / T0 M v) ∧ IsPolynomialOnReducedSet (ph M) 90 fun v => WeightedThetaChar M c (w4 M v i j k l) v / T0 M v
def ThetaJetsOfInputs : Prop := GaussianMomentCalculus → CongruenceCharacterExpansion → ThetaQuarticRelation → ThetaQuotientEstimate → ThetaJetPolynomial
def VectorFieldDerivativesPolynomial : Prop := ∀ g M, IsLargeLevel g M → (∀ a, AnalyticOnNhd ℂ (ph M a) (SiegelReducedSet g)) ∧ ∀ p : UpperTriangleIndex g,
  (∀ a, IsPolynomialOnReducedSet (ph M) 200 fun v => fderiv ℂ (ph M a) v (XX M p v)) ∧ (∀ k, IsPolynomialOnReducedSet (ph M) 200 fun v => VectorFieldJacobian M v p k) ∧
  ∃ Ω : SymmetricCoordinateSpace g → Mat g ℂ, (∀ i j, IsPolynomialOnReducedSet (ph M) 200 fun v => Ω v i j) ∧
    ∀ v ∈ SiegelReducedSet g, ∀ i j, fderiv ℂ (fun u => GG M u i j) v (XX M p v) = (GG M v * Ω v) i j
def ThetaDerivativeOfInputs : Prop := GaussianMomentCalculus → CongruenceCharacterExpansion → ThetaQuotientEstimate → ThetaJetPolynomial → VectorFieldDerivativesPolynomial
def ThetaQuotientAlgebraicity : Prop := ∀ g M b, Good g M b → ∀ f f' : SymmetricCoordinateSpace g → ℂ, IsPolynomialOnReducedSet (ph M) b f → IsPolynomialOnReducedSet (ph M) b f' → (∀ v ∈ SiegelReducedSet g, f' v ≠ 0) →
  ∃ P : MvPolynomial (Option (UpperTriangleIndex g)) ℂ, P ≠ 0 ∧ P.totalDegree ≤ E 1 b ∧
    ∀ v ∈ SiegelReducedSet g, MvPolynomial.eval (fun o => o.elim (f v / f' v) fun p => ex (v p + psi M v p)) P = 0
def ThetaQuotientAlgebraicityOfInputs : Prop := GaussianMomentCalculus → CongruenceCharacterExpansion → ThetaQuotientEstimate → ThetaQuotientAlgebraicity
def ThetaPackageOfInputs : Prop := GaussianMomentCalculus → ThetaQuotientEstimate → VectorFieldDerivativesPolynomial → ThetaQuotientAlgebraicity → ThetaPackage

end SiegelEffective.P
