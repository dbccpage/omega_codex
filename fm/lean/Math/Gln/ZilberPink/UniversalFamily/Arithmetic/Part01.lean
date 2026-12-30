import Gln.ZilberPink.Siegel.Defs
import Gln.ZilberPink.UniversalFamily.Statement

set_option autoImplicit false
noncomputable section
namespace HypothesesPart1.AR
open Matrix Complex SiegelZilberPink NumberField IsDedekindDomain
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ}

abbrev Fld := IntermediateField ℚ ℂ
abbrev Y (g n : ℕ) := Pt g × (SymplecticIndex g → ℝ) × (Fin n → ℂ)
abbrev Cd (g M n : ℕ) := (LevelCharacteristic g M × LevelCharacteristic g M) ⊕ (LevelCharacteristic g M × LevelCharacteristic g M) ⊕ Fin n
def thz (τ : Pt g) (y : SymplecticIndex g → ℚ) (z : Fin g → ℂ) : ℂ :=
  ∑' l : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => l j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ (b + z) - a ⬝ᵥ b / 2)
def xc (M : ℕ) (τ : Pt g) (p : SymplecticIndex g → ℝ) (c : LevelCharacteristic g M) : ℂ := thz τ (fun i => ((c i : ℕ) : ℚ) / M) (per τ p)
def co (M : ℕ) (x : Y g n) : Cd g M n → ℂ
  | .inl c => thetaNull₂ M x.1 c.1 / thetaNull₂ M x.1 c.2
  | .inr (.inl c) => xc M x.1 x.2.1 c.1 / xc M x.1 x.2.1 c.2
  | .inr (.inr j) => ex (x.2.2 j)
def zt (M : ℕ) : ℂ := ex (1 / (8 * M ^ 2))
abbrev Vr (g M n : ℕ) := LevelCharacteristic g M ⊕ LevelCharacteristic g M ⊕ Fin n
def BiForm {M : ℕ} (K : Fld) (F : MvPolynomial (Vr g M n) ℂ) : Prop := (∀ m, F.coeff m ∈ K) ∧
  ∃ e : ℕ × ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) (Sum.elim (fun _ => (0, 1)) fun _ => (0, 0))) e
def Vz {M : ℕ} (𝒢 : Set (MvPolynomial (Vr g M n) ℂ)) : Set (Y g n) := {x | x.1 ∈ siegel g ∧ ∀ F ∈ 𝒢,
  MvPolynomial.eval (Sum.elim (thetaNull₂ M x.1) (Sum.elim (xc M x.1 x.2.1) fun j => ex (x.2.2 j))) F = 0}
def NoLine (V : Set (Y g n)) (x : Y g n) : Prop := ∀ (v : Fin g → ℂ) (v' : Fin n → ℂ),
  (∀ (t : ℂ) p', per x.1 p' = per x.1 x.2.1 + t • v → (x.1, p', x.2.2 + t • v') ∈ V) → v = 0 ∧ v' = 0

structure Dm (g n : ℕ) where
  𝔥 : Lie g
  B : Submodule ℚ (SymplecticIndex g → ℚ)
  v₀ : SymplecticIndex g → ℚ
  L : Submodule ℚ (Fin n → ℚ)
  w₀ : Fin n → ℚ
abbrev Dm.BR (D : Dm g n) : Submodule ℝ (SymplecticIndex g → ℝ) := spanOver ℝ (D.B : Set (SymplecticIndex g → ℚ))
abbrev Dm.LC (D : Dm g n) : Submodule ℂ (Fin n → ℂ) := spanOver ℂ (D.L : Set (Fin n → ℚ))
def Dm.Ok (D : Dm g n) : Prop := InSymplecticLieAlgebra₂ D.𝔥 ∧ ∀ A ∈ D.𝔥, ∀ b ∈ D.B, A *ᵥ b ∈ D.B
def Dm.dom (D : Dm g n) : Set (Y g n) := {x | x.1 ∈ domain D.𝔥 ∧ (x.2.1 - fun i => (D.v₀ i : ℝ)) ∈ D.BR ∧
  (x.2.2 - fun j => (D.w₀ j : ℂ)) ∈ D.LC}
def least (x : Y g n) : Set (Y g n) := {x' | ∀ D : Dm g n, D.Ok → x ∈ D.dom → x' ∈ D.dom}
def Dm.Cx (D : Dm g n) (N : ℕ) : Prop := Den (D.𝔥 : Set (Mat g ℚ)) N ∧
  (∃ P : Mat g ℤ, Pᵀ * J (Fin g) ℤ = J (Fin g) ℤ * P ∧ (∀ v, toQ P *ᵥ v ∈ D.B) ∧ ∀ v ∈ D.B, toQ P *ᵥ v = (N : ℚ) • v) ∧
  (∀ i, (D.v₀ i).den ∣ N) ∧ (∀ j, (D.w₀ j).den ∣ N) ∧
  ∃ b : Fin n → Fin n → ℤ, (∀ i j, |b i j| ≤ N) ∧ D.L = Submodule.span ℚ (Set.range fun i j => (b i j : ℚ))
def Small (x : Y g n) (X : ℝ) : Prop := ∃ (D : Dm g n) (N : ℕ), D.Ok ∧ D.dom = least x ∧ D.Cx N ∧ (N : ℝ) ≤ X
def Dm.Nr (D : Dm g n) (x : Y g n) : Prop := D.Ok ∧ Nor D.𝔥 x.1 ∧ (∀ b ∈ D.BR, cx x.1 *ᵥ b ∈ D.BR) ∧
  ∀ A ∈ D.𝔥, toR A *ᵥ (x.2.1 - fun i => (D.v₀ i : ℝ)) ∈ D.BR
def Dm.wsd (D : Dm g n) (x : Y g n) : Set (Y g n) :=
  {x' | x'.1 ∈ ws D.𝔥 x.1 ∧ x'.2.1 - x.2.1 ∈ D.BR ∧ x'.2.2 - x.2.2 ∈ D.LC}
def pair (x x' : Y g n) : Y (g + g) (n + n) :=
  (reindex finSumFinEquiv finSumFinEquiv (fromBlocks x.1 0 0 x'.1),
    Sum.elim (Fin.append (x.2.1 ∘ .inl) (x'.2.1 ∘ .inl)) (Fin.append (x.2.1 ∘ .inr) (x'.2.1 ∘ .inr)),
    Fin.append x.2.2 x'.2.2)
def Lift (M : ℕ) (ξ : Cd g M n → ℂ) (x : Y g n) : Prop := x.1 ∈ siegel g ∧ co M x = ξ
def NB (M : ℕ) (X : ℝ) (ξ ξ' : Cd g M n → ℂ) : Prop := ∃ x x', Lift M ξ x ∧ Lift M ξ' x' ∧
  ∃ (D : Dm (g + g) (n + n)) (N : ℕ), D.Ok ∧ D.Cx N ∧ (N : ℝ) ≤ X ∧ pair x x' ∈ D.dom ∧
    ∀ x'', pair x x'' ∈ D.dom → x'' ∈ least x'
def ID (M : ℕ) (𝒩 : Set (Dm g n)) (ξ : Cd g M n → ℂ) : Prop := ∃ x, Lift M ξ x ∧ ∃ D ∈ 𝒩, D.Nr x ∧
  D.wsd x ⊆ least x ∧ ∃ x' ∈ D.wsd x, x' ≠ x

section
variable {κ : Type} [Fintype κ]
def Cj (K : Fld) (ξ : κ → ℂ) : Set (κ → ℂ) := {ξ' | ∃ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) ∧ ξ' = fun i => σ (ξ i)}
def ht {k : Fld} [NumberField k] (y : κ → k) : ℝ := (∑ i, Height.logHeight₁ (y i)) / Module.finrank ℚ k
def lrd (k : Fld) [NumberField k] : ℝ := Real.log |(discr k : ℝ)| / Module.finrank ℚ k
def Ine (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ a, IsAlgebraic ℚ a → a ∈ O → O.valuation (σ a - a) < 1
def Wt (k : Fld) [NumberField k] (P : ValuationSubring ℂ → Prop) (t : ℝ) : Prop :=
  ∀ S : Finset (HeightOneSpectrum (𝓞 k)), (∀ v ∈ S, ∃ O, P O ∧ ∀ a : 𝓞 k, O.valuation ((a : k) : ℂ) < 1 ↔ a ∈ v.asIdeal) →
    ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) ≤ t * Module.finrank ℚ k
def Mov (ξ ξ' : κ → ℂ) (O : ValuationSubring ℂ) : Prop := ∃ σ, Ine O σ ∧ ξ' = fun i => σ (ξ i)
end
def Bad {M : ℕ} (ξ : Cd g M n → ℂ) (O : ValuationSubring ℂ) : Prop := ∃ j, O.valuation (ξ (.inr (.inr j))) ≠ 1

def ArithmeticDef1 : Prop := ∀ g n, Lev fun M => ∀ (K : Fld) [NumberField K] (𝒢 : Set (MvPolynomial (Vr g M n) ℂ)) (C : ℝ → ℝ),
  (∀ F ∈ 𝒢, BiForm K F) → ∃ (c κ : ℕ) (𝒩 : Set (Dm g n)), 𝒩.Finite ∧ ∀ x ∈ Vz 𝒢, ∀ (k : Fld) [NumberField k],
    (∀ i, co M x i ∈ k) → NoLine (Vz 𝒢) x →
    (∀ ε X : ℝ, 0 < ε → 1 ≤ X → ({ξ' ∈ Cj K (co M x) | NB M X (co M x) ξ'}.ncard : ℝ) ≤ C ε * X ^ ε) →
      Small x (c * (Module.finrank ℚ k : ℝ) ^ κ) ∨ ∃ ξ' ∈ Cj K (co M x), ID M 𝒩 ξ'

def DISC : Prop := ∀ (K : Fld) [NumberField K], ∃ c : ℝ, ∀ (κ : Type) [Fintype κ] (ξ : κ → ℂ) (k : Fld) [NumberField k]
  (T : Finset (κ → ℂ)) (lam : (κ → ℂ) → ℝ), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) → ↑T = Cj K ξ \ {ξ} →
  (∀ ξ' ∈ T, ∀ (k' : Fld) [NumberField k'], k ≤ k' → (∀ i, ξ' i ∈ k') → Wt k' (Mov ξ ξ') (lam ξ')) →
    lrd k ≤ c * (Module.finrank ℚ k : ℝ) ^ 2 + ∑ ξ' ∈ T, lam ξ'
def HB : Prop := ∀ g n, Lev fun M => ∀ (K : Fld) [NumberField K] (𝒢 : Set (MvPolynomial (Vr g M n) ℂ)),
  (∀ F ∈ 𝒢, BiForm K F) → ∃ C : ℝ, ∀ x ∈ Vz 𝒢, ∀ (k : Fld) [NumberField k] (y : Cd g M n → k) (t : ℝ), K ≤ k → zt M ∈ k →
    (∀ i, (y i : ℂ) = co M x i) → NoLine (Vz 𝒢) x → Wt k (Bad (co M x)) t → ht y ≤ C * (lrd k + t + Module.finrank ℚ k)
def ArithmeticDef5 : Prop := ∀ g n, Lev fun M => ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∃ 𝒩 : Set (Dm g n), 𝒩.Finite ∧
  ∀ (x : Y g n) (ξ' : Cd g M n → ℂ) (k : Fld) [NumberField k] (y : Cd g M n → k), x.1 ∈ siegel g → zt M ∈ k →
    (∀ i, (y i : ℂ) = co M x i) → (∀ i, ξ' i ∈ k) →
    Wt k (fun O => Mov (co M x) ξ' O ∧ (ξ' ≠ co M x ∨ Bad ξ' O)) (ht y / A + A ^ c) ∨
      ID M 𝒩 ξ' ∧ NB M (A ^ c) (co M x) ξ'
def LC : Prop := ∀ g n, Lev fun M => ∃ c : ℕ, ∀ (x : Y g n) (k : Fld) [NumberField k] (y : Cd g M n → k),
  x.1 ∈ siegel g → (∀ i, (y i : ℂ) = co M x i) → Small x ((Module.finrank ℚ k + ht y + 2) ^ c)
def ArithmeticDef2 : Prop := DISC → HB → ArithmeticDef5 → LC → ArithmeticDef1

def SZ1 : Prop := ∀ g, Lev fun M => ∃ C : ℝ, ∀ τ ∈ siegel g, ∀ (k : Fld) [NumberField k] (y : LevelCharacteristic g M × LevelCharacteristic g M → k),
  zt M ∈ k → (∀ c, (y c : ℂ) = thetaNull₂ M τ c.1 / thetaNull₂ M τ c.2) → ht y ≤ C * (lrd k + Module.finrank ℚ k)
def MarkP (σ : ℂ ≃+* ℂ) (τ τ' : Pt g) (u : ℕ → Mat g ℤ) (p p' : SymplecticIndex g → ℝ) (c : ℕ → SymplecticIndex g → ℤ) : Prop :=
  (∀ (N N' : ℕ) i, 0 < N' → N ∣ N' → (N : ℤ) ∣ c N i - c N' i) ∧ ∀ (N N' : ℕ) (j : ℤ), 0 < N' → 2 * N ^ 2 ∣ N' → ∃ s : ℂ, s ≠ 0 ∧ ∀ a : SymplecticIndex g → ℤ,
    σ (thz τ (fun i => (a i : ℚ) / N) (per τ fun i => j * p i / N)) =
      s * thz τ' (fun i => ((u N' *ᵥ a) i : ℚ) / N) (per τ' fun i => j * (p' i + c N' i) / N)
def ArithmeticDef4 : Prop := ∀ g σ (τ τ' : Pt g) u, Mark σ τ τ' u → (∀ p, ∃ p' c, MarkP σ τ τ' u p p' c) ∧
  (∀ p p' c q q' e, MarkP σ τ τ' u p p' c → MarkP σ τ τ' u q q' e → MarkP σ τ τ' u (p + q) (p' + q') (c + e)) ∧
  ∀ (φ φ' : Mat g ℤ) p p' c, cx τ * toR (toQ φ) = toR (toQ φ) * cx τ → Link u u (toQ φ) (toQ φ') →
    MarkP σ τ τ' u p p' c → MarkP σ τ τ' u (toR (toQ φ) *ᵥ p) (toR (toQ φ') *ᵥ p') fun N => φ' *ᵥ c N
def Rat' (M : ℕ) (k : Fld) (τ : Pt g) (p : SymplecticIndex g → ℝ) : Prop := ∀ c c', xc M τ p c / xc M τ p c' ∈ k
def NT : Prop := ∀ g, Lev fun M => ∃ c : ℕ, ∀ τ ∈ siegel g, ∀ (k : Fld) [NumberField k] (y : LevelCharacteristic g M × LevelCharacteristic g M → k),
  zt M ∈ k → (∀ c, (y c : ℂ) = thetaNull₂ M τ c.1 / thetaNull₂ M τ c.2) → ∃ (G : AddSubgroup (SymplecticIndex g → ℝ)) (q : (SymplecticIndex g → ℝ) → ℝ),
    (∀ p, Rat' M k τ p → p ∈ G) ∧ (∀ p ∈ G, 0 ≤ q p ∧ ∀ p' ∈ G, q (p + p') + q (p - p') = 2 * q p + 2 * q p') ∧
    (∀ p (z : LevelCharacteristic g M × LevelCharacteristic g M → k), (∀ c, (z c : ℂ) = xc M τ p c.1 / xc M τ p c.2) → q p ≤ ht z + c * (ht y + 1)) ∧
    (∀ φ : Mat g ℤ, cx τ * toR (toQ φ) = toR (toQ φ) * cx τ → ∀ p ∈ G, toR (toQ φ) *ᵥ p ∈ G ∧
      q (toR (toQ φ) *ᵥ p) ≤ -((φ * J (Fin g) ℤ * φᵀ * J (Fin g) ℤ).trace : ℝ) * q p) ∧
    ∀ p ∈ G, q p * (Module.finrank ℚ k + ht y + 2) ^ c < 1 → ∃ (e : ℕ) (l : SymplecticIndex g → ℤ), 0 < e ∧
      (e : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ c ∧ (e : ℝ) • p = fun i => (l i : ℝ)

end HypothesesPart1.AR
