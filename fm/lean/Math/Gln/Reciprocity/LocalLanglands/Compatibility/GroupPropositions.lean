import Gln.Reciprocity.LocalLanglands.Compatibility.Interface

open NumberField Filter Matrix Complex RamanujanSelberg
open scoped Classical ComplexConjugate Topology Pointwise

noncomputable section
namespace LocalLanglandsTheory

def Datum.IsChar (D : Datum) {K : Type} [Field K] (ε : K →+* Qb) (n : ℕ) (f : D.Z → ℂ) : Prop :=
  ∃ ρ : D.Z → Mat n, D.IsRep ε ρ ∧ ∀ g, D.H ε g → (ρ g).trace = f g
def Datum.MemWeilGroup (D : Datum) (p : Nat.Primes) (x : D.Z) (σ : GQ) : Prop := ∃ m, Deg (D.prime p x) p σ m

structure WeilFacts (D : Datum) : Prop where
  max : ∀ p x, (D.prime p x).IsMaximal ∧ ((p : ℕ) : 𝓞 Qb) ∈ D.prime p x
  onto : ∀ P : Ideal (𝓞 Qb), P.IsMaximal → ∃ p x, D.prime p x = P
  move : ∀ p x y, D.prime p (x * y) = (D.gal y)⁻¹ • D.prime p x
  conjugation₂ : ∀ p x y σ c, D.loc p (x * y) ((D.gal y)⁻¹ * σ * D.gal y) c = y⁻¹ * D.loc p x σ c * y
  one : ∀ p x, D.loc p x 1 1 = 1
  mul : ∀ p x σ τ c c', D.MemWeilGroup p x σ → D.MemWeilGroup p x τ → D.loc p x (σ * τ) (c * c') = D.loc p x σ c * D.loc p x τ c'
  gal : ∀ p x σ c, D.MemWeilGroup p x σ → D.gal (D.loc p x σ c) = σ
  cont : ∀ p x σ, Continuous (D.loc p x σ)
  inW : ∀ (K : Type) [Field K] [NumberField K] (ε : K →+* Qb) v p x σ m, D.Weil ε v p x σ m → D.MemWeilGroup p x σ ∧ ∀ c, D.H ε (D.loc p x σ c)
  ex : ∀ (K : Type) [Field K] [NumberField K] (ε : K →+* Qb) v m, ∃ p x σ, D.Weil ε v p x σ m
  isOpen : ∀ (K : Type) [Field K] [NumberField K] (ε : K →+* Qb), IsOpen {g | D.H ε g}
  galCont : Continuous D.gal
  smooth : ∀ (K : Type) [Field K] [NumberField K] (ε : K →+* Qb) n (ρ : D.Z → Mat n) p x, D.IsRep ε ρ → ∃ N : IntermediateField ℚ Qb, FiniteDimensional ℚ N ∧
    ∀ σ, Deg (D.prime p x) p σ 0 → σ ∈ N.fixingSubgroup → ρ (D.loc p x σ 1) = 1
  embOnto : ∀ e : Qb →+* ℂ, ∃ x, e = D.e.comp (D.gal x : Qb →+* Qb)
  real : ∀ (K : Type) [Field K] [NumberField K] (ε : K →+* Qb) x, D.H ε (x⁻¹ * D.j * x) ↔ ComplexEmbedding.IsReal (D.emb ε x)
  embEq : ∀ (K : Type) [Field K] [NumberField K] (ε : K →+* Qb) x y, D.H ε (x⁻¹ * y) ↔ D.emb ε x = D.emb ε y
  embAll : ∀ (K : Type) [Field K] [NumberField K] (ε : K →+* Qb) τ, ∃ x, D.emb ε x = τ
def St_weil : Prop := ∀ D, WeilFacts D

structure RepFacts (D : Datum) {K : Type} [Field K] (ε : K →+* Qb) : Prop where
  add : ∀ n m f g, D.IsChar ε n f → D.IsChar ε m g → D.IsChar ε (n + m) (f + g)
  mul : ∀ n m f g, D.IsChar ε n f → D.IsChar ε m g → D.IsChar ε (n * m) (f * g)
  inv : ∀ n f, D.IsChar ε n f → D.IsChar ε n (fun g => f g⁻¹) ∧ (∀ g, D.H ε g → f g⁻¹ = conj (f g)) ∧ ∀ g h, D.H ε g → D.H ε h → f (h⁻¹ * g * h) = f g
  ind : ∀ (E : Type) [Field E] (ε' : E →+* Qb) (T : Type) [Fintype T] (y : T → D.Z) n f, IsOpen {g | D.H ε' g} → (∀ g, D.H ε' g → D.H ε g) → (∀ t, D.H ε (y t)) →
    (∀ g, D.H ε g → ∃! t, D.H ε' ((y t)⁻¹ * g)) → D.IsChar ε' n f →
    D.IsChar ε (Fintype.card T * n) fun g => ∑ t, if D.H ε' ((y t)⁻¹ * g * y t) then f ((y t)⁻¹ * g * y t) else 0
  ker : ∀ n (ρ : D.Z → Mat n) g, D.IsRep ε ρ → D.H ε g → (ρ g).trace = n → ρ g = 1
  irr : ∀ n (ρ : D.Z → Mat n), D.IsRep ε ρ → ((∀ V : Submodule ℂ (Fin n → ℂ), (∀ g, D.H ε g → ∀ y ∈ V, ρ g *ᵥ y ∈ V) → V = ⊥ ∨ V = ⊤) ↔
    ¬ ∃ a b f g, 0 < a ∧ 0 < b ∧ D.IsChar ε a f ∧ D.IsChar ε b g ∧ ∀ h, D.H ε h → (ρ h).trace = f h + g h)
def St_reps : Prop := ∀ (D : Datum) (K : Type) [Field K] (ε : K →+* Qb), RepFacts D ε

def Diag (c : SU2) (t : ℂ) : Prop := c.val = !![t, 0; 0, conj t]
def St_circle : Prop := (∀ t : ℂ, ‖t‖ = 1 ↔ ∃ c, Diag c t) ∧ (∀ c : SU2, ∃ b d t, Diag d t ∧ c = b * d * b⁻¹) ∧
  (∀ (s : Finset ℤ) (a : ℤ → ℂ), (∀ t : ℂ, ‖t‖ = 1 → ∑ m ∈ s, a m * t ^ m = 0) → ∀ m ∈ s, a m = 0) ∧
  ∀ (Γ : Type) [Group Γ] (n : ℕ) (ρ : Γ × SU2 →* Mat n), (∀ g, (ρ g)ᴴ * ρ g = 1) → (Continuous fun c => ρ (1, c)) →
    ∃ (s : Finset ℤ) (d : ℤ → ℕ) (r : ∀ m, Γ →* Mat (d m)), (∀ m g, (r m g)ᴴ * r m g = 1) ∧ (∀ m g, ρ (g, 1) = 1 → r m g = 1) ∧
      ∀ g c t, Diag c t → (ρ (g, c)).trace = ∑ m ∈ s, (r m g).trace * t ^ m

def segmentPointCount (q : ℝ) (b : Multiset (ℂ × ℕ)) (s : ℂ) : ℕ :=
  (b.map fun y => ((Finset.range (y.2 + 1)).filter fun i : ℕ => (q : ℂ) ^ s = y.1 * (q : ℂ) ^ ((i : ℂ) - (y.2 : ℂ) / 2)).card).sum
def ratio (F : ℂ → ℂ) (s : ℂ) : ℂ := F s / conj (F (1 - conj s))
def GammaRealQuotient (μ : Multiset ℂ) (s : ℂ) : ℂ := (μ.map fun x => (Gammaℝ (s + x))⁻¹ / (Gammaℝ (1 - s + conj x))⁻¹).prod
def HasDiv (f : ℂ → ℂ) (d : ℂ → ℤ) : Prop := MeromorphicOn f Set.univ ∧ ∀ s, meromorphicOrderAt f s = d s
def Per (p : ℕ) (d : ℂ → ℤ) : Prop := (∀ s, d (s + 2 * Real.pi * I / Real.log p) = d s) ∧ ∃ X : Finset ℂ, ∀ s, d s ≠ 0 → (p : ℂ) ^ s ∈ X

def St_seg : Prop := ∀ (q : ℝ) (b : Multiset (ℂ × ℕ)), 1 < q → (∀ y ∈ b, ‖y.1‖ = 1) →
  HasDiv (ratio (euler q b)) (fun s => segmentPointCount q b s - segmentPointCount q b (s - 1)) ∧ (∃ B : ℝ, ∀ s, segmentPointCount q b s ≠ 0 → |s.re| ≤ B) ∧
  (∀ p f : ℕ, p.Prime → 0 < f → q = p ^ f → Per p fun s => segmentPointCount q b s) ∧
  (∀ b' : Multiset (ℂ × ℕ), (∀ y ∈ b', ‖y.1‖ = 1) → segmentPointCount q b = segmentPointCount q b' → b = b') ∧
  ∀ w : Multiset (ℂ × ℤ), (∀ y ∈ w, y.1 ≠ 0) → (∀ (j : ℕ) (t : ℂ), ‖t‖ = 1 → (w.map fun y => y.1 ^ (j + 1) * t ^ y.2).sum =
      (b.map fun y => y.1 ^ (j + 1) * ∑ i ∈ Finset.range (y.2 + 1), t ^ i * conj t ^ (y.2 - i)).sum) →
    (∀ s, segmentPointCount q b s = (w.filter fun y => (q : ℂ) ^ s = y.1 * (q : ℂ) ^ (-(y.2 : ℂ) / 2)).card) ∧ ((∀ y ∈ w, y.2 = 0) → b = w.map fun y => (y.1, 0))
def St_sep : Prop := (∀ (S : Finset ℕ) (d : ℕ → ℂ → ℤ) (h : ℂ → ℤ) (B : ℝ), (∀ p ∈ S, p.Prime ∧ Per p (d p)) → (∀ s, h s ≠ 0 → |s.im| ≤ B) →
    (∀ s, ∑ p ∈ S, d p s + h s = 0) → (∀ p ∈ S, d p = 0) ∧ h = 0) ∧
  (∀ (p : ℕ) (ι : Type) (S : Finset ι) (d : ι → ℂ → ℤ), p.Prime → (∀ u ∈ S, Per p (d u)) →
    (∀ (r : ι → ℚ) s, ∑ u ∈ S, d u (s + 2 * Real.pi * I / Real.log p * r u) = 0) → ∀ u ∈ S, d u = 0) ∧
  ∀ (d : ℂ → ℤ) (B : ℝ), (∀ s, d (s - 1) = d s) → (∀ s, d s ≠ 0 → |s.re| ≤ B) → d = 0
def St_gamma : Prop := (∀ μ : Multiset ℂ, ∃ (d : ℂ → ℤ) (B : ℝ), HasDiv (GammaRealQuotient μ) d ∧ ∀ s, d s ≠ 0 → |s.im| ≤ B) ∧
  (∀ (μ μ' : Multiset ℂ) d, (∀ x ∈ μ, 0 ≤ x.re) → (∀ x ∈ μ', 0 ≤ x.re) → HasDiv (GammaRealQuotient μ) d → HasDiv (GammaRealQuotient μ') d → μ = μ') ∧
  (∀ s : ℂ, (Gammaℝ s)⁻¹ * (Gammaℝ (s + 1))⁻¹ = (Gammaℂ s)⁻¹) ∧
  ∀ (h e : ℕ) (u : ℂ), (fun s => (I ^ ((h + 1 + e) % 2) * (Gammaℝ (s + (u + h / 2) + ((h + 1 + e) % 2 : ℕ)))⁻¹ / (Gammaℝ (1 - s - (u + h / 2) + ((h + 1 + e) % 2 : ℕ)))⁻¹) *
      (I ^ (e % 2) * (Gammaℝ (s + (u - h / 2) + (e % 2 : ℕ)))⁻¹ / (Gammaℝ (1 - s - (u - h / 2) + (e % 2 : ℕ)))⁻¹)) =ᶠ[codiscrete ℂ]
    fun s => I ^ (h + 1) * (Gammaℂ (s + u + h / 2))⁻¹ / (Gammaℂ (1 - s - u + h / 2))⁻¹
def St_two : Prop := ∀ (K : Type) [Field K] [NumberField K] (B : Pl K → ℂ → ℂ) μ T C η Λ, Completes B μ T C η Λ → Λ ≠ 0 →
  (∀ μ' T' C' η' Λ', Completes B μ' T' C' η' Λ' → Λ' ≠ 0) ∧ ∀ (L L' : Pl K → ℂ → ℂ) (f g Q γ : ℂ → ℂ) (x₀ : ℝ) (S : Finset (Pl K)), (∀ v, Differentiable ℂ (B v) ∧ Differentiable ℂ (L v) ∧ Differentiable ℂ (L' v) ∧ B v ≠ 0 ∧ L v ≠ 0 ∧ L' v ≠ 0) →
  Differentiable ℂ f → Differentiable ℂ g → Differentiable ℂ Q → Q ≠ 0 →
  (∀ s : ℂ, x₀ < s.re → ∃ a a', HasProd (fun v => (L v s)⁻¹) a ∧ f s = Q s * a ∧ HasProd (fun v => (L' v s)⁻¹) a' ∧ g s = Q (1 - s) * a') →
  (f =ᶠ[codiscrete ℂ] fun s => γ s * g (1 - s)) → (∀ v ∉ S, L v = B v ∧ L' v = fun s => conj (B v (conj s))) →
  (fun s => η * (C : ℂ) ^ (1 / 2 - s) * GammaRealQuotient μ s * ∏ v ∈ S, ratio (B v) s) =ᶠ[codiscrete ℂ] fun s => γ s * ∏ v ∈ S, L v s / L' v (1 - s)

end LocalLanglandsTheory
