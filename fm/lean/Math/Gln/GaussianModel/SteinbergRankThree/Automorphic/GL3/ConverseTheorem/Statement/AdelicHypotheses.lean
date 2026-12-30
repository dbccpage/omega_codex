import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.Adeles

noncomputable section
namespace AutomorphicGLn.Statement.Adelic
open NumberField MeasureTheory ComplexConjugate Filter Topology

variable {k : Type} [Field k] [NumberField k] (F : Forms k) (V : ∀ n, F.Form → Submodule ℂ (G k n → ℂ)) (n : ℕ)

variable {n} in
structure IsInduced (χ : Fin n → ℤ × ℂ) (Φ : G k n → ℂ) : Prop extends IsSmooth Φ where
  isLocal : IsLocal none Φ
  borel (b : GL (Fin n) ℂ) (g) : b.1.BlockTriangular id → Φ (atInfinity b * g) =
    (∏ i, (b i i / ‖b i i‖) ^ (χ i).1 * (‖b i i‖ : ℂ) ^ ((χ i).2 + (n - 1 - 2 * i.1))) * Φ g

structure Meaning (σ : F.Form) : Prop where
  rank : V n σ ≠ ⊥ → F.rank σ = n
  cuspidal : ∀ φ ∈ V n σ, IsCuspidal φ
  stable : ∀ φ ∈ V n σ, (∀ a, right a φ ∈ V n σ) ∧ ∀ L, derivs L φ ∈ V n σ
  central : ∀ z ∈ scalars k n, ∃ c : ℂ, ∀ φ ∈ V n σ, right z φ = c • φ
  hecke (v j) : ∀ φ ∈ V n σ, Fixed (congruence n {v} 0) φ → hecke v j φ = heckeValue n v j (F.α σ v) • φ
  induced : ∀ φ ∈ V n σ, φ ≠ 0 → ∃ (χ : Fin n → ℤ × ℂ) (I : Module.End ℂ (G k n → ℂ)),
    Finset.univ.val.map χ = F.arch σ ∧ I φ ≠ 0 ∧ ∀ φ' ∈ V n σ, IsInduced χ (I φ') ∧
      (∀ a, I (right (atInfinity a) φ') = right (atInfinity a) (I φ')) ∧ ∀ L, I (derivs L φ') = derivs L (I φ')
  arch_le : ∀ x ∈ F.arch σ, |x.2.re| ≤ 1
  cond_lastRow (v : Place k) (l) : ∀ φ ∈ V n σ, φ ≠ 0 → Fixed (lastRow n v l) φ → ¬v.asIdeal ^ (l + 1) ∣ F.cond σ
  cond_level (v : Place k) (e) : ∀ φ ∈ V n σ, φ ≠ 0 → HasLevel e φ → ¬v.asIdeal ^ (n * e v + 1) ∣ F.cond σ

variable (k) in
def cusp : Set (G k n → ℂ) := {φ | IsCuspidal φ ∧ Fixed (scalars k n) φ}

structure IsDecomposition (pr : F.Form → Module.End ℂ (G k n → ℂ)) : Prop where
  mem (σ) : ∀ φ ∈ cusp k n, pr σ φ ∈ cusp k n ∩ V n σ
  right (σ a) : ∀ φ ∈ cusp k n, pr σ (right a φ) = right a (pr σ φ)
  derivs (σ L) : ∀ φ ∈ cusp k n, pr σ (derivs L φ) = derivs L (pr σ φ)
  orthogonal (σ τ) : σ ≠ τ → ∀ φ ∈ cusp k n ∩ V n σ, ∀ φ' ∈ cusp k n ∩ V n τ, petersson φ φ' = 0
  complete : ∀ φ ∈ cusp k n, Tendsto (fun s => eLpNorm (φ - ∑ σ ∈ s, pr σ φ) 2 (autMeasure k n .univ)) atTop (𝓝 0)

variable (k) in
def Sobolev : Prop := ∃ (d : ℕ) (c : ℝ), ∀ φ ∈ cusp k n, ∀ e, HasLevel e φ → ∀ A : NNReal,
  (∀ L ∈ words n d, eLpNorm (derivs L φ) 2 (autMeasure k n .univ) ≤ A) →
    ∀ g, ‖φ g‖ ≤ c * (e.prod fun v l => (ResidueFieldSize v : ℝ) ^ l) ^ d * A

def params (τ : Multiset (F.Form × ℝ)) (v : Place k) : Multiset ℂ :=
  τ.bind fun x => (F.α x.1 v).map (· * ((ResidueFieldSize v : ℝ) ^ (-x.2) : ℝ))

def exponents (τ : Multiset (F.Form × ℝ)) (ε : ℤˣ) : Multiset ℂ :=
  τ.bind fun x => (F.arch x.1).map fun y => (y.2 + (ε : ℤ) * y.1) / 2 + x.2

inductive Acts (Z : ℤˣ → ℕ → List (Lie n) →₀ ℂ) (e : Place k →₀ ℕ) :
    ((G k n → ℂ) → G k n → ℂ) → (Multiset (F.Form × ℝ) → ℂ) → Prop
  | hecke (v j) : e v = 0 → Acts Z e (hecke v j) fun τ => heckeValue n v j (params F τ v)
  | central (ε l) : Acts Z e (fun φ => (Z ε l).sum fun L c => c • derivs L φ) fun τ => (exponents F τ ε).esymm l
  | const (c : ℂ) : Acts Z e (c • ·) fun _ => c
  | add {T T' t t'} : Acts Z e T t → Acts Z e T' t' → Acts Z e (T + T') (t + t')
  | comp {T T' t t'} : Acts Z e T t → Acts Z e T' t' → Acts Z e (T ∘ T') (t * t')

def spectrum (e : Place k →₀ ℕ) : Set (Multiset (F.Form × ℝ)) := {τ | (τ.map fun x => F.rank x.1).sum = n ∧
  ∀ x ∈ τ, |x.2| ≤ n / 2 ∧ ∃ φ ∈ V (F.rank x.1) x.1, φ ≠ 0 ∧ HasLevel e φ}

def Plancherel : Prop := ∃ Z : ℤˣ → ℕ → List (Lie n) →₀ ℂ, (∀ ε l, ∀ L ∈ (Z ε l).support, L.length ≤ l) ∧
  ∀ (φ : G k n → ℂ) (e), IsSmooth φ → HasLevel e φ → (∀ γ ∈ global k n, ∀ g, φ (γ * g) = φ g) →
    (∃ C, IsCompact C ∧ ∀ g, φ g ≠ 0 → ∃ γ ∈ global k n, γ * g ∈ C) →
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (τ : X → spectrum F V n e), ∀ T t, Acts F n Z e T t →
      Measurable (fun x => t (τ x)) ∧ eLpNorm (T φ) 2 (quot (global k n) .univ) = eLpNorm (fun x => t (τ x)) 2 μ

def Distinguished (σ : F.Form) : Prop := ∃ φ ∈ cusp k n ∩ V n σ, period φ ≠ 0

def asaiEulerFactorInv (σ : F.Form) (v : Place k) (s : ℝ) : ℂ := open Classical in
  let x : ℝ := (below v : ℝ) ^ (-s)
  if bar v = v then ((F.α σ v).map (1 - · * (x : ℂ))).prod * (((F.α σ v).powersetCard 2).map (1 - ·.prod * (x : ℂ) ^ 2)).prod
  else ((tensor (F.α σ v) (F.α σ (bar v))).map (1 - · * (x : ℂ))).prod

variable (ψ : AddChar (Adele k) Circle) (T : Finset (Option (Place k)))

structure IsUnramifiedOutside : Prop where
  continuous : Continuous ψ
  global (x : k) : ψ (principal k x) = 1
  real : ∀ x ∈ realAdeles k, ψ x = 1
  infinite : none ∈ T
  full : ∀ v ∈ T, ∀ w, under w = under v → w ∈ T
  field (v : Place k) : some v ∉ T → ¬(below v : ℤ) ∣ discr k
  conductor (v : Place k) : some v ∉ T → ∀ x : Adele k, x.1 = 0 → (∀ w ≠ v, x.2 w = 0) →
    (Divides v 0 x ↔ ∀ y, Divides v 0 y → ψ (x * y) = 1)

variable {n}

def HasWhittaker (φ Φ : G k n → ℂ) : Prop :=
  Fixed (congruence n {v | some v ∉ T} 0) φ ∧ Set.EqOn (whittaker ψ φ) Φ (atPlaces n T)

def innerMeasure (v : Option (Place k)) : Measure (G k n) := kirillov (atPlaces n {v})

def periodMeasure (p : ℕ) : Measure (G k n) := kirillov (real k n ∩ atPlaces n {v | under v = p})

structure IsModel (σ : F.Form) (𝒲 : Option (Place k) → Submodule ℂ (G k n → ℂ)) : Prop where
  mem : ∀ v ∈ T, ∀ W ∈ 𝒲 v, IsSmooth W ∧ IsLocal v W ∧ (∀ a, right a W ∈ 𝒲 v) ∧
    ∀ u ∈ unipotent k n ∩ atPlaces n {v}, ∀ g, W (u * g) = generic ψ u * W g
  span : ∀ φ ∈ V n σ, Fixed (congruence n {v | some v ∉ T} 0) φ → ∃ Φ ∈ Submodule.span ℂ
    ((fun W => ∏ v ∈ T, W v) '' Set.pi T (𝒲 ·)), HasWhittaker ψ T φ Φ
  pure : ∀ W ∈ Set.pi T (𝒲 ·), ∃ φ ∈ V n σ, HasWhittaker ψ T φ (∏ v ∈ T, W v)
  inner : ∃ c : ℝ, 0 < c ∧ ∀ W ∈ Set.pi T (𝒲 ·), ∀ W' ∈ Set.pi T (𝒲 ·), ∀ φ ∈ V n σ, ∀ φ' ∈ V n σ,
    HasWhittaker ψ T φ (∏ v ∈ T, W v) → HasWhittaker ψ T φ' (∏ v ∈ T, W' v) →
    petersson φ φ' = c * ∏ v ∈ T, ∫ g, W v g * conj (W' v g) ∂innerMeasure v
  memLp : ∀ v ∈ T, ∀ W ∈ 𝒲 v, MemLp W 2 (innerMeasure v)
  period (P : Nat.Primes → Place k) : (∀ p, below (P p) = p) → ∃ (c : ℝ) (R : ℂ), 0 < c ∧
    Tendsto (fun s : ℝ => (s - 1) * ∏' p : {p // some (P p) ∉ T}, (asaiEulerFactorInv F σ (P p) s)⁻¹) (𝓝[>] 1) (𝓝 R) ∧
    ∀ W ∈ Set.pi T (𝒲 ·), ∀ φ ∈ V n σ, HasWhittaker ψ T φ (∏ v ∈ T, W v) →
      period φ = c * R * ∏ p ∈ T.image under, ∫ g, ∏ v ∈ T with under v = p, W v g ∂periodMeasure p
  integrable : ∀ W ∈ Set.pi T fun v => (𝒲 v : Set (G k n → ℂ)), ∀ p ∈ T.image under,
    Integrable (fun g => ∏ v ∈ T with under v = p, W v g) (periodMeasure p)
  split (v : Place k) : some v ∈ T → bar v ≠ v → ∀ W ∈ 𝒲 (some v), ∃ W' ∈ 𝒲 (some (bar v)), ∀ g ∈ real k n, W' g = conj (W g)

structure AdelicCuspFormHypotheses : Prop where
  meaning : ∀ n σ, Meaning F V n σ
  decomposition : ∀ n ≥ 2, ∃ pr, IsDecomposition F V n pr
  sobolev : ∀ n ≥ 2, Sobolev k n
  plancherel : ∀ n ≥ 1, Plancherel F V n
  selfDual : ∀ n σ, Odd n → Distinguished F V n σ →
    (∀ v, F.α σ (bar v) = (F.α σ v).map conj) ∧ (F.arch σ).map (fun x => (x.1, -x.2)) = F.arch σ
  models : ∀ n ψ T, IsUnramifiedOutside ψ T → ∃ 𝒜 : Multiset (ℤ × ℂ) → Submodule ℂ (G k n → ℂ), ∀ σ, F.IsRegular σ →
    Distinguished F V n σ → (∃ φ ∈ V n σ, φ ≠ 0 ∧ Fixed (congruence n {v | some v ∉ T} 0) φ) →
    ∃ 𝒲, 𝒲 none = 𝒜 (F.arch σ) ∧ IsModel F V ψ T σ 𝒲

end AutomorphicGLn.Statement.Adelic
