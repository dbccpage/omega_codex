import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Defs

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

class CompactGroup (K : Type) [Group K] extends MetricSpace K, MeasureSpace K where
  [compactSpace : CompactSpace K]
  [borelSpace : BorelSpace K]
  [isTopologicalGroup : IsTopologicalGroup K]
  [isometricLeft : IsIsometricSMul K K]
  [isometricRight : IsIsometricSMul Kᵐᵒᵖ K]
  [isProbabilityMeasure : IsProbabilityMeasure (volume : Measure K)]
  [isHaarMeasure : (volume : Measure K).IsHaarMeasure]
  [isInvInvariant : (volume : Measure K).IsInvInvariant]

attribute [instance 50] CompactGroup.toMetricSpace CompactGroup.toMeasureSpace CompactGroup.compactSpace
  CompactGroup.borelSpace CompactGroup.isTopologicalGroup CompactGroup.isometricLeft CompactGroup.isometricRight
  CompactGroup.isProbabilityMeasure CompactGroup.isHaarMeasure CompactGroup.isInvInvariant

instance (priority := 50) instIsMulRightInvariantVolume_reciprocity {K : Type} [Group K] [CompactGroup K] : (volume : Measure K).IsMulRightInvariant := by
  rw [← Measure.inv_eq_self (volume : Measure K)]; infer_instance

variable {Λ : DepthSpace} {G : Ground Λ} (P : PrimeDepths Λ) {X Y K : Type} [MetricSpace X] [MeasurableSpace X]
  [MetricSpace Y] [Group K] [CompactGroup K]

section Marks

variable (𝓜 : Filter (Set X → ℝ → G.Sub))

structure IsMoving (𝔪 : Measure X) : Prop where
  neBot : 𝓜.NeBot
  tame : ∀ ⦃Ω⦄, MeasurableSet Ω → Fine P ⊤ ⊥ 𝓜 fun Z => Z Ω
  tendsto_val : ∀ ⦃Ω⦄, MeasurableSet Ω → Tendsto (fun i => val (i.1 Ω i.2)) (𝓜 ×ˢ (⊤ : Filter ℝ)) (𝓝 (𝔪.real Ω))
  tendsto_inter : ∀ ⦃Ω Ω'⦄, MeasurableSet Ω → MeasurableSet Ω' →
    Tendsto (fun i => dist (i.1 (Ω ∩ Ω') i.2) (i.1 Ω i.2 ⊓ i.1 Ω' i.2)) (𝓜 ×ˢ (⊤ : Filter ℝ)) (𝓝 0)

def Relates (rel : X → X → Y) : Prop :=
  ∀ ⦃A B A' B' : Set X⦄, IsClosed A → IsClosed B → IsClosed A' → IsClosed B' →
    Disjoint (image2 rel A B) (image2 rel A' B') → ∀ ε > (0 : ℝ), ∀ᶠ Z in 𝓜 ×ˢ 𝓜, ∀ c : ℝ,
    ∃ R : ℝ → G.Sub, Invariant P ⊤ univ ε R ∧ ∀ u,
      relVal (G.tensor.left (Z.1 A u) ⊓ G.tensor.right (Z.2 B (u + c))) (R u) ≤ ε ∧
      relVal (R u) (G.tensor.left (Z.1 A'ᶜ u) ⊔ G.tensor.right (Z.2 B'ᶜ (u + c))) ≤ ε

def directIntegral (Z : Set X → ℝ → G.Sub) (r : SimpleFunc X X) (y : X → ℝ → G.Sub) (u : ℝ) : G.Sub :=
  r.range.sup fun x => G.tensor.left (Z (r ⁻¹' {x}) u) ⊓ G.tensor.right (y x u)

def Integrates (y : X → ℝ → G.Sub) : Prop :=
  ∀ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ r : SimpleFunc X X, (∀ x, dist (r x) x ≤ ρ) →
    ∀ᶠ Z in 𝓜, Invariant P ⊤ univ ε (directIntegral Z r y)

def Separated (q : Filter ℕ) : Prop :=
  ∀ ⦃Ω⦄, MeasurableSet Ω → ∀ ε > (0 : ℝ), ∀ᶠ Z in 𝓜, ∀ᶠ p : ℕ in q, ∀ u, ∀ t > (0 : ℝ),
    contact (t • P p) (Z Ω u) (Z Ωᶜ u) ≤ ε * (t * log p)

structure IsNormal (𝓠 : Filter ℕ) (𝔪 : Measure X) (A : X → ℝ → G.Sub) : Prop where
  isometry : ∀ u, Isometry (A · u)
  algebraic : ∀ x, Algebraic P ⊤ 𝓠 (A x)
  moving : IsMoving P 𝓜 𝔪
  relates : Relates P 𝓜 dist
  integrates : Integrates P 𝓜 A

end Marks

variable (K) in
structure Frobenius where
  law : ℕ → Measure K
  law_univ : ∀ p, law p univ = if p.Prime then 1 else 0
  chart : ∀ p : ℕ, Chart Λ ((log p).toNNReal • law p)
  chart_one : ∀ p, chart p 1 = P p

namespace Frobenius

variable {P} (V : Frobenius P K) [SMul K X]

instance (p : ℕ) : IsFiniteMeasure (V.law p) := ⟨by rw [V.law_univ]; split_ifs <;> simp⟩

def above (p : ℕ) (C : Set K) : Λ := V.chart p (C.indicator 1)

def Near (V' : Frobenius P K) : Prop :=
  ∀ ⦃C C' : Set K⦄, IsClosed C → IsClosed C' → Disjoint C C' →
    Tendsto (fun p : ℕ => size (V.above p C ⊓ V'.above p C') / log p) atTop (𝓝 0)

def Moves (q : Filter ℕ) (𝓜 : Filter (Set X → ℝ → G.Sub)) : Prop :=
  ∀ ⦃C : Set K⦄ ⦃Ω Ω' : Set X⦄, IsClosed C → IsClosed Ω → IsOpen Ω' → (∀ g ∈ C, ∀ x ∈ Ω, g • x ∈ Ω') →
    ∀ ε > (0 : ℝ), ∀ᶠ Z in 𝓜, ∃ θ > (0 : ℝ), ∀ᶠ p : ℕ in q, ∀ u,
      lengthMod ((θ * exp u) • V.above p C) (Z Ω u) (Z Ω' (u + log p)) ≤ ε * (θ * exp u * log p)

def CongruentFor {α : Type*} (cost : Λ → α → α → ℝ) (q : Filter ℕ) (y : X → ℝ → α) : Prop :=
  ∀ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ η > (0 : ℝ), ∃ θ > (0 : ℝ), ∀ᶠ p : ℕ in q, ∀ (u : ℝ) (g : K) (x : X), ∀ t ∈ Icc 0 (θ * exp u),
    ∀ d ∈ Icc 0 (V.above p (Metric.closedBall g ρ)),
      cost (t • d) (y x u) (y (g • x) (u + log p)) ≤ t * (ε * size d + η * log p)

def Congruent (q : Filter ℕ) (y : X → ℝ → G.Sub) : Prop :=
  V.CongruentFor (fun δ (S T : G.Sub) => dist (S.red δ) (T.red δ)) q y

structure IsCoverFun (y : X → ℝ → G.Sub) : Prop where
  continuous : UniformEquicontinuous fun u x => y x u
  tame : ∀ x, Tame P ⊤ (y x)
  congruent : V.Congruent atTop y

def support : Set K := {g | ∀ U ∈ 𝓝 g, ¬Tendsto (fun p => (V.law p).real U) atTop (𝓝 0)}

variable (G)

def Separates (p : ℕ) (N : Set K) : Prop :=
  ∀ η > (0 : ℝ), ∃ e : ℝ → Λ, (∀ u, e u ∈ Icc 0 (P p) ∧ (1 - η) * log p ≤ size (e u)) ∧
    ∀ k ∈ N, ∃ y : K → ℝ → G.Sub, V.IsCoverFun y ∧ ∃ c > (0 : ℝ), ∀ u, ∀ t > (0 : ℝ), ∀ d ∈ Icc 0 (e u),
      c * (t * size d) ≤ dist ((y 1 u).red (t • d)) ((y k u).red (t • d))

structure Generates (𝓠 : Filter ℕ) : Prop where
  thick : IsThick 𝓠
  tendsto_one : ∀ U ∈ 𝓝 (1 : K), Tendsto (fun p => (V.law p).real Uᶜ) (𝓠 ⊓ atTop) (𝓝 0)
  dense : Dense (Subgroup.closure V.support : Set K)

structure IsCover (𝓠 : Filter ℕ) : Prop extends V.Generates 𝓠 where
  marks : ∃ 𝓜 : Filter (Set K → ℝ → G.Sub), IsMoving P 𝓜 volume ∧ V.Moves atTop 𝓜

structure IsExactCover (𝓠 : Filter ℕ) : Prop extends V.Generates 𝓠 where
  marks : ∃ 𝓜 : Filter (Set K → ℝ → G.Sub), IsMoving P 𝓜 volume ∧ V.Moves atTop 𝓜 ∧
    ∀ p, p.Prime → V.Separates G p {1}ᶜ → Separated P 𝓜 (pure p) ∧ V.Moves (pure p) 𝓜

variable {G V} in
theorem IsExactCover.isCover {𝓠} (h : V.IsExactCover G 𝓠) : V.IsCover G 𝓠 :=
  ⟨h.1, h.marks.imp fun _ h => ⟨h.1, h.2.1⟩⟩

end Frobenius

end FontaineMazurTheory.Monodromy
