import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Marks
import Gln.Reciprocity.FontaineMazur.Ground.Limit.Pairing
import Gln.Reciprocity.FontaineMazur.Extension.BaseChange.Filtration

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open scoped NNReal

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {K : Type} [Group K] [CompactGroup K] {α : Type*}

structure IsFamily (x : ℝ → RealFiltration G.Sub) : Prop where
  sq : ∀ ε > (0 : ℝ), ∃ R : ℝ≥0, ∀ᶠ u in atTop, dist (x u) ((x u).truncate R) ≤ ε
  height : ∃ h : ℝ, ∀ᶠ u in atTop, HtLE (x u) (h * exp u)

inductive Follows (G : Ground Λ) (x : α → ℝ → RealFiltration G.Sub) :
    ∀ {Λ' : DepthSpace} (G' : Ground Λ'), DepthHom Λ Λ' → (α → ℝ → RealFiltration G'.Sub) → Prop
  | first {Λ' : DepthSpace} {G' : Ground Λ'} {ι : Type} {c : Scales ι} {D : c.DepthLimit (fun _ => Λ) Λ'} {x'} (isFar : c.IsFar)
    (L : c.GroundLimit D (fun _ => G) G') (lim : ∀ a u, L.FiltLim (fun i => x a (u + log (c.factor i))) (x' a u)) :
    Follows G x G' D.hom x'
  | far {Λ' Λ'' : DepthSpace} {G' : Ground Λ'} {G'' : Ground Λ''} {φ x' x''} {ι : Type} {c : Scales ι}
    {D : c.DepthLimit (fun _ => Λ') Λ''} (before : Follows G x G' φ x') (isFar : c.IsFar) (L : c.GroundLimit D (fun _ => G') G'')
    (lim : ∀ a u, L.FiltLim (fun i => x' a (u + log (c.factor i))) (x'' a u)) : Follows G x G'' (D.hom.comp φ) x''
  | extend {Λ' Λ'' : DepthSpace} {G' : Ground Λ'} {G'' : Ground Λ''} {φ ψ x'} (before : Follows G x G' φ x')
    (e : G'.Extension G'' ψ) : Follows G x G'' (ψ.comp φ) fun a u => e.filt (x' a u)

structure IsFineSeq (l : Filter ℝ) (𝓠 : Filter ℕ) {Γ : ℕ → Type} [∀ n, Group (Γ n)] [∀ n, Fintype (Γ n)] [∀ n, SheetGroup (Γ n)]
    {law : ∀ n, Cover.FrobeniusLaw (Γ n)} (W : ∀ n, Cover.Places P (law n)) (x : ∀ n, Γ n → ℝ → RealFiltration G.Sub) : Prop where
  sq : ∀ ε > (0 : ℝ), ∃ R : ℝ≥0, ∀ᶠ n in atTop, ∀ γ, ∀ᶠ u in l, dist (x n γ u) ((x n γ u).truncate R) ≤ ε
  dist_le : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ γ, ∃ r > (0 : ℝ), ∀ᶠ u in l, ∀ v ∈ Icc u (u + r), dist (x n γ u) (x n γ v) ≤ ε
  defect_le : ∀ ε > (0 : ℝ), ∃ Q ∈ 𝓠, ∀ᶠ n in atTop, ∃ θ > (0 : ℝ), ∀ᶠ p : ℕ in atTop, p ∈ Q → p.Prime → ∀ γ, ∀ᶠ u in l,
    ∑ g, defect ((θ * exp u) • (W n).above p {g}) (x n γ u) (x n (g * γ) (u + log p)) ≤ ε * (θ * exp u * log p)

def gridFilt {L : Type*} [CompleteMetricLattice L] (s : ℝ≥0) (c : ℝ) (N : ℕ) (A : ℕ → L) : RealFiltration L :=
  (s • runningSum (fun k => RealFiltration.indicator (A k)) N).translate c

namespace Frobenius

variable (V : Frobenius P K)

def IsCoverFilt (y : K → ℝ → RealFiltration G.Sub) : Prop := ∀ a, V.IsCoverFun fun κ u => (y κ u).step a

def FiltCongruent (q : Filter ℕ) (y : K → ℝ → RealFiltration G.Sub) : Prop :=
  V.CongruentFor (fun δ (a b : RealFiltration G.Sub) => defect δ a b + defect δ b a) q y

variable (G) in
structure IsOver {Γ : Type} [Group Γ] [SheetGroup Γ] {law : Cover.FrobeniusLaw Γ} (W : Cover.Places P law) (f : K →* Γ) : Prop where
  continuous : Continuous f
  onto : Function.Surjective f
  tendsto : ∀ γ, Tendsto (fun p : ℕ => ‖V.above p (f ⁻¹' {γ}) - W.above p {γ}‖ / log p) atTop (𝓝 0)
  separates : ∀ p, law.Good p → V.Separates G p {k | f k ≠ 1}
  above_eq : ∀ p, law.Good p → V.Separates G p {1}ᶜ → ∀ γ, V.above p (f ⁻¹' {γ}) = W.above p {γ}

end Frobenius

end FontaineMazurTheory.Monodromy
