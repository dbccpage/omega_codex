import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.Constants

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Equiv Filter Topology Metric

structure Rough (L : Lin) (T : Type*) where
  values : Finset T
  part : T → L.Sub Unit

variable {K L : Lin} {T U G : Type*}

def Within [Ranked L] [PseudoMetricSpace T] (ε : ℝ) (v w : Set T → L.Sub Unit) : Prop :=
  ∀ V, IsClosed V → exc (v V) (w (cthickening ε V)) ≤ ε ∧ exc (w V) (v (cthickening ε V)) ≤ ε

namespace Rough

open Classical in
def event (v : Rough L T) (V : Set T) : L.Sub Unit := {t ∈ v.values | t ∈ V}.sup v.part

instance : CoeFun (Rough L T) fun _ => Set T → L.Sub Unit := ⟨event⟩

def ErrorLe [Ranked L] (v : Rough L T) (δ : ℝ) : Prop := ∑ t ∈ v.values, rk (v.part t) ≤ 1 + δ ∧ 1 - δ ≤ rk (v.values.sup v.part)

@[simps] def image [Ranked K] [Ranked L] (v : Rough K T) (φ : Emb K L) : Rough L T := ⟨v.values, fun t => φ (v.part t)⟩

@[simps] def prod (v : Rough L T) (w : Rough L U) : Rough L (T × U) := ⟨v.values ×ˢ w.values, fun p => v.part p.1 ⊓ w.part p.2⟩

variable [Sited L] [Group G]

def ratio (u : Rough L G) (g : Perm Site) (V : Set G) : L.Sub Unit := u.prod (u.image (perm g)) {p | p.1 * p.2⁻¹ ∈ V}

structure IsCocycle [Dist G] (c : Rough L G) (δ : ℝ) (S : Set Site) (g : Perm Site) : Prop where
  countable : S.Countable
  disjoint : Disjoint S (g '' S)
  «on» : ∀ t ∈ c.values, On (S ∪ g '' S) (c.part t)
  error : c.ErrorLe δ
  mul (h k : Perm Site) : (∀ s ∈ S, h s = g s ∧ k s = s ∧ h (g s) = k (g s)) →
    1 - δ ≤ rk ((c.prod (c.image (perm h))).prod (c.image (perm k)) {p | dist (p.1.1 * p.1.2) p.2 ≤ δ})

end Rough

def TheoremB : Prop := ∀ (G : Type) [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
  NoSmallSubgroups G → ∀ ε > 0, ∃ δ > 0, ∀ (K : Lin) [Tensor K] [Complete K], Rich K → ∀ (c : Rough K G) S g, c.IsCocycle δ S g →
    (∃ (E : Extension K) (H : Subgroup G) (ρ : Action H E.Ω) (u : Rough E.Ω G), IsClosed (H : Set G) ∧ ρ.Faithful ∧ ρ.fixed = E.j.range ∧
      HasNoNewConstants E.j ∧ (∀ t, On S (u.part t)) ∧ u.ErrorLe ε ∧ Within ε (c.image E.j.toEmb) (u.ratio g)) ∧
    ∃ (c' : Label K G) (S' : Set Site) (g' : Perm Site), (∀ s ∈ S, s ∈ S' ∧ g s = g' s) ∧ c'.IsCocycle S' g' ∧ Within ε c c'

def SeparablyClosed (K : Lin) [Tensor K] [Complete K] : Prop := ∀ E : Extension K, E.j.range.IsGalois → E.j.Surjective

structure Closure (K : Lin) [Tensor K] [Complete K] extends Extension K where
  largest : j.IsLargest
  Γ : Type
  [group : Group Γ]
  [topology : TopologicalSpace Γ]
  [topologicalGroup : IsTopologicalGroup Γ]
  [compact : CompactSpace Γ]
  [t2 : T2Space Γ]
  ρ : Action Γ Ω
  faithful : ρ.Faithful
  fixed : ρ.fixed = j.range

attribute [instance] Closure.group Closure.topology Closure.topologicalGroup Closure.compact Closure.t2

def GaloisGroupOfUltraproduct : Prop := ∀ {I : Type} (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (K : I → Lin) [∀ i, Tensor (K i)] [∀ i, Complete (K i)],
  (∀ i, Rich (K i)) → ∀ (C : ∀ i, Closure (K i)) (L Ω : Lin) [Tensor L] [Complete L] [Tensor Ω] [Complete Ω]
    (Λ : SitedUltraproduct 𝒰 K L) [Λ.Termwise] (Λ' : SitedUltraproduct 𝒰 (fun i => (C i).Ω) Ω) [Λ'.Termwise] (D : Closure L),
    ∃ (τ : SitedFieldEmbedding D.Ω Ω) (a : (∀ i, (C i).Γ) →* D.Γ),
      (∀ (ι : Type) [Finite ι] (X : ∀ i, (K i).Sub ι), Families.supported K X → τ (D.j (Λ.lim X)) = Λ'.lim fun i => (C i).j (X i)) ∧
      (∀ γ (ι : Type) [Finite ι] (Y : D.Ω.Sub ι) X, Families.supported _ X → τ Y = Λ'.lim X →
        τ (D.ρ (a γ) Y) = Λ'.lim fun i => (C i).ρ (γ i) (X i)) ∧ DenseRange a ∧
      ∀ (G : Type) [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G], NoSmallSubgroups G →
        (∀ φ : D.Γ →ₜ* G, ∃ ψ : ∀ i, (C i).Γ →ₜ* G, ∀ γ, Tendsto (fun i => ψ i (γ i)) 𝒰 (𝓝 (φ (a γ)))) ∧
        ∀ ψ : ∀ i, (C i).Γ →ₜ* G, ∃ φ : D.Γ →ₜ* G, ∀ γ, Tendsto (fun i => ψ i (γ i)) 𝒰 (𝓝 (φ (a γ)))

def UltraproductSeparablyClosed : Prop := ∀ {I : Type} (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (K : I → Lin) [∀ i, Tensor (K i)]
  [∀ i, Complete (K i)], (∀ i, Rich (K i)) → ∀ (L : Lin) [Tensor L] [Complete L] (Λ : SitedUltraproduct 𝒰 K L) [Λ.Termwise],
    (∀ i, SeparablyClosed (K i)) → SeparablyClosed L

end GaussianFoundations.Nullstellensatz
