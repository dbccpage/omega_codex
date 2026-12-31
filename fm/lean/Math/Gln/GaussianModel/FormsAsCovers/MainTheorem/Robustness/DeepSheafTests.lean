import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.CutErrorBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.SubquotientDefect

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Ranks
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (sec)
open Language.Thick (coh)
section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R]

variable (𝒜) in
structure Kind where
  U : Set B
  (kill unit : Set (Axes.Form 𝒜))

namespace Kind
variable (κ : Kind 𝒜)

def Inverts (M : GrMod 𝒜 (Spaces R)) (a : G) : Prop := ∀ y ∈ κ.unit, IsIso (M.act (a - y.g) a y.x)

variable [Module ℝ G] (A : Rich 𝔸) (h : G)

structure Has (X : 𝔸.Mod R) : Prop where
  thick : Tendsto (fun θ : ℝ => thin κ.U h (θ • h) X) (𝓝[>] 0) (𝓝 0)
  kill : ∀ y ∈ κ.kill, sec y.cen y.g X = 0
  unit : ∀ y ∈ κ.unit, IsIso (sec y.cen y.g X)

structure Small : Prop where
  kill : ∀ y ∈ κ.kill, Dom A h y.g
  unit : ∀ y ∈ κ.unit, y.g ∈ A.nef

def gauge (θ : ℝ) (X : 𝔸.Mod R) : ℝ := thin κ.U h (θ • h) X + θ * size h X

def IsAdditive (t : 𝔸.Mod R → ℝ) : Prop := ∀ ⦃X Y Z⦄, IsExt X Y Z → κ.Has h X → κ.Has h Y → κ.Has h Z → t Y = t X + t Z

structure IsTest (θ b : ℝ) (t : 𝔸.Mod R → ℝ) : Prop where
  add : κ.IsAdditive h t
  bound ⦃X⦄ : κ.Has h X → |t X| ≤ size h X + b * κ.gauge h θ X

end Kind
end

structure Stage (r : ℕ) extends Frame.Case r where
  moves : Rate.Moves toCase.𝒜 .univ
  h : toCase.G
  ample : IsAmple A h
  κ : Kind toCase.𝒜

variable {r : ℕ} {ι : Type*} (𝒰 : Ultrafilter ι) {L : ι → Stage r} (N : ℕ)

abbrev Stage.Cx (l : Stage r) := l.𝔸.Mod l.c.R

abbrev Stage.Mod (l : Stage r) := GrMod l.𝒜 (Spaces l.c.R)

def IsDeep (Q : ∀ i, (L i).Cx) : Prop := ∀ ε > 0, ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ i in 𝒰, (L i).κ.Has (L i).h (Q i) ∧ (L i).κ.gauge (L i).h θ (Q i) ≤ ε

structure IsDeepTest (t : ∀ i, (L i).Cx → ℝ) : Prop where
  add : ∀ᶠ i in 𝒰, (L i).κ.IsAdditive (L i).h (t i)
  bound ⦃Q⦄ : IsDeep 𝒰 Q → ∀ ε > 0, ∀ᶠ i in 𝒰, |t i (Q i)| ≤ size (L i).h (Q i) + ε

variable {𝒰} in
theorem IsDeepTest.of_uniform {t : ∀ i, (L i).Cx → ℝ} {b} (u : ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ i in 𝒰, (L i).κ.IsTest (L i).h θ b (t i)) : IsDeepTest 𝒰 t := by
  refine ⟨u.exists.choose_spec.mono fun _ k => k.add, fun Q deep ε pos => ?_⟩
  obtain ⟨θ, ⟨u, d⟩, (p : 0 < θ)⟩ := ((u.and (deep (ε / max b 1) (by positivity))).and self_mem_nhdsWithin).exists
  filter_upwards [u, d] with i u d
  exact (u.bound d.1).trans (add_le_add le_rfl ((mul_le_mul (le_max_left b 1) d.2 (add_nonneg (thin_nonneg ..) (mul_nonneg p.le (size_nonneg ..)))
    (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))))

def IsFit (M : ∀ i, (L i).Mod) : Prop := ∃ m, ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 N, len ((M i).obj (n • (L i).h)) ≤ m ∧ (L i).κ.Inverts (M i) (n • (L i).h)

structure IsRank (σ : (∀ i, (L i).Mod) → ℝ) : Prop where
  ext {T : ∀ i, ShortComplex (L i).Mod} : (∀ᶠ i in 𝒰, (T i).ShortExact) → IsFit 𝒰 N (fun i => (T i).X₂) → IsFit 𝒰 N (fun i => (T i).X₃) →
    σ (fun i => (T i).X₂) ≤ σ (fun i => (T i).X₁) + σ fun i => (T i).X₃
  sum {M M'} : IsFit 𝒰 N M → IsFit 𝒰 N M' → σ (fun i => M i ⊞ M' i) = σ M + σ M'
  near {M M' : ∀ i, (L i).Mod} {η : ℝ} (f : ∀ i, M i ⟶ M' i) : IsFit 𝒰 N M → IsFit 𝒰 N M' → (∀ᶠ i in 𝒰, ∑ n ∈ Icc 1 N, isoError ((f i).app (n • (L i).h)) ≤ η) →
    |σ M - σ M'| ≤ N * η

structure Extends (t : ∀ i, (L i).Cx → ℝ) (σ : (∀ i, (L i).Mod) → ℝ) : Prop extends IsRank 𝒰 N σ where
  rows {Q} {ε : ℝ} : IsDeep 𝒰 Q → 0 < ε → ∀ᶠ i in 𝒰, |σ (fun i => coh 0 (Q i)) - t i (Q i)| ≤ N * ∑ n ∈ Icc 1 N, Frame.irreg (Q i) (n • (L i).h) + ε

end FormsAsCovers.Summit.Robustness.Ranks
