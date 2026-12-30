import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.GradingVariables
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.SectionRanks

noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology
open Summit.Model.Over (mul Kernels AreUniformlyThick)

def mapRank {K α β : Type} [OpField K] [Fintype α] {V : α → ModuleCat.{0} Kᵐᵒᵖ} {W : β → ModuleCat.{0} Kᵐᵒᵖ} (u : ∀ j i, V i ⟶ W j) : ℝ :=
  (Rk (LinearMap.pi fun j => ∑ i, (u j i).hom ∘ₗ .proj (φ := (V ·)) i).range ⊥).toReal

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {n₀ : ℕ}

variable (Y) in
abbrev fixed (f : X.F) : Y.Ring := fun _ => UltraPower.diag late (Y.change.hom f)

def combs (B : Set Y.Ring) : AddSubgroup Y.Ring := .closure {s | ∃ b ∈ B, ∃ c, b * Y.const c = s}

variable (n₀) in
structure Ultra (𝒰 : Ultrafilter ι) (M : Y.Mod H) (M' : Y'.Mod H) where
  lim (a b : Deg H) : (ι → (M.obj a ⟶ M.obj b)) →+ (M'.obj a ⟶ M'.obj b)
  comp {a b c : Deg H} (u v) : lim a c (fun q => u q ≫ v q) = lim a b u ≫ lim b c v
  rank {α β : Type} [Fintype α] [Fintype β] {a : α → Deg H} {b : β → Deg H} (u : ι → ∀ j i, M.obj (a i) ⟶ M.obj (b j)) :
    Tendsto (fun q => mapRank (u q)) 𝒰 (𝓝 (mapRank fun j i => lim (a i) (b j) (u · j i)))
  scalar {a b : Deg H} {φ : X.E n₀} : (∀ p, X.val n₀ p φ ≤ (b - a).1 p) →
    lim a b (fun _ => mul M a b (fixed Y ((X.chart n₀).x φ))) = mul M' a b (fixed Y' ((X.chart n₀).x φ))
  hom (f : ι → (M ⟶ M)) : ∃ f' : M' ⟶ M', ∀ a, f'.app a = lim a a fun q => (f q).app a
  twist {t : Deg H} (f : ι → (M ⟶ M.twist t)) : ∃ f' : M' ⟶ M'.twist t, ∀ a, f'.app a = lim a (a + t) fun q => (f q).app a

structure Ultra.Spans {𝒰 : Ultrafilter ι} {M : Y.Mod H} {M' : Y'.Mod H} (L : Ultra n₀ 𝒰 M M') (D : P → ℝ) (S : Set Y'.Ring) (B : ι → Set Y.Ring) : Prop where
  mem (q) : B q ⊆ Y.all.sec D
  out {γ : Type} [Fintype γ] {s : γ → Y'.Ring} : (∀ k, s k ∈ S) → ∃ t : ι → γ → Y.Ring, (∀ q k, t q k ∈ combs (B q)) ∧
    ∀ a b : Deg H, D ≤ (b - a).1 → ∃ τ : M'.obj b ≅ M'.obj b, ∀ k, mul M' a b (s k) ≫ τ.hom = L.lim a b fun q => mul M a b (t q k)

structure Inherits (C : ℝ) (M : Y.Mod H) (M' : Y'.Mod H) : Prop where
  space (a) : IsLat Y'.C (M'.obj a)
  dim (a) : Summit.Model.dim M' a = Summit.Model.dim M a
  isOver {a} : Summit.Model.Over.IsOver M a → Summit.Model.Over.IsOver M' a
  thick : AreUniformlyThick tripleUltrafilter.toFilter fun _ => M'
  kernels {a v r} {δ : ℝ} : Summit.Model.Over.IsOver M a → 0 < δ → IsConvex v.1 → Kernels M a (v + δ • (convex P).polar H) r → Kernels M' a v r
  exact {h} : IsAmple (Y.all.rich H) h → (∀ a, Dom (Y.all.rich H) (C • h) a → Summit.Model.Over.IsOver M a) →
    IsExact (Y.all.rich H) (C • h) M → IsExact (Y'.all.rich H) h M'
  regular : (∀ a, Summit.Model.Over.IsOver M a) → Summit.Model.Over.IsRegular M → Summit.Model.Over.IsRegular M'

variable (X n₀) in
structure IsCompanion (A : Chart X.k X.F (X.E n₀) d) : Prop where
  x : A.x = (X.chart n₀).x
  vol {Q} : IsPolytope Q → A.variety.vol Q = X.vol (Q ∘ X.val n₀)
  mem (Y : X.Over) {Q s} : IsPolytope Q → s ∈ (A.map Y.change).variety.𝒜 Q → (fun _ => s) ∈ Y.all.sec (Q ∘ X.val n₀)

def OnMoves (A : Chart X.k X.F (X.E n₀) d) (Q D : Val (X.E n₀) → ℝ) (good : Set Y.Ring → Prop) : Prop := ∃ δ > 0, ∀ᶠ N : Set Y.F in (A.map Y.change).variety.sections Q,
  1 ∈ N → ∀ b : UltraPower Y.F late → UltraPower Y.F late,
    (∃ θ y : UltraPower Y.F late, IsUnit θ ∧ ‖y‖ ≤ δ ∧ ∀ f ∈ UltraPower.diag late '' N, b f ∈ (A.map Y.change).variety.𝒜 D ∧ y ∣ θ * ev f - b f) →
      good ((fun s _ => s) '' (b '' (UltraPower.diag late '' N)))

variable (X n₀) in
def HasLimits (C : ℝ) (p : Chart X.k X.F (X.E n₀) d → Prop) : Prop := ∀ ⦃Y : X.Over⦄ ⦃H : (convex P).Convex⦄ ⦃M : Y.Mod H⦄, X.IsBig H →
  (∀ a, elen (M.obj a) ≠ ⊤) → AreUniformlyThick tripleUltrafilter.toFilter (fun _ => M) → ∀ ⦃R Q D⦄, IsPolytope R → IsPolytope D → 0 ≤ R →
  ∀ t > (0 : ℝ), R + t • (X.chart n₀).H ≤ Q → Q + t • (X.chart n₀).H ≤ D → ∀ good, (∀ A, IsCompanion X n₀ A → p A → OnMoves A Q D good) →
    ∃ (Y' : X.Over) (M' : Y'.Mod H) (ι : Type) (𝒰 : Ultrafilter ι) (L : Ultra n₀ 𝒰 M M') (B : ι → Set Y.Ring),
      Inherits C M M' ∧ (∀ᶠ q in 𝒰, good (B q)) ∧ L.Spans (D ∘ X.val n₀) (Y'.all.sec (R ∘ X.val n₀)) B

end FormsAsCovers.Summit.Transport
