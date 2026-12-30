import Gln.GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Defs
import Gln.GaussianModel.AllRanks.Transport.SystemProduct
import Gln.GaussianModel.AllRanks.Code.Hard

noncomputable section
namespace FormsAsCovers.Rate.Match
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Grand.Variety
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Transport (spread diag)
open scoped Pointwise

variable {k F K : Type} [OpField k] [OpField F] [OpField K] [Consts k F]

variable (k F) in
structure Sections where
  sec : ℕ → AddSubgroup F
  const (n a) : emb k F a ∈ sec n
  mul {m n s t} : s ∈ sec m → t ∈ sec n → s * t ∈ sec (m + n)
  copy (g : Laurent.Sym) {n s} : s ∈ sec n → g • s ∈ sec n
  ξ : F

namespace Sections
variable (S : Sections k F) (ε δ : ℝ)

def HasDenominators : Prop := ∀ (N : Finset F) (y : F), ‖y‖ ≤ δ → (∀ s ∈ N, s ∈ S.sec 4 ∧ y ∣ s) →
  ∃ σ ∈ S.sec 4, 1 - ε ≤ ‖σ‖ ∧ ∃ b ∈ S.sec 4, ∃ c : k, ‖c‖ ≤ ε ∧ ∀ s ∈ N, ∃ a ∈ S.sec 4, σ * s = b * emb k F c * a

def Separates : Prop := ∀ V : Set F, V.Finite → V ⊆ S.sec 1 → ∀ μ ≥ 1, 1 - δ ≤ excess k μ V ∅ → ∀ J : ℕ,
  1 - ε ≤ excess k (δ * μ * (J + 1)) (V * (S.ξ ^ ·) '' Set.Iic J) ∅

def IsMove (N : Set F) (b : F → F) : Prop := ∃ θ y : F, IsUnit θ ∧ ‖y‖ ≤ δ ∧ ∀ f ∈ N, b f ∈ S.sec 1 ∧ y ∣ θ * ev f - b f

def HasRay (e : ℕ) (N : Set F) : Prop := (∃ b, S.IsMove δ N b) ∧
  ∃ μ ≥ 1, ∃ R : Ray k F e μ δ, excess k (e * μ) (tens N R.prod) ∅ ≤ δ ∧ ∃ b, S.IsMove δ R.prod b

end Sections

variable (F K) in
structure Wild where
  W : Type
  [ring : Ring W]
  f : F →+* W
  c : K →+* W

attribute [instance] Wild.ring

def CompletesSampleToUnit (k : Type) [OpField k] [Consts k F] (α : Wild F K) (ε δ : ℝ) : Prop := ∀ (κ : Type) [Fintype κ] (V : κ → F) (n : ℕ), ∀ Λ > 0,
  1 - δ ≤ excess k Λ (.range V) ∅ → n ≤ δ * Λ → ∀ A : Fin n → κ → K,
    ∃ (c : κ → K) (c₀ : K), (∀ i, ∑ a, A i a * c a = 0) ∧ ‖c₀‖ ≤ ε ∧ IsUnit (∑ a, α.f (V a) * α.c (c a) + α.c c₀)

@[inherit_doc CompletesSampleToUnit] def IsDiffuse (k : Type) [OpField k] [Consts k F] (α : Wild F K) : Prop := ∀ ε > (0 : ℝ), CompletesSampleToUnit k α ε (ε / 3)

structure Action (S : Sections k F) (j : k →ₒ K) where
  T : Set Site
  B : Set Site
  large : ¬B.Countable
  free : B ⊆ .range odd \ T
  subset : T ⊆ .range odd
  π : ℕ → F → K
  add {n s t} : s ∈ S.sec n → t ∈ S.sec n → π n (s + t) = π n s + π n t
  mul {m n s t} : s ∈ S.sec m → t ∈ S.sec n → π (m + n) (s * t) = π m s * π n t
  const (a) : π 0 (emb k F a) = ev (j a)
  lies {n s A} : s ∈ S.sec n → Lies A s → Lies (T ∪ even '' A) (π n s)
  x : K
  y : K
  lies_x : Lies T x
  lies_y : Lies T y
  commute : Commute x y
  commute_x {n s} : s ∈ S.sec n → Commute x (π n s)
  commute_y {n s} : s ∈ S.sec n → Commute y (π n s)

namespace Action
variable {S : Sections k F} {j : k →ₒ K} (M : Action S j)

def Steady (α : Wild F K) (J : ℕ) (ω : ℝ) : Prop := ∀ (κ : Type) [Fintype κ] (s : κ → F) (i : κ → ℕ) (c : κ → K), (∀ a, s a ∈ S.sec 4 ∧ i a ≤ J) →
  IsUnit (∑ a, α.f (s a * S.ξ ^ i a) * α.c (c a)) → 1 - ω ≤ ‖∑ a, M.π 4 (s a) * (M.x ^ i a * M.y ^ (J - i a)) * ev (c a)‖

structure IsEnd (g : K) : Prop where
  lies : Lies M.T g
  x : Commute g M.x
  y : Commute g M.y
  π {n s} : s ∈ S.sec n → Commute g (M.π n s)

structure Matching (R J : ℕ) (N : Set F) (G : Set K) (η ζ : ℝ) extends Sheaf.Means K R where
  X : (lin K).Sub Bool
  lies (b) : Lies M.B (Λ b)
  on : On (Set.range odd) X
  onto (b) : 1 - η ≤ rk (X.map (.pull fun _ : Unit => b))
  graph : rk (spread (fun (t : F × ℕ) b => toOp K (M.π 1 t.1 * ((Λ b * M.x) ^ t.2 * M.y ^ (J - t.2)))) (N ×ˢ Set.Iic J) X) ≤ 1 + η
  keeps : ∀ g ∈ G, exc ((diag fun _ => toOp K g).image X) X ≤ ζ

end Action

def HasMatchings (H : ℝ) : Prop := ∀ η > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ δ' > (0 : ℝ), ∀ e : ℕ, ∃ C : ℕ,
  ∀ {k F K : Type} [OpField k] [OpField F] [OpField K] [Consts k F] [HasPoints k F] [Algebra ℚ K] (j : k →ₒ K) {α : Wild F K}, RamanujanBound.HardWith (lin K) H → IsDiffuse k α →
  ∀ S : Sections k F, S.HasDenominators ε δ → S.Separates ε δ → ∀ ℓ ≥ 2, ∀ J ≥ 2 ^ ℓ ^ C, ∀ M : Action S j, M.Steady α J ε →
    ∀ N : Set F, N.Finite → 1 ∈ N → (∀ g : Fin (ℓ ^ C) → Laurent.Sym, S.HasRay δ' e (⋃ i, (g i • ·) '' N)) → ∀ b, S.IsMove δ' N b →
      ∀ G : Finset K, G.card ≤ ℓ → (∀ g ∈ G, M.IsEnd g) → Nonempty (M.Matching (2 ^ ℓ ^ C) J (b '' N) G η (1 / ℓ))

end FormsAsCovers.Rate.Match
