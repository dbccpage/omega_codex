import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.Defs
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit
open Function Finset Matrix
open scoped UpperHalfPlane
variable {R H V : Type} [Ring R] [Algebra ℂ R] [HasDim R] [AddCommGroup H] [Module R H] [Module ℂ H] [IsScalarTower ℂ R H]
  [AddCommGroup V] [Module R V] [Module ℂ V] [IsScalarTower ℂ R V] {τ : Bool → ℍ} {ι : Type} [Fintype ι] {P Q : Submodule ℚ ℂ}

variable (τ ι) in
structure Bundle where
  M : Bool → Matrix ι ι ℤ
  c : Bool → ι → ℂ
  symm (f) : (M f).IsSymm
  θ : (Bool → ι → ℂ) → ℂ
  ne_zero (x) : θ x ≠ 0
  automorphic (f x s) : Automorphic (τ f) (s ⬝ᵥ M f *ᵥ s) (lineTwist (M f) (c f) (x f) s) fun y => θ (x + along f s y)

variable (ι) in
structure Numbers where
  Idx : Type
  [fintype : Fintype Idx]
  M : Idx → Bool → Matrix ι ι ℤ
  n : ℕ
  r : Fin n → ℝ
  g : Fin n → Bool → Matrix ι ι ℝ
  e : Fin n → Bool → (ι → ℤ) → ℝ
  r_nonneg (i) : 0 ≤ r i
  e_nonneg (i f s) : 0 ≤ e i f s
  symm (i f) : (g i f).IsSymm
  sum_r : ∑ i, r i = Fintype.card Idx
  sum_g (f j k) : ∑ i, r i * g i f j k = ∑ a, (M a f j k : ℝ)
attribute [instance] Numbers.fintype

def entry (g : Matrix ι ι ℝ) (s t : ι → ℤ) : ℝ := ∑ j, ∑ k, s j * g j k * t k

def size (g : Bool → Matrix ι ι ℝ) : ℝ := ∑ f, ∑ j, ∑ k, |g f j k|

def Pair.det (q : Pair ι) (g : Bool → Matrix ι ι ℝ) : ℝ :=
  entry (g q.f) q.s q.s * entry (g q.f') q.t q.t - if q.f = q.f' then entry (g q.f) q.s q.t ^ 2 else 0

def bellForm (e : Bool ↪ ι) (g : Bool → Matrix ι ι ℝ) : ℝ :=
  let a f := g f (e f) (e f)
  let c f := g f (e !f) (e !f)
  let h f := g f (e true) (e false)
  ∏ f, (3 * a f - c f + 4 * h f) - 64 * (∏ f, a f + ∏ f, c f) + 7 * ∑ f, (h f ^ 2 - a f * c f)

namespace Numbers
variable (N : Numbers ι)

def before (φ : (Bool → Matrix ι ι ℝ) → ℝ) : ℝ := ∑ a, φ fun f => (N.M a f).map (↑)

def after (φ : (Bool → Matrix ι ι ℝ) → ℝ) : ℝ := ∑ i, N.r i * φ (N.g i)

def error (𝒮 : Finset (ι → ℤ)) (T : ℝ) : ℝ :=
  N.before (fun g => min (size g ^ 3 / T) (size g ^ 2)) + N.after (fun g => min (size g ^ 3 / T) (size g ^ 2)) +
    T * (Fintype.card N.Idx + ∑ i, ∑ f, ∑ s ∈ 𝒮, N.e i f s)

end Numbers

variable (R H τ) in
structure Stage (N : Numbers ι) (Q : Submodule ℚ ℂ) where
  dim_eq : dim (⊤ : Submodule R H) = 1
  L : N.Idx → Bundle τ ι
  M_eq (a) : (L a).M = N.M a
  U : Fin (N.n + 1) → Presheaf R (N.Idx → H) τ ι
  mono_fibre {x} : Over Q x → Monotone fun i => (U i).fibre x
  mono {x} (f s d c) : Over Q x → Monotone fun i => (U i).Γ f x s d c
  exists_ker {x} (i) : Over Q x → ∃ π : Module.End R (N.Idx → H), LinearMap.ker π = (U i).fibre x
  fibre_zero {x} : Over Q x → (U 0).fibre x = ⊥
  zero {x} (f s d c) : Over Q x → (U 0).Γ f x s d c = ⊥
  last {x} (f s d c) : Over Q x → (U (.last _)).Γ f x s d c = .span R {φ | ∃ (g : N.Idx → ℂ → ℂ) (v : H),
    (∀ a, g a ∈ Sec (τ f) (s ⬝ᵥ (L a).M f *ᵥ s + d) (lineTwist ((L a).M f) ((L a).c f) (x f) s + c)) ∧
      φ = fun y a => (g a y / (L a).θ (x + along f s y)) • v}
  dim_fibre {x} (i : Fin N.n) : Over Q x → realDim ((U i.succ).fibre x) = realDim ((U i.castSucc).fibre x) + N.r i
  upper (i : Fin N.n) {f x s} (d : ℤ) (c) {α : Type} [Fintype α] {y : α → ℂ} : Over Q x → s ≠ 0 → (∀ j, y j ∈ Q) → Apart (τ f) y →
    excess ((U i.succ).Γ f x s d c ⊓ ⨅ j, ((U i.castSucc).fibre (x + along f s (y j))).comap (LinearMap.proj (y j))) ((U i.castSucc).Γ f x s d c) ≤
      N.r i * max (d + entry (N.g i f) s s - Fintype.card α) 0 + N.e i f s
  lower (i : Fin N.n) (f) {x s} {ε : ℝ} : Over Q x → s ≠ 0 → 0 < ε → ∀ᶠ d : ℤ in .atTop, ∀ c,
    N.r i * (d + entry (N.g i f) s s) - ε ≤ excess ((U i.succ).Γ f x s d c) ((U i.castSucc).Γ f x s d c)

variable (τ P Q) in
structure Room : Prop where
  period (f p) : period (τ f) p ∈ P
  le : P ≤ Q
  spare : ∃ a : ℕ → ℂ, (∀ n, a n ∈ Q) ∧ LinearIndependent ℚ fun n => P.mkQ (a n)

structure Stage.Piece {N : Numbers ι} (S : Stage R H τ N Q) (P : Submodule ℚ ℂ) (i : Fin N.n) extends Presheaf R (N.Idx → H) τ ι where
  slope : Bundle τ ι
  c_eq : slope.c = 0
  near (f j k) : |slope.M f j k - N.g i f j k| ≤ 1
  π : (Bool → ι → ℂ) → Module.End R (N.Idx → H)
  π_eq {x x'} : Same τ x x' → π x' = π x
  ker_π {x} : Over P x → LinearMap.ker (π x) = (S.U i.castSucc).fibre x
  π_zero {x} : ¬Over P x → π x = 0
  fibre_def (x) : fibre x = ((S.U i.succ).fibre x).map (π x)
  hasRank : toPresheaf.HasRank P (N.r i)
  mem {f x s d c c' σ g} {α : Type} [Fintype α] {y : α → ℂ} : Over P x → Apart (τ f) y → (∀ j, y j ∈ Q ∧ y j ∉ P) → s ≠ 0 →
    g ∈ Sec (τ f) (Fintype.card α) c' → g ≠ 0 → (∀ j, g (y j) = 0) →
      σ ∈ (S.U i.succ).Γ f x s (d - s ⬝ᵥ slope.M f *ᵥ s + Fintype.card α) (c - lineTwist (slope.M f) (slope.c f) (x f) s + c') →
        (∀ j, σ (y j) ∈ (S.U i.castSucc).fibre (x + along f s (y j))) →
          (fun z => (slope.θ (x + along f s z) / g z) • π (x + along f s z) (σ z)) ∈ Γ f x s d c
  flat (f) {s} : s ≠ 0 → toPresheaf.NearlyFlat P (N.r i) f s (N.e i f s + N.r i * (∑ j, |(s j : ℝ)|) ^ 2)
