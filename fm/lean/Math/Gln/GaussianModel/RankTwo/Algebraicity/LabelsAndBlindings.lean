import Gln.GaussianModel.RankTwo.Algebraicity.Defs
import Gln.GaussianModel.RankTwo.BaseChange.ChernClass

noncomputable section
namespace RankTwoForms.Algebraicity₂
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Filter Surf
open scoped RealInnerProductSpace

variable {K F : Ground} {e : K.Hom F}

structure Ideals (K : Ground) (Y : Type) where
  (kernel whole least : (Fun K.k).Sub Unit)
  source : Y → (Fun K.k).Sub Unit
  fixed : K.S.Fixed (sys whole kernel)
  const_least : K.S.V.const least
  const (y) : K.S.V.const (source y)
  least_le (y) : least ≤ source y
  le_whole (y) : source y ≤ whole
  generate : whole ≤ least ⊔ kernel

def Ideals.cls {Y} (A : Ideals K Y) (e : K.Hom F) (N : (Fun K.k).Sub Unit) : F.S.SystemClass₂ := e.cl (K.S.cls (sys N A.kernel))

structure Labels (Q : Residue e) (P : F.S.Prim) (C : ℕ) (η : ℝ) (β : Type) extends Ideals K (β → Bool) where
  M : F.S.SystemClass₂
  bit : β → Bool → F.S.SystemClass₂
  nef : Nef M
  nef_bit (p s) : Nef (bit p s)
  meets : ∃ (t : ℝ) (E : _), ‖M‖ ≤ C * t ∧ ‖M.2 - t • P - e.prim E‖ ≤ η * t
  level (y y') : dot M (toIdeals.cls e (source y) - toIdeals.cls e (source y')) ≤ η
  gain (p s y y') : (if y p = s then 1 else 0) - (if y' p = s then 1 else 0) - η ≤
    dot (bit p s) (toIdeals.cls e (source y) - toIdeals.cls e (source y'))
  rest (p y) : letI R := bit p true + bit p false - (2 : ℝ) • M; letI A := toIdeals.cls e
    ‖R‖ ≤ ‖M‖ ∧ ‖R‖ * ‖A (source y) - A least‖ ≤ η ∧ ‖R‖ * ‖(A whole - A (source y)).1‖ ≤ η ∧ ‖R.2‖ * ‖A whole‖ ≤ η
  y₀ : β → Bool
  φ : (β → Bool) → (Op (Fun Q.N.k))ˣ
  subsheaf (y) : Q.N.S.V.Subsheaf (φ y).1.graph
  sites : Set Site
  on_φ (y) : On sites (φ y).1.graph
  off : On sitesᶜ kernel ∧ On sitesᶜ whole ∧ On sitesᶜ least ∧ ∀ y, On sitesᶜ (source y)
  cheap (y) : letI b := Fun.map Q.base.emb
    letI Z := (b (source y₀)).prod (b (source y)) ⊓ ((φ y).1.graph ⊔ Lin.Sub.prod ⊥ (b kernel))
    dot (Q.far.cl M) (Q.near.cl (Q.N.S.poles Z)) ≤ exc whole kernel * (dot M (toIdeals.cls e (source y)) + η)
  smooth : ∃ (N A : (Fun Q.N.k).Sub Unit) (μ : ℝ), letI V := Q.N.S.V
    (sys N A).Over V.const V.field ∧ On sitesᶜ N ∧ On sitesᶜ A ∧ 1 ≤ μ ∧ μ ≤ η⁻¹ ^ C ∧ (1 - η) * μ ≤ (sys N A).hull V.const μ ∧
    ∀ y, rawHull V.const (2 * μ) (N.pow _) (A.pow _ ⊔ (φ y).1.graph) ≤ (1 + η) * μ * exc N A

structure Blinding (Q : Residue e) (P : F.S.Prim) (c : ℝ) (R : Set Site) where
  M : Ground
  far : F.Hom M
  δ : PSpec (On Rᶜ : Class Q.N.k) M.k
  «on» {ι : Type} [Finite ι] {Y : Q.N.k.Sub ι} {S} : On Rᶜ Y → On S Y → On (S ∪ R) (δ Y)
  base {ι : Type} [Finite ι] {X : K.k.Sub ι} : On Rᶜ X → δ (Q.base.emb X) = far.emb (e.emb X)
  Δ : M.S.Prim
  norm : ‖Δ‖ ≤ 1
  meets : c ≤ ⟪far.prim P, Δ⟫
  orth (E) : ⟪far.prim (e.prim E), Δ⟫ = 0
  falls {Y : ℕ → Q.N.k.Sub Unit} : (∀ n, On Rᶜ (Y n)) → letI X : (Fun Q.N.k).Sub Unit := ulim _ Y
    letI X' : (Fun M.k).Sub Unit := ulim _ fun n => δ (Y n)
    Q.N.S.V.Subsheaf X → M.S.V.Subsheaf X' ∧ ⟪(M.S.chern X').2, Δ⟫ = 0 ∧
      ∀ α, Nef α → dot (far.cl α) (M.S.chern X') ≤ dot (Q.far.cl α) (Q.near.cl (Q.N.S.chern X))

class Blindings : Prop where
  out {K F : Ground} {e : K.Hom F} {D} : IsTrue D → ¬Algebraic e D → ∃ c > 0, ∀ P, ‖P - D‖ ≤ c → ∀ Q : Residue e, Q.Averaged →
    ∀ (I : Type) (𝒰 : Ultrafilter I) (R : Set Site), R.Countable → R.Infinite → Nonempty (Blinding (Q.upow 𝒰) ((F.diag 𝒰).prim P) c R)

class Narrowing : Prop where
  out {k : Lin} [Tensor k] [Complete k] (C : ℕ) {c η₀ : ℝ} : HardSubspace₂.HardSubspaces (⊤ : SubField k) → 0 < c → 0 < η₀ →
    ∃ η ∈ Set.Ioc 0 η₀, ∃ (β : Type) (_ : Fintype β), Fintype.card β ≤ η⁻¹ ∧ ∀ {K F : Ground} (_ : SitedFieldEmbedding k K.k) {e : K.Hom F} {Q : Residue e} {P},
      Labels Q P C η β → ¬∀ R : Set Site, R.Countable → R.Infinite → Nonempty (Blinding Q P c R)

end RankTwoForms.Algebraicity₂
