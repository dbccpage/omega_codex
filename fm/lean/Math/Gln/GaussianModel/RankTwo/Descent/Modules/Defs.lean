import Gln.GaussianModel.RankTwo.Descent.Modules.FieldLimit
import Gln.GaussianModel.RankTwo.GenericSurface.OverGroundField

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] (S : GenericSurface Ω) (f : SitedFieldEmbedding S.const.lin k) {I : Type} (l : Filter I) (L : I → Lin)
  [∀ i, Sited (L i)] {P : I → Type} (w : ∀ i, Weight (P i)) {ι : Type} [Finite ι]

def AtMost (u : I → ℝ) (δ : ℝ) : Prop := ∀ ε > 0, ∀ᶠ i in l, u i ≤ δ + ε

structure Stages where
  const : Limit l L k
  value : Limit (inMean l w) (fun x => L x.1) Ω
  value_const {ι : Type} [Finite ι] {C : S.const.lin.Sub ι} {c} : const.Rep (f C) c → value.Rep (S.const.incl C) fun x => c x.1

variable (P) in
structure Target (T : Set Site) where
  N (i) : (L i).Sub Unit
  ker (i) : P i → (L i).Sub Unit
  r : I → ℝ
  pos (i) : 0 < r i
  le (i z) : ker i z ≤ N i
  rank (i z) : rk (N i) - rk (ker i z) ≤ r i
  flat (i) : Flat (N i)
  flat_ker (i z) : Flat (ker i z)
  countable : T.Countable
  on (i) : On T (N i)
  on_ker (i z) : On T (ker i z)

variable {S f l L} {T : Set Site}

def Target.share (τ : Target L P T) (a : ∀ x : Σ i, P i, (L x.1).Sub ι) (i) (Z : (L i).Sub ι) : ℝ :=
  (w i fun z => exc Z ((τ.ker i z).pow ι ⊔ a ⟨i, z⟩)) / τ.r i

def Target.hull (τ : Target L P T) (Λ : ℝ) (a : ∀ x : Σ i, P i, (L x.1).Sub Unit) (i) (Z : (L i).Sub Unit) : ℝ :=
  (w i).hull (Λ / τ.r i) Z fun z => τ.ker i z ⊔ a ⟨i, z⟩

namespace Stages
variable {w} (𝒮 : Stages S f l L w) (τ : Target L P T)

def Generic : Prop := ∀ {G : k.Sub Unit} {B g b}, 𝒮.const.Rep G g → 𝒮.value.Rep B b →
  Tendsto (fun x => exc (g x.1) (b x)) (inMean l w) (𝓝 (exc (Fun.const k G) (Fun.map f (S.toFun B))))

structure Takes (J : k.Sub ι) (A : Ω.Sub ι) (δ : ℝ) : Prop where
  off : On Tᶜ A
  out : ∃ Z, 𝒮.const.Rep J Z ∧ (∀ i, Z i ≤ (τ.N i).pow ι) ∧ ∀ a, 𝒮.value.Rep A a → (∀ x, On Tᶜ (a x)) → AtMost l (fun i => τ.share w a i (Z i)) δ

def Holds (X : k.Sub Unit) (A : Ω.Sub Unit) (Λ m : ℝ) : Prop := ∀ x a, 𝒮.const.Rep X x → (∀ i, x i ≤ τ.N i) → 𝒮.value.Rep A a → (∀ x, On Tᶜ (a x)) →
  AtMost l (fun i => m - τ.hull w Λ a i (x i)) 0

end Stages
end RankTwoForms.Descent
