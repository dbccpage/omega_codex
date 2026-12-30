import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Defs

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open SteinbergForms.Leaf (Roots Shtuka)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K]
  {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {y : O → Roots Cl}

variable (Γ O) in
structure Walk where
  steps : O → Finset G
  prob : O → G → ℝ
  nonneg : ∀ o, ∀ g ∈ steps o, 0 ≤ prob o g
  sum (o) : ∑ g ∈ steps o, prob o g = 1
  back : G → G × SL(n, ℚ_[ℓ])
  back_mem (g) : back g ∈ Γ
  compact : ∃ C, IsCompact C ∧ ∀ g, back g * (g, 1) ∈ C

namespace Walk
variable (W : Walk O Γ)

def step (g : G) (x : G × Shtuka Cl n) : G × Shtuka Cl n := ((W.back (x.1 * g)).1 * (x.1 * g), (W.back (x.1 * g)).2 • x.2)

variable (𝒰 out) in
def length (s t : ℝ) (a : I → G × Shtuka Cl n → Bop K) (x : I → G × Shtuka Cl n) : ℝ :=
  limUnder 𝒰 fun i => ∑ g ∈ W.steps (out i), W.prob (out i) g * lenIn s t (a i (W.step g (x i)))

end Walk

structure Filled.Stationary (Y : Filled Γ V out y) : Prop where
  bounded (b r) : ∃ R < 1, ∀ᶠ x in (Y.toric.vertex b r).mean.ae, ∀ᶠ i in 𝒰, ‖(Y.pt x i).2.entry‖ ≤ R ∧ Roots.log (Y.pt x i).2.base ≠ 0
  limited {D a} : a ∈ Y.regular D → ∃ W : Set (Wall n), W.Countable ∧ ∀ x, Proper 𝒰 Y.disc x → Avoids 𝒰 W x → Limited 𝒰 fun i => a i (x i)
  length (W : Walk O Γ) (b r) {D a} (s t) : a ∈ Y.regular D →
    ((Y.toric.vertex b r).mean fun x => W.length 𝒰 out s t a (Y.pt x)) = (Y.toric.vertex b r).length s t (limFun V a ∘ Y.pt)

def Filled.Irreducible (Y : Filled Γ V out y) : Prop := ∀ (W : Walk O Γ) (b r D), ∀ a ∈ Y.regular D, ∀ t L, let v := Y.toric.vertex b r
  v.Integral D (limFun V a ∘ Y.pt) → 0 < v.mean.prob {x | ∀ g : I → G, W.length 𝒰 out (-v.height D) t a (fun i => (g i, (Y.pt x i).2)) ≤ L} →
    v.length (-v.height D) t (limFun V a ∘ Y.pt) ≤ L

end SteinbergForms.Filling
