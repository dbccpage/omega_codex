import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.AffinoidData
import Gln.GaussianModel.SteinbergForms.Local.SequenceConfigurations

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Set Theta
open Local (Sections offGraphs)
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {m : ℕ} {G H Δ A I O : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [Group Δ] {toH : Δ →* H}
  {mat : Δ →* GL (Fin (m + 1)) ℚ_[ℓ]} {𝒰 : Ultrafilter I} {k K₀ K : Lin} [Tensor k] [Tensor K₀] [Tensor K] [ValuedField K] [AdicField σ K]
  (𝒮 : Sections σ A toH mat) (ι : G →* H)

variable (k K₀ K) in
structure Chow.Generic where
  adele : H
  matrix : GL (Fin (m + 1)) ℚ_[ℓ]
  ratio : ℝ
  const : SitedFieldEmbedding k K
  far : SitedFieldEmbedding k K₀
  family : Family K₀ A

namespace Chow.Generic
variable (c : Generic (m := m) (H := H) (A := A) k K₀ K) (V : ValuedPow 𝒰 1 K) (x : I → G × Pt (m + 1))

def value : Family V.K A := 𝒮.limit V (fun i => ι (x i).1 * c.adele) (fun i => (x i).2.translate c.matrix) (Real.exp c.ratio)

def Good : Prop := HaveSameType c.far ((V.diag one_pos).comp c.const) (fun _ : Unit => c.family) fun _ => c.value 𝒮 ι V x

structure IsDense : Prop where
  continuous : Family.Continuous c.far fun _ : Unit => c.family
  dense (g) : ∀ z ∈ offGraphs (m + 1), ∀ N ∈ Local.Kummer.near z, ∃ (𝒱 : Ultrafilter ℕ) (V : ValuedPow 𝒱 1 K) (y : ℕ → _),
    (𝒱 : Filter ℕ) ≤ atTop ∧ range y ⊆ N ∧ c.Good 𝒮 ι V fun i => (g, y i)

end Chow.Generic

variable {Γ : Subgroup (G × SL(m + 1, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {y : O → SteinbergForms.Leaf.Roots SteinbergRankThree.Half.Cl} (Y : Filled Γ V out y)
  (c : Chow.Generic (m := m) (H := H) (A := A) k K₀ K) [Complete K₀]

structure Filled.Steps (p : Pattern k A) (s t w ε : ℝ) (a : Fin 2 → I → G × SteinbergForms.Leaf.Pt (m + 1) → Bop K) : Prop where
  mem (j) : a j ∈ Y.regular (w • Stokes.border m)
  rank : rk ((p.map c.far).step c.family s) - ε ≤ Y.gauss.mean fun x => rk ((limFun V (a 0) (Y.pt x)).val.range ⊔ (limFun V (a 1) (Y.pt x)).val.range)
  exc_le (j) {x} : Proper 𝒰 Y.disc x → Avoids 𝒰 (range (Function.uncurry Wall.coord)) x → c.Good 𝒮 ι V x →
    exc (limFun V (a j) x).val.range ((p.map ((V.diag one_pos).comp c.const)).step (c.value 𝒮 ι V x) t) ≤ ε

def Filled.HasSteps : Prop := ∀ d b, ∀ ε > 0, ∃ B > 0, ∀ (p : Pattern k A) (s t M : ℝ), (p.map c.far).Regular c.family d b → (∀ a, On Y.sitesᶜ (p.mark a)) →
  0 ≤ s → s + ε * M ≤ t → p.degree + t ≤ M → 0 < M → (∀ a, p.order a ≤ M) → ∃ a, Y.Steps 𝒮 ι c p s t (B * M) ε a

end SteinbergForms.Filling
