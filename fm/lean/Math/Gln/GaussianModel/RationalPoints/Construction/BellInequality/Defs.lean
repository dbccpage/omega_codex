import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Defs
import Gln.GaussianModel.RationalPoints.Construction.Poincare.Defs
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.Refinement

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Filter Topology MeasureTheory Galois Poincare
open Zeros (Spectrum)

section
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] {U : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {K K₀ : Lin}
  [Ranked K] [Module k K.M] [Linear k K] [Ranked K₀] [Module k K₀.M] [Linear k K₀] {F : FlatSheaf k U K} {F₀ : FlatSheaf k U K₀}
  {N N₀ : Submodule ℝ S.N} [IsProbeSpace N] [IsProbeSpace N₀]

structure Cells (ν : Measure Chern) (δ : ℝ) where
  names : Finset Chern
  cell : Chern → Set Chern
  measurable (r) : MeasurableSet (cell r)
  disjoint : Set.PairwiseDisjoint names cell
  frontier : ∀ r ∈ names, ν (frontier (cell r)) = 0
  near : ∀ r ∈ names, ∀ g ∈ cell r, dist r g ≤ δ

def Cells.rest {ν δ} (C : Cells ν δ) : Set Chern := (⋃ r ∈ C.names, C.cell r)ᶜ

structure FlatSheaf.Values.Uncentred (G : F.Values N) (A : ℝ) (g : Label K Chern) (a : ℝ) (T : G.lin.Sub Unit) : Prop where
  le {B a'} : MeasurableSet B → g.law (frontier B) = 0 → a' ≤ A → (∀ r ∈ B, a + r (0, 0) ≤ a') → T ⊓ G.Φ (g B) ≤ G.T a'
  ge {B a'} : MeasurableSet B → g.law (frontier B) = 0 → a' ≤ A → (∀ r ∈ B, a' ≤ a + r (0, 0)) → G.T a' ⊓ G.Φ (g B) ≤ T

structure FlatSheaf.Whole (F : FlatSheaf k U K) (E E' : K.Sub Unit) : Prop where
  neutral (x) : F.Neutral x E
  split {ι : Type} [Finite ι] (X : K.Sub ι) : X ⊓ E.pow ι ⊔ X ⊓ E'.pow ι = X

structure Compares (G₀ : F₀.Values N₀) (G : F.Values N) (A μ : ℝ) (v : U) {e : S.N} (m₀ : e ∈ N₀) (m : e ∈ N) (γ : Label K₀ Chern) (g : Label K Chern)
    (gr : Spec K₀ K) (gr' : Spec G₀.lin G.lin) : Prop where
  whole₀ {B} : MeasurableSet B → γ.law (frontier B) = 0 → G₀.sheaf.Whole (G₀.Φ (γ B)) (G₀.Φ (γ Bᶜ))
  whole {B} : MeasurableSet B → g.law (frontier B) = 0 → G.sheaf.Whole (G.Φ (g B)) (G.Φ (g Bᶜ))
  Φ {ι : Type} [Finite ι] (Y : K₀.Sub ι) : gr' (G₀.Φ Y) = G.Φ (gr Y)
  sections {a} : 0 < a → ∃ T₀ T, G₀.Uncentred A γ a T₀ ∧ G.Uncentred A g a T ∧ A * exc T (gr' T₀) ≤ μ / a ^ 3
  degree {ι : Type} [Finite ι] {X : G₀.lin.Sub ι} {δ τ : ℝ} (C₀ : Cells γ.law δ) (C : Cells g.law δ) (φ s : ℝ) : 0 < s → 0 ≤ δ → 0 < τ → τ ≤ 1 →
    (∀ θ, G₀.sheaf.Fin (v, θ) X) → X ≤ (G₀.Φ (γ C₀.restᶜ)).pow ι →
      let X₀ r := X ⊓ (G₀.Φ (γ (C₀.cell r))).pow ι
      let X₁ r := gr' X ⊓ (G.Φ (g (C.cell r))).pow ι
      let ψ (r : Chern) := φ + r (0, 2) / ‖e‖ ^ 2
      (∀ r ∈ C.names, ∀ θ, G.sheaf.Fin (v, θ) (X₁ r)) ∧ ∑ r ∈ C.names, (G.sheaf.ht (v, ψ r • ⟨e, m⟩) (X₁ r) + (s - r (0, 1)) * rk (X₁ r)) ≤
        (1 + τ) * (∑ r ∈ C₀.names, ((1 + τ) * G₀.sheaf.ht (v, ψ r • ⟨e, m₀⟩) (X₀ r) + 100 * δ ^ 2 / (τ * ‖e‖ ^ 4) * G₀.sheaf.ht (0, ⟨e, m₀⟩) (X₀ r) +
          (s - r (0, 1)) * rk (X₀ r)) + Nat.card ι * (2 * δ + μ / s ^ 3))

namespace Poincare.Pair
variable [Ground k] {ι E Ω Ω₀ : Type} [Finite ι] [MeasurableSpace Ω] [MeasurableSpace Ω₀] [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E]
  {W : FlatSheaf k (Fin 2 → E) K} {W₀ : FlatSheaf k (Fin 2 → E) K₀} {e : S.N} (P : Pair W e Ω) (P₀ : Pair W₀ e Ω₀) {K₁ : Lin} [Ranked K₁]
  [Module k K₁.M] [Linear k K₁]

def sheaves (B : Set Ω) (H : ℕ+) (P₁ P₂ : (Fin 2 → M k) → Submodule k (ι → k)) (a : Fin 2 → GaussianInt) : Fin 2 → K.Sub (ι × Fin 2) :=
  ![P.sheaf B H P₁ fun _ => ⊤, P.sheaf B H P₂ fun p => pencil (M.row a p)]

def Rounded (W₁ : FlatSheaf k (Fin 2 → E) K₁) (gr : Spec K₁ K) (V₁ : K₁.Sub Unit) (B V : Set Ω) (Y : Fin 2 → K₁.Sub (ι × Fin 2)) (t : Params)
    (a : Fin 2 → GaussianInt) (w c δ : ℝ) : Prop :=
  ∃ (P₁ P₂ : _) (H : ℕ+) (θ : K₁.Map (ι × Fin 2) (ι × Fin 2)) (X : Fin 2 → K₁.Sub (ι × Fin 2)), Bundles P₁ P₂ t H w c ∧
    (∀ p, w * Module.finrank k (P₂ p) = t.ℓ * t.q₂) ∧ Function.Bijective θ ∧ (∀ x, W₁.Neutral x θ.graph) ∧ W₁.Fin (P.axis 0) (X 1) ∧
    (∀ s, W.h0 (P.axis 0) ⊥ (gr (X 1)) s ≤ W₁.h0 (P.axis 0) ⊥ (X 1) s) ∧ ∀ i, θ.image (Y i ⊓ V₁.pow _) ≤ X i ∧
      gr (X i) = P.sheaves (B ∩ V) H P₁ P₂ a i ∧ w * (rk (X i) - rk (Y i ⊓ V₁.pow _)) ≤ δ * P.Λ.law.real V

structure Degenerates (B : Set Ω) (B₀ : Set Ω₀) {g : Ω → Chern} {γ : Ω₀ → Chern} (m : Measurable g) (m₀ : Measurable γ)
    {W₁ : FlatSheaf k (Fin 2 → E) K₁} (G₁ : W₁.AllSections (P.axis 0) P.N) (g₁ : Label K₁ Chern) (gr : Spec K₀ K₁) (gr₂ : Spec K₁ K) : Prop where
  u : P₀.u = P.u
  law : g₁.law = (P.Λ.map g m).law
  neutral : g₁.In (W₁.Neutral (P.axis 0))
  compares : ∃ μ, ∀ A (p : 0 < A), ∃ gr', Compares (P₀.sections.on A p).toValues (G₁.on A p).toValues A μ (P.axis 1) P₀.mem P.mem (P₀.Λ.map γ m₀) g₁ gr gr'
  refines (A) (p : 0 < A) : ∃ gr', (G₁.on A p).Refines (P.sections.on A p).toValues A gr₂ gr'
  rounded (v : GaussianInt) : ∃ c μ : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ᶠ n : ℕ in atTop, ∀ (C φ : ℝ) (a), ∀ δ > 0,
    ∃ (ι : Type) (_ : Finite ι) (w : ℝ) (Y₀ : Fin 2 → K₀.Sub (ι × Fin 2)) (Y : Fin 2 → _) (C₀ : Cells (P₀.Λ.map γ m₀).law δ) (C₁ : Cells g₁.law δ),
      0 < w ∧ w * Nat.card ι = (params C φ v n).ℓ ^ 2 ∧ (∀ i, w * exc (Y i) (gr (Y₀ i)) ≤ μ / n) ∧ (∀ r ∈ C₀.rest ∪ C₁.rest, ε * n ^ 2 < ‖r‖) ∧
      (∀ r ∈ C₀.names, ‖r‖ ≤ ε * n ^ 2 + δ ∧
        P₀.Rounded W₀ (Emb.id K₀).toSpec (P₀.Λ.map γ m₀ (C₀.cell r)) B₀ (γ ⁻¹' C₀.cell r) Y₀ ((params C φ v n).shift (‖e‖ ^ 2) r) a w (c / n ^ 2) δ) ∧
      ∀ r ∈ C₁.names, ‖r‖ ≤ ε * n ^ 2 + δ ∧ P.Rounded W₁ gr₂ (g₁ (C₁.cell r)) B (g ⁻¹' C₁.cell r) Y ((params C φ v n).shift (‖e‖ ^ 2) r) a w (c / n ^ 2) δ

end Poincare.Pair
end

namespace Flat.Stages
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [Finite ι]

structure Degeneration (W₀ W : Stages c U I) where
  M : I → Type
  [fintype : ∀ n, Fintype (M n)]
  V (n) : M n → Piece c U
  weight (n) : M n → ℝ
  over₀ (n) : (W₀ n).J → M n
  over₁ (n) : (W n).J → M n
  part : W₀.Family Unit
  sites : W₀.sites = W.sites
  subset (n m) : (V n m).vars.sites ⊆ W.sites
  on_lo (n m) : On W.sites (V n m).lo
  on_hi (n m) : On W.sites (V n m).hi
  on_part (n j) : On W.sites (part n j)
  vars₀ (n j) : (W₀ n j).vars = (V n (over₀ n j)).vars
  vars (n j) : (W n j).vars = (V n (over₁ n j)).vars
  probe_over_base (n j) : (W₀ n j).probe = (V n (over₀ n j)).probe
  probe (n j) : (W n j).probe = (V n (over₁ n j)).probe
  weight₀ (n j) : (W₀ n).weight j = weight n (over₀ n j)
  weight_eq (n j) : (W n).weight j = weight n (over₁ n j)
  fin_part (n j) : (V n (over₀ n j)).Fin (part n j)
  part_inf (n j) : part n j ⊓ (W₀ n j).lo = (V n (over₀ n j)).lo
  part_sup (n j) : part n j ⊔ (W₀ n j).lo = (W₀ n j).hi
  part_deg (n j x) : let d : L.Sub Unit → ℝ := (W₀ n j).vars.deg ((W₀ n j).probe x); d (W₀ n j).hi - d (W₀ n j).lo ≤ d (part n j) - d (V n (over₀ n j)).lo
  fills₀ (n m) : Fills (fun j : {j // over₀ n j = m} => (W₀ n j).lo ⊓ (V n m).hi) (fun j => (W₀ n j).hi ⊓ (V n m).hi) (V n m).lo (V n m).hi
  fills (n m) : Fills (fun j : {j // over₁ n j = m} => (W n j).lo ⊓ (V n m).hi) (fun j => (W n j).hi ⊓ (V n m).hi) (V n m).lo (V n m).hi
  hi_le (n j) : (W n j).hi ≤ (V n (over₁ n j)).hi

attribute [instance] Degeneration.fintype

namespace Degeneration
variable {W₀ W : Stages c U I} (D : Degeneration W₀ W) (X : W₀.Family ι)

open Classical in
def sum (n : I) (m : D.M n) : L.Sub ι := Finset.sup {j | D.over₀ n j = m} (fun j => X n j ⊓ (D.part n j).pow ι) ⊔ (D.V n m).bot

def gr : W.Family ι := fun n j => D.sum X n (D.over₁ n j) ⊓ (W n j).top ⊔ (W n j).bot

end Degeneration

variable [FiniteDimensional ℝ U] (W : Stages c U I) (𝒰 : Ultrafilter I) (g : ∀ n, (W n).J → Chern)

structure Centred (centre : ∀ n, (W n).J → Form U) (x v : U) (e : c.spectrum.N) : Prop where
  near : Tendsto (fun n => (W n).sum fun j => let f := (W n j).form - centre n j
    (W n j).size * ((f x - g n j (0, 0)) ^ 2 + (f v - g n j (0, 1)) ^ 2 + ‖f.kappa x v - (g n j (0, 2) / ‖e‖ ^ 2) • e‖ ^ 2)) 𝒰 (𝓝 0)
  moment : ∃ C, ∀ᶠ n in 𝒰, (W n).sum (fun j => (W n j).size * ‖g n j‖ ^ 4) ≤ C

open Classical in
def select (s : ∀ n, Set (W n).J) : W.Family Unit := fun n j => if j ∈ s n then (W n j).hi else (W n j).lo

variable {W 𝒰} {k : Type} [Field k] [Module k L.M] [Scalars k L] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]

def Limit.Labels (Λ : W.Limit 𝒰 k K) (l : Label K Chern) : Prop :=
  ∀ B, MeasurableSet B → l.law (frontier B) = 0 → Λ.To (W.select fun n => g n ⁻¹' B) (l B)

end Flat.Stages
end GaussianFoundations.Points.Construction
