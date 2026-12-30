import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.BoundedOperators
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Points
import Gln.GaussianModel.SteinbergForms.Sheets.Defs
import Gln.GaussianModel.RankTwo.Foundations.Weights.RieszExtension

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open SteinbergForms.Leaf (Roots Shtuka)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K]

def limFun {X : Type} (V : ValuedPow 𝒰 1 K) (a : I → X → Bop K) (x : I → X) : Bop V.K := limitBoundedOperator V fun i => a i (x i)

structure Filled (Γ : Subgroup (G × SL(n, ℚ_[ℓ]))) (V : ValuedPow 𝒰 1 K) (out : I → O) (y : O → Roots Cl) extends Fibre n V.K where
  toric : toFibre.Toric G
  unit_eq : unit = 1
  dim_eq (D) : dim D = ⌈Divisor.volume D⌉₊ + 1
  size_zero : toric.size 0 = 1
  size_one : Tendsto (fun i => (y (out i)).size) 𝒰 (𝓝 (toric.size 1))
  disc : I → Set (Roots ℂ_[ℓ])
  mem_disc (i) : Roots.up (y (out i)) ∈ disc i
  disc_subset {r : O → ℝ} : (∀ o, 0 < r o) → ∀ᶠ i in 𝒰, disc i ⊆ Metric.ball (Roots.up (y (out i))) (r (out i))
  pt : Pt ≃ (I → G × Shtuka Cl n)
  pt_move (g x i) : pt (toric.move g x) i = ((pt x i).1 * g.1, (pt x i).2.translate g.2.1)
  tendsto_ord {x l} : Proper 𝒰 disc (pt x) → Avoids 𝒰 {l} (pt x) → Tendsto (fun i => l.ord (pt x i).2) 𝒰 (𝓝 (ord x l))
  incidence (j) : ∀ᶠ x in gauss.mean.ae, Tendsto (fun i => ‖(pt x i).2.incidence j‖) 𝒰 (𝓝 1)
  mean_eq (b r) : ∃ (w : I → Weight (G × Shtuka Cl n)) (_ : ∀ i, (w i).IsMean), ∀ {f : I → _ → ℝ} {F},
    (∀ x, Tendsto (fun i => f i (x i)) 𝒰 (𝓝 (F x))) → Bdd F → Tendsto (fun i => w i (f i)) 𝒰 (𝓝 ((toric.vertex b r).mean.map pt F))
  regular : Divisor n → Set (I → G × Shtuka Cl n → Bop K)
  regular_limited {D a} : a ∈ regular D → ∃ W : Finset (Wall n), ∀ x, Proper 𝒰 disc x → Avoids 𝒰 W x → Limited 𝒰 fun i => a i (x i)
  regular_mem {D a} : a ∈ regular D → limFun V a ∘ pt ∈ forms D
  regular_near {D a} : a ∈ regular D → ∃ (W : Finset (Wall n)) (U : O → Set G) (r : O → ℝ), (∀ o, U o ∈ 𝓝 1 ∧ 0 < r o) ∧
    ∀ x x', Proper 𝒰 disc x → Avoids 𝒰 W x → Proper 𝒰 disc x' → Avoids 𝒰 W x' → ∀ γ ∈ Γ,
      (∀ᶠ i in 𝒰, (γ.1 * (x i).1)⁻¹ * (x' i).1 ∈ U (out i) ∧ dist (γ.2 • (x i).2).entry (x' i).2.entry < r (out i)) → limFun V a x' = limFun V a x
  units : Set (I → G × Shtuka Cl n → Bop K)
  mem_units {p} : p ∈ units ↔ p ∈ regular 0 ∧ gauss.length 0 1 (limFun V p ∘ pt) = 1 ∧
    ∃ W : Set (Wall n), W.Countable ∧ ∀ x, Proper 𝒰 disc x → Avoids 𝒰 W x → ‖limFun V p x‖ ≤ 1
  mem_large {s} : s ∈ large ↔ ∃ (W : Set (Wall n)) (P : Set _), W.Countable ∧ P.Countable ∧ P ⊆ units ∧
    ∀ x, Proper 𝒰 disc (pt x) → Avoids 𝒰 W (pt x) → (∀ p ∈ P, (limFun V p (pt x)).lattice = ball 0) → x ∈ s
  fraction {D a} : a ∈ forms D → ∃ p ∈ units, ∃ q ∈ regular D, ∀ᶠ x in large, a x * limFun V p (pt x) = limFun V q (pt x)

structure Indexed {𝒦 : Ultrafilter ℕ} {P : Sheets.Power K 𝒦} (F : Sheets.Fibre P) where
  power : Sheets.Power K 𝒦
  [isScaled : IsScaled power.V]
  out : power.J → P.J
  tendsto_out (k) : Tendsto out (power.inner k) (P.inner k)
  base : Sheets.Fibre power
  base_pt (i) : base.pt i = F.pt (i.1, out i.2)
  Outer : Type
  outer : ℕ × power.J → Outer
  index : Outer → ℕ × P.J
  index_outer (i) : index (outer i) = (i.1, out i.2)
  pt : Outer → Roots Cl
  pt_outer : ∀ᶠ i in uiter 𝒦 power.inner, pt (outer i) = base.pt i

attribute [instance] Indexed.isScaled

structure Over (Γ : Subgroup (G × SL(n, ℚ_[ℓ]))) {𝒦 : Ultrafilter ℕ} {P : Sheets.Power K 𝒦} (F : Sheets.Fibre P) extends Indexed F where
  filled : Filled Γ power.V outer pt

variable (K) in
def CanFill (Γ : Subgroup (G × SL(n, ℚ_[ℓ]))) : Prop := ∀ {𝒦 : Ultrafilter ℕ} {P : Sheets.Power K 𝒦} (F : Sheets.Fibre P), Nonempty (Over Γ F)

end SteinbergForms.Filling
