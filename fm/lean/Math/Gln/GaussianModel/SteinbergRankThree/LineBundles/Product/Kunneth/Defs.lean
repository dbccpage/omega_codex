import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Length.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.Labels
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.ProductCharts

noncomputable section
namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Bundles Filter MeasureTheory MulOpposite
open scoped NNReal

structure Halves (X X₁ X₂ : Type) where
  fst : X → X₁
  snd : X → X₂
  pair : X₁ → X₂ → X
  fst_pair (x y) : fst (pair x y) = x
  snd_pair (x y) : snd (pair x y) = y
  pair_eta (x) : pair (fst x) (snd x) = x

attribute [simp] Halves.fst_pair Halves.snd_pair Halves.pair_eta

namespace Halves
variable {X X₁ X₂ : Type} (e : Halves X X₁ X₂)

@[simps] def symm : Halves X X₂ X₁ := ⟨e.snd, e.fst, fun y x => e.pair x y, by simp, by simp, by simp⟩

theorem ext {x y} (a : e.fst x = e.fst y) (b : e.snd x = e.snd y) : x = y := by rw [← e.pair_eta x, a, b, e.pair_eta]

end Halves

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂ : Type} [Leaf P] [Leaf P₁] [Leaf P₂]

variable (P P₁ P₂) in
structure LeafHalves extends Halves P P₁ P₂ where
  isFn_fst : IsFn ⊥ fst
  isFn_snd : IsFn ⊥ snd
  isFn_pair : IsFn ⊥ fun z : P₁ × P₂ => pair z.1 z.2
  mem_region {z R} : z ∈ region P R ↔ fst z ∈ region P₁ R ∧ snd z ∈ region P₂ R

namespace LeafHalves
variable (e : LeafHalves P P₁ P₂)

@[simps toHalves] def symm : LeafHalves P P₂ P₁ :=
  ⟨e.toHalves.symm, e.isFn_snd, e.isFn_fst, e.isFn_pair.comp (Half.isFn_snd.prodMk Half.isFn_fst), e.mem_region.trans and_comm⟩

def outer (f₁ : P₁ → Cl) (f₂ : P₂ → Cl) (z : P) : Cl := f₁ (e.fst z) * f₂ (e.snd z)

end LeafHalves

instance (J : Jets K P) : LeftOps K J.Fun := ⟨J.left⟩

def Jets.family (J : Jets K P) : J.Fun →ₗ[UnitBallSubring₆ K] P → Bop K := ⟨⟨(⇑), fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem Jets.family_apply (J : Jets K P) (s) : J.family s = s := rfl

variable [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  [TopologicalSpace H₁] [MeasureSpace H₁] [Group Γ₁] [MulAction Γ₁ P₁] [MulAction Γ₁ H₁]
  [TopologicalSpace H₂] [MeasureSpace H₂] [Group Γ₂] [MulAction Γ₂ P₂] [MulAction Γ₂ H₂]

structure Cuts.IsOwn (L : Cuts K P H) (Φ : L.End) : Prop where
  left {a : Bop K} : a.On L.allSitesᶜ → ∀ s, Φ (L.left a s) = L.left a (Φ s)
  sites {S} {s : L.Fun} : L.allSites ⊆ S → (∀ z, (s z).On S) → ∀ z, (Φ s z).On S

structure Label.Gens [IsFoliation P Γ H] (L : Label K P Γ H) (j : Cocycle σ P Γ) (ρ : σ → H → P → ℝ≥0) where
  sites : Set Site
  countable : sites.Countable
  subset : L.allSites ⊆ sites
  Idx : Type
  [fintype : Fintype Idx]
  sec : Idx → L.Fun
  pt : Idx → P
  inv : Idx → Idx → Bop K
  on_sec (k z) : (sec k z).On sites
  on_inv (k m) : (inv k m).On sites
  smul_mem (k) {c : Bop K} : ‖c‖ < 1 → op c • sec k ∈ L.lat j ρ
  norm_lt {s} : s ∈ L.lat j ρ → ∀ k, ‖∑ m, inv k m * s (pt m)‖ < 1
  generates {s} : s ∈ L.lat j ρ → ∑ k, op (∑ m, inv k m * s (pt m)) • sec k = s

attribute [instance] Label.Gens.fintype

variable (P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂) in
structure Factors where
  leaf : LeafHalves P P₁ P₂
  group : Halves Γ Γ₁ Γ₂
  base : Halves H H₁ H₂
  fst_mul (γ δ) : group.fst (γ * δ) = group.fst γ * group.fst δ
  snd_mul (γ δ) : group.snd (γ * δ) = group.snd γ * group.snd δ
  leaf_fst_smul (γ : Γ) (z) : leaf.fst (γ • z) = group.fst γ • leaf.fst z
  leaf_snd_smul (γ : Γ) (z) : leaf.snd (γ • z) = group.snd γ • leaf.snd z
  base_fst_smul (γ : Γ) (g) : base.fst (γ • g) = group.fst γ • base.fst g
  base_snd_smul (γ : Γ) (g) : base.snd (γ • g) = group.snd γ • base.snd g
  continuous_fst : Continuous base.fst
  continuous_snd : Continuous base.snd

namespace Factors
attribute [simp] fst_mul snd_mul leaf_fst_smul leaf_snd_smul base_fst_smul base_snd_smul
variable (e : Factors P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂)

@[simps] def symm : Factors P Γ H P₂ Γ₂ H₂ P₁ Γ₁ H₁ := ⟨e.leaf.symm, e.group.symm, e.base.symm, e.snd_mul, e.fst_mul, e.leaf_snd_smul,
  e.leaf_fst_smul, e.base_snd_smul, e.base_fst_smul, e.continuous_snd, e.continuous_fst⟩

def cocycle (j₁ : Cocycle σ P₁ Γ₁) (j₂ : Cocycle σ P₂ Γ₂) : Cocycle σ P Γ :=
  j₁.comap (.mk' _ e.fst_mul) _ e.leaf.isFn_fst e.leaf_fst_smul * j₂.comap (.mk' _ e.snd_mul) _ e.leaf.isFn_snd e.leaf_snd_smul

@[simp] theorem cocycle_apply (j₁ : Cocycle σ P₁ Γ₁) (j₂ γ i z) :
    e.cocycle j₁ j₂ γ i z = j₁ (e.group.fst γ) i (e.leaf.fst z) * j₂ (e.group.snd γ) i (e.leaf.snd z) := rfl

def weight (ρ₁ : σ → H₁ → P₁ → ℝ≥0) (ρ₂ : σ → H₂ → P₂ → ℝ≥0) (i : σ) (g : H) (z : P) : ℝ≥0 :=
  ρ₁ i (e.base.fst g) (e.leaf.fst z) * ρ₂ i (e.base.snd g) (e.leaf.snd z)

end Factors

structure IsProduct (e : Factors P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂) (L : Label K P Γ H) (L₁ : Label K P₁ Γ₁ H₁) (L₂ : Label K P₂ Γ₂ H₂) : Prop where
  disjoint : Disjoint L₁.allSites L₂.allSites
  allSites : L.allSites = L₁.allSites ∪ L₂.allSites
  window : L.window = e.base.fst ⁻¹' L₁.window ∩ e.base.snd ⁻¹' L₂.window
  cut {Z₁ Z₂} : MeasurableSet Z₁ → MeasurableSet Z₂ → L.cut (e.base.fst ⁻¹' Z₁ ∩ e.base.snd ⁻¹' Z₂) = L₁.cut Z₁ * L₂.cut Z₂
  move (γ z) : L.move γ z = L₁.move (e.group.fst γ) (e.leaf.fst z) * L₂.move (e.group.snd γ) (e.leaf.snd z)
  chart : L.chart.sites = L₁.chart.sites ∪ L₂.chart.sites
  jets : ∃ u : ∀ i, Halves (L.Idx i) (L₁.Idx i) (L₂.Idx i),
    (∀ i v w x y, L.chart.Joins v w x y ↔ L₁.chart.Joins ((u i).fst v) ((u i).fst w) x y ∧ L₂.chart.Joins ((u i).snd v) ((u i).snd w) x y) ∧
    ∀ 𝕜 f₁ f₂, IsFn 𝕜 f₁ → IsFn 𝕜 f₂ → ∀ i z v,
      L.jet i z (e.leaf.outer f₁ f₂) v = L₁.jet i (e.leaf.fst z) f₁ ((u i).fst v) * L₂.jet i (e.leaf.snd z) f₂ ((u i).snd v)

namespace IsProduct
variable {e : Factors P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂} {L : Label K P Γ H} {L₁ : Label K P₁ Γ₁ H₁} {L₂ : Label K P₂ Γ₂ H₂}

theorem symm (h : IsProduct e L L₁ L₂) : IsProduct e.symm L L₂ L₁ where
  disjoint := h.disjoint.symm
  allSites := h.allSites.trans (Set.union_comm ..)
  window := h.window.trans (Set.inter_comm ..)
  cut m n := (congrArg L.cut (Set.inter_comm ..)).trans ((h.cut n m).trans ((L₁.cut_on_allSites _).commute (L₂.cut_on_allSites _) h.disjoint))
  move γ z := (h.move γ z).trans ((L₁.on_move ..).commute (L₂.on_move ..) h.disjoint)
  chart := h.chart.trans (Finset.union_comm ..)
  jets := let ⟨u, a, b⟩ := h.jets; ⟨fun i => (u i).symm, fun _ _ _ _ _ => (a ..).trans and_comm, fun 𝕜 f g k l i z v =>
    (congrArg (L.jet i z · v) (funext fun _ => mul_comm ..)).trans ((b 𝕜 g f l k i z v).trans (mul_comm ..))⟩

@[irreducible] def slice (_ : IsProduct e L L₁ L₂) (w : P₂) : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] L₁.Fun :=
  Classical.epsilon fun Φ : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] L₁.Fun => ∀ s y, Φ s y = s (e.leaf.pair y w)

def slices (h : IsProduct e L L₁ L₂) : L.Fun →ₗ[UnitBallSubring₆ K] P₂ → L₁.Fun := .pi fun w => (h.slice w).restrictScalars _

@[simp] theorem slices_apply (h : IsProduct e L L₁ L₂) (s w) : h.slices s w = h.slice w s := rfl

@[irreducible] def tens (_ : IsProduct e L L₁ L₂) (t : L₂.Fun) : L₁.Fun →ₗ[(Bop K)ᵐᵒᵖ] L.Fun :=
  Classical.epsilon fun Φ : L₁.Fun →ₗ[(Bop K)ᵐᵒᵖ] L.Fun => ∀ s z, Φ s z = t (e.leaf.snd z) * s (e.leaf.fst z)

structure Lifts (h : IsProduct e L L₁ L₂) (Φ : L.End) (Φ₁ : L₁.End) : Prop where
  own : L₁.IsOwn Φ₁
  out {s : L.Fun} : (∀ z, L₂.cut .univ * s z = s z) → ∀ w, h.slice w (Φ s) = Φ₁ (h.slice w s)

end IsProduct

end SteinbergRankThree.Lam
