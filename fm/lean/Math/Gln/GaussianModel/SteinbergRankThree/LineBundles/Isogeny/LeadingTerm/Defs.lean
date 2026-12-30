import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.Multiaffine
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.GradedModuleOfWeight
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Kunneth.LatticeGenerators

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Filter MeasureTheory Isogeny.Leading
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Δ H I B α : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  [Group Δ] [MulAction Δ P] [MulAction Δ H] [Fintype I] [Fintype B] {j k : Cocycle σ P Δ} {ρ θ : σ → H → P → ℝ≥0}

structure IsKept (j : Cocycle σ P Δ) (ρ : σ → H → P → ℝ≥0) : Prop where
  metric : IsMetric ρ
  keeps : j.Keeps ρ

theorem IsKept.one : IsKept (1 : Cocycle σ P Δ) (1 : σ → H → P → ℝ≥0) := ⟨show IsMetric fun _ _ _ => 1 by ordinary, .const 1⟩
theorem IsKept.mul (a : IsKept j ρ) (b : IsKept k θ) : IsKept (j * k) (ρ * θ) := ⟨a.1.mul b.1, a.2.mul b.2⟩

theorem IsKept.prod {j : α → Cocycle σ P Δ} {ρ : α → σ → H → P → ℝ≥0} (h : ∀ a, IsKept (j a) (ρ a)) {s : Finset α} :
    IsKept (∏ a ∈ s, j a) (∏ a ∈ s, ρ a) := Finset.prod_hom_rel .one fun a _ _ => (h a).mul

variable [TatePeriod]

theorem Character.isKept (u : Character P Δ) (t) : IsKept (u.cocycle (σ := σ) t) (u.weight (H := H) t) := ⟨u.isMetric t, fun γ => .of_forall fun i g z => by
  simp only [Character.cocycle_apply, Character.weight, Torus.nnnorm_eq, ← NNReal.rpow_add Torus.ell_ne, u.smul]; congr 1; simp; ring⟩

def Character.degree (u : Character P Δ) : Additive (Cocycle σ P Δ) × (I →₀ ℕ) := (.ofMul (u.cocycle 1), 0)

variable (B) in
abbrev toriPolar : Polarisation (B → Clˣ) (B → Period) := .pi fun _ => Torus.polarisation

@[simps] def Character.eval (b : B) : Character (B → Clˣ) (B → Period) := ⟨(· b), Pi.evalMonoidHom _ b, isFn_apply b, fun _ _ => rfl⟩

theorem Character.prod_eval (t) : ∏ b, (eval b).cocycle (σ := σ) t = (toriPolar B).cocycle t := by ext; simp [cocycle, Finset.prod_pow]

namespace Twist.Setup

variable {τ : Twist K} {L : Label K P Δ H} (Y : τ.Setup L I)

def count (j : Cocycle σ P Δ) (a : Additive (Cocycle σ P Δ) × (I →₀ ℕ)) : ℝ :=
  realModuleDim₂ (.span (Bop K)ᵐᵒᵖ (Y.twist ((L.sections (j * a.1.toMul * Y.cocycle τ.margin)).restrictScalars _) a.2 : Set L.Fun))

theorem count_eq [IsLamination P Δ H] (h : IsKept (j * k) ρ) (c) : realModuleDim₂ (.span (Bop K)ᵐᵒᵖ (Y.lat (j * k) ρ c : Set L.Fun)) = Y.count j (.ofMul k, c) := by
  replace h := h.mul (show IsKept (Y.cocycle τ.margin) (Y.weight τ.margin) from .prod fun _ => .prod fun _ => Character.isKept ..)
  refine congrArg realModuleDim₂ (le_antisymm (Submodule.span_mono (Y.twist_mono fun _ m => m.1)) (Submodule.span_le.2 ?_))
  refine Y.twist_le (M := fun c => (Submodule.span (Bop K)ᵐᵒᵖ (Y.lat (j * k) ρ c : Set L.Fun)).restrictScalars _) (fun s m => ?_) (fun a b c s m => ?_) c
  · obtain ⟨m, z⟩ := m
    obtain ⟨t, r, l, rfl⟩ := mem_span_iff_deep.1 (((L.span_lat ..).trans (L.T_eq_sections h.1 h.2)).ge m)
    refine mem_span_iff_deep.2 ⟨t, r, Y.twist_zero.ge ⟨l, Y.mem_solutions.2 fun a b => mulPower_injective (K := K) t ?_⟩, rfl⟩
    simpa only [mulPower_apply, map_smul, smul_zero] using Y.mem_solutions.1 z a b
  · simp only [Submodule.restrictScalars_mem, lat] at m ⊢
    have := Submodule.apply_mem_span_image_of_mem_span (Y.pencil a b) m
    refine Submodule.span_mono ?_ this
    rintro _ ⟨x, m, rfl⟩; exact Y.pencil_mem a b m

end Twist.Setup

class Twist.Leading (τ : Twist K) : Prop where
  eq {L : Label K (Fin 2 × Fin 2 → Clˣ) (Fin 2 × Fin 2 → Period) (Fin 2 × Fin 2 → Odometer)} (Y : τ.Setup L (Fin 2)) :
    (∀ a b, Y.y a b = .eval (a, b)) → let j := (toriPolar _).cocycle 1
    mixed [(Y.y 0 0).degree, (Y.y 0 1).degree, (Y.y 1 0).degree, (Y.y 1 1).degree] (Y.count j) = realModuleDim₂ (L.sections j) / 16 ∧
    determinant Y.y (fun u v => mixed [(0, .single 0 1), u.degree, v.degree, (0, .single 1 1)] (Y.count j)) = -realModuleDim₂ (L.sections j) / 4

end SteinbergRankThree.Bundles
