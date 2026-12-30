import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Defs
import Gln.GaussianModel.SteinbergRankThree.Labels.TameFamilies.ClosedSpans

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H κ : Type} [Leaf P]

variable (K P) in
structure Jets where
  Idx : σ → Type
  [fintype : ∀ i, Fintype (Idx i)]
  [decEq : ∀ i, DecidableEq (Idx i)]
  deg (i) : Idx i ↪ (Var P →₀ ℕ)
  deg_lt (i u v) : deg i u v < σ.N i
  exists_deg (i) {d : Var P →₀ ℕ} : d.degree < σ.N i → ∃ u, deg i u = d
  chart : Chart Idx
  chart_one : ordOp K chart (fun _ => 1) = 1

attribute [instance] Jets.fintype Jets.decEq

namespace Jets

variable (J : Jets K P)

def jet (i : σ) (z : P) (f : P → Cl) : J.Idx i → Cl := fun u => MvPowerSeries.coeff (J.deg i u) (Half.taylor z f)

def In (Λ : σ → Set (P → Cl)) (s : P → Bop K) : Prop := Spanned J.chart (fun i => (fun f z => J.jet i z f) '' Λ i) s

def Lies (Λ : σ → Set (κ → P → Cl)) (s : κ → P → Bop K) : Prop :=
  Spanned J.chart (fun i => (fun f (p : κ × P) => J.jet i p.2 (f p.1)) '' Λ i) fun p => s p.1 p.2

def analytic : Submodule (Bop K)ᵐᵒᵖ (P → Bop K) where
  carrier := {s | ∃ 𝕜, ∀ R, ∃ t, J.In (fun i => Sec 𝕜 (region P R) fun _ => size t i) s}
  zero_mem' := ⟨⊥, fun _ => ⟨0, Spanned.zero⟩⟩
  add_mem' := by
    rintro s s' ⟨𝕜, h⟩ ⟨𝕜', k⟩
    have m {𝕜 𝕜' : Coef} {R t u s} (h : J.In (fun i => Sec 𝕜 (region P R) fun _ => size t i) s) (k : 𝕜 ≤ 𝕜') (l : t ≤ u) :
        J.In (fun i => Sec 𝕜' (region P R) fun _ => size u i) s := Spanned.mono h <| .of_forall fun i => Set.image_mono fun f m =>
      ⟨m.1.mono k, fun z r => (m.2 z r).trans (NNReal.rpow_le_rpow_of_exponent_le one_lt_ell.le (by gcongr))⟩
    exact ⟨𝕜 ⊔ 𝕜', fun R => let ⟨t, h⟩ := h R; let ⟨u, k⟩ := k R; ⟨t ⊔ u, Spanned.add (m h le_sup_left le_sup_left) (m k le_sup_right le_sup_right)⟩⟩
  smul_mem' := by
    rintro a s ⟨𝕜, h⟩
    obtain ⟨n, l⟩ := pow_unbounded_of_one_lt ‖a.unop‖ (one_lt_ell : (1 : ℝ) < ℓ)
    have p : (0 : ℝ) < ℓ := ell_pos
    refine ⟨𝕜, fun R => let ⟨t, h⟩ := h R; ⟨n + t, fun S q o k => ?_⟩⟩
    have := Spanned.norm_le h o (r := ((ℓ : ℝ) ^ n)⁻¹) (by positivity) <| k.mono fun i k => Set.forall_mem_image.2 fun f m => by
      let c := ((ℓ : Cl) ^ (n * σ.N i))⁻¹
      have b : IsFn 𝕜 fun _ : P => c := isFn_const (inv_mem (pow_mem (natCast_mem ..) _))
      have e (z) : J.jet i z ((fun _ => c) * f) = c • J.jet i z f := by ext; simp [jet, b.taylor_mul m.1]
      have := k _ ⟨(fun _ => c) * f, ⟨b.mul m.1, fun z r => by
        grw [Pi.mul_apply, nnnorm_mul, m.2 z r]; simp [c, size, add_mul, NNReal.rpow_add ell_pos.ne', NNReal.rpow_mul, pow_mul]⟩, rfl⟩
      simp only [e, Matrix.mulVec_smul, ← Finset.smul_sum, norm_smul] at this
      rw [inv_pow, ← one_div, le_div_iff₀' (by positivity)]; simpa [c, pow_mul] using this
    change ‖∑ z ∈ S, _ * (s z * a.unop)‖ ≤ 1
    simp only [← mul_assoc]; grw [← Finset.sum_mul, norm_mul_le, this]; exact inv_mul_le_one_of_le₀ l.le (by positivity)

def Fun : Type := J.analytic

instance : AddCommGroup J.Fun := inferInstanceAs (AddCommGroup J.analytic)

instance : Module (Bop K)ᵐᵒᵖ J.Fun := inferInstanceAs (Module (Bop K)ᵐᵒᵖ J.analytic)

instance : FunLike J.Fun P (Bop K) := ⟨Subtype.val, Subtype.val_injective⟩

abbrev End : Type := Module.End (Bop K)ᵐᵒᵖ J.Fun

abbrev Sub : Type := Submodule (Bop K)ᵐᵒᵖ J.Fun

def Takes (A : σ → (P → Cl) → P → Cl) (s s' : P → Bop K) : Prop :=
  ∃ 𝕜, ∀ R, ∃ t, J.Lies (fun i => (fun f => ![f, A i f]) '' Sec 𝕜 (region P R) fun _ => size t i) ![s, s']

@[irreducible] def app (A : σ → (P → Cl) → P → Cl) : J.End := Classical.epsilon fun Φ : J.End => ∀ s : J.Fun, J.Takes A s (Φ s)

def mul (f : σ → P → Cl) : J.End := J.app fun i g => f i * g

@[irreducible] def left (a : Bop K) : J.End := Classical.epsilon fun Φ : J.End => ∀ s z, Φ s z = a * s z

end Jets

variable [TopologicalSpace H] [MeasureSpace H]

variable (K P H) in
structure Cuts extends Jets K P where
  window : Set H
  isOpen_window : IsOpen window
  bounded : IsCompact (closure window)
  nonempty : window.Nonempty
  sites : Set Site
  countable : sites.Countable
  disjoint : Disjoint sites chart.sites
  cut : Set H → Bop K
  cut_window : cut window = cut .univ
  cut_inter {Z Z'} : MeasurableSet Z → MeasurableSet Z' → cut (Z ∩ Z') = cut Z * cut Z'
  cut_union {Z Z'} : MeasurableSet Z → MeasurableSet Z' → Disjoint Z Z' → cut (Z ∪ Z') = cut Z + cut Z'
  on_cut (Z) : (cut Z).On sites
  norm_cut (Z) : ‖cut Z‖ ≤ 1
  unit : ℝ
  unit_pos : 0 < unit
  rank_cut {Z} : MeasurableSet Z →
    Tendsto (fun i => unit * volume.real (Z ∩ window) * (Fintype.card (Idx i) / σ.N i ^ Fintype.card (Var P))) σ.𝒰 (nhds (cut Z).rank)

namespace Cuts

variable (L : Cuts K P H)

def only (Z : Set H) : L.End := L.left (L.cut Z)

def LeOver (𝕜 : Coef) (s : P → Bop K) (ρ : σ → H → P → ℝ≥0) : Prop :=
  ∀ R Z (ρ₀ : σ → P → ℝ≥0), MeasurableSet Z → (∀ᶠ i in σ.𝒰, ∀ g ∈ Z ∩ L.window, ∀ z ∈ region P R, ρ i g z ≤ ρ₀ i z) →
    L.In (fun i => Sec 𝕜 (region P R) (ρ₀ i)) fun z => L.cut Z * s z

structure Le (s : L.Fun) (ρ : σ → H → P → ℝ≥0) : Prop where
  only_univ : L.only .univ s = s
  out : ∃ 𝕜, L.LeOver 𝕜 s ρ

end Cuts

variable [Group Γ] [MulAction Γ P] [MulAction Γ H]

variable (Γ H P) in
class IsFoliation : Prop where
  transversal : Transversal Γ H
  leafAction : LeafAction P Γ
  openPos : (volume : Measure H).IsOpenPosMeasure
  free {γ : Γ} {g : H} : γ • g = g → γ = 1
  proper {C : Set H} (R) : IsCompact C → {γ : Γ | (∃ g ∈ C, γ • g ∈ C) ∧ ∃ z ∈ region P R, γ • z ∈ region P R}.Finite

variable (Γ H P) in
class IsLamination : Prop extends IsFoliation P Γ H where
  cocompact {Z : Set H} : IsOpen Z → Z.Nonempty → ∃ R, ∀ (g : H) (z : P), ∃ γ : Γ, γ • g ∈ Z ∧ γ • z ∈ region P R

namespace IsLamination
export IsFoliation (transversal leafAction openPos free proper)
end IsLamination

open Matrix Kronecker in
def Mixes {ι : σ → Type} [∀ i, Fintype (ι i)] (R : Chart ι) (S : Set Site) (M : ∀ i, Set (κ → Matrix (ι i) (ι i) Cl)) (c : κ → Bop K) : Prop :=
  ∀ ⦃U : σ → Type⦄ [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] (R' : Chart U) (d : Disjoint R.sites R'.sites) {α : Type} (z : α → κ) {Λ s},
    Disjoint S R'.sites → Spanned (R.tens R' d) Λ s →
      Spanned (R.tens R' d) (fun i => .image2 (fun m v a => (m (z a) ⊗ₖ 1) *ᵥ v a) (M i) (Λ i)) fun a => c (z a) * s a

variable (K P Γ H) in
structure Label extends Cuts K P H where
  move : Γ → P → Bop K
  on_move (γ z) : (move γ z).On (sites ∪ chart.sites)
  move_one (z) : move 1 z = cut .univ
  move_cut (γ z) {Z} : MeasurableSet Z → move γ z * cut Z = cut (γ • Z) * move γ z
  move_mul (γ δ : Γ) (z) : move γ (δ • z) * move δ z = move (γ * δ) z * cut (δ⁻¹ • window)
  cut_move (γ z) : cut .univ * move γ z = move γ z
  tame (γ : Γ) (R) : Mixes chart sites (fun i => {m | ∃ f ∈ Integral ⊥ (region P R), ∀ 𝕜 g, IsFn 𝕜 g →
    ∀ z, (m z).mulVec (toJets.jet i z g) = toJets.jet i (γ • z) fun y => (f * g) (γ⁻¹ • y)}) (move γ)

namespace Label

variable (L : Label K P Γ H) (j : Cocycle σ P Γ)

@[irreducible] def push (γ : Γ) : L.End := Classical.epsilon fun Φ : L.End => ∀ s z, Φ s (γ • z) = L.move γ z * s z

def act (γ : Γ) : L.End := L.mul (j γ) * L.push γ

def sections : L.Sub := ⨅ γ : Γ, LinearMap.eqLocus (L.act j γ) (L.only (γ • L.window)) ⊓ LinearMap.eqLocus (L.only .univ) 1

def T (ρ : σ → H → P → ℝ≥0) : L.Sub := L.sections j ⊓ .span _ {s | L.Le s ρ}

def HasSeries (φ s : L.Fun) : Prop := ∀ z, HasSum (fun γ : Γ => L.act j γ φ z) (s z)

end Label

end SteinbergRankThree.Lam
