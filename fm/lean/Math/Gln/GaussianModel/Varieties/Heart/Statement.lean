import Gln.GaussianModel.Varieties.Heart.Defs

noncomputable section
namespace GaussianVarieties.Heart
open GaussianCohomology GaussianFoundations.Laurent TensorProduct Marked Finset Filter
open Fintype (card)
variable {R : Type} [OpField R] [Algebra Qbar R] {S : Blocks} {α J V V' : Type} [Fintype α] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']

def Local (x : Marked R R J V) (y : Marked R R J V') (s : Finset J) (η : ℝ) (g : V →ₗ[R] V') : Prop := x.Linear y g ∧ x.loss y s g ≤ η

def Bounded (T : Marked.Formula J R α) (s : Finset J) (b : ℕ) : Prop := T.conds.Uses s ∧ card T.β ≤ b ∧ T.conds.ncard ≤ b

def defects (n : ℕ) (W : Conds S.Spot R α) (grid : Finset ℤ) : ℝ :=
  ∑ a ∈ grid, defect S n (fun a => ((S.lineSpace R (S.units n) fun i => a * S.units n i).reindex Blocks.Spot.mark).sol W) ⊥ a

namespace Probes
variable (S) (K : Probes R S.width) (L : ℕ) (C : ℝ)

section
variable {S} (z : Stage R S.width) (n : ℕ) (W : Conds S.Spot R α)

structure Part where
  N : ℕ
  pos : 0 < N
  src : Submodule R (Fin N → α → K.src.Space z)
  tgt : Submodule R (Fin N → α → K.tgt.Space z)
  mid : ℤ → Submodule R (Fin N → α → K.mid.Space z)
  src_le : src ≤ .pi .univ fun _ => (K.src.on z n 0).sol W
  tgt_le : tgt ≤ .pi .univ fun _ => (K.tgt.on z n 0).sol W
  mid_le (a) : mid a ≤ .pi .univ fun _ => (K.mid.on z n a).sol W
  fg (a) : (mid a).FG
  times_mem {a b : ℤ} {c : R} {f v} : (∀ x, Commute c (z.e x)) → f ∈ S.forms Qbar (fun i => b * S.units n i) → v ∈ mid a →
    times (c ⊗ₜ S.reduce f) v ∈ mid (a + b)
  base : ℤ → Submodule R (α → K.mid.Space z)
  base_le (a) : base a ≤ .pi .univ fun _ => K.mid.sections z n a
  base_fg (a) : (base a).FG
  times_base {a b : ℤ} {c : R} {f v} : (∀ x, Commute c (z.e x)) → f ∈ S.forms Qbar (fun i => b * S.units n i) → v ∈ base a →
    times (c ⊗ₜ S.reduce f) v ∈ base (a + b)

variable {K z n W}
def Part.gain (A : K.Part z n W) (T : Marked.Formula S.Spot R α) : ℝ :=
  (2 * rdim R A.src - rdim R A.tgt) / A.N - (2 * rdim R ((K.src.on z n 0).val T) - rdim R ((K.tgt.on z n 0).val T))

structure Part.Improves (A : K.Part z n W) (T : Marked.Formula S.Spot R α) (s : Finset S.Spot) (η ε : ℝ) : Prop where
  regular : ∀ a : ℕ, a ≤ L → defect S n A.mid ⊥ a ≤ A.N * ε
  gain : 0 ≤ A.gain T + ε
  base_regular : ∀ a : ℕ, a ≤ L → defect S n A.base ⊥ a ≤ 0
  excess : ∀ a : ℕ, a ≤ L → exc (A.base a) ((K.mid.on z n a).val T) ≤ C * (A.gain T + ε)
  killed {β γ : Type} [Fintype β] (m : Matrix β γ (R ⊗[Qbar] S.Ring)) : (∀ b c x, Commute (m b c) (z.e x ⊗ₜ 1)) → ∀ a : ℕ, a ≤ L →
    rdim R (killed m (A.mid a)) / A.N ≤ rdim R (killed m (A.base a)) + card β * ε
  tgt (g) : Local (K.src.on z n 0) (K.tgt.on z n 0) s η g → exc (A.src.map ((g.compLeft α).compLeft _)) A.tgt ≤ A.N * ε
  mid (a : ℕ) (g) : a ≤ L → Local (K.src.on z n 0) (K.mid.on z n a) s η g → exc (A.src.map ((g.compLeft α).compLeft _)) (A.mid a) ≤ A.N * ε
end

def HasImprovableBound : Prop := ∀ (b : ℕ) (s : Finset S.Spot), ∀ ε > 0, ∃ s', ∃ η > 0, ∀ s'', ∀ᶠ n : ℕ in atTop, ∀ (z : Stage R S.width) (α : Type) [Fintype α]
  (W : Conds S.Spot R α) (T : Marked.Formula S.Spot R α), card α ≤ b → W.ncard ≤ b → W.Uses s → T.conds.Uses s'' → Prod.map id T.out.mulVec '' W ⊆ T.conds →
    ∃ A : K.Part z n W, A.Improves L C T s' (η * z.vol n) (ε * z.vol n)

def Regularises : Prop := ∀ (b : ℕ) (s : Finset S.Spot), ∀ ε > 0, ∃ s', ∃ η > 0, ∀ᶠ n : ℕ in atTop, ∀ (z : Stage R S.width) (U V : Marked.Formula S.Spot R Unit)
  (g g' : Fin 2 → _), Bounded U s b → Bounded V s b →
    letI x := K.src.on z n 0
    letI y := K.tgt.on z n 0
    letI M := K.mid.on z n
    (∀ k, Local x y s' (η * z.vol n) (g k) ∧ Local x y s' (η * z.vol n) (g' k)) → ∀ a : ℕ, 0 < a → a + S.width + 1 < L →
      defect S n (M · |>.val U) (M · |>.val V) a ≤ ε * z.vol n + C * (
        exc (y.val U) (y.val V ⊔ ⨆ k, (x.val U).map ((g k).compLeft Unit)) + exc (x.val U ⊓ ⨅ k, (y.val V).comap ((g' k).compLeft Unit)) (x.val V) +
        |∑ a ∈ range (L + 1), exc ((M a).val U) ((M a).val V) - exc (x.val U) (x.val V) - exc (y.val U) (y.val V)|)

def Balances (grid : Finset ℤ) : Prop := ∀ s, ∀ᶠ n : ℕ in atTop, ∀ (z : Stage R S.width) (α : Type) [Fintype α] (T : Marked.Formula S.Spot R α), T.conds.Uses s →
  letI x := K.src.on z n 0
  letI y := K.tgt.on z n 0
  letI M := K.mid.on z n
  rdim R (x.val T) ≤ 2 * rdim R (y.val T) ∧ ∀ W : Conds S.Spot R α, W.Uses s →
    letI ε := C * card z.μ * defects n W grid
    (∀ a : ℕ, a ≤ L → exc (y.sol W) (y.val T) + C⁻¹ * exc ((M a).sol W) ((M a).val T) ≤ 2 * exc (x.sol W) (x.val T) + ε) ∧
      |∑ a ∈ range (L + 1), (M a).dim W - x.dim W - y.dim W| ≤ ε ∧ ∀ a : ℕ, a ≤ L → defect S n (M · |>.sol W) ⊥ a ≤ ε

structure Good (a₀ : ℤ) (grid : Finset ℤ) : Prop where
  pos : 0 < C
  le_tw (p) : a₀ ≤ K.src.tw p ∧ a₀ ≤ K.tgt.tw p ∧ a₀ ≤ K.mid.tw p
  le_grid : ∀ a ∈ grid, a₀ ≤ a
  rank_pos : ∀ p, K.mid.tw (p + 2) = K.mid.tw (p + 1) → ∀ m : Matrix _ _ R, m.map (· ⊗ₜ 1) = K.mid.cx.d (p + 1) →
    0 < ∑ q ∈ range p, (-1) ^ q * (card (K.mid.cx.V (q + 2)) : ℝ) + (-1) ^ p * mrank m
  improvable_bound : K.HasImprovableBound S L C
  regularises : K.Regularises S L C
  balances : K.Balances S L C grid

end Probes
end GaussianVarieties.Heart
