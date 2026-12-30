import Gln.GaussianModel.Varieties.Transfer.MatricesAtPlaces
import Gln.GaussianModel.Varieties.Transfer.NeumannRanks
import Gln.GaussianModel.Varieties.Transfer.Defs
noncomputable section
namespace GaussianVarieties.Transfer
open Matrix Filter Topology Contract GaussianCohomology MulOpposite
open GaussianFoundations.Laurent (OpField)
variable {A F R E T L α : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Fintype α] [Fintype L] [DecidableEq L]
  [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Ring E] [Algebra Qbar E]

def coef {G : Local A} : G.Coef →ₐ[Qbar] G.Oᵐᵒᵖ := G.coefs.val.op

structure Legs (G : Local A) (n : G.I → L → ℕ) where
  frame : G.Frame
  [has : G.Has frame]
  equiv (i) : (∀ l, Fin (n i l)) ≃ frame.w i

attribute [instance] Legs.has

def Legs.jet {G : Local A} {n : G.I → L → ℕ} (P : Legs G n) (𝔣 : G.Frame) (s : L × Qbar × ℝ) : G.Oᵐᵒᵖ :=
  op (𝔣.shift (wide P.frame fun i => (Line.jet (n i) s).reindex (P.equiv i) (P.equiv i)).unop)

variable {l : Ultrafilter T} {G : T → Local A} {Λ : T → Type} [∀ t, Ring (Λ t)] [∀ t, RamanujanBound.BigLength (Λ t)] {Q : ∀ t, (G t).Value (Λ t)} {N : ∀ t, Submodule (Λ t) (Q t)}
  (V : Sight l Q N) {γ : Germs F R}

namespace Sight

theorem congr {x y} (h : ∀ᶠ t in l, x t = y t) : V.ψ x = V.ψ y := by
  have := tendsto_nhds_unique (V.tendsto fun t => of fun _ _ : Unit => (x - y) t) ((V.tendsto fun t => of fun _ _ : Unit => (0 : ∀ t, (G t).Oᵐᵒᵖ) t).congr' (h.mono (by simp +contextual)))
  simpa [mrank_unique, -Pi.sub_apply, -Pi.zero_apply, sub_eq_zero, show V.ψ (fun _ => 0) = 0 from map_zero _] using this

variable (γ) in
structure Generic (φ : E →+* V.carrier) (ε : E →ₐ[Qbar] F) (u : Bool → ∀ t, (G t).I → ℕ) (σ : Bool → T → Qbar →+* Qbar) : Prop where
  scalars (c) : φ (algebraMap Qbar E c) = V.ψ fun _ => algebraMap Qbar _ c
  big (k t) : Tendsto (u k t) (G t).filter atTop
  lines {L : Type} [Fintype L] [DecidableEq L] (side : L → Bool) (𝔣 : ∀ t, (G t).Frame) [∀ t, (G t).Has (𝔣 t)] {b : ℝ} : 0 < b → (∃ n : ℕ, b = n) →
    ∃ P : ∀ t, Legs (G t) fun i l => ⌈b * u (side l) t i⌉₊, ∀ {α β : Type} [Fintype α] [Fintype β] (M : Matrix α β (L × Qbar × ℝ ⊕ E)),
      (∀ p q s, M p q = .inl s → IsIntegral A s.2.1) →
        mrank (M.map (Sum.elim (fun s => V.ψ fun t => (P t).jet (𝔣 t) (s.1, σ (side s.1) t s.2.1, s.2.2)) φ)) = γ.lineRank b (M.map (Sum.map id ε))

def Lifts (φ : E →+* V.carrier) (f' : ∀ t, α → (G t).Coef) (f : α → E) : Prop := ∃ z : V.carrierˣ, (∃ c : ∀ t, (G t).Coef, V.ψ (coef <| c ·) = z) ∧ ∀ a, V.ψ (coef <| f' · a) = φ (f a) * z

end Sight

def unitOn (v : Place A) (side : Bool) (i : v.I) : ℕ := (if side then v.q else 1 : ℕ) * v.N i

def conjOn (v : Place A) (side : Bool) : Qbar →+* Qbar := if side then v.conj.toRingHom else .id _

variable (γ)

def ShallowLines (l : Ultrafilter ℕ) (v : ℕ → Place A) (lifts : Subalgebra Qbar (F × ∀ t, (v t).Coef)) : Prop :=
  ∀ {L : Type} [Fintype L] [DecidableEq L] (side : L → Bool) {b : ℝ}, 0 < b → (∃ n : ℕ, b = n) → ∃ P : ∀ t, Legs (v t).toLocal fun i k => ⌈b * unitOn (v t) (side k) i⌉₊,
    ∀ {α β : Type} [Fintype α] [Fintype β] (M : Matrix α β (L × Qbar × ℝ ⊕ lifts)), (∀ p q s, M p q = .inl s → IsIntegral A s.2.1) → ∀ ε > 0, ∀ᶠ t in l,
      ∀ 𝔣 ∈ (v t).frames, (v t).Near ε (γ.lineRank b (M.map (Sum.map id (·.1.1)))) fun Q N =>
        rankOn Q N (M.map (Sum.elim (fun s => (P t).jet 𝔣 (s.1, conjOn (v t) (side s.1) s.2.1, s.2.2)) fun x => coef (x.1.2 t)))

def DeepLines (tame : Subalgebra Qbar F) (v : Place A) {Λ : ℕ → Type} [∀ n, Ring (Λ n)] [∀ n, RamanujanBound.BigLength (Λ n)] (deep : ∀ n, v.Value (Λ n))
    (row : ℕ → ∀ {α : Type} [Fintype α], (α → F) → α → v.Coef) : Prop := ∀ l : Ultrafilter ℕ, (l : Filter ℕ) ≤ atTop → ∃ (V : Sight l deep fun _ => ⊤) (φ : tame →+* V.carrier),
  V.Generic γ φ tame.val (fun _ _ => v.N) (fun _ _ => .id _) ∧ ∀ {α : Type} [Fintype α] (f : α → tame), V.Lifts φ (row · (f ·)) f

end GaussianVarieties.Transfer
