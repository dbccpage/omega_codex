import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.LengthsAlongBase
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.Relation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.OneCell

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Inner.Folding
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone Pairs
open Robustness.Along (Obeys Stem IsMatrixImage)
local notation "Cvx" => Grand.Limit.IsConvex
variable {B : Ground} {P P₀ I κ F : Type} [Limit.Divisors P] [Limit.Divisors P₀] [Fintype κ] [DecidableEq κ] {d d₀ N W : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕏₀ : Model P₀ d₀}
  {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {h : B.SplitsAt tripleUltrafilter} {f : 𝕏.self.C →ₒ B.E} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]
  {𝒰 : Ultrafilter I} {c : B.Cell 𝒰} {a Z : Deg H} {𝓑 : ∀ n, Submodule ℚ (𝕏.E n)}

namespace Summands
variable {s : Summands N W H A h f κ c} {m : ℕ} {Q : Inner 𝕏.self H A} {𝒯 : κ ⊕ κ → Set (Deg H)} (site : ∀ l, (s.term l).Q.site = Q.site)
include site

theorem isScalar_slice (along : ∀ l, (s.term l).IsAlong 𝓑 Z) (p : Weak.ample H a) (t T) :
    Robustness.Along.IsScalar (Robustness.Along.scalars m c ((s.O.φ m).comp Q.hide)) T (Robustness.Along.slice (fun l => (s.stem m along l).clean (𝒯 l)) t a) := .heap fun l => by
  rw [← hide_eq site l]; unfold Robustness.Along.part
  split; exacts [Term.isScalar_clean m (s.outlet l) (s.le l) (s.low l) (s.high l) (𝒯 l) p T,
    Term.isScalar m (s.outlet l) (s.le l) (s.high l) (Weak.isConvex_of_ample p) T]

theorem IsStableUnderFixedScalars.spread {V x y} {r : ∀ l, (s.leaf m l).Row ((x : _ → _) l) ((y : _ → _) l) 0} (k : s.IsStableUnderFixedScalars m Q (relation r V)) (along : ∀ l, (s.term l).IsAlong 𝓑 Z) {b : Deg H}
    (p : Weak.ample H b) (q : Cvx (a - b).1) : s.IsStableUnderFixedScalars m Q (Pairs.spread 𝒯 Sum.isLeft V r b (a - b) a) :=
  have am : Weak.ample H a := add_sub_cancel b a ▸ (Weak.ample H).add p q
  Robustness.Along.IsScalar.spread (s.stem m along) 𝒯 Sum.isLeft (Weak.isConvex_of_ample p) q (k.map site along .zero (Weak.isConvex_of_ample am)) (isScalar_slice site along am .univ _)

set_option maxHeartbeats 400000 in
theorem exists_baseSurjectionDatum_summands [Countable I] (splits : B.SplitsAt 𝒰) (big : 𝕏.IsBig H) (consts : ∀ x, f x ∈ B.consts) (inv : s.Inverts m 𝒯) {O : Robustness.Compare.Order 𝕏 H}
    (taken : O.taken = Q.site ⁻¹' B.sites) (am : Weak.ample H O.p) {pull S 𝓒} {low : 𝕏₀.Lower 𝕏 pull} (base : Robustness.Along.IsBase (Y := 𝕏.self) O.Z low S 𝓒)
    (mem : ∀ g ∈ O.base, Transport.ground 𝕏.self g ∈ S) (along : ∀ l, (s.term l).IsAlong (Robustness.Along.exps low 𝓒) O.Z) {j : F → _} {ψ}
    (obeys : ∀ l, Obeys (s.term l).R j ψ ⊤) (value : ∀ y ∈ S, Lies O.takenᶜ y → ∃ x, j x = y ∧ Lies B.sitesᶜ (ψ x)) {rows : Set (Deg H)}
    {U : ∀ a, Submodule (s.O.𝕋 m).base.Cᵐᵒᵖ ((total (s.pure m 𝒯)).obj a)} (each : ∀ a ∈ rows, Weak.ample H a ∧ s.IsStableUnderFixedScalars m Q (U a) ∧
      ((toHalf (s.pure m 𝒯) Sum.isLeft true).app a).hom.ker ⊓ ((toHalf (s.pure m 𝒯) Sum.isLeft false).app a).hom.ker ≤ U a)
    {k : Deg H → ℕ} {val : ∀ a, (total (s.pure m 𝒯)).obj a →ₗ[(s.O.𝕋 m).base.Cᵐᵒᵖ] Fin (k a) → (s.O.𝕋 m).base.C}
    (bed : ∀ a S (U : Submodule _ ((total (s.pure m 𝒯)).obj a)), Robustness.Compare.LiesOn S (U.map (Pairs.chart (s.pure m 𝒯) a)) → Robustness.Compare.LiesOn S (U.map (val a))) :
    ∃ V, Robustness.Compare.BaseSurjectionDatum val (fun j a => ((toHalf (s.pure m 𝒯) Sum.isLeft j).app a).hom.ker) U rows O V :=
  have reads := Q.reads s.O consts m
  Robustness.Along.exists_baseTransport_of_cell (c := c) (m := m) (h := h) (e := s.on) (Q := fun l => (s.term l).R.twist (s.term l).S.cv) (φ := s.O.φ m) (ρ := (s.O.φ m).comp Q.hide) splits
    (fun l => (s.stem m along l).clean (𝒯 l)) Sum.isLeft (fun l => ((s.term l).S.hide_eq m (s.outlet l)).trans (hide_eq site l))
    taken ⟨reads.1, reads.2, reads.3⟩ (B.countable.preimage Q.site.injective) bed big base
    (fun l => (along l).lean.isFlat (s.term l).S.cv h (s.cell l) m (s.O.φ m)) am mem (fun l _ _ _ g k => (Inner.bed (s.outlet l) h ((s.term l).S.ready.twist (s.term l).S.cv).sound m).smul g k)
    (fun l => (obeys l).twist (s.term l).S.cv) value fun a i => let ⟨p, fair, le⟩ := each a i; ⟨p, isLevel big along base.isFilled base.cvx inv p, le, fair, (isScalar_slice site along p · _)⟩

omit site in
theorem still {J : Type} {w : Robustness.Compare.Wish 𝕏 H J} {O : Robustness.Compare.Order 𝕏 H} (big : 𝕏.IsBig H) (along : ∀ l, (s.term l).IsAlong 𝓑 O.Z) (filled : Robustness.Along.IsFilled O.Z 𝓑)
    (cZ : Cvx O.Z.1) (inv : s.Inverts m 𝒯) (taken : O.taken = Q.site ⁻¹' B.sites) (poles : ∀ o ∈ w.poles, ∃ t ≥ (0 : ℝ), t • O.Z = o) (am : ∀ a ∈ w.rows, Weak.ample H a)
    {U : ∀ a, Submodule (s.O.𝕋 m).base.Cᵐᵒᵖ ((total (s.pure m 𝒯)).obj a)} (each : ∀ a ∈ w.all, Weak.ample H a ∧ s.IsStableUnderFixedScalars m Q (U a) ∧
      ((toHalf (s.pure m 𝒯) Sum.isLeft true).app a).hom.ker ⊓ ((toHalf (s.pure m 𝒯) Sum.isLeft false).app a).hom.ker ≤ U a)
    (kills : ∀ l, ∀ z ∈ O.𝒵, ∀ ⦃a b : Deg H⦄, Cvx a.1 → Cvx b.1 → ∀ t ∈ 𝕏.self.all.sec ↑(b - a - z), (s.term l).R.on (s.cell l) m a b (fun _ => t) = 0) :
    Robustness.Compare.Still w O (toHalf (s.pure m 𝒯) Sum.isLeft) U :=
  Robustness.Along.still (Z := Robustness.Along.scalars m c ((s.O.φ m).comp Q.hide)) (fun l => (s.stem m along l).clean (𝒯 l)) _ (taken ▸ B.countable.preimage Q.site.injective)
    (fun l _ => Term.injective_val m (s.outlet l) (s.le l)) (fun l => (Inner.bed (s.outlet l) h ((s.term l).S.ready.twist (s.term l).S.cv).sound m).const) cZ poles
    (fun a i => ⟨am a i, isLevel big along filled cZ inv (am a i)⟩) (taken ▸ each) fun l _ p z i => Term.kills_clean m (s.outlet l) (s.le l) (𝒯 l) p (kills l z i)

end Summands
end FormsAsCovers.Summit.Prime.Inner.Folding
