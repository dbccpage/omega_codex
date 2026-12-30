import Gln.GaussianModel.LanglandsGroup.Defs
import Gln.GaussianModel.Foundations.Integers.Main

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers

variable {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'} {Z Z' : Flow} {F : SubField L} {τ : PartialFieldEmb F L'}
  {ι : Type} [Finite ι] {X : L.Sub ι}

variable (Θ Θ' τ) in
structure KeepsFlow : Prop where
  const {ι : Type} [Finite ι] {X : L.Sub ι} : Neutral X → Neutral (τ X)
  mem {ι : Type} [Finite ι] {X : L.Sub ι} : Θ.field X → Θ'.field (τ X)
  flow {ι : Type} [Finite ι] (t) {X : L.Sub ι} : Θ.field X → Θ'.cover.act t (τ X) = τ (Θ.cover.act t X)

theorem KeepsFlow.act_eq (h : KeepsFlow Θ Θ' τ) (N : Cover Θ Z) (N' : Cover Θ' Z') {z u} (p : Z.pos z = Z'.pos u) (x : Θ.field X) :
    N'.act u (τ X) = τ (N.act z X) := by
  rw [N'.apply_eq Θ'.cover.toAbove (u' := Flow.line.real (Z'.pos u)) (by simp) (h.mem x), h.flow _ x,
    N.apply_eq Θ.cover.toAbove (u' := Flow.line.real (Z'.pos u)) (by simpa) x]

theorem KeepsFlow.congr (h : KeepsFlow Θ Θ' τ) {F' : SubField L} {σ : PartialFieldEmb F' L'}
    (e : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Θ.field X → σ X = τ X) : KeepsFlow Θ Θ' σ where
  const n := by rw [e (Θ.constants_le n)]; exact h.const n
  mem x := by rw [e x]; exact h.mem x
  flow t _ x := by rw [e x, e (Θ.cover.act.mem t x), h.flow t x]

end LanglandsGroupTheory
