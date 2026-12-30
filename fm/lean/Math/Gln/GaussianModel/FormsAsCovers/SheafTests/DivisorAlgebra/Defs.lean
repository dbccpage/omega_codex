import Gln.GaussianModel.AllRanks.Variety.FreePolytopes

noncomputable section
namespace FormsAsCovers.Tests
open Grand Grand.Variety GaussianFoundations.Laurent QuaternionForms Filter Topology
open scoped ENNReal

structure Tower (K : Type) [OpField K] (d : ℕ) (P : Type) where
  E : ℕ → Type
  [group : ∀ n, AddCommGroup (E n)]
  [module : ∀ n, Module ℚ (E n)]
  X (n : ℕ) : Variety K (E n) d
  Near : (P → ℝ) → (∀ n, Val (E n) → ℝ) → Prop
  polytope {D Q} : Near D Q → ∀ n, IsPolytope (Q n)
  zero : Near 0 0
  add {D D' Q Q'} : Near D Q → Near D' Q' → Near (D + D') (Q + Q')
  sup {D D' Q Q'} : Near D Q → Near D' Q' → Near (D ⊔ D') (Q ⊔ Q')
  smul {D Q} {c : ℝ} : Near D Q → 0 ≤ c → ∃ Q', Near (c • D) Q'
  vol : (P → ℝ) → ℝ
  tendsto {D Q} : Near D Q → Tendsto (fun n => (X n).vol (Q n)) late (𝓝 (vol D))
  narrow : ∃ (h : ℕ → P → ℝ) (N : ℕ → ∀ n, Val (E n) → ℝ), Antitone N ∧ (∀ j, Near (h j) (N j) ∧ 0 ≤ N j ∧ 0 < vol (h j)) ∧
    ∀ D Q, Near D Q → Tendsto (fun j => vol (h j + D)) atTop (𝓝 (vol D))

namespace Tower
attribute [instance] group module
variable {K P : Type} [OpField K] {d : ℕ} (T : Tower K d P)

abbrev Ring : Type := ∀ n, (T.X n).Lim

abbrev Deg : Type := ∀ n, Val (T.E n) → ℝ

abbrev Sub : Type := ∀ n, Submodule (Values K)ᵐᵒᵖ (T.X n).Amb

def Almost (V W : T.Sub) : Prop := Tendsto (fun n => Rk (V n) (W n)) late (𝓝 0)

def Maps (Q : T.Deg) (s : T.Ring) : Prop :=
  ∀ ⦃D R⦄, T.Near D R → T.Almost (fun n => ((T.X n).Γ (R n)).map ((T.X n).act (s n))) fun n => (T.X n).Γ (Q n + R n)

def IsSection (D : P → ℝ) (s : T.Ring) : Prop := s = 0 ∨ ∃ U Q, T.Near U Q ∧ U ≤ D ∧ T.Maps Q s

end Tower
end FormsAsCovers.Tests
