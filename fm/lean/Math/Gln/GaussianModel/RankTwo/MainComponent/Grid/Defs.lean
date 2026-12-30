import Gln.GaussianModel.RankTwo.MainComponent.Grid.ExplicitRing
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Defs

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Lin.Sub ValuedField Finset Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P Ω : Type}

namespace Cone
variable {ρ γ : Axis} {S : Set Site} {μ : ℝ} (C : Cone K ρ γ S μ)

def HasDiagonal : Prop := ∀ w θ, ρ.ε ≤ θ → γ.ε ≤ θ → ∀ t, γ.mass t ≤ 2 * w - 20 * θ → ∃ f, IsFunction S C.ker f ∧
  (∀ r c, opImage f (ball 0) ≤ ball (w - θ) ⊔ sub (C.ker r c)) ∧ (∀ c ∈ t, opImage f (ball 0) ≤ ball θ ⊔ sub (univ.inf (C.ker · c))) ∧
    ∀ r t', γ.mass t' ≤ w + 9 * θ → ∃ h, IsFunction S C.ker h ∧ opImage (C.eqn ∅ t' (w + 9 * θ) - h * f) (ball 0) ≤ ball θ ⊔ sub (univ.inf (C.ker r))

def Multiplies (c : γ) (η : ℝ) : Prop := ∃ (T : Set Site) (g : Equiv.Perm Site) (π : Op K) (U : K.Sub Unit), T.Countable ∧ Disjoint S T ∧ g '' S ⊆ T ∧
  On (S ∪ T) π.graph ∧ On T U ∧ η ^ 2 * μ ≤ rk U ∧ opImage π (ball 0) ≤ lat U ∧ ∀ r, π.graph.relImage (C.ker r c) ≤ C.ker r c ∧
    exc (π.graph.relImage (perm g (C.ker r c))) (C.ker r c) ≤ 3 * η * μ * rk U ∧
      ∃ E, On T E ∧ rk E ≤ rk U ∧ twist η (lat U) ≤ opImage π (lat E) ⊔ sub (C.ker r c)

end Cone

variable (K P Ω) in
structure Grid where
  (ρ γ : Axis)
  sites : Set Site
  countable : sites.Countable
  μ : ℝ
  pos : 0 < μ
  cone : Ω → Cone K ρ γ sites μ
  pt : Ω → ρ → γ → P

namespace Grid
variable (C : Grid K P Ω) (A : P → K.Sub Unit)

@[reducible] def swap : Grid K P Ω := ⟨C.γ, C.ρ, C.sites, C.countable, C.μ, C.pos, fun ω => (C.cone ω).swap, fun ω c r => C.pt ω r c⟩

def van (ω : Ω) : Finset C.ρ → Finset C.γ → ℝ → K.Mod Unit := (C.cone ω).van fun r c => A (C.pt ω r c)

def len (Y Z : K.Mod Unit) : ℝ := C.γ.ε / C.μ * ValuedField.len Y Z

def rowLen (Y : K.Mod Unit) (Θ : ℝ) (r : C.ρ) (ω : Ω) : ℝ := C.len Y (C.van A ω {r} univ Θ)

end Grid

variable (K) in
structure Grids (w : Weight P) where
  Ω : Type
  mean : Weight Ω
  [isMean : mean.IsMean]
  filter : Filter (Grid K P Ω)
  [neBot : filter.NeBot]
  law : ∀ᶠ C in filter, ∀ r c f, Bdd f → (mean fun ω => f (C.pt ω r c)) = w f
  off {T : Set Site} : T.Countable → ∀ᶠ C in filter, Disjoint C.sites T
  fine {η : ℝ} : 0 < η → ∀ᶠ C in filter, C.ρ.ε ≤ η ∧ C.γ.ε ≤ η
  long (M : ℝ) : ∀ᶠ C in filter, M ≤ C.ρ.mass univ ∧ M ≤ C.γ.mass univ

attribute [instance] Grids.isMean Grids.neBot

namespace Grids
variable {w : Weight P} (G : Grids K w)

@[reducible] def swap : Grids K w where
  Ω := G.Ω
  mean := G.mean
  filter := G.filter.map Grid.swap
  law := eventually_map.2 <| G.law.mono fun _ h c r => h r c
  off := G.off
  fine h := eventually_map.2 <| (G.fine h).mono fun _ => And.symm
  long M := eventually_map.2 <| (G.long M).mono fun _ => And.symm

def Steady {α : Type*} (m : P → α) : Prop := ∃ f : G.Ω → α, ∀ᶠ C in G.filter, ∀ ω r c, m (C.pt ω r c) = f ω

def RowBound (X : Samp K P) (b : ℝ) : Prop := ∀ Θ ≥ 0, ∀ η > 0, ∀ᶠ C in G.filter, ∀ r,
  G.mean (C.rowLen X.kernel (lat X.source) Θ r) ≤ w X.rank * (Θ ^ 2 / 2 + b * Θ) + η

def Fills (X : Samp K P) (a b η : ℝ) : Prop := ∀ᶠ C in G.filter, ∀ s t, C.ρ.mass s ≤ a ∨ #s ≤ 1 → C.γ.mass t ≤ b ∨ #t ≤ 1 →
  (1 - η) * (#s * #t * C.μ * w X.rank) ≤ G.mean fun ω => len (lat X.source) (C.van X.kernel ω s t 1)

structure Gauss (g : Weight P) where
  pt (C : Grid K P G.Ω) : G.Ω → C.ρ → P
  law : ∀ᶠ C in G.filter, ∀ r f, Bdd f → (G.mean fun ω => f (pt C ω r)) = g f

variable {G} {g : Weight P}

def Gauss.Sees (Γ : G.Gauss g) (X : Samp K P) (b : ℝ) : Prop := ∀ k ≥ 0, ∀ Θ ≥ 0, ∀ η > 0, ∀ Y ≤ lat X.source, ∀ᶠ C in G.filter, ∀ r,
  (G.mean fun ω => |C.len Y (twist k (lat X.source) ⊔ C.van X.kernel ω {r} univ Θ) -
    Θ * len Y (twist k (lat X.source) ⊔ sub (X.kernel (Γ.pt C ω r)))|) ≤ w X.rank * (4 * k * (b + k)) + η

end Grids
end RankTwoForms.Component
