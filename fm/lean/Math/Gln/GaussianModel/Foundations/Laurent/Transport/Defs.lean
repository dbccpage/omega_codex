import Gln.GaussianModel.Foundations.Laurent.TwoVariables.Taylor

noncomputable section
namespace GaussianFoundations.Laurent
open Ser
variable {F K K' : Type} [OpField F] [OpField K] [OpField K'] {T : Type*} [MeasurableSpace T]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]

def Label.SlopeLE (u : Label (Ser (Ser F)) T) (σ : ℝ) : Prop := ∀ r > σ, ∃ a, u.In (ValAt (F := F) r a)

def Link.SlopeLE (m : Link (Ser (Ser F)) G) (σ : ℝ) : Prop := ∀ r > σ, ∃ a, m.EntryIdempotentsMem (ValAt (F := F) r a)

namespace Cover

def between (Y : Cover K G) (φ ψ : K →ₒ Ser K') : Link (Ser K') G :=
  Classical.epsilon fun m => (Y.image φ).IsIso (Y.image ψ) m ∧ m.value atZero = (Y.image ψ).toLink.value atZero

variable (Y : Cover (Ser F) G)

def transport : Link (Ser (Ser F)) G := Y.between taylor C

structure SlopeLE (σ : ℝ) : Prop where
  nonneg : 0 ≤ σ
  link : Y.transport.SlopeLE σ

def slope : ℝ := sInf {σ | Y.SlopeLE σ}

def Tame : Prop := Y.SlopeLE 0

end Cover
end GaussianFoundations.Laurent
