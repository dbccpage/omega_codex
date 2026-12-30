import Gln.Reciprocity.FontaineMazur.JetTransfer.Defs
import Gln.Reciprocity.FontaineMazur.DeRham.Sections.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Curve

open Finset Filter Topology MetricLattice CompleteMetricLattice RealFiltration
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer
open Cover

variable {Λ : DepthSpace} {G : Ground Λ} {K : Type} [Group K] [SheetGroup K] [Fintype K] {P : PrimeDepths Λ}
  {law : FrobeniusLaw K} {V : Cover.Places P law} {Q : Form K}

variable (G K) in
structure Short where
  η : ℝ
  d : ℝ
  S : (Pt K → ℝ) → G.Sub

namespace Short

def jets (i : Short G K) (ν : ℝ) (γ : K) (s : ℝ) : G.Sub :=
  i.S (max s 0 • DeRham.cell (Set.Ico (log ν) (log ν + i.η)) γ)

def unit (i : Short G K) : ℝ := i.η / (Fintype.card K * i.d)

variable (G V Q) in
def filter : Filter (Short G K) :=
  (𝓝[>] 0).bind fun η => atTop.bind fun d => (𝓟 {S | IsCurve V Q d S}).map (mk η d)

omit [Fintype K] in
theorem eventually_iff {p : Short G K → Prop} :
    (∀ᶠ i in filter G V Q, p i) ↔ ∀ᶠ η in 𝓝[>] 0, ∀ᶠ d in atTop, ∀ S, IsCurve V Q d S → p ⟨η, d, S⟩ := .rfl

end Short

end FontaineMazurTheory.Transfer
