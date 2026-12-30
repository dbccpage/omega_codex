import Gln.GaussianModel.RationalPoints.Construction.Family.Basic
import Gln.GaussianModel.RationalPoints.Construction.Family.LinearSystem.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology Lin.Sub
open scoped ENNReal
variable {k : Type} [Field k] {ι κ β Ω V : Type} [Finite ι] [Finite κ] [Finite β] [AddCommGroup V] [Module k V]

variable (ι) in
def evalAt (w : β → Ω → k) (u : Ω) : Matrix ι (β × ι) k :=
  scalarMatrixOf k (fun x i => act (.of fun (_ : Unit) b => w b u) (fun b => x (b, i)) ()) fun _ _ _ => act_natural ..

theorem act_evalAt [Fintype β] (w : β → Ω → k) (u : Ω) (x : β × ι → V) : act (evalAt ι w u) x = fun i => ∑ b, w b u • x (b, i) := by
  rw [evalAt, act_scalarMatrix_of_formula]; simp [act_apply]

variable {L : Lin} [Module k L.M] [Linear k L]

def Curve.cut (w : β → Ω → k) (S : Finset Ω) (F : Ω → L.Sub ι) : L.Sub (β × ι) := S.inf fun u => (F u).scalarComap (evalAt ι w u)

variable [Ground k]

def InSystem (w : β → M k → k) : Prop := ∃ U a, IsSystem U a ∧ ∀ b, w b ∈ U

structure IsBasis (w : β → M k → k) (a : ℤ) : Prop where
  indep : LinearIndependent k w
  system : IsSystem (.span k (.range w)) a

def secBasis (D : M k →₀ ℤ) (b : Fin (Module.finrank k (Sec D))) : M k → k := Module.finBasis k (Sec D) b

theorem secBasis_mem (D : M k →₀ ℤ) (b) : secBasis D b ∈ Sec D := Subtype.prop _

@[simp] theorem span_secBasis (D : M k →₀ ℤ) : Submodule.span k (.range (secBasis D)) = Sec D := by
  rw [show secBasis D = (Sec D).subtype ∘ Module.finBasis k (Sec D) from rfl, Set.range_comp, Submodule.span_image]; simp

theorem isBasis_sec (D : M k →₀ ℤ) : IsBasis (secBasis D) D.degree :=
  ⟨(Module.finBasis k (Sec D)).linearIndependent.map' (Sec D).subtype (by simp), by simpa using isSystem_sec D⟩

omit [Finite β] in
theorem IsBasis.inSystem {w : β → M k → k} {a} (h : IsBasis w a) : InSystem w := ⟨_, _, h.system, fun b => Submodule.subset_span ⟨b, rfl⟩⟩

theorem IsBasis.card_eq {w : β → M k → k} {a} (h : IsBasis w a) (pos : 0 < a) : (Nat.card β : ℤ) = a := by
  have := Fintype.ofFinite β
  rw [← h.system.finrank_eq pos, finrank_span_eq_card h.indep, Nat.card_eq_fintype_card]

namespace Curve
variable [Ranked L]

structure Tame (G : Set (M k)) (F : M k → L.Sub ι) : Prop where
  general : ∀ᶠ u in general (M k), u ∈ G
  rk_eq {u} : u ∈ G → rk (F u) = generalFibreRank F
  le {β : Type} [Finite β] {w : β → M k → k} {N : L.Sub (β × ι)} {u} : InSystem w → {u ∈ G | N ≤ (F u).scalarComap (evalAt ι w u)}.Infinite → u ∈ G →
    N ≤ (F u).scalarComap (evalAt ι w u)

variable [Complete L]

def sections (w : β → M k → k) (F : M k → L.Sub ι) : L.Sub (β × ι) :=
  Flag.lub fun N : {N : L.Sub (β × ι) // ∀ᶠ u in general (M k), N ≤ (F u).scalarComap (evalAt ι w u)} => N.1

def defect (F : M k → L.Sub ι) (D : M k →₀ ℤ) : ℝ := D.degree * generalFibreRank F - rk (sections (secBasis D) F)

def height (F : M k → L.Sub ι) : ℝ≥0∞ := ⨆ D, .ofReal (defect F D)

end Curve
end GaussianFoundations.Points.Construction
