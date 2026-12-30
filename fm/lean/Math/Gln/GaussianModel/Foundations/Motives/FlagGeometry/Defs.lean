import Gln.GaussianModel.Foundations.Motives.FlagAutomorphisms

noncomputable section
namespace GaussianFoundations
open MeasureTheory Filter Topology ENNReal

namespace Flag
variable {α Ω : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [MeasurableSpace Ω]

def mid [CompleteSpace α] (y z : Flag α) : Flag α := (2⁻¹ : ℝ) • (y + z)

instance instInhabited : Inhabited (Flag α) := ⟨0⟩

def bary (μ : Measure Ω) (y : Ω → Flag α) : Flag α :=
  Classical.epsilon fun b => ∀ z, ∫ ω, d2 (y ω) b ^ 2 ∂μ ≤ ∫ ω, d2 (y ω) z ^ 2 ∂μ

def excess (y z : Flag α) (c : ℝ) : ℝ := ∫ p, max (p.1 - p.2 - c) 0 ∂joint y z

def cost (φ : ℝ → ℝ) (y z : Flag α) : ℝ≥0∞ := ∫⁻ p, .ofReal (φ (p.1 - p.2)) ∂joint y z

def dk (k : ℝ) (y z : Flag α) : ℝ≥0∞ := cost (|·| ^ k) y z ^ k⁻¹

structure IsYoung (φ : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ .univ φ
  zero : φ 0 = 0
  nonneg (x) : 0 ≤ φ x

variable (α) in
@[ext] structure Sq where
  val : Flag α

instance : MetricSpace (Sq α) where
  dist y z := d2 y.1 z.1
  dist_self _ := d2_self _
  dist_comm _ _ := d2_comm ..
  dist_triangle _ _ _ := d2_triangle ..
  eq_of_dist_eq_zero h := Sq.ext (d2_eq_zero.1 h)

@[simp] theorem Sq.dist_eq (y z : Sq α) : dist y z = d2 y.1 z.1 := rfl

def Converges {ι : Type*} (y : ι → Flag α) (l : Filter ι) (z : Flag α) : Prop := Tendsto (fun i => d2 (y i) z) l (𝓝 0)

structure Random (μ : Measure Ω) (y : Ω → Flag α) : Prop where
  measurable : AEStronglyMeasurable (fun ω => Sq.mk (y ω)) μ
  memLp : MemLp (fun ω => ‖y ω‖) 2 μ

structure Factors (P Q : α → Prop) : Prop where
  left : IsLat P
  right : IsLat Q
  closed_left : IsClosed {a | P a}
  closed_right : IsClosed {a | Q a}
  rk_inf {a b} : P a → Q b → rk (a ⊓ b) = rk a * rk b

end Flag

variable {L : Lin} [Ranked L] [Degrees L] {ι : Type} [Finite ι]

open Classical in
def Flag.extendedHeight (X : L.Sub ι) : ℝ≥0∞ := if Bdl X then .ofReal (ht X) else ∞

def Flag.height (y : Flag (L.Sub ι)) : ℝ≥0∞ := ∫⁻ t, Flag.extendedHeight (y t)

structure Flag.Simple (y : Flag (L.Sub ι)) : Prop where
  scores : ∃ S : Finset ℝ, y.LawSupportedIn S
  bdl (t) : Bdl (y t)

end GaussianFoundations
