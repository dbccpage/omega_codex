import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.Defs
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields

noncomputable section
namespace SteinbergRankThree.Gauss.Fibre
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] {k : SubField F} {B : Fibre k} {H : Type} [Group H] [TopologicalSpace H] (ρ : Translations k H)
  {α : Type*} {l : Filter α}

namespace Pt
variable (z : B.Pt) (y y' : B.Rat) (A A' : F.Sub Unit) (Y Y' : B.κ.Sub Unit)

theorem type_mem (t) : z.type t ∈ Set.Icc 0 1 := ⟨exc_nonneg .., (excess_le_rk₂ ..).trans (by simpa using rk_mono (le_top (a := z.j t.2)))⟩

theorem type_le : z.type (A, Y) ≤ z.type (A', Y') + (exc Y Y' + exc A' A) := by
  have a := excess_triangle₄ (z.j Y) (z.j Y') (z.x A)
  have b := excess_triangle₄ (z.j Y') (z.x A') (z.x A)
  have c := z.x.excess_spec_le A' A
  have d : exc (z.j Y) (z.j Y') = exc Y Y' := by simp
  simp only [type]; linarith

theorem abs_type_sub : |z.type (A, Y) - z.type (A', Y)| ≤ dist A A' := by
  have a := z.type_le A A' Y Y
  have b := z.type_le A' A Y Y
  rw [excess_self₃] at a b
  rw [abs_le, dist_eq_excess_add_excess]; constructor <;> linarith [exc_nonneg A A', exc_nonneg A' A]

@[simp] theorem type_move (g) : (z.move ρ g).type (A, Y) = z.type (ρ.toAction g A, Y) := rfl

@[simp] theorem type_down (w : z.fibre.Pt) : (z.down w).type (A, Y) = w.type (A, z.j Y) := rfl

theorem gap_swap : exc (z.x A) (z.j (y.x A)) = z.gap y A := by rw [excess_swap₂]; simp [gap, type]

theorem abs_type_sub_gap : |z.type (A, Y) - y.type (A, Y)| ≤ z.gap y A := by
  have a := excess_triangle₄ (z.j Y) (z.j (y.x A)) (z.x A)
  have b := excess_triangle₄ (z.j Y) (z.x A) (z.j (y.x A))
  have d : exc (z.j Y) (z.j (y.x A)) = exc Y (y.x A) := by simp
  rw [gap_swap] at b
  simp only [gap, type, Rat.type] at *
  rw [abs_le]; constructor <;> linarith

theorem gap_le : z.gap y A ≤ z.gap y' A + exc (y.x A) (y'.x A) := by simpa using z.type_le A A (y.x A) (y'.x A)

theorem abs_type_down_sub (w : z.fibre.Pt) : |(z.down w).type (A, Y) - z.type (A, Y)| ≤ w.gap z.rat A :=
  w.abs_type_sub_gap z.rat A (z.j Y)

def ulim {I : Type} (𝒰 : Ultrafilter I) (z : I → B.Pt) : B.Pt where
  κ := FieldUltraproduct 𝒰 fun i => (z i).κ
  j := .ulim 𝒰 fun i => (z i).j
  x := .ulim 𝒰 fun i => (z i).x
  const m := by simp [(z _).const m]

theorem tendsto_type_ultralimit {I : Type} (𝒰 : Ultrafilter I) (z : I → B.Pt) : Tendsto (fun i => (z i).type) 𝒰 (𝓝 (ulim 𝒰 z).type) :=
  tendsto_pi_nhds.2 fun t =>
    have : HasLim fun i => (z i).j t.2 := .point (X := fun _ => t.2) fun i => (z i).j.toPoint
    have : HasLim fun i => (z i).x t.1 := .point (X := fun _ => t.1) fun i => (z i).x
    tendsto_exc_ultralimit 𝒰 (fun i => (z i).j t.2) fun i => (z i).x t.1

end Pt

variable (B) in
theorem isCompact_types : IsCompact (Set.range (Pt.type (B := B))) := by
  rw [isCompact_iff_compactSpace, ← isCompact_univ_iff, isCompact_iff_ultrafilter_le_nhds]
  intro 𝒰 _
  choose z e using fun τ : Set.range (Pt.type (B := B)) => τ.2
  refine ⟨⟨_, Pt.ulim 𝒰 z, rfl⟩, trivial, tendsto_id'.1 (tendsto_subtype_rng.2 ?_)⟩
  simpa only [e, id] using Pt.tendsto_type_ultralimit 𝒰 z

theorem exists_tendsto_type (𝒰 : Ultrafilter α) (z : α → B.Pt) : ∃ ζ : B.Pt, Tendsto (fun i => (z i).type) 𝒰 (𝓝 ζ.type) := by
  obtain ⟨_, ⟨ζ, rfl⟩, h⟩ := B.isCompact_types.ultrafilter_le_nhds' (𝒰.map fun i => (z i).type) (mem_map.2 (.of_forall fun i => ⟨z i, rfl⟩ : ∀ᶠ _ in _, _))
  exact ⟨ζ, h⟩

@[simp] theorem Rat.type_move (y : B.Rat) (g A Y) : (y.move ρ g).type (A, Y) = y.type (ρ.toAction g A, Y) := rfl

@[simp] theorem Rat.move_x (y : B.Rat) (g) (A : F.Sub Unit) : (y.move ρ g).x A = y.x (ρ.toAction g A) := rfl

def _root_.SteinbergRankThree.Gauss.Translations.onType (g : H) (τ : B.Test → ℝ) (t : B.Test) : ℝ := τ (ρ.toAction g t.1, t.2)

theorem Pt.type_move_eq (z : B.Pt) (g) : (z.move ρ g).type = ρ.onType g z.type := rfl

@[simp] theorem onType_one (τ : B.Test → ℝ) : ρ.onType 1 τ = τ := by ext; simp [Translations.onType, Action.one_apply]

theorem onType_mul (g h) (τ : B.Test → ℝ) : ρ.onType (g * h) τ = ρ.onType g (ρ.onType h τ) := by
  ext; simp [Translations.onType, Action.mul_apply]

theorem tendsto_onType {z : α → B.Pt} {g : α → H} {τ h} (a : Tendsto (fun i => (z i).type) l (𝓝 τ)) (b : Tendsto g l (𝓝 h)) :
    Tendsto (fun i => ρ.onType (g i) (z i).type) l (𝓝 (ρ.onType h τ)) := tendsto_pi_nhds.2 fun t => by
  refine (tendsto_pi_nhds.1 a (ρ.toAction h t.1, t.2)).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => (z i).abs_type_sub ..) ?_)
  simpa using (tendsto_const_nhds (x := ρ.toAction h t.1)).dist (((ρ.continuous t.1).tendsto h).comp b)

theorem Pt.continuous_onType (z : B.Pt) : Continuous fun g => ρ.onType g z.type :=
  continuous_iff_continuousAt.2 fun _ => tendsto_onType ρ (z := fun _ => z) tendsto_const_nhds tendsto_id

theorem Arc.centre_le (w : B.Arc) : w.centre.type ≤ w.type := fun _ => red.excess_spec_le ..

@[simp] theorem Arc.type_centre_down {z : B.Pt} (w : z.fibre.Arc) (A Y) : w.down.centre.type (A, Y) = w.centre.type (A, z.j Y) := rfl

end SteinbergRankThree.Gauss.Fibre
