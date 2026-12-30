import Gln.GaussianModel.Ramanujan.BaseChange.KuznetsovComparison.OpenCell
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Instances.Matrix

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Compare
open Matrix Topology
variable {n : ℕ} {α R : Type} [TopologicalSpace α] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {c : R}

def valueAt (x : α) : C(α, R) →+* R := ⟨⟨⟨fun f => f x, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

def generic {X : α → Matrix (Fin n) (Fin n) R} (h : Continuous X) : Matrix (Fin n) (Fin n) C(α, R) := fun i j => ⟨_, h.matrix_elem i j⟩

theorem continuous_move {g : α → Matrix (Fin n) (Fin n) (Quad c)} {X : α → Matrix (Fin n) (Fin n) R} (re : ∀ i j, Continuous fun x => (g x i j).re)
    (im : ∀ i j, Continuous fun x => (g x i j).im) (h : Continuous X) : Continuous fun x => move (g x) (X x) :=
  let G : Matrix (Fin n) (Fin n) (Quad (ContinuousMap.const α c)) := fun i j => ⟨⟨_, re i j⟩, ⟨_, im i j⟩⟩
  (continuous_matrix fun i j => (move G (generic h) i j).2).congr fun x => map_move (X := generic h) (valueAt (R := R) x) rfl G

@[fun_prop] theorem continuous_move_right (g : Matrix (Fin n) (Fin n) (Quad c)) : Continuous (move g) :=
  continuous_move (fun _ _ => continuous_const) (fun _ _ => continuous_const) continuous_id

@[fun_prop] theorem continuous_disc : Continuous (disc (n := n) c) :=
  (disc (ContinuousMap.const (Matrix (Fin n) (Fin n) R) c) (generic continuous_id)).2.congr fun x =>
    map_disc (c := ContinuousMap.const _ c) (X := generic continuous_id) (valueAt (R := R) x)

@[fun_prop] theorem continuous_form {y : α → Twice n → R} {t : α → Fin n → R} (a : Continuous y) (b : Continuous t) :
    Continuous fun x => form c (y x) (t x) :=
  (continuous_matrix fun i j => (form (ContinuousMap.const α c) (fun i => ⟨_, continuous_pi_iff.1 a i⟩)
    (fun i => ⟨_, continuous_pi_iff.1 b i⟩) i j).2).congr fun x => map_form (c := ContinuousMap.const α c) (valueAt (R := R) x) _ _

variable {K : Type} [NormedField K] [CompleteSpace K] (c : K)

theorem isOpenEmbedding_chart : IsOpenEmbedding (chart (n := n) c) := by
  let U := {X : Matrix (Fin n) (Fin n) K | Cell c X}
  have o : IsOpen U := by
    have := isOpen_iInter_of_finite fun k : Set.Iic n => (isOpen_ne (x := (0 : K))).preimage
      ((continuous_disc (c := c)).comp (continuous_id.matrix_submatrix (Fin.castLE k.2) (Fin.castLE k.2)))
    convert this using 1
    ext; simp [U, Cell]
  obtain ⟨y, t, e⟩ := Cell.exists_form (c := ContinuousMap.const U c) (X := generic continuous_subtype_val) fun k l =>
    (ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun X => (map_disc (valueAt (R := K) X)).trans_ne (X.2 k l).ne_zero
  obtain ⟨g, k, r⟩ : ∃ g : U → (Twice n → K) × (Fin n → Kˣ), Continuous g ∧ ∀ X, chart c (g X) = X.1 := by
    refine ⟨fun X => (fun i => y i X, fun i => Units.map (valueAt (R := K) X).toMonoidHom (t i)),
      .prodMk (by fun_prop) (continuous_pi fun i => Units.continuous_iff.2 ⟨(t i).1.2, (t i).2.2⟩), fun X => ?_⟩
    have := congrArg (Matrix.map · (valueAt (R := K) X)) e
    rwa [map_form] at this
  have : Continuous (chart (n := n) c) := by unfold chart; fun_prop
  refine o.isOpenEmbedding_subtypeVal.comp (Homeomorph.isOpenEmbedding (Y := U)
    ⟨⟨fun p => ⟨chart c p, cell_form.2 fun i => (p.2 i).isUnit⟩, g, fun p => chart_injective c (r _), fun X => Subtype.ext (r X)⟩, this.subtype_mk _, k⟩)

end RamanujanBound.Change.Compare
