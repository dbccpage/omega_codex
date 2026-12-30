import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Representation.HilbertSpace
import Gln.GaussianModel.SteinbergRankThree.Picard.ClassTypes

namespace SteinbergRankThree.Descent.Representation
open GaussianFoundations GaussianFoundations.Galois Maass Hodge MeasureTheory Finsupp

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] [IsRich K] {W : Weil Z} {σ : Action Z K} (𝓜 : Model W σ) {f : SteinbergForm}
  {v : 𝔾 → Lp ℝ 2 Γ.prob}

theorem ofType_turn {y} (t : 𝓜.base.OfType v y) (s) : 𝓜.base.OfType v (turn 𝓜.classes (W.Fr s) y) := t.map _ fun g y => by
  show (turn 𝓜.classes (W.Fr s) ∘L 𝓜.base.act g) y = _
  rw [← turn_ofGt 𝓜 g, ← turn_mul, ← W.Fr_comm, turn_mul]; rfl

theorem _root_.SteinbergRankThree.Model.nonempty_algebraic (o : Occurs f v) (S : Submodule ℝ 𝓜.base.SurfaceClass) [FiniteDimensional ℝ S] (ne : S ≠ ⊥)
    (mem : ∀ {y}, y ∈ S ↔ 𝓜.base.IsTrue y ∧ 𝓜.base.OfType v y) : Nonempty (Frobenius.Algebraic 𝓜.classes f) := by
  let i : space 𝓜 →ₗ[ℝ] 𝓜.base.SurfaceClass := (Prim.val (h := 𝓜.classes.H)).toLinearMap ∘ₗ (space 𝓜).subtype
  have val (φ y) : i (action 𝓜 φ⁻¹ y) = turn 𝓜.classes φ (i y) := (val_action ..).trans (by rw [inv_inv]; rfl)
  have : FiniteDimensional ℝ (S.comap i) := .of_injective (i.submoduleComap S) fun x y e => Subtype.ext (Subtype.ext (Prim.val_injective congr(($e).1)))
  obtain ⟨y, m, n⟩ := S.ne_bot_iff.1 ne
  refine (nonempty_family_of_typed o (S.comap i) (fun s y m => ?_) (fun y m => (mem.1 m).2.imp fun C k c => ?_)
    ((Submodule.ne_bot_iff _).2 ⟨⟨⟨y, (mem.1 m).1.prim⟩, subset_closure (mem.1 m).1⟩, m, fun z => n congr(i $z)⟩) (continuous_action 𝓜)).map (·.algebraic)
  · rw [Submodule.mem_comap, val]; exact mem.2 ⟨isTrue_turn 𝓜 (mem.1 m).1 _, ofType_turn 𝓜 (mem.1 m).2 s⟩
  · refine le_trans (b := ‖i _‖) (Prim.norm_le _) ?_
    simpa only [apply_linearCombination, Function.comp_def, val, turn_ofGt] using k c

end SteinbergRankThree.Descent.Representation
