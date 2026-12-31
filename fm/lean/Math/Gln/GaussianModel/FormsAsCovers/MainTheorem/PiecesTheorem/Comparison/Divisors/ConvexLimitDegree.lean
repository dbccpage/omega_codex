import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Divisors.ConvexDivisorDegree
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Divisors.DeterminantDivisors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.PolesAndLegs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.BaseModels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.DeterminantBound

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Main
open Filter FormsAsCovers.Summit.Fibres.Finer.FibreRefinement FormsAsCovers.Summit.Prime.Yoneda

theorem _root_.FormsAsCovers.Summit.Fibres.Finer.FibreRefinement.Slant.rescale {P : Type} [Grand.Limit.Divisors P] {d} {X : Summit.Model P d} {Φ z z' : P → ℝ} {e c a b : ℝ} (h : Slant X Φ (c • z) (c • z') e)
    (c0 : 0 < c) (a0 : 0 < a) (b0 : 0 < b) (x : IsLeg X (a • z)) (y : IsLeg X (b • z')) : Slant X Φ (a • z) (b • z') (e * c / b) := by
  have := h.nonneg
  refine ⟨h.round, by positivity, List.forall_mem_cons.2 ⟨x, List.forall_mem_singleton.2 y⟩, fun w m pos => ?_⟩
  obtain ⟨p, k⟩ := h.scaled w (m * b / c) ((mul_pos pos (div_pos b0 c0)).trans_eq (by field_simp))
  exact ⟨p * c / a, by simpa only [smul_smul, div_mul_cancel₀ _ a0.ne', div_mul_cancel₀ _ c0.ne'] using k⟩

theorem exists_slant_halves {P : Type} [FormsAsCovers.Graph.Meets 1 P] {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Grand.Arith L] {F : Powers.CoverField L} {W : Counted P} (H : Marked F W) {A : W.Atlas}
    (mem : ∀ j, H.half j ∈ (A.piece 0).V) (big : 0 < A.model.vol (poles H 1)) {Φ} (c : Grand.Limit.IsConvex Φ) :
    ∃ e, Slant A.model Φ ((W.val · (-H.half 0)) ⊔ 0) ((W.val · (-H.half 1)) ⊔ 0) e := by
  refine exists_slant rfl ⟨0, -⟨_, mem 0⟩, rfl⟩ ⟨0, -⟨_, mem 1⟩, rfl⟩ (big.trans_eq ?_) c
  have := congrArg FormsAsCovers.Graph.cl (FormsAsCovers.Summit.Fibres.Finer.poles_whole H 1 1)
  rw [FormsAsCovers.Graph.cl.map_add, FormsAsCovers.Graph.cl_unit ((W.mem_units _).2 ⟨_, rfl⟩), add_zero, Nat.cast_one] at this
  rw [show (W.val · (-H.half 0)) ⊔ 0 + (W.val · (-H.half 1)) ⊔ 0 = Fibres.Finer.zerosOf H (1, 1) by ext; simp [Fibres.Finer.zerosOf]]
  exact congrArg (fun x => FormsAsCovers.Graph.deg (x ^ 2) / _) this

variable {G : Given}

set_option maxHeartbeats 400000 in
theorem Scene.eventually_degrees (X : Scene G) : ∀ᶠ A in X.T.counted.aligned, ∀ ⦃Φ⦄, (X.T.ballBase X.target.square.full).Descends Φ →
    ∃ e, Slant A.model Φ (Real.log 2 • fun p => (X.T.place p).1.det.z) (Real.log 2 • fun p => (X.T.place p).1.det.mirror.z) e := by
  let B := X.T.ballBase X.target.square.full; let H := marked (W := B.counted) X.holds
  classical
  obtain ⟨A, mem⟩ := Eventually.exists (f := B.counted.aligned) (p := fun A => ∀ j, X.holds.half j ∈ (A.piece 0).V)
    ⟨fun _ => Finset.univ.image X.holds.half, .of_forall fun _ h j => h 0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
  refine (B.eventually_hom A).mono fun _ ⟨f, _⟩ Φ k => ?_
  have zeros (j) : B.pull ((fun p => B.counted.val p (-X.holds.half j)) ⊔ 0) = Real.log 2 • fun p => ![(X.T.place p).1.det.z, (X.T.place p).1.det.mirror.z] j :=
    (B.pull_eq (v := fun p => max (B.val p (-X.holds.half j)) 0) fun p z => by simp [B.val_zero z]).trans <| funext fun p => by
      have := FormsAsCovers.Summit.Total.half_eq X.target.square.full j p
      rw [map_neg]; change max (-X.T.val p (X.target.square.full.hom.exp (X.target.square.full.holds.half j))) 0 = Real.log 2 * _
      linarith only [this, max_zero_sub_max_neg_zero_eq_self (X.T.val p (X.target.square.full.hom.exp (X.target.square.full.holds.half j)))]
  obtain ⟨e, h⟩ := exists_slant_halves H (A := A) mem (vol_poles (marked (W := B.counted) X.holds) mem (vol_box X.target.square.full)) k.isConvex
  rw [show H.half = X.holds.half from rfl] at h
  replace h := h.pull f
  rw [zeros 0, zeros 1, k.pull_eq] at h
  exact ⟨e, h⟩

def Choices.HasDegrees (C : Choices G) : Prop := ∀ ⦃Φ⦄, (C.T.ballBase C.target.square.full).Descends Φ →
  ∃ e, Slant C.top (Φ ∘ C.place 0) (Real.log 2 • C.fast ∘ C.place 0) (Real.log 2 • C.slow ∘ C.place 0) e

variable (G) in
theorem eventually_hasDegrees : ∀ᶠ C : Choices G in choices G, C.HasDegrees := by
  suffices ∀ᶠ C : Choices G in choices G, ∀ ⦃Φ⦄, (C.T.ballBase C.target.square.full).Descends Φ → ∃ e, Slant C.total Φ (Real.log 2 • C.fast) (Real.log 2 • C.slow) e from
    this.mono fun C k _ m => (k m).imp fun _ h => (((((((h.pull (C.atlases.above.over.hom 0)).pull C.square.toLine).pull (Model.toLine _)).pull (Model.toLine _)).pull (Model.toLine _)).pull
      (Model.toLine _)).pull (Model.toLine _)).pull C.two.line.line.finalBaseChange.toModel
  refine eventually_choices.2 fun X => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ _ => ?_
  exact X.eventually_degrees.mono fun _ k => .of_forall fun _ _ _ => k

end FormsAsCovers.Summit.Main
