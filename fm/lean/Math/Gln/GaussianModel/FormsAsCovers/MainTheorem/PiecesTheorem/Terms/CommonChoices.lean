import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RoundTests.AgreementAndComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.CommonAtlasBands
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.LiftData.FactorDivisors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.CommonBase

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Main
open Filter Topology Choices
open Prime.Strong (ConcaveBand ApproximatesThetaUnit)

variable {G : Given} (C : Choices G)

structure Choices.Shared [C.HasGrids] (A : C.base.counted.Atlas) where
  B : Prime.Term.Footing C.toScene A C.surface.F
  two : B.𝓣 = C.surface.two
  w : ℝ
  radius : w ∈ Set.Ioc 0 C.radius
  theta_unit_approx (s : ℚ) : ApproximatesThetaUnit C s
  supportCondition (s : ℚ) : ConcaveBand C s
  positive (s : ℚ) : (supportCondition s).IsPositive B w
  owns (s : ℚ) (a k) : ∃ Ψ : ℕ → C.T.P → ℝ, (∀ k, Exact.IsBase C.o (C.pr · |>.det) 0 (Ψ k)) ∧ Fibres.Finer.RoundAgreementOnRays C s a k Ψ A
  deep (s : ℚ) : ∃ v ≥ w, (supportCondition s).IsDeep B v

theorem eventually_trueHom {p : ∀ C : Choices G, C.base.counted.Atlas → Prop} (h : ∀ C : Choices G, ∃ A : C.base.counted.Atlas, ∀ atlases, p { C with atlases } A) :
    ∀ᶠ C in choices G, ∃ A, p C A ∧ ∃ g : A.model.Hom C.total C.base.pull, g.change = C.base.hom.change := by
  refine eventually_choices.2 fun X => .of_forall fun k => .of_forall fun o => .of_forall fun N => .of_forall fun ε T => .of_forall fun S => .of_forall fun η => .of_forall fun κ K B => ?_
  obtain n | ⟨⟨Z⟩⟩ := isEmpty_or_nonempty (Atlases X)
  · exact .of_forall fun _ => .of_forall fun _ a s => n.elim ⟨_, _, a, s⟩
  obtain ⟨A, h⟩ := h ⟨X, k, o, N, ε, T, η, κ, S, K, B, Z⟩
  exact (X.base.eventually_hom A).mono fun _ f => .of_forall fun _ _ _ => ⟨A, h _, f⟩

def Choices.chosenFactorData [C.HasGrids] (s i x) := (C.exists_isConvex_isUnder_comp_place s i x).choose

set_option maxHeartbeats 800000 in
theorem eventually_shared {p : ∀ C : Choices G, C.base.counted.Atlas → Prop} (h : ∀ (C : Choices G) [C.HasGrids], C.tower.Obeys (Prime.IsTied C.L G.n) ∧ C.tower.Rises (Prime.AreTied C.L G.n) →
    ∀ᶠ A in C.base.counted.aligned, ∀ atlases, p { C with atlases } A) : ∀ᶠ C : Choices G in choices G, ∀ [C.HasGrids],
      C.tower.Obeys (Prime.IsTied C.L G.n) ∧ C.tower.Rises (Prime.AreTied C.L G.n) → ∃ A, p C A ∧
        (∃ g : A.model.Hom C.total C.base.pull, g.change = C.base.hom.change) ∧ Nonempty (C.Shared A) := by
  refine ((eventually_trueHom (p := fun C A => ∀ [C.HasGrids], C.tower.Obeys (Prime.IsTied C.L G.n) ∧ C.tower.Rises (Prime.AreTied C.L G.n) → C.HasDegrees →
    Fibres.Finer.IsOwned C → p C A ∧ Nonempty (C.Shared A))
    fun C => ?_).and ((eventually_hasDegrees G).and (Fibres.Finer.eventually_isOwned G))).mono fun C ⟨⟨A, k, f⟩, degrees, owned⟩ _ tied =>
      have k := k tied degrees (owned tied.1 tied.2); ⟨A, k.1, f, k.2⟩
  by_cases k : ∃ (atlases : _) (_ : HasGrids (C := { C with atlases })), Fibres.Finer.IsOwned { C with atlases } ∧
    C.tower.Obeys (Prime.IsTied C.L G.n) ∧ C.tower.Rises (Prime.AreTied C.L G.n)
  swap; · exact (eventually_true C.base.counted.aligned).exists.imp fun _ _ a grids tied _ owned => (k ⟨a, grids, owned, tied⟩).elim
  obtain ⟨first, grids, owned, tied⟩ := k
  choose Ψ' base' owns using fun x : ℚ × (Fin 2 → signs) × Option (Fin 2) => owned x.1 x.2.1 x.2.2
  obtain ⟨w, pos, belts⟩ := Prime.Strong.exists_belts (C := C) tied.1
  have : (FormsAsCovers.Near.Diagonal.large C.surface.two).NeBot := by
    have key {F} [k : Closed.IsCover (L := C.L) F] (𝓣 : F.Two) : (FormsAsCovers.Near.Diagonal.large 𝓣).NeBot := by obtain ⟨_, _, rfl⟩ := k; infer_instance
    exact key _
  refine Eventually.exists (f := C.base.counted.aligned) ?_
  filter_upwards [h { C with atlases := first } tied, (Prime.Term.eventually_based C.toScene le_rfl C.surface.two C.surface.moderate).exists.choose_spec,
    belts (tied.1.exhausts.le 0) le_rfl C.surface.two,
    C.le_halved C.surface.two (eventually_countable_forall.2 owns)]
    with A more flow_over_base belts owns atlases _ _ degrees _
  obtain ⟨B, two, -⟩ := flow_over_base
  choose theta_unit_approx supportCondition positive using belts atlases
  exact ⟨more atlases, ⟨B, two, w ⊓ C.radius, ⟨lt_min pos C.radius_pos, inf_le_right⟩, theta_unit_approx, supportCondition,
    fun s _ _ _ _ _ _ flows p narrow => (positive s B two).1 flows p fun v ne => (narrow v ne).trans inf_le_left,
    fun s a k => ⟨_, base' (s, a, k), owns (s, a, k) atlases degrees⟩, fun s => ⟨w, inf_le_left, (positive s B two).2⟩⟩⟩

theorem exists_positions {w : ℝ} (pos : 0 < w) (y : ℝ) : ∃ S : Finset ℚ, ∀ u : ℝ, ∃ s ∈ S, ∃ U ∈ 𝓝 u, ∀ v ∈ U ∩ Set.Icc (-y) y, |v - s| ≤ w := by
  obtain ⟨S, cover⟩ := (isCompact_Icc (a := -y) (b := y)).elim_finite_subcover (fun s : ℚ => Metric.ball (s : ℝ) w) (fun _ => Metric.isOpen_ball) fun u _ => Set.mem_iUnion.2 (exists_rat_near u pos)
  refine ⟨insert 0 S, fun u => ?_⟩
  by_cases mem : u ∈ Set.Icc (-y) y
  · obtain ⟨s, a, b⟩ := Set.mem_iUnion₂.1 (cover mem)
    exact ⟨s, Finset.mem_insert_of_mem a, _, Metric.isOpen_ball.mem_nhds b, fun _ k => le_of_lt k.1⟩
  exact ⟨0, Finset.mem_insert_self .., _, isClosed_Icc.isOpen_compl.mem_nhds mem, fun _ k => (k.1 k.2).elim⟩

end FormsAsCovers.Summit.Main
