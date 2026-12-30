import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.LiftWeight

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Main
open Filter Topology Choices GaussianFoundations.Laurent
open GaussianFoundations (Lin Site)
open Grand.Limit (IsConvex majorant)
open Grand (IsPolytope)
open Prime.Term (TestConstants Query)
open Prime.Interior (Sited Numbers)
open Products.Lat (grid Dir)

variable {G : Given} {C : Choices G} [C.HasGrids] {Q H} {F : C.Frame Q H}

variable (C) in
theorem Choices.exists_extraPolytope (ins : C.total.NearlyContainsPolytopes) (Θ) {r : ℝ} (pos : 0 < r) : ∃ ρ : (C.T.P → ℝ) → ℝ, (∀ D, IsConvex D → 0 < ρ D) ∧ ∀ᶠ j in atTop, ∀ D, IsConvex D → ∀ u > 0, ∀ i,
    ∃ P : C.ExtraPolytope (ρ D • D), ∀ᶠ H in Fibres.polars C.Top, ∀ {Q} (F : C.Frame Q H), Q i = C.polytope Θ r j + P.R → letI p := ![grid u 0 1 0, grid u 1 0 0] i
      ∃ O : P.FactorPolytopeData F i p, Nonempty (Prime.Interior.Side F.frame p O.D O.z) ∧ ∀ n, IsConvex (F.frame.dir (![.two, .one] i) n + O.D).1 := by
  refine (C.exists_sides ins Θ pos).imp fun ρ ⟨ρ0, h⟩ => ⟨ρ0, h.mono fun j h D cv u u0 i => ?_⟩
  obtain ⟨k, R, B, poly, mem, round, le, h⟩ := h D cv (![2 * u, u] i : ℕ)⁻¹ (by fin_cases i <;> simpa) 1 one_pos
  obtain ⟨edge, plus, h⟩ := h i
  refine ⟨⟨_, B, ⟨k, R, poly, rfl⟩, mem, ⟨round, le⟩, edge, plus⟩, h.mono fun H ⟨E, eq, h⟩ Q F e => ?_⟩
  obtain ⟨z, v, side, spare⟩ := h F e
  have fine : (![.two, .one] i : Dir).by ((![2 * u, u] i : ℕ) : NNRat)⁻¹ = ![grid u 0 1 0, grid u 1 0 0] i := by clear * -; fin_cases i <;> simp [grid]
  rw [fine] at side spare; rw [one_smul] at side
  refine ⟨⟨E, z, v, eq, spare⟩, side, fun n => ?_⟩
  have := (((C.lifting_place i).pulls ((((Θ.isHull (γ := Θ.γ 0) (C.T.isShtukas C.atlases.one).units j).convex.const_mul pos.le).add round).add (cv.const_mul (ρ0 D cv).le))).add
    ((Near.Top.plus_far C i).1.const_mul (F.pos n).1.le)).add ((C.convex_points i).2.2.const_mul (F.pos n).2.1.le)
  exact this.congr fun p => by rw [Submodule.coe_add, Frame.dir_eq, eq, e]; dsimp [polytope]; ring

def AssembledFrameData.placing {𝔸 : C.base.counted.Atlas} {g : 𝔸.model.Hom C.total C.base.pull} {κ a π size letters y K ε cost η I D₁ D₂ z₁ z₂} (𝔅 : AssembledFrameData F g κ a π size letters y K ε cost η) (δ : Dials)
    (Z : ∀ x : 𝔅.𝒬.Spot, Sited I π D₁ D₂ z₁ z₂ F.L x) (pad : ∀ x, F.IsPadded (Z x).f.ν) (count : δ.W < I.M ∧ π.count = I.M + I.M)
    (room : I.A + 1 + (2 * C.dim + 2 + Prime.Term.labelCount C.dim) ≤ I.q₀) (mesh : π.q = I.q₀ * 2 ^ π.Δ.i) (small : I.θ₁ * I.q₀ ≤ 1) (terms : ℚ → Prime.Term.Terms C.Top)
    (depth : ℕ) (plus : 0 ≤ Q 1) : 𝔅.Placing δ I.A where
  place x := (Z x).place
  k := _
  o := _
  places x := Frame.isPlaced (Z x) (pad x) (by omega) room mesh small
  strict x := (Z x).same.2.1 ▸ ((pad x).smul (Z x).f.pos.2.1).strict
  early x j l := have := (Z x).f.room.1; ((Z x).window (j := I.A - j) (by omega)).imp fun _ e => by rw [e, add_right_comm, ← add_mul, Nat.sub_add_cancel (by omega)]
  slow x := ⟨id, fun n => (congrFun (Z x).same.2.2.1 n).le⟩
  bounded x n p := by
    have pos : 0 ≤ (F.frame.deg (Products.Steps.tick .one π.q 1) n + (Z x).place.e n).1 p :=
      add_nonneg (by rw [F.frame.deg_by]; exact mul_nonneg (NNRat.cast_nonneg _) (Frame.dir_nonneg plus n p)) (((Z x).place.tiny.2 n).2 p)
    generalize F.frame.deg _ n + (Z x).place.e n = h at pos ⊢
    clear * - pos; simp [abs_of_nonneg pos, mul_assoc]
  terms := terms
  depth := depth

end FormsAsCovers.Summit.Main
