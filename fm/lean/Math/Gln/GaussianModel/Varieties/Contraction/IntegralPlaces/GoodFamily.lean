import Gln.GaussianModel.Varieties.Contraction.IntegralPlaces.DeepValues

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Integral
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Laurent Filter Setting Ground Topology GaussianCohomology MulOpposite RamanujanBound
open Maass.Reduction.ValuationRanks.Valuations (pol)
variable [Ground] (D : ℕ) (A : Type) [CommRing A] [IsLocalization.Away (D : ℤ) A] [Algebra A Qbar] [Transfer.Rational A] (s : Set F)

def tame : Subalgebra Qbar F := Algebra.adjoin Qbar (⋃ z, actOp z '' s)

theorem actOp_one (x) : actOp 1 x = x := graphIn_injective ((graphIn_actOp ..).trans (Setting.act_one (graphIn_mem x)))

theorem subset_tame : s ⊆ tame s := fun x m => Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨1, x, m, actOp_one x⟩)

theorem mapsTo_tame (z) : tame s ≤ (tame s).comap (AlgHom.ofClass (actOp z)) := Algebra.adjoin_le <| Set.iUnion_subset fun w => Set.image_subset_iff.2 fun x m =>
  Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨z * w, x, m, graphIn_injective (by
    change _ = graphIn (actOp z (actOp w x)); simpa only [graphIn_actOp] using Setting.act_mul z w (graphIn_mem x))⟩)

structure Family (v : ℕ → L.Place) (z : ℕ → Z) where
  q : ℕ → ℕ+
  modulus (t) : modulus (z t) = q t
  root (t) : Root D (v t)
  genericOnShallowValues₂ : GenericOnShallowValues atTop v
  isTame (t) : IsTame (v t) (needed D A (tame s))
  congruent : ∀ a ∈ away D, ∀ η > 0, ∀ᶠ t in atTop, (root t).Congruent (q t) η a (gal (z t) a)
  near : ∀ x ∈ tame s, ∀ ε > 0, ∀ᶠ t in atTop, ∃ y u : (integralOperators₂ (v t))ᵐᵒᵖ, ‖up y - toOps x‖ ≤ ε ∧ ‖up (y + u * op (root t).π) - toOps (actOp (z t) x)‖ ≤ ε

variable {D A s}

theorem Root.exists_layout {v} (ρ : Root D v) (q σ) {S : Blocks} (mov : ∀ k, S.moving k) (side) : ∃ L : Contract.Layout S _, (ρ.place A q σ).IsUnitLayout side L := by
  have p (k) : 0 < (ρ.place A q σ).scale side k := by unfold Contract.Place.scale; split <;> simp
  obtain ⟨_, h⟩ := Legs.exists_fits D A (Λ := Σ k, Fin (S.factor k).d) (fun k => short_mul _) fun i k => Nat.le_mul_of_pos_left (τ.N i) (p k.1)
  obtain ⟨P, -⟩ := h.legs ρ
  exact ⟨⟨_, fun i k => Nat.mul_pos (p k) (τ.N_pos i), _, P.frame, fun i => by simp [← Fintype.card_congr (P.equiv i), Blocks.vol, Fintype.prod_sigma]⟩,
    fun k _ => mov k, by simp [Blocks.units, mov], fun _ => rfl⟩

namespace Family
variable {v z} (f : Family D A s v z) [IsDomain A] [IsPrincipalIdealRing A]

abbrev place (t) := (f.root t).place A (f.q t) (gal (z t))

omit [IsDomain A] [IsPrincipalIdealRing A] in
include f in
theorem exists_tendsto (x) : ∃ y : ∀ t, (integralOperators₂ (v t))ᵐᵒᵖ, Tendsto (up <| y ·) atTop (𝓝 (toOps x)) := by
  choose y h using fun t : ℕ => exists_near (v := v t) (toOps x) (Nat.one_div_pos_of_nat (n := t))
  exact ⟨y, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) h (add_zero (0 : ℝ) ▸ (tendsto_pol f.genericOnShallowValues₂.lossless x).add tendsto_one_div_add_atTop_nhds_zero_nat))⟩

omit [IsDomain A] [IsPrincipalIdealRing A] in
theorem mem_lifts (e) {x} {y : ∀ t, (integralOperators₂ (v t))ᵐᵒᵖ} (h : Tendsto (up <| y ·) atTop (𝓝 (toOps x))) : (copyAlong e x, fun t => (f.root t).coef A ((copy e).op (y t))) ∈ lifts A f.root := by
  refine ⟨fun t => (copy e).op (y t), ?_, by simp⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  simpa only [up_copy, show toOps (copyAlong e x) = copyAlong e (toOps x) from map_copy toOps.toOpHom .., ← map_sub, Neumann.norm_map] using h

abbrev good {S : Blocks} (X : Variety A) [Embedded X S] [Jets.Base X] (side : S.ι → Bool) {C} (mov : ∀ k, S.moving k) (su : Transfer.Suits A S C) : Contract.Good X germs side C :=
  have h : Transfer.ShallowLines germs (hyperfilter ℕ) f.place (lifts A f.root) := shallowLines A f.root f.q (gal <| z ·) f.genericOnShallowValues₂ f.congruent Nat.hyperfilter_le_atTop
  have d (t) := (f.root t).deepLines A (f.isTame t) (f.q t) (gal (z t))
  have isUnitLayout_at_each_place (t) := ((f.root t).exists_layout (A := A) (f.q t) (gal (z t)) mov side).choose_spec
  have st : Transfer.Steady := Transfer.steady
  { filter := hyperfilter ℕ, v := f.place, L := _, isUnitLayout_at_each_place, lifts := lifts A f.root
    exists_lift x := let ⟨y, h⟩ := f.exists_tendsto x; ⟨fun t => (f.root t).coef A (y t), y, h, by simp⟩
    evens x := let ⟨y, h⟩ := f.exists_tendsto x; ⟨_, f.mem_lifts _ h, fun t o => by
      change Commute (Hat.of (copy _ (copy _ (y t).unop))) _; rw [Root.copy_trans]
      exact (f.root t).commute_move (Set.disjoint_range_iff.2 fun _ => sites.surjective.forall.2
        (Sum.forall.2 ⟨by simp [coefSites], Angles.Exact.halves.surjective.forall.2 (by simp [coefSites, oddSites])⟩)) ..⟩
    odds x := let ⟨y, h⟩ := f.exists_tendsto x; ⟨fun t => (f.root t).coef A (y t), _, ⟨y, h, by simp⟩, f.mem_lifts _ h, fun t => by
      change Hat.of (copy _ (copy _ (y t).unop)) = Hat.of (copy _ (copy _ (y t).unop)); rw [Root.copy_trans, Root.copy_trans]
      congr 3; ext; simp [coefSites, oddSites]⟩
    dim := h.dim X st su isUnitLayout_at_each_place
    defect := h.defect X st su isUnitLayout_at_each_place
    generic := fun Y _ _ _ _ _ _ _ _ m => h.generic st su Y (m · |>.2)
    generic₂ := fun Y Y' _ _ _ _ _ _ _ _ m a b _ _ => h.generic₂ st su Y Y' m a b
    Λ t := (f.root t).Ranks
    deep t := (f.root t).deep A
    moduleLength_deep _ _ := moduleDim_self
    torsion t n := ((f.root t).exists_reduce n).choose_spec.choose_spec.1.imp fun k e => LinearMap.ext fun x => (congrArg (x * op ·) e).trans (mul_zero x)
    row t := (f.root t).row A
    row_single t n _ _ _ a := funext fun b => by
      rw [Root.row, ((f.root t).exists_row _).choose_spec.choose_spec.1 (Pi.single a 1) (by ext; simp [Pi.single_apply])]; simp [Pi.single_apply]
    tame := tame s
    zero_tame := zero_mem _
    one_tame := one_mem _
    dim_deep := fun t _ Y _ _ _ _ _ _ _ _ m => (d t).dim st su (fun _ => moduleDim_self) Y (m · |>.2)
    defect_deep := fun t _ _ _ _ => (d t).defect X st su (fun _ => moduleDim_self) (isUnitLayout_at_each_place t)
    ordinary := fun t _ _ _ _ m => Transfer.Steady.ordinary germs st (f.place t) (m · |>.1)
    move t := actOp (z t)
    symmetry t := (f.modulus t ▸ movesLine (z t)).isSymmetry
    move_tame _ := mapsTo_tame s _
    exists_near {α} _ x b m := by
      let w (t a) := (if b then actOp (z t) ∘ x else x) a
      have ex (a) := exists_diagonal_pos (l := atTop) (A := fun t => (integralOperators₂ (v t))ᵐᵒᵖ × (integralOperators₂ (v t))ᵐᵒᵖ)
        (p := fun ε t y => ‖up y.1 - toOps (x a)‖ ≤ ε ∧ ‖up (y.1 + y.2 * op (f.root t).π) - toOps (w t a)‖ ≤ ε)
        (fun ε p => (f.near _ (m a) ε p).mono fun t ⟨y, u, h⟩ => by cases b; exacts [⟨(y, 0), by simpa [w] using h.1⟩, ⟨(y, u), h⟩]) fun _ l h => ⟨h.1.trans l, h.2.trans l⟩
      choose y near using ex
      let g (a t) := (y a t).1 + (y a t).2 * op (f.root t).π
      refine ⟨fun a => ⟨(x a, fun t => (f.root t).coef A (g a t)), (y a · |>.1), Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p =>
        (near a ε p).mono fun _ h => mem_closedBall_iff_norm.2 h.1, by simp [g, Root.coef]⟩, fun _ => rfl, fun ε p => Nat.hyperfilter_le_atTop ?_⟩
      obtain ⟨η, η0, small⟩ := exists_pos_mul_lt (half_pos p) (Fintype.card α)
      filter_upwards [eventually_all.2 fun a => near a η η0] with t near
      have row := ((f.root t).exists_row (w t)).choose_spec.choose_spec.2 fun a => (f.isTame t).1 (.inl ⟨_, by cases b; exacts [m a, mapsTo_tame s _ (m a)], rfl⟩)
      filter_upwards [row ε p, row η η0] with n big row
      refine ⟨_, big.1.trans ((f.root t).rlen_range_op_pow_eq_norm A ..).ge, ((f.root t).rlen_range_form_sub_le_sum_norm A n _ (g · t) _).trans ((Finset.sum_le_card_nsmul _ _ (η + η) fun a _ => ?_).trans
        (by rw [Finset.card_univ, nsmul_eq_mul]; linarith only [small]))⟩
      exact (Neumann.triangle _ _ _).trans (add_le_add (by grw [← sub_mul, Neumann.mul_le_left]; exact (near a).2) ((Neumann.sub_rev ..).trans_le (row.2 a))) }

end Family
end GaussianVarieties.Integral
