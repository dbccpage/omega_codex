import Gln.GaussianModel.SteinbergForms.FilledFibre.DiscFractions.DiagonalSchwarz
import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.TranslationDensity

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set Stage
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open Divisor (deg Ample)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L L' : Setting K (m + 1) Γ G} {P : Outline} {D E : Divisor (m + 1)} {W : Finset (Wall (m + 1))}

abbrev _root_.SteinbergForms.Leaf.Setting.Listing.move {v V} (X : L.Listing v V) (hG : L'.toG = L.toG) (hS : L'.toSL = L.toSL) (γ : X.J → Γ)
    (w : ∀ j, L'.toG (γ j) • X.leaves j ⊆ L'.window) (h : X.Movable (range (L'.toSL ∘ γ))) : L'.Listing v V :=
  have := L.borel; have := L.topGroup; have := L.haar
  { X with
    leaves j := L'.toG (γ j) • X.leaves j
    piece j := L'.toSL (γ j) • X.piece j
    point j := (L'.toG (γ j) * (X.point j).1, L'.toSL (γ j) • (X.point j).2)
    point_mem j := (X.point_mem j).imp smul_mem_smul_set smul_mem_smul_set
    measurable j := (X.measurable j).const_smul _
    leaves_subset := w
    affinoid j := (X.affinoid j).smul _
    dist_le j := forall_mem_image.2 fun z k i => (Leaf.Grid.Node.dist_smul _ ((X.affinoid j).bounded.log_ne k) ..).trans_le (X.dist_le j z k i)
    unique u g z o l := ((Equiv.prodCongrLeft fun j => .mulLeft (γ j)).existsUnique_congr fun ⟨_, _⟩ => by
      simp [mem_smul_set_iff_inv_smul_mem, mul_smul, mul_assoc, hG, hS]).1 (X.unique u g o l)
    eq_or_disjoint {j k} h e := (X.eq_or_disjoint ((L'.toSL (γ j))⁻¹ * (h * L'.toSL (γ k))) e).imp (by simp [mul_smul, inv_smul_eq_iff])
      (by simpa [mul_smul] using (disjoint_smul_set (a := L'.toSL (γ j))).2 ·)
    hasMass j := h _ ⟨j, rfl⟩ j
    sum_volume := by simpa only [Measure.real, measure_smul] using X.sum_volume }

theorem eventually_movable {v V} {C : Set SL(m + 1, ℚ_[ℓ])} (c : IsCompact C) : ∀ᶠ X in lists L v V, X.Movable C :=
  mem_inf_of_right (mem_iInf_of_mem ⟨C, c⟩ (mem_principal_self _))

theorem eventually_move (b : Back L') (hG : L'.toG = L.toG) (hS : L'.toSL = L.toSL) (u : L'.unit = L.unit) {v V} {p : L'.Listing v V → Prop}
    (h : ∀ᶠ X in lists L' v V, p X) : ∀ᶠ X in lists L v V, ∃ (Y : _) (f : Y.J ≃ X.J), p Y ∧ Y.unit = X.unit ∧ ∀ j, Y.point j = b.rep (X.point (f j)) ∧
      Y.piece j = L'.toSL (b.elem (X.point (f j)).1) • X.piece (f j) ∧ Y.share (Y.leaves j) = X.share (X.leaves (f j)) := by
  let ok (X : L.Listing v V) := (∀ j, L'.toG (b.elem (X.point j).1) • X.leaves j ⊆ L'.window) ∧ X.Movable (range (L'.toSL ∘ fun j => b.elem (X.point j).1))
  have t : Tendsto (fun X : Subtype ok => X.1.move hG hS _ X.2.1 X.2.2) (comap Subtype.val (lists L v V)) (lists L' v V) := by
    refine tendsto_inf.2 ⟨tendsto_inf.2 ⟨?_, tendsto_lift'.2 fun s i => ?_⟩, tendsto_iInf.2 fun C => tendsto_principal.2 <|
      ((eventually_movable (C.2.mul b.isCompact)).comap _).mono fun X k h i j => by simpa only [mul_smul] using k _ (mul_mem_mul i (b.mem_moves (X.1.point j).1)) j⟩
    · refine tendsto_iff_comap.2 ((comap_mono (inf_le_left.trans inf_le_left)).trans ?_)
      simp only [Setting.long, comap_inf, comap_iInf, comap_comap]; rfl
    obtain ⟨U, u, B, n, l⟩ := mem_prod_iff.1 i
    obtain ⟨r, p, k⟩ := Metric.nhds_basis_closedBall.mem_iff.1 n
    obtain ⟨ρ, near, o⟩ := ((Making.moves_near b.isCompact p).and self_mem_nhdsWithin).exists
    refine ((eventually_fine u o).comap _).mono fun X f j => ?_
    rintro ⟨-, -⟩ ⟨⟨g, x, rfl⟩, z, y, rfl⟩
    exact l ⟨by simpa [mul_assoc] using mem_smul_set_iff_inv_smul_mem.1 ((f j).1 x),
      k (mem_closedBall_zero_iff.2 ((abs_dist.trans (dist_eq_norm' ..)).trans_le (near _ (b.mem_moves _) _ _ ((f j).2 z y))))⟩
  filter_upwards [eventually_comap.1 (t.eventually h), eventually_fine b.room_mem one_pos, eventually_movable b.isCompact] with X h f k
  obtain ⟨_, _, _⟩ : _ ∧ _ ∧ _ := ⟨L.borel, L.topGroup, L.haar⟩
  have o : ok X := ⟨fun j => (smul_set_mono (f j).1).trans ((smul_smul ..).le.trans ((smul_set_subset_mul (b.mem_baseRegion _)).trans b.window)),
    forall_mem_range.2 fun _ => k _ (b.mem_moves _)⟩
  exact ⟨X.move hG hS _ o.1 o.2, .refl _, h ⟨X, o⟩ rfl, by simp [Setting.Listing.unit, u], fun j => ⟨rfl, rfl, by simp [Setting.Listing.share, Measure.real]⟩⟩

end SteinbergForms.Filling.Limit
