import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.ProductDifferences
import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.FractionRelations
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.SharpSchwarz.Main

noncomputable section
namespace SteinbergForms.Filling.Stokes.Make
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small IsProj)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Filling.Stage (Back SectionFractionData Blocks mix)
open Cells (apart above)
open SteinbergForms.Leaf.Potential (lg)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} {Y : Set (Pt (m + 1))}
  {V V₀ : Finset Rim} {A₀ : Leaf.Annulus} {b : Back L} {R : Room L} {D : Divisor (m + 1)} {μ ν θ η : ℝ} {Y₁ : Set (Pt (m + 1))} {T Z : Set Site} {g : Equiv.Perm Site}

theorem read_copy {P S} {E : Cells.Discs S} {x} (c : Cells.Cell L P E T μ x) (h) (f : ∀ s ∈ T, g s = s) (φ) : c.read ((L.copy g h).map φ) = g • c.read φ := by
  obtain ⟨J, _, r, y, -, rfl⟩ := (φ.exists_on.choose_spec.2.mono (T := ∅ᶜ) (by simp)).exists_sum (by simp) (by simp) (mem_span_univ (s := (⊥, L.level)) φ le_rfl)
  simp [(L.copy g h).smul, copy_ofRow, Finset.smul_sum, (c.on_read subset_rfl Fun.on_ofRow).fixed f]

theorem exists_wider (h : SteinbergForms.Filling.Stage.Swap T Z g) (l : L.sites ⊆ T) {φ : L.Fun} (o : φ.On Zᶜ) :
    ∃ T' ⊇ T, ∃ (Z' : _) (p : Equiv.Perm Site) (f : ∀ s ∈ T, p s = s), SteinbergForms.Filling.Stage.Swap T' Z' (g * p⁻¹) ∧ ((L.copy p (f · <| l ·)).map φ).On T' := by
  obtain ⟨E, c, k⟩ := φ.exists_on
  replace k := (k.inter o).mono (T := T ∪ E \ (T ∪ Z)) (by grind)
  replace c := c.mono (sdiff_subset (t := T ∪ Z))
  have e : ∀ s ∈ E \ (T ∪ Z), s ∉ T ∧ s ∉ Z := by simp +contextual
  generalize E \ (T ∪ Z) = E at *
  obtain ⟨N, n, i, d⟩ := SteinbergForms.Filling.Stage.exists_room (c.union (h.left.union h.right))
  obtain ⟨p, s⟩ := SteinbergForms.Filling.Stage.exists_swap c n i (d.mono_left subset_union_left)
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := h
  obtain ⟨-, -, -, b₄, b₅, b₆, -⟩ := s
  simp only [disjoint_left, mem_union] at d a₃
  have f (s) (m : s ∈ T ∨ s ∈ Z) : p s = s := by grind
  have f' (s) (m : s ∉ T) (n : s ∉ Z) : g s = s := by grind
  have x (s) (m : p s ∈ E) : s ∉ T ∧ s ∉ Z ∧ s ∉ E := by grind
  refine ⟨T ∪ p ⁻¹' E, by simp, Z ∪ E, p, (f · <| .inl ·), ?_, ((L.copy p _).on_iff.2 k).mono (by grind)⟩
  rw [inv_eq_of_mul_eq_one_right (show p * p = 1 from Equiv.ext b₄)]
  refine ⟨a₁.union (c.preimage p.injective), a₂.union c, disjoint_left.2 (by grind), fun s => ?_, by simp; grind, fun s => by by_cases s ∈ Z <;> by_cases s ∈ E <;> simp <;> grind,
    a₇.mono (by simp; grind)⟩
  by_cases s ∈ T; · simp; grind
  by_cases g s ∈ T; · simp; grind
  by_cases s ∈ E <;> by_cases p s ∈ E <;> simp <;> grind

theorem AffinoidFractionData.exists_cell (t : AffinoidFractionData b R A Y) (x : G × Y) (h : x.1 ∈ b.home) : ∃ c : Cells.Cell L t.plan t.discs t.fractionData.sites t.fractionData.rank (x.1, x.2),
    c.read = (t.fractionData.cell x).read ∧ c.core = (t.fractionData.cell x).core := by
  generalize t.fractionData.cell x = c; revert c; rw [b.rep_eq h]; exact fun c => ⟨c, rfl, rfl⟩

def AffinoidFractionData.Makes (t : AffinoidFractionData b R A Y) (ψ : Pt (m + 1) → ℝ) (a : G × Pt (m + 1) → Bop K) : Prop := ∃ (φ : L.Fun) (v : Bop K),
  Ripe A (coords m) t.quality ψ φ ∧ φ.On R.farᶜ ∧ L.left R.cut φ = φ ∧ v.On R.allᶜ ∧ Deep 0 v ∧ a = fun x => t.fractionData.frac v x φ

theorem AffinoidFractionData.Makes.off {t : AffinoidFractionData b R A Y} {ψ a} (h : t.Makes ψ a) (x) : (a x).On R.allᶜ := by
  obtain ⟨φ, v, -, o, -, p, -, rfl⟩ := h
  exact t.fractionData.on_frac (o.mono (by grind)) p R.isSwap.disjoint.subset_compl_left x

set_option maxHeartbeats 1000000 in
theorem eventually_detects (two : 2 ≤ m) (L : Setting K (m + 1) Γ G) [Fence W] (clear : Cells.Clear W Y₁) (A₀ : Leaf.Annulus) (ne : V₀.Nonempty) (hD : D ∈ poles W) (nef : 0 ≤ D.deg)
    {slack l : ℝ} (pμ : 0 < μ) (pk : 0 < slack) (hl : l ∈ Ioo 0 1) (pθ : 0 < θ) (pη : 0 < η) : ∃ B ⊇ Y₁, Cells.Clear W B ∧ ∀ {b : Back L} {R A Y} {ν : ℝ} {χ ψ ψ'},
      Interior A W Y₁ → Y₁ ⊆ Y → 0 < ν → A₀.set 0 ⊆ A.set ν → Mild A W χ → Mild A W ψ → Mild A W ψ' →
      ∀ᶠ t in affinoidFractionFilter b R A Y, ∀ A₁ V β (h : ℝ) (d : Leaf.Side → ℝ), Suits A₀ V₀ μ A₁ V β → (∀ k, 0 < d k) →
      (∀ k ∈ sides V, Sum.elim D.deg β k + slack ≤ l * d k) → ∀ᶠ X in lists L V,
      (∀ j, X.leaves j ⊆ b.home ∧ X.piece j ⊆ above A₁ Y₁ ∧ low (X.point j).2 D + baseWeightValuation (X.point j).2.base β + h ≤ 0) →
      ∀ {c} (J : Rack X d R.all c) {S F ψ₁ ψ₂ a u w ζ}, t.Makes ψ a →
      Term A W A₁ B R.all t.quality c μ θ η χ (fun z => low z D + baseWeightValuation z.base β + h) ψ₁ ψ S 0 →
      Term A W A₁ B R.all t.quality c μ θ η χ (fun z => low z D + baseWeightValuation z.base β + h) ψ₂ ψ' F t.fractionData.narrow → Deep 0 u → Deep 0 w →
      Small θ ζ (mix J.block (fun j => a (X.point j)) * J.read S * u - J.read F * w) →
      ∃ k : Bop K, Deep 0 k ∧ (1 - k).rank ≤ ζ + t.err * (∑ j, J.block j).rank ∧ ∀ x ∈ b.home ×ˢ above A₁ Y₁, ∃ e, Nearly R.all (3 * t.err) e ∧
        ∀ τ, (∀ z ∈ above A₁ (t.shape.ball x.2 t.discs.inner), τ ≤ baseWeightValuation z.base β + h) → Cells.Low (L.left e (L.left (a x) (op (u * k) • S) - op (w * k) • F))
          (x.1 • t.leaves) (above A₁ (t.shape.ball x.2 t.discs.inner)) (low x.2 D + τ + (θ - 3 * η)) := by
  obtain ⟨B, large, hB, d₀, p₀, M, H⟩ := Cells.diagonal_sharp two L (gauss m) A₀ ne clear (hasPoles hD) nef pμ pk hl pθ pη
  refine ⟨B, large, hB, fun {b R A Y ν χ ψ ψ'} h₁ sub pν inside hχ hψ hψ' => ?_⟩
  obtain ⟨Y₂, h₂, balls⟩ := exists_balls h₁ (isCompact_singleton (x := 1)) (mild_low hD 0) pη
  have plan : ∀ᶠ P in cellPlanFilter G, P.radius ≤ d₀ ∧ P.loss ≤ d₀ ∧ M ≤ P.err * P.depth := eventually_cellData_of_eventually_parameters <| by
    filter_upwards [self_mem_nhdsWithin] with e (a : 0 < e)
    filter_upwards [Ioc_mem_nhdsGT p₀] with _ c
    filter_upwards [(tendsto_id.const_mul_atTop a).eventually_ge_atTop M] with _ x
    filter_upwards [Ioc_mem_nhdsGT p₀] with _ y
    exact ⟨_, univ_mem, by rintro _ rfl rfl rfl rfl -; exact ⟨y.2, c.2, x⟩⟩
  obtain ⟨r, balls, pr⟩ := (balls.and self_mem_nhdsWithin).exists
  refine (eventually_wide pr).mp <| (eventually_err pη).mp <| (eventually_twin hB pν hD pη hχ (ψ' := (cond · ψ ψ')) (Bool.rec hψ' hψ)).mp <|
    eventually_affinoidFractionFilter <| plan.mono fun P h => ?_
  obtain ⟨U, hU, H⟩ := H P h.1 h.2.1 h.2.2
  refine ⟨U, hU, H.mono fun S H => .of_forall ?_⟩
  rintro _ t rfl rfl leaves - twin err wide A₁ V β h d suits pd thick
  obtain ⟨β', suits', same, eq⟩ := suits_const suits pμ h
  obtain ⟨ρ, pρ, H⟩ := H A₁ V β' d suits' pd (fun k i => same _ k i ▸ thick k i) t.discs t.outer_eq
  filter_upwards [lists_le H, eventually_fine hU pρ] with X H fine mem c J S F ψ₁ ψ₂ a u w ζ makes hS hF du dw small
  have oa := makes.off; have sites := R.sites.trans R.subset
  obtain ⟨φ, v, ripe, oφ, cut, ov, dv, rfl⟩ := makes
  have i (j) := (mem j).2.1 (X.point_mem j).2
  let pt (j) : G × Y := ((X.point j).1, ⟨_, sub (i j).1⟩)
  have left {c : Bop K} (o : c.On R.allᶜ) {S : L.Fun} (p : S.On R.all) (u : Bop K) : L.left c (op u • S) = op (c * u) • S := by
    rw [map_smul, p.left_eq (by rwa [union_eq_left.2 sites]), smul_smul, op_mul]
  have cores := t.cores (e := t.err) (t.fractionData.cell · |>.on_core) (t.fractionData.cell · |>.proj_core.deep) fun x =>
    (t.fractionData.cell x).rank_margin.trans (mul_le_mul_of_nonneg_right t.fractionData.err_le t.fractionData.rank_pos.le)
  simp only [fun j => t.fractionData.frac_eq (sub (i j).1)] at small
  refine (t.fractionData.fractionConstruction.detects (pt := pt) (τ := θ - 3 * η) (R := fun x θ u w => x.1 ∈ b.home → x.2.1 ∈ above A₁ Y₁ → ∀ τ,
      (∀ z ∈ above A₁ (t.shape.ball x.2.1 t.discs.inner), τ ≤ baseWeightValuation z.base β + h) →
        Cells.Low (op u • S - op w • F) (x.1 • t.leaves) (above A₁ (t.shape.ball x.2.1 t.discs.inner)) (low x.2.1 D + τ + θ))
    (fun x => ⟨fun _ _ _ _ _ => by simpa using .zero, fun h k a b τ l => by simpa [add_smul, add_sub_add_comm] using (h a b τ l).add (k a b τ l),
      fun h d e a b τ l => by simpa only [op_mul, mul_smul, smul_sub] using ((h a b τ l).mul_deep d).of_le .rfl .rfl (by linarith),
      fun h d o e a b τ l => ?_⟩) J.blocks (J.on_read hS.on .rfl) (J.on_read hF.on .rfl) err.1.1.le ov dv (t.fractionData.off_read oφ) (t.fractionData.jets_read cut)
    (fun x => t.fractionData.fractionConstruction.off (cores.on x)) cores.rank ?_ du dw small).imp fun k ⟨dk, rk, H⟩ => ⟨dk, rk, fun x hx => ?_⟩
  · rw [← left o hS.on, ← left o hF.on, ← map_sub]
    exact ((h a b τ l).left (o.mono (compl_subset_compl.2 sites))).weaken fun _ _ => by grw [deep_iff_nnnorm_le_power.1 d, ← Leaf.pw_add, Leaf.negPower_le_negPower]; linarith
  swap
  · obtain ⟨e, o, d, r, H⟩ := H (x.1, ⟨_, sub hx.2.1⟩)
    refine ⟨e, ⟨o, d, by linarith⟩, ?_⟩
    rw [left (oa x) hS.on, map_sub, left o hS.on, left o hF.on]; beta_reduce; rw [t.fractionData.frac_eq (sub hx.2.1)]; exact H hx.1 hx.2
  intro u w du dw rel x home x₁ τ le
  obtain ⟨T, big, Z, p, fix, swap, on⟩ := exists_wider R.isSwap sites oφ
  have e₁ (x) := read_copy (t.fractionData.cell x) (fix · <| sites ·) (fix · <| t.fractionData.subset.2 ·) φ
  have e₂ {a : Bop K} (o : a.On R.all) : p⁻¹ • a = a := inv_smul_eq_iff.2 (o.fixed fix).symm
  obtain ⟨Φ, cut, sum⟩ := twin (β := β') (ψ := (cond · ψ₁ ψ₂)) (φ := (cond · S F)) (φ' := (cond · ((L.copy p (fix · <| sites ·)).map φ) t.fractionData.narrow))
    ((suits.cases.elim (by simp +contextual) And.left : A₁.set 0 ⊆ A₀.set 0).trans inside) (sites.trans big)
    (Bool.rec ⟨hF.mild, hF.on.mono (big.trans le_sup_left), hF.on'.mono (big.trans le_sup_left), hF.cut, hF.isSection, hF.le, hF.isBoundedSection, hF.bound⟩
      ⟨hS.mild, hS.on.mono (big.trans le_sup_left), on, hS.cut, hS.isSection, hS.le, ⟨(isSection_copy _).2 ripe.1, (le_copy _).2 ripe.2⟩, hS.bound⟩)
    (Ψ := fun z => low z D + baseWeightValuation z.base β + h) (fun z i => by rw [eq _ i, add_assoc]) du dw
  obtain ⟨C, r₁, r₂⟩ := t.exists_cell x home
  replace H := H (fun j => ⟨(fine j).1.trans inter_subset_right, fun z i => ⟨(mem j).2.1 i, (fine j).2 i⟩⟩) Φ (J.mono big).wide swap cut (fun j => by
    have home := (mem j).1 (X.point_mem j).1
    obtain ⟨C, r, -⟩ := t.exists_cell (pt j) home
    have := (J.blocks.proj j).deep.mul rel le_rfl
    rw [mul_sub, J.block_mix fun _ => R.isSwap.off_copy (t.fractionData.off_read oφ _),
      J.block_mix fun _ => R.isSwap.off_copy (t.fractionData.fractionConstruction.off (t.fractionData.fractionConstruction.on_frame _))] at this
    refine ⟨t.window home, _, _, C, ?_⟩
    rw [bound_eq_pw h₁ (i j).1 hD, eq _ (i j).2, ← Leaf.pw_add, ← deep_iff_nnnorm_le_power]
    refine (this.mono (by linarith [(mem j).2.2])).of_eq (.trans ?_ (sum fun φ ψ u => (R.swap * p⁻¹) • C.read ψ * ((J.jets j).read φ * u)).symm)
    simp only [Bool.cond_true, Bool.cond_false, r, mul_smul, e₁, inv_smul_smul, e₂ (t.fractionData.fractionConstruction.on_frame _), mul_neg, sub_eq_add_neg])
    (x.1, x.2) x₁ (t.window home) (low x.2.1 D + τ - η) (fun z k => by
      obtain ⟨v, l⟩ := balls _ x₁.1 1 rfl z (by simpa using k.1.1.trans wide.1.le)
      rw [bound_eq_pw h₂ v hD, eq _ k.2, Leaf.negPower_le_negPower]; linarith [(abs_le.1 l).1, le z k]) _ (t.fractionData.subset.2.trans big) _ C
  rw [sum fun φ ψ u => op ((R.swap * p⁻¹) • (C.core * C.read ψ) * u) • φ] at H
  simp only [Bool.cond_true, Bool.cond_false, r₁, r₂, mul_smul R.swap, smul_mul' p⁻¹, e₁, inv_smul_smul, e₂ (t.fractionData.fractionConstruction.on_frame _), e₂ (cores.on _), mul_neg, op_neg,
    neg_smul, ← sub_eq_add_neg] at H
  exact H.of_le (smul_set_mono leaves) .rfl (by linarith [err.2.2])

end SteinbergForms.Filling.Stokes.Make
