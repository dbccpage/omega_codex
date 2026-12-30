import Gln.GaussianModel.SteinbergForms.FilledFibre.Irreducible.MeanAttained
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.LocalSections

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set MeasureTheory MulOpposite
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt Setting Rim Roots)
open scoped MatrixGroups Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} {b : Stage.Back L} {A : Leaf.Annulus} {c : Rim} {μ ε θ : ℝ} {V Y : Set (Pt (m + 1))} {ψ : Pt (m + 1) → ℝ}

open Cells in
theorem Plain.eventually_wide (h : Plain V) (P : CellParameters G) : ∀ᶠ S in thin, ∀ D : Discs S, Irreducible.ThinPieces P D V S.wide := by
  obtain ⟨j, c, p, l⟩ := h.chart
  rw [thin_iff]
  filter_upwards [eventually_cuts h.affinoid.bounded.tame p (j := j) (by simpa using l), shell_small h.affinoid.bounded.tame P.radius_pos] with a ⟨c⟩ small
  obtain ⟨C, inside⟩ := c.eventually_piece.exists
  filter_upwards [eventually_le_div P.loss_pos C] with η ⟨p, u⟩
  filter_upwards [tendsto_wide.eventually (c.mem_shell ((P.depth - P.loss) / η)), eventually_ge_atTop c.M] with M sh big D
  obtain ⟨t, e⟩ := SteinbergRankThree.Bop.exists_rpow D.inner_pos
  have q : 0 < (P.depth - P.loss) / η := div_pos (by linarith [P.loss_le, P.loss_pos]) p
  have base {x : ℝ} : x * ℓ ^ M ≤ (ℓ : ℝ) ^ (-(t - M)) ↔ x ≤ D.inner := by rw [mul_pow_le, sub_add_cancel, e]
  refine ⟨Option (Eqn (m + 1)), inferInstance, _, _, (Option.elim · (t - M) fun _ : Eqn (m + 1) => (P.depth - P.loss) / η), c.family h.affinoid big, Option.forall.2 ⟨?_, fun _ => q⟩, fun y m =>
    ⟨fun z i => ⟨small y m 0 z i.1, mul_pow_le_one.1 (i.2 none)⟩,
      fun z i => (inside y m 0 le_rfl z (antitone_shell _ _ (by simpa) i.1)).2 M _ (i.2.trans D.outer_le), fun z i => ?_, fun z i =>
      ⟨sh y m z i.1.1 ((base.1 (i.2 none)).trans D.inner_lt.le) _ le_rfl fun j => i.2 (some j), base.1 (i.2 none)⟩⟩⟩
  · exact sub_pos.2 (neg_lt_neg_iff.1 ((Real.rpow_lt_rpow_left_iff Local.Lengths.ell_gt).1 (e.trans_lt D.inner_lt)))
  obtain ⟨a, b⟩ := inside y m _ q.le z (antitone_shell _ _ (by rw [sub_div]; linarith) i.1)
  exact ⟨b M _ (i.2.trans D.inner_lt.le), Option.forall.2 ⟨base.2 i.2, a⟩⟩

open Stokes Stokes.Make
variable {R : Room L}

theorem eventually_deeper (θ : ℝ) (p : 0 < ε) : ∀ᶠ t in affinoidFractionFilter b R A Y, θ ≤ t.plan.err * t.plan.depth - 5 * t.plan.loss ∧ t.plan.loss < ε :=
  eventually_of_eventually_cellData (p := fun P => θ ≤ P.err * P.depth - 5 * P.loss ∧ P.loss < ε) <| eventually_cellData_of_eventually_parameters <| by
    filter_upwards [self_mem_nhdsWithin] with e o
    filter_upwards [Ioo_mem_nhdsGT p] with l k
    filter_upwards [(tendsto_id.const_mul_atTop o).eventually_ge_atTop (θ + 5 * l)] with d h
    exact .of_forall fun _ => ⟨_, univ_mem, by rintro P rfl rfl rfl - -; exact ⟨le_sub_iff_add_le.2 h, k.2⟩⟩

theorem eventually_even (hY : Interior A (coords m) Y) (k : Mild A (coords m) ψ) (θ0 : 0 < θ) : ∃ H > 0, ∀ ε > 0, ∀ᶠ t in affinoidFractionFilter b R A Y, ∀ S : L.Fun,
    Ripe A (coords m) t.quality ψ S → L.left R.cut S = S → ∀ v, Deep 0 v → S.On R.farᶜ → (∀ x, x.2 ∈ Y → (t.fractionData.frac v x S).len θ ∈ Icc 0 H) ∧
      Irreducible.Even L Y t.leaves t.modulus ε fun x => (t.fractionData.frac v x S).len θ := by
  obtain ⟨C, C0, tame, thin⟩ := ((eventually_gt_atTop 0).and ((eventually_tame (b := b) (R := R) hY k).and
    (eventually_tame (b := b) (R := R) hY (mild_total (Submodule.smul_mem _ 1 border_mem) 0 0)))).exists
  refine ⟨θ + C + 1, by positivity, fun ε e => ?_⟩
  obtain ⟨η, η0, l⟩ := exists_pos_mul_lt e (4 * (θ + C + 1))
  filter_upwards [tame, thin, eventually_narrow one_pos, eventually_err η0, eventually_err one_pos, eventually_deeper (θ + 2 * (1 + C)) one_pos, eventually_leaves univ_mem]
    with t tame thin narrow ⟨⟨_, err⟩, _⟩ ⟨_, _, loss⟩ ⟨deep, _⟩ ⟨_, leaves⟩ S ripe cut v int off
  have d (x : G × _) (i : x.2 ∈ Y) : Deep (-C - 1) (t.fractionData.frac v x S) := 
    (t.fractionData.deep_frac (t := -C) int fun _ => Cells.Low.of_le ((tame ripe).tamed _ (b.rep_mem i)).outer (subset_univ _) .rfl le_rfl).mono
  refine ⟨fun x i => ⟨Bop.len_nonneg .., ((Bop.small_of_rank (Bop.rank_le_one _)).len_le (d x i)).trans (by linarith)⟩, fun x y γ i j p q => ?_⟩
  have h := t.fractionData.near int off cut C0.le (tame ripe) (thin (by simpa using narrow)) i j (leaves p) q
  have A := (h.mono (θ := θ) (ε := 4 * η)).len_le ((d y j).sub (d x i))
  have B := Bop.len_le_add θ (t.fractionData.frac v x S) (t.fractionData.frac v y S); rw [← neg_sub, Bop.len_neg] at B
  rw [abs_le]; constructor <;> linarith [Bop.len_le_add θ (t.fractionData.frac v y S) (t.fractionData.frac v x S)]

set_option maxHeartbeats 600000 in
theorem eventually_frac_psh (hY : Interior A (coords m) Y) (k : Mild A (coords m) ψ) (θ0 : 0 < θ) : ∃ 𝒱 ∈ Leaf.Potential.fine Y, ∀ ε > 0, ∀ᶠ t in affinoidFractionFilter b R A Y, ∀ S : L.Fun,
    Ripe A (coords m) t.quality ψ S → L.left R.cut S = S → ∀ v, Deep 0 v → ∀ V ∈ 𝒱, V ⊆ Y → ∀ g, ∃ φ, HasFlatMinorants (analyticOn V) (weak (analyticOn V)) φ ∧
      ∀ z : V, |(t.fractionData.frac v (g, z) S).len θ - φ z| ≤ ε := by
  have moved : Interior A (coords m) (b.moves • Y) := hY.imp fun _ h => ⟨h.1, inner_smul b.isCompact h.1.le h.2⟩
  obtain ⟨⟨N, near, hN⟩, _, -, plain, f⟩ := And.intro moved.around (exists_plain moved.bounded 1)
  obtain ⟨𝒜, fin, chart, -, cov⟩ := Leaf.Potential.exists_cover moved.bounded ((Leaf.Potential.fine_subset near).and f)
  replace plain (U) (i : U ∈ 𝒜) : Plain U := let ⟨a, _, V, j, l⟩ := chart U i
    have l := Leaf.Potential.subset_of_around l; have p := (plain V j).1
    ⟨a, fun k => (p.factor k).imp fun _ h => h.subset l, p.chart.subset l⟩
  obtain ⟨B, bd, θB⟩ := ((Limit.Outline.eventually_le (k.slow hN)).and (eventually_ge_atTop θ)).exists
  refine ⟨_, Limit.fine_smul hY.bounded b.isCompact cov, fun ε e => ?_⟩
  obtain ⟨η, η0, l⟩ := exists_pos_mul_lt e (θ + B + 6)
  filter_upwards [eventually_err η0, eventually_err one_pos, eventually_deeper (4 * B + 1) η0, eventually_region hN 0,
    of_radius (fin.eventually_all.2 fun U i => Leaf.Grids.ball_subset (chart U i).1),
    eventually_affinoidFractionFilter (p := fun t => Cells.Fits t.plan t.shape N ∅ ∧ ∀ U ∈ 𝒜, Irreducible.ThinPieces t.plan t.discs U t.shape.wide) <| .of_forall fun P => ⟨_, univ_mem, by
      filter_upwards [Cells.eventually_fits P hN.bounded finite_empty, fin.eventually_all.2 fun U i => (plain U i).eventually_wide P] with S x y
      exact .of_forall (by rintro _ t rfl rfl - -; exact ⟨x, (y · · _)⟩)⟩]
    with t ⟨⟨_, err⟩, ⟨l0, _⟩, loss⟩ ⟨_, _, one⟩ ⟨deep, lo⟩ ⟨reg, qual⟩ room ⟨fits, pieces⟩ S ripe cut v int V sub VY g
  generalize t.fractionData = M
  obtain ⟨U, mem, sub⟩ := sub _ (b.mem_moves g)
  obtain ⟨aff, UN, -⟩ := chart U mem
  replace room := room U mem
  have dl := t.plan.loss_pos
  have off := M.fractionConstruction.off_cut.mono (compl_le_compl (M.subset.1.trans M.subset.2))
  obtain ⟨y, dy, ey⟩ : ∃ y, Deep 0 y ∧ R.swap • (v * (M.fractionConstruction.cut * M.fractionConstruction.unit)) = y := ⟨_, (int.mul M.fractionConstruction.small.proj.deep).perm _, rfl⟩
  obtain ⟨χ, eχ⟩ : ∃ χ, χ = op y • L.left M.fractionConstruction.cut S := ⟨_, rfl⟩
  have low₀ : Cells.Low S univ U (-B) := ripe.le.mono le_top (UN.trans reg) fun z i => Leaf.negPower_anti (neg_le_of_abs_le (bd z (UN i)))
  have low : Cells.Low χ univ U (-B) := eχ ▸ ((low₀.left off).mono le_top le_rfl
    fun _ _ => mul_le_of_le_one_left' (Bop.deep_zero_iff.1 M.fractionConstruction.proj_cut.deep)).integral (Bop.deep_zero_iff.1 dy)
  have an : χ.Near U fun _ => Leaf.pw t.plan.depth :=
    eχ ▸ ((ripe.isSection.left (θ' := t.plan.depth) off (Limit.deep_iff_nnnorm_le_power.1 M.fractionConstruction.proj_cut.deep.mono)).smul (Limit.deep_iff_nnnorm_le_power.1 dy.mono)).near _ (UN.trans reg) aff
  obtain ⟨φ, psh, h⟩ := Irreducible.exists_psh (.const θ) (L.toG (b.elem g) * g) fits sub UN (pieces U mem) aff room
    (fun y i z h => ⟨room y i h.1, (Cells.Discs.weight_eq (t.outer_eq ▸ h.2) _).trans_le (Leaf.negPower_zero ▸ Leaf.negPower_anti (by linarith))⟩) le_rfl aff.fixes M.fractionConstruction.left
    (M.subset.1.trans M.subset.2) an low (fun y i => ⟨an.mono (fun _ h => room y i h.1) fun _ _ => Leaf.negPower_anti (by linarith),
      low.of_le le_rfl fun _ h => room y i h.1, low.of_le le_rfl (fun _ h => room y i h.1) (sub_le_self _ t.discs.rise_nonneg)⟩) (by linarith)
    (fun _ => (abs_of_pos θ0).trans_le θB) (by linarith)
  refine ⟨_, (psh.smul (L.toSL (b.elem g)) fun _ => smul_mem_smul_set).const_mul M.fractionConstruction.size.cast_nonneg, fun ⟨z, i⟩ => ?_⟩
  specialize h ⟨_, smul_mem_smul_set i⟩; dsimp only at h ⊢; generalize φ _ = p at h
  have read {φ} (h : Cells.Low φ univ U (-B)) := M.deep_read (g, ⟨z, VY i⟩) (h.of_le le_top (fun _ h => room _ (sub (smul_mem_smul_set i)) h.1) le_rfl)
  obtain ⟨A₁, A₂⟩ := M.fractionConstruction.len_frac (θ := θ) (M.jets_read cut (g, ⟨z, VY i⟩)) (read low₀) int (by linarith)
  rw [M.frac_eq (x := (g, z)) (VY i)]; dsimp only at A₁ A₂ ⊢
  replace read := read low
  generalize (M.fractionConstruction.frac v _ _).len θ = f at A₁ A₂
  generalize M.cell (g, ⟨z, VY i⟩) = c at A₁ A₂ read
  have μ0 := M.rank_pos
  have k0 : (0 : ℝ) < M.fractionConstruction.size := M.fractionConstruction.size.cast_nonneg.lt_of_ne' (left_ne_zero_of_mul_eq_one M.fractionConstruction.size_mul)
  have x := M.fractionConstruction.off_cut.mono (compl_le_compl M.subset.2); have w : R.cut.On M.sitesᶜ := M.cut.2.mono fun _ => And.right
  have rank {a : Bop K} {r} (o : a.On M.sites) (l : a.rank ≤ r * M.rank) : (a * c.read χ).rank ≤ r / M.fractionConstruction.size := by
    have := R.cut.rank_nonneg; have := M.fractionConstruction.cut.rank_nonneg
    rw [eχ, ← cut, map_smul, c.read_left _ x, c.read_left _ w, op_smul_eq_mul, ← mul_assoc M.fractionConstruction.cut, ← mul_assoc a, ← mul_assoc a]
    grw [Bop.rank_mul_le_left, Bop.rank_mul_le_left, o.rank_mul (x.mul w) disjoint_compl_right, M.fractionConstruction.off_cut.rank_mul (M.cut.2.mono sdiff_subset) disjoint_compl_left, l, le_div_iff₀ k0]
    linear_combination r * M.fractionConstruction.size_mul
  rw [ey, ← c.read_left _ x, ← op_smul_eq_mul y, ← map_smul, ← eχ] at A₁ A₂
  obtain ⟨B₁, B₂⟩ := h _ _ c M.subset.1 M.subset.2
  have Q := c.jets_read χ ▸ rank c.on_jets (c.rank_jets.trans (one_mul _).symm).le
  have C := Bop.len_le_add θ (c.read χ) (c.core * c.read χ)
  have D := (Bop.small_of_rank (θ := θ) (rank (c.on_jets.sub c.on_core) (c.rank_margin.trans (mul_le_mul_of_nonneg_right (M.err_le.trans err.le) μ0.le)))).len_le
    (s := -B) ((c.proj_jets.deep.sub c.proj_core.deep).mul read)
  rw [sub_mul c.jets, c.jets_read] at D
  grw [Limit.len_shift Q l0.le, C, D, B₁] at A₁; grw [Limit.len_shift Q (by positivity)] at B₂
  replace B₂ := mul_le_mul_of_nonneg_left B₂ k0.le
  simp only [mul_add (M.fractionConstruction.size : ℝ), mul_left_comm (M.fractionConstruction.size : ℝ), mul_div_cancel₀ _ k0.ne'] at A₁ B₂
  clear * - A₁ A₂ B₂ θ0 θB η0 err loss one lo l l0
  rw [abs_le]; constructor <;> nlinarith

theorem exists_sheet (A : Leaf.Annulus) (pμ : 0 < μ) :
    ∃ B, Interior A (coords m) B ∧ ∀ c, A.Holds μ c → ∀ᶠ z in ((gauss m).over c).generic, ∃ γ : SL(m + 1, ℚ_[ℓ]), γ • z ∈ B := by
  classical
  obtain ⟨net, unit, B, -, bB, co⟩ := Leaf.Potential.exists_net (Leaf.Potential.steady_over (m := m) A) one_pos
  refine ⟨B ∩ A.zone μ (coords m) 1, ⟨μ, pμ, bB.subset inter_subset_left, 1, one_pos, inter_subset_right⟩, fun c h => ?_⟩
  have : Fence (coords m ∪ net.image (0, ·)) := ⟨le_sup_left, Finset.forall_mem_union.2 ⟨Fence.norm_eq, Finset.forall_mem_image.2 unit⟩⟩
  filter_upwards [generic_zone h, generic_walls (coords m ∪ net.image (0, ·)) c] with z a w
  exact (co z (set_anti A pμ.le a.1) 0 fun l i => (w (0, l) (by simp [i])).ge).imp fun γ i =>
    ⟨i, by simpa only [Leaf.Annulus.zone, mem_ofPred, base_move, Leaf.Shtuka.wall_sl_smul (log_ne_of_mem a.1 pμ.le)] using a⟩

open scoped SteinbergForms.Filling.Typical in
theorem eventually_fibres (two : 2 ≤ m) (pμ : 0 < μ) (holds : A.Holds μ c) : ∀ᶠ k in atTop, ∀ Y ⊇ region A (coords m) k, Interior A (coords m) Y →
    ∀ (R : Room L) {ψ θ ε}, Mild A (coords m) ψ → 0 < θ → 0 < ε → ∀ᶠ t in affinoidFractionFilter b R A Y, ∀ᶠ X in lists L {c}, (∀ j, X.piece j ⊆ Y) →
      ∀ S : L.Fun, Ripe A (coords m) t.quality ψ S → L.left R.cut S = S → ∀ v, Deep 0 v → S.On R.farᶜ → ∀ᶠ y in generic c, ∀ᶠ r in 𝓝[>] 0, ∀ c' : Rim, c'.size y ≤ r →
        ∀ᶠ X' in lists L {c'}, (∀ j, X'.piece j ⊆ Y) → ∑ j, X.share (X.leaves j) * (t.fractionData.frac v (X.point j) S).len θ ≤
          ∑ j, X'.share (X'.leaves j) * (t.fractionData.frac v (X'.point j) S).len θ + ε := by
  have := L.topGroup; have := L.locallyCompact; have := L.second; have := L.borel; have := L.haar
  let : MeasurableSpace SL(m + 1, ℚ_[ℓ]) := borel _; have : BorelSpace SL(m + 1, ℚ_[ℓ]) := ⟨rfl⟩
  obtain ⟨stock⟩ := nonempty_stock two b
  obtain ⟨X, -⟩ := (stock.out (V := {c}) (by simp)).exists
  obtain ⟨j, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((X.sum_share 1).trans_ne (by simp))
  obtain ⟨T⟩ := Nonempty.intro (Typical.nodeTiling X j)
  obtain ⟨B, hB, gen⟩ := exists_sheet (m := m) A pμ
  obtain ⟨D, near, hD⟩ := hB.around
  have moved : Interior A (coords m) ((Prod.snd '' T.hull) • D) := hD.imp fun _ h => ⟨h.1, inner_smul (T.compact.image continuous_snd) h.1.le h.2⟩
  filter_upwards [hD.eventually, moved.eventually] with k DY hull Y sub hY R ψ θ ε mild θ0 e
  obtain ⟨⟨H, H0, even⟩, 𝒱, charts, psh⟩ := And.intro (eventually_even (b := b) (R := R) hY mild θ0) (eventually_frac_psh (b := b) (R := R) hY mild θ0)
  obtain ⟨ε, p, rfl⟩ : ∃ η > 0, ε = 11 * η := ⟨ε / 11, by positivity, by ring⟩
  filter_upwards [even ε p, psh ε p] with t even psh
  filter_upwards [Irreducible.eventually_fibres Measure.haar T stock holds hY.bounded near (DY.trans sub)
      (fun x i z j => sub (hull (smul_mem_smul (mem_image_of_mem Prod.snd i) j))) gen charts t.leaves_mem t.modulus_pos p H0] with X h mem S ripe cut v int off
  obtain ⟨bd, even⟩ := even S ripe cut v int off
  replace psh := psh S ripe cut v int
  generalize t.fractionData.frac v = F at bd even psh ⊢
  exact h mem (fun x => (F x S).len θ) even bd psh

end SteinbergForms.Filling.Chow
