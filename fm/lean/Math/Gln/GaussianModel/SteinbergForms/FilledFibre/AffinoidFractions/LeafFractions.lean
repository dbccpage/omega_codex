import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.LeafFractionsExist
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.NefWeights
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.DiagonalSchwarz.Regions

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
  {ψ : Pt (m + 1) → ℝ} {η : ℝ} {z : Pt (m + 1)} {φ : L.Fun}

theorem size_pos (c : Rim) (y) : 0 < c.size y := (Leaf.negPower_pos _).trans_le le_sup_right

def baseWeightValuation (y : Roots ℂ_[ℓ]) : (Rim →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ fun c => -lg (c.size y)

@[simp] theorem flatWeight_single (y c e) : baseWeightValuation y (.single c e) = -(e * lg (c.size y)) := by simp [baseWeightValuation]

theorem powNeg_flatWeight_eq_prod (y β) : Leaf.pw (baseWeightValuation y β) = β.prod (·.size y ^ ·) := by
  rw [baseWeightValuation, Finsupp.linearCombination_apply, Finsupp.sum, power_sum₂]
  exact Finset.prod_congr rfl fun c _ => by rw [smul_eq_mul, mul_comm, ← Leaf.negPower_rpow, Potential.powNeg_neg_log (size_pos ..).ne']

theorem bound_eq_pw (h : Interior A W Y) (i : z ∈ Y) {D} (d : D ∈ poles W) (β) : (gauss m).bound D β z = Leaf.pw (low z D + baseWeightValuation z.base β) := by
  rw [bound_eq (h.log_ne i) (fun l k => let ⟨_, p, l⟩ := h.above k; p.trans_le (l z i)) d, Leaf.pw_add, powNeg_flatWeight_eq_prod]

theorem base_move (γ : SL(m + 1, ℚ_[ℓ])) (z : Pt (m + 1)) : (γ • z).base = z.base := by simp [Shtuka.sl_smul, Shtuka.base_smul]

theorem mild_flatWeight_base (β) : Mild A W fun z => baseWeightValuation z.base β := by
  induction β using Finsupp.induction_linear with
  | zero => simpa using mild_const 0
  | add _ _ h k => simpa using h.map₂ k continuous_add
  | single c e => exact ⟨fun h => by
      simpa using (slow_log (w := (c.size ·.base)) ((Potential.slow_dist h.bounded c.centre).map (continuous_id.max continuous_const))
        ⟨_, Leaf.negPower_pos _, fun _ _ => le_sup_right⟩).map (continuous_const_mul e).neg, by simp [base_move]⟩

theorem inner_smul {μ} {C : Set SL(m + 1, ℚ_[ℓ])} (c : IsCompact C) (p : 0 ≤ μ) : A.Inner μ W Y → A.Inner μ W (C • Y)
  | ⟨b, r, o, h⟩ => ⟨b.compact_smul c, r, o, smul_subset_iff.2 fun γ _ z i => by
    simpa only [Leaf.Annulus.zone, mem_ofPred, base_move, Shtuka.wall_sl_smul (b.log_ne i)] using h i⟩

theorem exists_balls (h : Interior A W Y) {C : Set SL(m + 1, ℚ_[ℓ])} (c : IsCompact C) (k : Mild A W ψ) (p : 0 < η) :
    ∃ V, Interior A W V ∧ ∀ᶠ r in 𝓝[>] 0, ∀ z ∈ Y, ∀ γ ∈ C, ∀ y, apart (γ • z) y ≤ r → y ∈ V ∧ |ψ y - ψ z| ≤ η := by
  have i : Interior A W (C • Y) := h.imp fun _ h => ⟨h.1, inner_smul c h.1.le h.2⟩
  obtain ⟨V, a, v⟩ := i.around
  have n : ∀ᶠ x in Potential.close (C • Y), |ψ x.2 - ψ x.1| ≤ η := mem_iff_ultrafilter.2 fun 𝒲 l =>
    let ⟨_, x, y⟩ := k.slow i 𝒲 l; (y.sub x).abs.eventually_le_const (by simpa)
  exact ⟨V, v, nhdsWithin_le_nhds <| (eventually_blob (inter_mem (mem_map.1 a) n)).mono fun r H z x γ g y l => by
    simpa [k.inv γ (h.log_ne x)] using H _ (smul_mem_smul g x) y l⟩

theorem clear_of (h : Interior A W Y) : Cells.Clear W Y := let ⟨_, _, b, c, p, l⟩ := h; ⟨b, c, p, fun _ i => (l i).2⟩

theorem interior_above (h : Cells.Clear W Y) {B : Leaf.Annulus} {ν : ℝ} (p : 0 < ν) (l : B.set 0 ⊆ A.set ν) : Interior A W (above B Y) :=
  let ⟨b, c, o, s⟩ := h.inner B; ⟨ν, p, b, c, o, fun _ i => ⟨l (s i).1, (s i).2⟩⟩

theorem eventually_disc (A : Leaf.Annulus) (μ : ℝ) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ A.set μ, ∀ y, ‖y - x‖ ≤ r → y ∈ A.set μ := by
  refine nhdsWithin_le_nhds ?_
  have e (t) := gt_mem_nhds (NNReal.coe_pos.2 (Leaf.negPower_pos t))
  filter_upwards [e (A.depth + μ), A.holes.eventually_all.2 fun h _ => e (h.2 - μ)] with r a c x i y l
  refine ⟨by simpa using nn_add_le (a := y - x) (l.trans a.le) i.1, fun h k => le_of_not_gt fun n => (i.2 h k).not_gt ?_⟩
  simpa using nn_sub_lt (b := y - x) n (l.trans_lt (c h k))

theorem exists_within (h : Interior A W Y) : ∃ V, Interior A W V ∧ ∀ᶠ r in 𝓝[>] 0, Cells.Within r Y V := by
  obtain ⟨B, -, c, -, w⟩ := (clear_of h).exists_within
  obtain ⟨μ, p, b, _, -, s⟩ := h
  obtain ⟨ν, p, l⟩ := exists_margin p
  obtain ⟨r, d, o⟩ := ((eventually_disc (shrink A ν) 0).and self_mem_nhdsWithin).exists
  refine ⟨_, interior_above c (B := shrink A ν) p (by simp), ?_⟩
  filter_upwards [w, Cells.base_near b.tame o] with _ w n z i
  obtain ⟨V, x, a, k⟩ := w z i
  exact ⟨_, Cells.above_mono x, Cells.affinoid_above a _, fun y e => ⟨k y e, d _ (by simpa using set_anti A (by linarith : ν ≤ μ) (s i).1) _ (n z i y e)⟩⟩

theorem region_mono : Monotone (region A W) := fun a b l z h =>
  ⟨⟨set_anti A (by gcongr) h.1.1, fun w i => le_trans (by gcongr) (h.1.2 w i)⟩, h.2.trans (by gcongr)⟩

variable (L) in
structure Room where
  (cells all far : Set Site)
  swap : Equiv.Perm Site
  isSwap : SteinbergForms.Filling.Stage.Swap all far swap
  sites : L.sites ⊆ cells
  subset : cells ⊆ all
  infinite : (cells \ L.sites).Infinite
  cut : Bop K
  proj : IsProj cut
  on_cut : cut.On (all \ cells)
  pos : 0 < cut.rank

variable (A W) in
structure Ripe (Q : ℕ) (ψ : Pt (m + 1) → ℝ) (φ : L.Fun) : Prop where
  isSection : φ.IsSection (region A W Q) Q
  le : φ.IsBoundedByPow univ (region A W Q) fun z => Leaf.pw (ψ z)

theorem Ripe.mono {Q χ} (h : Ripe A W Q ψ φ) (l : ∀ z ∈ region A W Q, χ z ≤ ψ z) : Ripe A W Q χ φ := ⟨h.1, h.2.weaken fun z i => Leaf.negPower_le_negPower.2 (l z i)⟩

structure AffinoidFractionData (b : Back L) (R : Room L) (A : Leaf.Annulus) (Y : Set (Pt (m + 1))) where
  (err loss width modulus : ℝ)
  plan : Cells.CellParameters G
  shape : Cells.Shape
  discs : Cells.Discs shape
  leaves : Set G
  leaves_mem : leaves ∈ 𝓝 1
  modulus_pos : 0 < modulus
  quality : ℕ
  outer_eq : discs.outer = shape.wide
  rise_eq : discs.rise = 0
  fractionData : SectionFractionData b plan discs R.all R.far R.swap R.cut Y modulus loss err
  sites_eq : fractionData.sites = R.cells
  narrow : Ripe A (coords m) quality (low · (width • border m)) fractionData.narrow

variable (G) in
def cellPlanFilter : Filter (Cells.CellParameters G) := comap (fun P => (P.err, P.loss, P.depth, P.radius, P.leaves.supp))
  ((𝓝[>] 0).curry <| (𝓝[>] 0).curry <| atTop.curry <| (𝓝[>] 0).curry (𝓝 1).smallSets)

theorem eventually_cellData_of_eventually_parameters {p : Cells.CellParameters G → Prop} (h : ∀ᶠ e in 𝓝[>] 0, ∀ᶠ l in 𝓝[>] 0, ∀ᶠ θ in atTop, ∀ᶠ r in 𝓝[>] 0, ∃ O ∈ 𝓝 1, ∀ P : Cells.CellParameters G, P.err = e → P.loss = l →
    P.depth = θ → P.radius = r → P.leaves.supp ⊆ O → p P) : ∀ᶠ P in cellPlanFilter G, p P := by
  simp only [cellPlanFilter, eventually_comap, eventually_curry_iff, Prod.mk.injEq, eventually_smallSets]
  exact h.mono fun _ h => h.mono fun _ h => h.mono fun _ h => h.mono fun _ ⟨O, o, h⟩ => ⟨O, o, fun _ l P ⟨a, b, c, d, e⟩ => h P a b c d (e ▸ l)⟩

def affinoidFractionFilter (b : Back L) (R : Room L) (A : Leaf.Annulus) (Y) : Filter (AffinoidFractionData b R A Y) :=
  comap (fun t => ((t.err, t.loss, t.width), t.plan, t.shape, t.discs.inner, t.modulus, t.leaves, t.quality))
    (((𝓝[>] 0).curry <| (𝓝[>] 0).curry (𝓝[>] 0)).curry <| (cellPlanFilter G).curry <| Cells.thin.curry <| (𝓝[>] 0).curry <| (𝓝[>] 0).curry <| (𝓝 1).smallSets.curry atTop)

variable {b : Back L} {R : Room L}

theorem eventually_affinoidFractionFilter {p : AffinoidFractionData b R A Y → Prop} (h : ∀ᶠ P in cellPlanFilter G, ∃ U ∈ 𝓝 1, ∀ᶠ S in Cells.thin, ∀ᶠ Q in atTop,
    ∀ t : AffinoidFractionData b R A Y, t.plan = P → t.shape = S → t.leaves ⊆ U → t.quality = Q → p t) : ∀ᶠ t in affinoidFractionFilter b R A Y, p t := by
  rw [affinoidFractionFilter, eventually_comap, eventually_curry_iff]
  refine .of_forall fun _ => ?_
  simp only [eventually_curry_iff, Prod.mk.injEq, eventually_smallSets]
  exact h.mono fun _ ⟨U, u, h⟩ => h.mono fun _ h => .of_forall fun _ => .of_forall fun _ => ⟨U, u, fun _ l => h.mono fun _ h t ⟨_, a, b, _, _, c, d⟩ => h t a b (c ▸ l) d⟩

theorem eventually_of_eventually_cellData {p : Cells.CellParameters G → Prop} (h : ∀ᶠ P in cellPlanFilter G, p P) : ∀ᶠ t in affinoidFractionFilter b R A Y, p t.plan :=
  eventually_affinoidFractionFilter (h.mono fun _ h => ⟨_, univ_mem, .of_forall fun _ => .of_forall fun _ _ e _ _ _ => e ▸ h⟩)

theorem of_radius {p : ℝ → Prop} (h : ∀ᶠ r in 𝓝[>] 0, p r) : ∀ᶠ t in affinoidFractionFilter b R A Y, p t.plan.radius :=
  eventually_of_eventually_cellData (p := (p ·.radius)) <| eventually_cellData_of_eventually_parameters <| .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => h.mono fun _ h => ⟨_, univ_mem, fun _ _ _ _ e _ => e ▸ h⟩

theorem of_quality {p : Cells.CellParameters G → ℕ → Prop} (h : ∀ P : Cells.CellParameters G, ∀ᶠ Q in atTop, p P Q) : ∀ᶠ t in affinoidFractionFilter b R A Y, p t.plan t.quality :=
  eventually_affinoidFractionFilter (.of_forall fun P => ⟨_, univ_mem, .of_forall fun _ => (h P).mono fun _ h _ e _ _ f => e ▸ f ▸ h⟩)

theorem of_err {p : ℝ → ℝ → ℝ → Prop} (h : ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ w in 𝓝[>] 0, p ε δ w) : ∀ᶠ t in affinoidFractionFilter b R A Y, p t.err t.loss t.width :=
  Eventually.comap (p := fun x : (ℝ × ℝ × ℝ) × _ => p x.1.1 x.1.2.1 x.1.2.2) (eventually_curry_iff.2 <|
    Eventually.mono (p := fun x => p x.1 x.2.1 x.2.2) (by simpa only [eventually_curry_iff] using h) fun _ h => .of_forall fun _ => h) _

theorem of_modulus {p : ℝ → ℝ → Prop} (h : ∀ i > 0, ∀ᶠ ρ in 𝓝[>] 0, p i ρ) : ∀ᶠ t in affinoidFractionFilter b R A Y, p t.discs.inner t.modulus :=
  Eventually.comap (p := fun x : _ × _ × _ × ℝ × ℝ × _ => p x.2.2.2.1 x.2.2.2.2.1) (eventually_curry_iff.2 <| .of_forall fun _ => by
    simp only [eventually_curry_iff]
    exact .of_forall fun _ => .of_forall fun _ => eventually_nhdsWithin_of_forall fun i o => (h i o).mono fun _ h => by simp [h]) _

theorem eventually_err (p : 0 < η) : ∀ᶠ t in affinoidFractionFilter b R A Y, t.err ∈ Ioo 0 η ∧ t.loss ∈ Ioo 0 (t.err * η) ∧ t.loss < η :=
  of_err (p := fun ε δ _ => ε ∈ Ioo 0 η ∧ δ ∈ Ioo 0 (ε * η) ∧ δ < η) <| by
    filter_upwards [Ioo_mem_nhdsGT p] with ε a
    filter_upwards [Ioo_mem_nhdsGT p, Ioo_mem_nhdsGT (mul_pos a.1 p)] with δ c d using .of_forall fun _ => ⟨a, d, c.2⟩

theorem eventually_leaves {U : Set G} (u : U ∈ 𝓝 1) : ∀ᶠ t in affinoidFractionFilter b R A Y, t.plan.leaves.supp ⊆ U ∧ t.leaves ⊆ t.plan.leaves.step :=
  eventually_affinoidFractionFilter <| eventually_cellData_of_eventually_parameters <| .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ =>
    ⟨U, u, fun P _ _ _ _ l => ⟨_, P.leaves.step_mem, .of_forall fun _ => .of_forall fun _ t e _ s _ => by subst e; exact ⟨l, s⟩⟩⟩

theorem eventually_wide (p : 0 < η) : ∀ᶠ t in affinoidFractionFilter b R A Y, t.shape.wide < η ∧ t.modulus < t.discs.inner :=
  .and (eventually_affinoidFractionFilter <| .of_forall fun _ => ⟨_, univ_mem, Cells.eventually_thin <| .of_forall fun _ => .of_forall fun _ =>
    Eventually.mono (Ioo_mem_nhdsGT p) fun _ h => .of_forall fun _ _ _ e _ _ => e ▸ h.2⟩)
    (of_modulus (p := (· > ·)) fun _ p => nhdsWithin_le_nhds (gt_mem_nhds p))

theorem eventually_region {V} (h : Interior A W V) (θ : ℝ) : ∀ᶠ t in affinoidFractionFilter b R A Y, V ⊆ region A W t.quality ∧ θ + t.plan.depth ≤ t.quality :=
  of_quality fun P => h.eventually.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (θ + P.depth))

theorem eventually_narrow (p : 0 < η) : ∀ᶠ t in affinoidFractionFilter b R A Y, Ripe A (coords m) t.quality (low · (η • border m)) t.fractionData.narrow :=
  (of_err (p := fun _ _ w => w ∈ Ioc 0 η) (.of_forall fun _ => .of_forall fun _ => Ioc_mem_nhdsGT p)).mono fun t h => t.narrow.mono fun z i => by
    simpa using mul_le_mul_of_nonpos_right h.2 (low_border_le ((interior_region _).log_ne i))

theorem eventually_blob_subset (h : Interior A W Y) : ∀ᶠ t in affinoidFractionFilter b R A Y, ∀ z ∈ Y, blob z t.modulus ⊆ t.shape.ball z t.discs.inner := by
  filter_upwards [of_modulus fun _ p => Cells.base_near h.bounded.tame p, eventually_wide one_pos] with t a c z i y l
  exact ⟨le_trans l (c.2.trans t.discs.inner_lt).le, a z i y l⟩

theorem neBot_of_interior_shrink (two : 2 ≤ m) {ν : ℚ≥0} (p : (0 : ℝ) < ν) (h : Interior (shrink A ν) (coords m) Y) : (affinoidFractionFilter b R (shrink A ν) Y).NeBot := by
  obtain ⟨_, _, _, _, _⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨L.topGroup, L.locallyCompact, L.second, L.borel, L.haar⟩
  obtain ⟨μ, o, h⟩ := h
  have M := SteinbergForms.Filling.Stage.eventually_fractionData_on two b p (lt_add_of_pos_left _ o) (coord_mem · 0) ((inner_shrink ..).1 h)
  refine ⟨fun H => ?_⟩
  replace H := eventually_false_iff_eq_bot.2 H
  simp only [affinoidFractionFilter, cellPlanFilter, eventually_comap, eventually_curry_iff] at H
  obtain ⟨ε, H, a⟩ := (H.and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨δ, H, c⟩ := (H.and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨w, H, w0⟩ := (H.and self_mem_nhdsWithin).exists
  obtain ⟨e, H, e1, e2⟩ := (H.and (inter_mem (Ioo_mem_nhdsGT one_pos) (Ioc_mem_nhdsGT (div_pos a.1 (show (0 : ℝ) < 100 * (m + 1) by positivity))))).exists
  obtain ⟨l, H, l1, l2⟩ := (H.and (Ioc_mem_nhdsGT (div_pos (mul_pos c.1 a.1) (show (0 : ℝ) < 100 by simp)))).exists
  obtain ⟨θ, H, big⟩ := (H.and (eventually_ge_atTop (2 * l))).exists
  obtain ⟨r, H, r0, O, u, M⟩ := (H.and (eventually_mem_nhdsWithin.and M)).exists
  obtain ⟨O', u', H⟩ := eventually_smallSets.1 H
  obtain ⟨N, s⟩ := Cells.exists_support (inter_mem u u') e1.1
  let P : Cells.CellParameters G := ⟨θ, l, e, r, l1, big, e1, r0, N⟩
  obtain ⟨S, H, ⟨_, -, M⟩, wide⟩ := ((H _ (s.trans inter_subset_right) P rfl).and ((M δ c ε a w w0 P rfl (s.trans inter_subset_left)
    ((le_div_iff₀' (by positivity)).1 e2.2) (by dsimp [P]; linarith)).and (Cells.eventually_thin (p := (0 < ·.wide)) <|
      .of_forall fun _ => .of_forall fun _ => self_mem_nhdsWithin))).exists
  obtain ⟨i, H, ⟨ρ₁, p₁, M⟩, i0, i1⟩ := (H.and (M.and (Ioo_mem_nhdsGT wide))).exists
  obtain ⟨ρ, H, ρ0, ρ1⟩ := (H.and (Ioc_mem_nhdsGT p₁)).exists
  obtain ⟨U, u, H⟩ := H.exists_mem_of_smallSets
  obtain ⟨Q, H⟩ := H.exists
  have I := interior_region (A := shrink A ν) (W := coords m) Q
  obtain ⟨M, x, -, y, z⟩ := M ⟨S.wide, i, 0, i0, i1.le, le_rfl, i1, le_rfl⟩ rfl Y .rfl _ (.fixed rfl rfl) ρ (.inl ρ1) _
    (I.elim fun _ h => inner_mono ((inner_shrink ..).1 h.2) (by linarith [h.1])) Q 0 _ _ _ R.isSwap _ _ R.sites R.subset R.infinite R.proj R.on_cut R.pos
  refine H ⟨ε, δ, w, ρ, P, S, _, U, u, ρ0, Q, rfl, rfl, M, x, y, z.weaken fun z i => ?_⟩ rfl
  have pos (k) : z.wall k (Pi.single 0 1) ≠ 0 := let ⟨_, p, l⟩ := I.above (coord_mem k 0); (p.trans_le (l z i)).ne'
  have := low_anti (W := coords m) (I.log_ne i) (sum_mem (t := .univ) fun k _ => single_mem k 0 1) border_mem
    (Finset.sum_le_sum fun k _ => Finset.single_le_sum (f := fun i => Finsupp.single (Wall.coord k i) (1 : ℝ)) (by simp) (Finset.mem_univ 0))
  rw [Pi.one_apply, one_mul, ← Potential.powNeg_neg_log (mul_ne_zero (pos 0) (pos 1)), Leaf.negPower_rpow, Leaf.negPower_le_negPower, Potential.log_mul₂ (pos 0) (pos 1), map_smul,
    neg_mul_neg, mul_comm]
  exact mul_le_mul_of_nonneg_left (this.trans_eq (by simp [low, Wall.coord])) (le_of_lt w0)

variable (h : Interior A (coords m) Y) (k : Mild A (coords m) ψ)
include h k

theorem eventually_read (p : 0 < η) : ∀ᶠ t in affinoidFractionFilter b R A Y, ∀ {φ : L.Fun}, Ripe A (coords m) t.quality ψ φ →
    ∀ x : G × Y, Deep (ψ x.2 - η) ((t.fractionData.cell x).read φ) := by
  obtain ⟨V, v, H⟩ := exists_balls h b.isCompact k p
  filter_upwards [of_radius H, eventually_region v 0] with t H s φ r x
  replace H := H _ x.2.2 _ (b.mem_moves x.1)
  exact t.fractionData.deep_read x ((r.le.onto fun z i => s.1 (H z i.1).1).weaken fun z i => Leaf.negPower_le_negPower.2 (by linarith [(abs_le.1 (H z i.1).2).1]))

theorem eventually_tame : ∀ᶠ C in atTop, ∀ᶠ t in affinoidFractionFilter b R A Y, ∀ {φ : L.Fun}, Ripe A (coords m) t.quality ψ φ → SteinbergForms.Filling.Stage.Tame b t.plan t.discs Y (-C) φ := by
  obtain ⟨V, v, H⟩ := exists_balls h b.isCompact k one_pos
  obtain ⟨C₀, c⟩ := exists_abs_le v.bounded (k.slow v)
  obtain ⟨U, u, w⟩ := exists_within (h.imp fun _ h => ⟨h.1, inner_smul b.isCompact h.1.le h.2⟩)
  filter_upwards [eventually_ge_atTop C₀] with C big
  filter_upwards [of_radius H, eventually_region v (-C), of_radius w, eventually_region u 0] with t H s w s' φ r
  have sub : ∀ z ∈ b.moves • Y, ∀ r, t.plan.ball z r ⊆ V := forall_mem_image2.2 fun γ g z i _ y l => (H z i γ g y l.1).1
  have sec := r.isSection.mono s.1 s.2
  have le : φ.IsBoundedByPow univ V fun _ => Leaf.pw (-C) := (r.le.onto s.1).weaken fun z i => Leaf.negPower_le_negPower.2 (by linarith [(abs_le.1 (c z i)).1])
  exact ⟨fun z i => ⟨let ⟨_, a, c, d⟩ := w z i; (r.isSection.near _ (a.trans s'.1) c).mono (fun y l => d y l.1) fun _ _ => Leaf.negPower_le_negPower.2 s.2, le.onto (sub z i _), by simpa [t.rise_eq] using le.onto (Z' := univ) (sub z i _)⟩,
    sec.invariant.mono (iUnion₂_subset (sub · · _)) fun _ _ => le_rfl⟩

end SteinbergForms.Filling.Stokes.Make
