import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.ProductDifferences
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.DiagonalSchwarz.Main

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
  {A₀ : Leaf.Annulus} {b : Back L} {R : Room L} {D : Divisor (m + 1)} {μ ν w ε : ℝ} {c : Rim} {d : Leaf.Side → ℝ}

theorem mild_total (h : D ∈ poles W) (β a) : Mild A W fun z => low z D + baseWeightValuation z.base β + a := by
  simpa using (mild_low h 0).map₂ (mild_flatWeight_base β) (continuous_add.add_const a)

theorem Ripe.smul {Q ψ χ t} {φ : L.Fun} {x : Bop K} (h : Ripe A W Q ψ φ) (d : Deep t x) (p : 0 ≤ t) (l : ∀ z, χ z ≤ t + ψ z) : Ripe A W Q χ (op x • φ) :=
  ⟨h.1.smul (deep_iff_nnnorm_le_power.1 d.mono), (h.2.smul x).weaken fun z _ => by grw [deep_iff_nnnorm_le_power.1 d, ← Leaf.pw_add, Leaf.negPower_le_negPower, l]⟩

theorem len_mul_power (a : Bop K) (r t) : (a * (Bop.power K r).1).len t = a.len (t - r) :=
  le_antisymm ((Deep.power r).len_mul_right a) (by simpa using (Deep.power_inv r).len_mul_right (θ := t - r) (t := t) (a * (Bop.power K r).1))

theorem count_mul_power (a : Bop K) (r t) : (a * (Bop.power K r).1).count t = a.count (t - r) :=
  le_antisymm ((Deep.power r).count_mul_right a) (by simpa using (Deep.power_inv r).count_mul_right (θ := t - r) (t := t) (a * (Bop.power K r).1))

theorem eventually_circle (A : Leaf.Annulus) :
    ∀ᶠ X in lists L {c}, ∀ j, ∀ z ∈ X.piece j, ‖z.base - c.centre‖₊ = Leaf.pw c.depth ∧ ∀ h ∈ A.holes, ‖z.base - h.1‖₊ = c.size h.1 :=
  lists_le <| eventually_generic (p := fun _ z => ‖z.base - c.centre‖₊ = Leaf.pw c.depth ∧ ∀ h ∈ A.holes, ‖z.base - h.1‖₊ = c.size h.1) <| by
    simp only [Finset.mem_singleton, forall_eq]
    exact .and (by simpa [Rim.size] using generic_dist (gauss m) c c.centre) (A.holes.eventually_all.2 fun h _ => generic_dist ..)

theorem Rack.mix_read {V d T e} {X : L.Listing (gauss m) V} (J : Rack X d T e) {z : X.J → Bop K} {φ : L.Fun} (o : ∀ j, (z j).On Tᶜ) (p : φ.On T) :
    mix J.block z * J.read φ = ∑ j, (J.jets j).read φ * z j := by
  simp only [mix, Finset.sum_mul, fun j => ((o j).commute (J.on_read p .rfl) disjoint_compl_left).right_comm, J.block_read]

structure AffinoidFractionData.Pure (t : AffinoidFractionData b R A Y) (ψ : Pt (m + 1) → ℝ) (φ : L.Fun) : Prop extends Ripe A (coords m) t.quality ψ φ where
  «on» : φ.On R.all
  cut : L.left R.cut φ = φ

variable (A₀ D μ d) in
structure Spare (V : Finset Rim) (ψ : Pt (m + 1) → ℝ) (β : Rim →₀ ℝ) (a s : ℝ) : Prop where
  pos : 0 < μ
  nonempty : V.Nonempty
  mem : D ∈ poles (coords m)
  nef : 0 ≤ D.deg
  thick (k) : 0 < d k
  slope : ∀ y ∈ A₀.set 0, baseWeightValuation y β + a ≤ 0 ∧ (y ∉ A₀.set μ → baseWeightValuation y β + a ≤ -s)
  out : ∃ β₀ a₀, (∀ z, ψ z = low z D + baseWeightValuation z.base β₀ + a₀) ∧ Suits A₀ V μ A₀ V (β₀ + β) ∧ ∀ k ∈ sides V, Sum.elim D.deg ⇑(β₀ + β) k < d k

theorem exists_slack {V} {x : Leaf.Side → ℝ} (y : Leaf.Side → ℝ) (h : ∀ k ∈ sides V, x k < d k) : ∃ κ ∈ Ioo 0 1, ∀ k ∈ sides V, x k + κ * y k + κ < (1 - κ) * d k :=
  (Eventually.and (Ioo_mem_nhdsGT one_pos) <| nhdsWithin_le_nhds <| (sides V).eventually_all.2 fun k i =>
    ContinuousAt.eventually_lt (x₀ := (0 : ℝ)) (f := fun κ => x k + κ * y k + κ) (g := fun κ => (1 - κ) * d k) (by fun_prop) (by fun_prop) (by simpa using h k i)).exists

variable {V : Finset Rim} {ψ : Pt (m + 1) → ℝ} {β : Rim →₀ ℝ} {a s e η θ : ℝ}

theorem Spare.mild (h : Spare A₀ D μ d V ψ β a s) : Mild A (coords m) ψ := let ⟨_, _, e, _⟩ := h.out; funext e ▸ mild_total h.mem _ _

theorem Spare.zone (h : Spare A₀ D μ d V ψ β a s) : ∀ᶠ X in lists L V, ∀ j, ∀ z ∈ X.piece j, z ∈ A₀.zone μ (coords m) 1 ∧ ∀ D ∈ poles (coords m), low z D = 0 :=
  let ⟨_, _, _, k, _⟩ := h.out; eventually_zone (k.holds · · |>.1) h.pos.le

variable (two : 2 ≤ m) (spare : Spare A₀ D μ d V ψ β a s) (pν : 0 < ν) (inside : A₀.set 0 ⊆ A.set ν) (hY : Interior A (coords m) Y) (he : e ∈ Ioo 0 1)
  (le : 4 * (m + 1) * e ≤ ε)
include two spare pν inside hY he le

set_option maxHeartbeats 400000 in
theorem eventually_exchange (pη : 0 < η) (lη : 9 * η ≤ e * s) : ∀ᶠ t in affinoidFractionFilter b R A Y, ∃ core, t.Cores ε core ∧ ∀ᶠ X in lists L V, ∀ mem,
    (∀ j, X.leaves j ⊆ b.home) → (∀ j, ∀ z ∈ X.piece j, 0 ≤ ψ z + baseWeightValuation z.base β + a) → ∀ (J : Rack X d R.all R.cut) {S F u y}, t.Pure ψ S → t.Pure ψ F →
      Deep 0 u → Deep 0 y → (J.reading mem t.fractionData.narrow).times (fun x => R.swap • (t.fractionData.cell x).read S) * u =
        (J.reading mem F).times (fun x => R.swap • (t.fractionData.cell x).read t.fractionData.narrow) * y →
      Deep η ((J.reading mem S).times (fun x => R.swap • (core x * (t.fractionData.cell x).read t.fractionData.narrow)) * R.swap • u -
        (J.reading mem t.fractionData.narrow).times (fun x => R.swap • (core x * (t.fractionData.cell x).read F)) * R.swap • y) := by
  obtain ⟨pμ, ne, hD, nef, pd, slope, β₀, a₀, eψ, suits, thick⟩ := id spare
  obtain ⟨κ, ⟨κ0, κ1⟩, hκ⟩ := exists_slack (Sum.elim (border m).deg 0) thick
  have ps : 0 < s := pos_of_mul_pos_right (by linarith) he.1.le
  obtain ⟨β', suits, same, eq⟩ := suits_const suits pμ (a₀ + a - η)
  have hF := widen_mem hD κ
  obtain ⟨B, -, hB, d₀, p₀, H⟩ := Cells.diagonal two L (gauss m) A₀ ne (clear_of hY) {1} (hasPoles hF)
    (fun k => by have : 0 ≤ D.deg k := nef k; simp; positivity) pμ κ0 (l := 1 - κ) ⟨by linarith, by linarith⟩ ps pη
  let Ψ (z : Pt (m + 1)) := ψ z + low z (κ • border m) + (baseWeightValuation z.base β + a) - η
  have mn : Mild A (coords m) (low · (κ • border m)) := by simpa only [sub_zero] using mild_low (Submodule.smul_mem _ κ border_mem) 0
  have mp := spare.mild (A := A)
  have mΨ : Mild A (coords m) Ψ := (mp.map₂ mn continuous_add).map₂ (mild_flatWeight_base β) (f := fun p => p.1 + (p.2 + a) - η) (by fun_prop)
  have mχ := (mp.map₂ mn (f := fun p => -min p.1 p.2) (by fun_prop)).map₂ mΨ continuous_max
  dsimp only at mχ
  have bd (z : Pt (m + 1)) (i : z.base ∈ A₀.set 0) : low z (D + κ • border m) + baseWeightValuation z.base β' = Ψ z := by simp [eq _ i, Ψ, eψ]; ring
  obtain ⟨Y₂, h₂, balls⟩ := exists_balls hY (isCompact_singleton (x := 1)) mΨ pη
  obtain ⟨r, disc, pr⟩ := ((eventually_disc A₀ 0).and self_mem_nhdsWithin).exists
  have plan : ∀ᶠ P in cellPlanFilter G, P.err < e ∧ P.loss < η ∧ s ∈ Icc (2 * P.loss) P.depth ∧ P.radius ≤ d₀ := eventually_cellData_of_eventually_parameters <| by
    filter_upwards [Ioo_mem_nhdsGT he.1] with _ a
    filter_upwards [Ioo_mem_nhdsGT (half_pos ps), Ioo_mem_nhdsGT pη] with _ c d
    filter_upwards [eventually_ge_atTop s] with _ x
    filter_upwards [Ioc_mem_nhdsGT p₀] with _ y
    exact ⟨_, univ_mem, by rintro _ rfl rfl rfl rfl -; exact ⟨a.2, d.2, ⟨by linarith [c.2], x⟩, y.2⟩⟩
  refine (eventually_of_eventually_cellData plan).mp <| (of_radius balls).mp <| (eventually_wide pr).mp <| (eventually_blob_subset hY).mp <| (eventually_narrow κ0).mp <|
    (eventually_twin hB pν hF pη mχ (ψ' := (cond · ψ fun z => low z (κ • border m))) (Bool.rec mn mp)).mp <|
    eventually_affinoidFractionFilter <| plan.mono fun P h => ?_
  obtain ⟨U, hU, H⟩ := H P h.2.2.2 h.2.2.1
  refine ⟨U, hU, H.mono fun S H => .of_forall ?_⟩
  rintro _ t rfl rfl leaves - twin narrow blobs wide balls ⟨err, loss, hs, -⟩
  have rad := t.discs.radius_mem (P := t.plan) ⟨ps.le, hs.2⟩
  have r0 := t.discs.inner_pos.trans_le rad.1
  have rep (x : G × Y) : (b.rep (x.1, x.2.1)).2 ∈ b.moves • Y := b.rep_mem x.2.2
  have all (x : G × Y) := (t.fractionData.cell x).exists_reads (e := e) t.fractionData.fits (rep x) t.outer_eq ⟨err.le, he.2⟩
  choose core dc rc reads using all
  replace reads (x) := reads x _ hs
  refine ⟨core, t.cores (fun x => (reads x).on) dc fun x => (rc x).trans (mul_le_mul_of_nonneg_right (by
    push_cast; linarith only [le, mul_le_mul_of_nonneg_left err.le (Nat.cast_add_one_pos (α := ℝ) m).le]) t.fractionData.rank_pos.le), ?_⟩
  obtain ⟨ρ, pρ, H⟩ := H _ _ β' d suits pd (fun k i => by
    rw [same _ k i]; refine le_trans (le_of_eq ?_) (hκ k i).le
    cases k <;> simp) t.discs _ ⟨r0, t.outer_eq ▸ rad.2⟩
  filter_upwards [lists_le H, eventually_fine hU pρ, eventually_fine t.leaves_mem t.modulus_pos, spare.zone]
    with X H fine fine' zone mem home flat J S F u y hS hχ du dy rel
  have base (j z i) := set_anti A₀ pμ.le (zone j z i).1.1
  have term {ψ₁ ψ₂ φ φ'} (m₁ : Mild A (coords m) ψ₁) (h : t.Pure ψ₁ φ) (k : t.Pure ψ₂ φ')
      (e : ∀ z, min (ψ z) (low z (κ • border m)) ≤ ψ₁ z ∧ ψ₁ z + ψ₂ z = ψ z + low z (κ • border m)) :
      Term A (coords m) A₀ B R.all t.quality R.cut μ s η (fun z => max (-min (ψ z) (low z (κ • border m))) (Ψ z)) Ψ ψ₁ ψ₂ φ φ' :=
    ⟨m₁, h.on, k.on, h.cut, h.isSection.mono (fun _ i => i.2.1) le_rfl, h.le.onto fun _ i => i.2.1, k.1, fun z i => ⟨neg_le.1 (le_sup_of_le_left (neg_le_neg (e z).1)),
      le_sup_right, by dsimp only [Ψ]; linarith only [(e z).2, (slope _ i.2).1], fun n => by dsimp only [Ψ]; linarith only [(e z).2, (slope _ i.2).2 n]⟩⟩
  replace narrow : t.Pure _ _ := ⟨narrow, t.fractionData.on_narrow, t.fractionData.cut_narrow⟩
  obtain ⟨Φ, cut, sum⟩ := twin (μ := μ) (s := s) (Ψ := Ψ) (c := R.cut) (ψ := (cond · (fun z => low z (κ • border m)) ψ)) (φ := (cond · t.fractionData.narrow F))
    (φ' := (cond · S t.fractionData.narrow)) inside (R.sites.trans R.subset)
    (Bool.forall_bool.2 ⟨term mp hχ narrow fun _ => ⟨inf_le_left, rfl⟩, term mn narrow hS fun _ => ⟨inf_le_right, add_comm ..⟩⟩) bd du dy
  have E (j) := b.rep_eq (x := ((X.point j).1, (X.point j).2)) (home j (X.point_mem j).1)
  have self (x : G × Pt (m + 1)) : Cells.Matches L t.shape {1} x x := ⟨1, by simp [t.fractionData.fits.wide_pos.le]⟩
  have off {φ : L.Fun} (o : φ.On R.all) (x) := R.isSwap.off_copy (t.fractionData.fractionConstruction.off (t.fractionData.on_read o .rfl x))
  have off' {φ : L.Fun} (o : φ.On R.all) (x) := R.isSwap.off_copy (t.fractionData.fractionConstruction.off (((reads x).on.mono t.fractionData.subset.2).mul (t.fractionData.on_read o .rfl x)))
  replace H := H (fun j => ⟨(fine j).1.trans inter_subset_right, fun z i => ⟨⟨mem j i, base j z i⟩, (fine j).2 i⟩⟩) Φ J.wide R.isSwap ⟨cut, fun j =>
    ⟨b.rep ((X.point j).1, (X.point j).2), by rw [E]; exact self _, t.window (b.mem_baseRegion _), by simp [E, r0.le], _, t.fractionData.subset.2, _, _, _, _,
      reads ((J.reading mem 0).pt j), (sum fun φ ψ u => R.swap • (t.fractionData.cell _).read ψ * ((J.jets j).read φ * u)).trans <| by
        simpa only [Bool.cond_true, Bool.cond_false, mul_neg, add_neg_eq_zero] using (J.block_mix (fun _ => off hS.on _) j _ _).symm.trans
          (congr(J.block j * $rel).trans (J.block_mix (fun _ => off t.fractionData.on_narrow _) j _ _))⟩⟩
  simp only [SteinbergForms.Filling.Stage.BlockJetReading.times]
  rw [J.mix_read (fun _ => off' t.fractionData.on_narrow _) hS.on, J.mix_read (fun _ => off' hχ.on _) t.fractionData.on_narrow, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine .sum fun j _ => ?_
  have i := (X.point_mem j).2
  have := (H (b.rep ((X.point j).1, (X.point j).2)) _ (by rw [E]; exact mem j i) (t.window (b.mem_baseRegion _)) (self _) _ ⟨r0, rad.2⟩ (-(2 * η)) (by
    rw [E]; intro z k
    have x := disc _ (base j _ i) _ (k.2.trans (rad.2.trans wide.1.le))
    obtain ⟨v, l⟩ := balls _ (mem j i) 1 rfl z (by simpa using k.1)
    refine ⟨x, by simpa [norm_sub_rev] using k.2, ?_⟩
    have p : -η ≤ Ψ (X.point j).2 := by simp only [Ψ, map_smul, (zone j _ i).2 _ border_mem, smul_zero]; linarith only [flat j _ i]
    rw [bound_eq_pw h₂ v hF, bd z x, Leaf.negPower_le_negPower]; linarith [(abs_le.1 l).1])).right _ t.fractionData.subset.2 (reads ((J.reading mem 0).pt j))
    (by rw [E]; exact fun y l => disc _ (base j _ i) y (l.trans wide.1.le))
  rw [sum fun φ ψ u => op (R.swap • (core _ * (t.fractionData.cell _).read φ * u)) • ψ] at this
  refine (J.deep j (this.of_le (t := η) (by rw [E]; exact (fine j).1.trans inter_subset_right) (by
    rw [E]; exact fun z k => (blobs _ (mem j i) ((fine' j).2 k)).imp_right (·.trans rad.1)))).of_eq ?_
  simp only [Bool.cond_true, Bool.cond_false, map_add, map_smul, op_smul_eq_mul, smul_mul', smul_neg, mul_neg, mul_assoc, sub_eq_add_neg]

theorem eventually_lower (lε : ε ≤ 1 / 4) (pθ : 0 < θ) (lθ : 18 * θ ≤ e * s) : ∀ᶠ t in affinoidFractionFilter b R A Y, ∀ᶠ X in lists L V, ∀ mem, (∀ j, X.leaves j ⊆ b.home) →
    (∀ j, ∀ z ∈ X.piece j, 0 ≤ ψ z + baseWeightValuation z.base β + a) → ∀ (J : Rack X d R.all R.cut) {S F} {y : Bop K}, t.Pure ψ S → t.Pure ψ F →
      (∑ j, J.block j).rank - (J.read F).count (ε * θ) ≤ ε * (∑ j, J.block j).rank → y.On R.farᶜ → Deep 0 y →
      R.cut.rank * t.fractionData.rank * ((J.read S * y).len θ - 14 * ε * θ * (∑ j, J.block j).rank) ≤
        (J.reading mem S).total θ fun x => (t.fractionData.cell x).read S * y := by
  have pε : 0 < ε := le.trans_lt' (mul_pos (by positivity) he.1)
  have pη := mul_pos pε pθ
  filter_upwards [eventually_exchange two spare pν inside hY he le (mul_pos two_pos pθ) (by linarith), eventually_region hY 0, eventually_err pε, eventually_err pη,
    eventually_read hY ((mild_const (ε * θ)).map₂ spare.mild continuous_add) pη] with t ⟨core, cores, H⟩ reg err loss read
  filter_upwards [H, spare.zone] with X H zone mem home flat J S F y hS hF fills oy dy
  have pos (j z) (i : z ∈ X.piece j) : 0 ≤ ψ z := by linarith [flat j z i, (spare.slope _ (set_anti A₀ spare.pos.le (zone j z i).1.1)).1]
  let s := (Bop.power K (ε * θ)).1
  have pure {φ} (h : t.Pure ψ φ) : t.Pure ψ (op s • φ) :=
    ⟨h.smul (.power _) pη.le fun _ => by linarith, h.on.smul (Bop.on_power ..), by rw [map_smul, h.cut]⟩
  replace read {φ} (h : t.Pure ψ φ) (x) : Deep 0 ((t.fractionData.cell ((J.reading mem 0).pt x)).read (op s • φ)) :=
    (read (h.smul (.power _) pη.le fun _ => le_rfl) _).mono <| by simpa using pos x _ (X.point_mem x).2
  have valid {φ ψ} (h : Ripe A (coords m) t.quality ψ φ) (o : φ.On R.all) (z : ∀ j, ∀ z ∈ X.piece j, 0 ≤ ψ z) :
      (J.reading mem φ).Valid R.all R.far (∑ j, J.block j).rank :=
    ⟨J.blocks, le_rfl, t.fractionData.fractionConstruction.off (J.on_read o .rfl), J.deep_read h.le fun j x i => ⟨reg.1 (mem j i), z j x i⟩, J.sum_read _⟩
  have v₁ := valid t.narrow t.fractionData.on_narrow fun j z i => by simp [(zone j z i).2 _ border_mem]
  have v₂ := valid (pure hS).1 (pure hS).on pos
  have pu := t.fractionData.fractionConstruction.unit.rank_nonneg
  let κ : SteinbergForms.Filling.Stage.FractionConstructionData _ _ _ _ _ _ (ε * (2 * θ)) ε := { t.fractionData.fractionConstruction with
    plain := { t.fractionData.fractionConstruction.plain with
      nonneg := by positivity
      deep_inv := fun x => (t.fractionData.fractionConstruction.plain.deep_inv x).mono (by linarith [loss.2.2])
      left := fun x => (t.fractionData.fractionConstruction.plain.left x).trans (by grw [err.1.2])
      right := fun x => (t.fractionData.fractionConstruction.plain.right x).trans (by grw [err.1.2]) } }
  have dn (x) : Deep 0 ((t.fractionData.cell x).read t.fractionData.narrow) := by simpa [Deep] using t.fractionData.fractionConstruction.plain.deep_frame x
  have on {φ : L.Fun} (o : φ.On R.all) (x) := κ.off (t.fractionData.on_read o .rfl x)
  have big : θ + 2 * (ε * (2 * θ)) ≤ 2 * θ := by nlinarith
  have a := κ.plain.le_len_times κ.rank_le (κ.disjoint.mono_right κ.subset) (κ.valid v₂) pθ.le big pε.le le_rfl (oy.mono (compl_subset_compl.2 κ.subset)) dy
  have e := κ.len_le (q := fun x => (t.fractionData.cell x).read (op s • S)) (q' := fun x => core x * (t.fractionData.cell x).read t.fractionData.narrow) v₁ v₂
    ⟨fun _ => on (pure hS).on _, read hS, fun _ => t.fractionData.jets_read (pure hS).cut _⟩ pθ.le big pε.le le_rfl
    ⟨J.read (op s • F), _, ⟨κ.off (J.on_read (pure hF).on .rfl), J.sum_read _, by
      rw [map_smul, op_smul_eq_mul, count_mul_power]; convert fills using 3; ring⟩,
      (J.blocks.deep fun j => ((cores.deep _).mul (read hF j) le_rfl).perm R.swap).mul v₁.int,
      fun u y a b e => (H mem home flat J (pure hS) (pure hF) a b e).mono⟩ (fun _ => (cores.deep _).mul (dn _)) (dy.perm R.swap)
  have f := J.blocks.len_le (fun j => κ.off_copy ((on (pure hS).on ((J.reading mem 0).pt j)).mul oy)) v₁.int θ
  have g := SteinbergForms.Filling.Stage.len_le_of_rank (θ := θ) (s := 0) (η := (∑ j, J.block j).rank * (ε * (R.cut.rank * t.fractionData.rank)))
    (a := (J.reading mem (op s • S)).times (fun x => R.swap • (t.fractionData.cell x).read t.fractionData.narrow) * y)
    (b := (J.reading mem (op s • S)).times (fun x => R.swap • (core x * (t.fractionData.cell x).read t.fractionData.narrow)) * y) (by
      grw [← sub_mul, ← sub_mul, Bop.rank_mul_le_left, Bop.rank_mul_le_left, SteinbergForms.Filling.Stage.mix_sub]; simp only [← smul_sub]
      refine J.blocks.rank_le (fun j => κ.off_copy ((on t.fractionData.on_narrow _).sub ((κ.off (cores.on _)).mul (on t.fractionData.on_narrow _)))) fun j => ?_
      grw [Bop.rank_perm, ← t.fractionData.jets_read t.fractionData.cut_narrow, ← mul_assoc, ← sub_mul, Bop.rank_mul_le_left, cores.rank])
    (((J.blocks.deep fun _ => (dn _).perm _).mul v₂.int le_rfl).mul dy) (((J.blocks.deep fun _ => ((cores.deep _).mul (dn _) le_rfl).perm _).mul v₂.int le_rfl).mul dy)
  rw [κ.copy_copy, SteinbergForms.Filling.Stage.BlockJetReading.times.eq_1 (J.reading mem t.fractionData.narrow),
    ((J.on_read t.fractionData.on_narrow .rfl).commute (κ.off_copy oy) disjoint_compl_right).right_comm, SteinbergForms.Filling.Stage.mix_mul _ _ (R.swap • y)] at e
  simp only [← smul_mul', Bop.len_perm] at e f; rw [κ.rank_unit] at a
  have shift (x : Bop K) : (x * s * y).len θ = (x * y).len (θ - ε * θ) := by rw [(commute_power _ y).right_comm, len_mul_power]
  have h := ((J.read S * y).len_sub_len_mem (sub_le_self θ pη.le)).2
  rw [sub_sub_cancel] at h
  grw [Bop.count_le_rank, Bop.rank_mul_le_left, (J.sum_read S ▸ Bop.rank_mul_le_left _ _ : (J.read S).rank ≤ (∑ j, J.block j).rank)] at h
  have k := Finset.sum_le_sum (s := .univ) fun j _ => mul_le_mul_of_nonneg_left
    (((t.fractionData.cell ((J.reading mem 0).pt j)).read S * y).len_depth_mono (sub_le_self θ pη.le)) (J.block j).rank_nonneg
  simp only [map_smul, op_smul_eq_mul, shift] at a e f g
  replace h := mul_le_mul_of_nonneg_left h (mul_pos R.pos t.fractionData.rank_pos).le
  rw [SteinbergForms.Filling.Stage.BlockJetReading.total, SteinbergForms.Filling.Stage.total]; linarith

end SteinbergForms.Filling.Stokes.Make
