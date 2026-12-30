import Gln.GaussianModel.SteinbergForms.FilledFibre.Restriction.DiscAction

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open Limit (Outline)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G I O : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G}
  {A : Leaf.Annulus} {W : Walls m} {D F : Divisor (m + 1)} {P : Outline} {q n : ℕ} {T : Set Site} {e : Bop K} {S : L.Fun}
open Make Stage
open Cells (apart above)

theorem term_of {A₁ Ω Q V ψ} {φ : L.Fun} {χ : Pt (m + 1) → ℝ} {w τ c ρ : ℝ} (hD : D ∈ poles W) (pw : 0 < w) (lρ : τ ≤ ρ * w) (lc : c ≤ 1)
    (rise : ∀ z : Pt (m + 1), ∀ μ ≤ 1, z.base ∈ A₁.set μ ↔ P.rise q z ≤ ρ + 1 - μ) (sub : above A₁ Ω ⊆ V) (s : Make.Source T e V (Q : ℕ) (fun z => low z D - P.rise q z - c) S)
    (o : φ.On T) (r : Ripe A (coords m) Q ψ φ) (sum : ∀ z, z.base ∈ A₁.set 0 → low z F - 1 ≤ low z D - c + ψ z) (crude : ∀ z, ρ + 2 - low z D ≤ χ z ∧ low z F ≤ χ z) :
    Term A W A₁ Ω T Q e 1 τ 1 χ (fun z => low z F - (1 + w) * P.rise q z - 2) (fun z => low z D - P.rise q z - c) ψ S φ :=
  have l : Ω ∩ above A₁ (region A W Q) ⊆ V := fun _ i => sub ⟨i.1, i.2.2⟩
  ⟨mild_rise hD c, s.on, o, s.cut, s.isSection.mono l le_rfl, s.le.onto l, r, fun z i => by
    have x := (rise z 0 zero_le_one).1 i.2; have y := P.rise_nonneg q z; have := mul_nonneg pw.le y; have := sum z i.2; obtain ⟨_, _⟩ := crude z
    exact ⟨by linarith, by linarith, by linarith, fun i => by linarith [mul_lt_mul_of_pos_right (not_le.1 (mt (rise z 1 le_rfl).2 i)) pw]⟩⟩

theorem eventually_suits {A₀ : Leaf.Annulus} {V₀} (h : P.area.centre ∈ A₀.set 0) (ρ : ℕ) {w : ℝ} (p : 0 < w) : ∀ᶠ q in atTop, ∃ A₁ : Leaf.Annulus,
    Suits A₀ V₀ 1 A₁ {P.frameCircle q} (.single (P.frameCircle q) (1 + w)) ∧ P.disc q ⊆ A₁.set 0 ∧ A₁.set 0 ⊆ P.area.set 1 ∧
      ∀ z : Pt (m + 1), ∀ μ ≤ 1, z.base ∈ A₁.set μ ↔ P.rise q z ≤ ρ + 1 - μ := by
  obtain ⟨q₀, inside⟩ := (P.tendsto_pw_rim_depth.eventually (eventually_disc A₀ 0)).exists
  filter_upwards [exists_disc P (ρ + 1), eventually_ge_atTop (q₀ + (ρ + 1))] with q ⟨A₁, holes, cen, depth, eq⟩ lq
  have anti {i j} (l : i ≤ j) : P.disc j ⊆ P.disc i := set_anti _ (by gcongr)
  have k {μ : ℝ} (l : μ ≤ 1) : A₁.depth + μ ≤ ((P.frameCircle q).depth : ℝ) := by rw [depth]; push_cast; linarith [ρ.cast_nonneg (α := ℝ)]
  refine ⟨A₁, ⟨.inr ⟨fun y i => inside _ h _ (P.mem_disc.1 (anti (by omega) (eq ▸ i))), holes, rfl⟩, by simp, ?_, fun _ i => .inl (Finsupp.support_single_subset i)⟩,
    eq ▸ anti (by omega), eq ▸ set_anti _ (le_add_of_le_of_nonneg one_le_two (by positivity)), fun z μ l => ?_⟩
  · simp only [Finset.mem_singleton, forall_eq, Finsupp.single_eq_same]
    exact ⟨⟨max_le (by simp [cen, Outline.frameCircle]) (Leaf.negPower_anti (k le_rfl)), by simp [holes]⟩, by positivity⟩
  refine Iff.trans (b := A₁.depth + μ ≤ (P.frameCircle q).depth - P.rise q z) ?_ (by rw [depth]; push_cast; constructor <;> intro <;> linarith)
  rw [← Leaf.negPower_le_negPower, ← P.size_eq, Leaf.Rim.size, max_le_iff, and_iff_left (Leaf.negPower_anti (k l))]; simp [Leaf.Annulus.set, holes, cen, Outline.frameCircle]

theorem eventually_coarse {η τ d : ℝ} (a : 0 < η) (b : 0 < τ) (c : 0 < d) : ∀ᶠ P in cellPlanFilter G, P.err < η ∧ P.loss < 1 ∧ τ ∈ Icc (2 * P.loss) P.depth ∧ P.radius ≤ d :=
  eventually_cellData_of_eventually_parameters <| by
    filter_upwards [Ioo_mem_nhdsGT a] with _ a
    filter_upwards [Ioo_mem_nhdsGT (half_pos b), Ioo_mem_nhdsGT one_pos] with _ b d
    filter_upwards [eventually_ge_atTop τ] with _ x
    filter_upwards [Ioc_mem_nhdsGT c] with _ y
    exact ⟨_, univ_mem, by rintro _ rfl rfl rfl rfl -; exact ⟨a.2, d.2, ⟨by linarith [b.2], x⟩, y.2⟩⟩

set_option maxHeartbeats 600000 in
theorem eventually_spreads (two : 2 ≤ m) (b : Back L) (A₀ : Leaf.Annulus) [Fence W] (hD : D ∈ poles W) {B w ε : ℝ} (nef : 0 ≤ (D + B • border m + w • border m).deg)
    (pw : w ∈ Ioo 0 1) (pε : 0 < ε) {d : Leaf.Side → ℝ} (pd : ∀ k, 0 < d k) (thick : ∀ k, Sum.elim (D + B • border m + w • border m).deg (fun _ => 1 + w) k + w ≤ (1 - w) * d k)
    {Y₀ Y₁} (h₁ : Interior A W Y₁) (near : ∀ᶠ r in 𝓝[>] 0, Cells.Within r Y₀ Y₁) (θ : ℝ) : ∃ Ω ⊇ Y₁, Cells.Clear W Ω ∧ ∀ {R A' Y} {ν : ℝ}, 0 < ν → A₀.set 0 ⊆ A'.set ν →
      Interior A' (coords m) Y → ∀ᶠ t in affinoidFractionFilter b R A' Y, ∃ core, t.Cores ε core ∧ ∀ P : Outline, P.area.centre ∈ A₀.set 0 → ∀ᶠ q in atTop, ∀ᶠ X in lists L {P.frameCircle q}, ∀ mem,
        (∀ j, X.leaves j ⊆ b.home ∧ ∀ z ∈ X.piece j, z ∈ Y₁ ∧ z.base ∈ P.disc q) → ∀ {T e S χ} (J : Rack X d T e), T ⊆ R.all →
          Make.Source T e {z ∈ above A₀ Ω | z.base ∈ P.area.set 1} t.quality (fun z => low z D - P.rise q z - 0) S →
          Make.Source T e {z ∈ above A₀ Ω | z.base ∈ P.area.set 1} t.quality (fun z => low z (D + B • border m) - P.rise q z - 1) χ →
            Spreads t core J mem (low · (B • border m) - -1) S χ (fun x => {g ∈ x.1 • t.leaves | x.1 ∈ b.home ∧ x.2.1 ∈ Y₀})
              (fun x => {z | apart x.2 z ≤ t.modulus ∧ z.base ∈ P.disc q}) θ := by
  have hF := widen_mem hD B; have hΔ := widen_mem hF w
  obtain ⟨η, η₁, pη, lη⟩ := (Eventually.and (nhdsWithin_le_nhds (((continuous_const_mul (4 * (m + 1) : ℝ)).tendsto' 0 0 (mul_zero _)).eventually_le_const pε))
    (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨Y₂, h₂, balls⟩ := exists_within h₁
  obtain ⟨H, bound⟩ := (Outline.eventually_le ((mild_low hΔ 0).slow h₂)).exists
  obtain ⟨τ, pτ, lτ : _ ≤ η * τ⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_mul_atTop pη).eventually_ge_atTop (θ + H + 8))).exists
  obtain ⟨⟨ρ, lρ⟩, r₃, near, p₃⟩ := And.intro (exists_nat_ge (τ / w)) (near.and self_mem_nhdsWithin).exists
  rw [div_le_iff₀ pw.1] at lρ
  obtain ⟨Ω, big, hΩ, d₀, p₀, diag⟩ := Cells.diagonal two L (gauss m) A₀ (Finset.singleton_nonempty ⟨0, 1, one_pos⟩) (clear_of h₁) {1} (hasPoles hΔ) nef one_pos pw.1
    (l := 1 - w) ⟨sub_pos.2 pw.2, sub_lt_self _ pw.1⟩ pτ one_pos
  refine ⟨Ω, big, hΩ, fun {R A' Y ν} pν inside hY => ?_⟩
  have mild {W : Walls m} {D} (h : D ∈ poles W) : Mild A' W (low · D) := by simpa only [sub_zero] using mild_low h 0
  have plan := eventually_coarse (G := G) pη pτ p₀
  refine (eventually_of_eventually_cellData plan).mp <| (eventually_wide p₃).mp <| (of_radius balls).mp <| (eventually_blob_subset hY).mp <| (eventually_narrow pw.1).mp <|
    (eventually_twin hΩ pν hΔ one_pos (((mild hD).map₂ (mild hF) (f := fun p => max (ρ + 2 - p.1) (ρ + 2 - p.2)) (by fun_prop)).map₂ (mild hΔ) continuous_max)
      (ψ' := (cond · (fun z => low z (B • border m) - -1) fun z => low z (w • border m))) (Bool.rec (mild (border_smul_mem w)) (mild_low (border_smul_mem B) _))).mp <|
    eventually_affinoidFractionFilter <| plan.mono fun P h => ?_
  obtain ⟨U, hU, H⟩ := diag P h.2.2.2 h.2.2.1
  refine ⟨U, hU, H.mono fun S diag' => .of_forall ?_⟩; clear diag H plan h
  rintro _ t rfl rfl leaves - twin narrow blobs balls wide ⟨err, loss, hs, -⟩
  have rad := t.discs.radius_mem (P := t.plan) ⟨pτ.le, hs.2⟩
  have r0 := t.discs.inner_pos.trans_le rad.1
  choose core dc rc reads using fun x : G × Y => (t.fractionData.cell x).exists_reads (e := η) t.fractionData.fits (b.rep_mem (x := (x.1, x.2.1)) (Y := Y) x.2.2) t.outer_eq ⟨err.le, lη⟩
  replace reads (x) := reads x _ hs
  refine ⟨core, t.cores (reads · |>.on) dc fun x => (rc x).trans (mul_le_mul_of_nonneg_right (le_trans (by grw [err]; push_cast; linarith only []) η₁) t.fractionData.rank_pos.le),
    fun P centre => ?_⟩
  filter_upwards [eventually_suits (m := m) (V₀ := {⟨0, 1, one_pos⟩}) centre ρ pw.1, P.tendsto_pw_rim_depth.eventually (Ioc_mem_nhdsGT t.discs.inner_pos)] with q ⟨A₁, suits, in₁, in₂, rise⟩ tiny
  obtain ⟨β, suits, mass, eβ⟩ := suits_const suits one_pos (-((1 + w) * (P.frameCircle q).depth) - 2)
  have bd (z : Pt (m + 1)) (i : z.base ∈ A₁.set 0) : low z (D + B • border m + w • border m) + baseWeightValuation z.base β =
      low z (D + B • border m + w • border m) - (1 + w) * P.rise q z - 2 := by rw [eβ _ i, depthSum_single_circle]; ring
  obtain ⟨r, pr, diag⟩ := diag' _ _ β _ suits pd (fun k i => by
    rw [mass _ k i]
    obtain k | c := k; · exact thick (.inl k)
    obtain rfl : c = P.frameCircle q := by simpa [Leaf.sides] using i
    simpa using thick (.inr (P.frameCircle q))) t.discs _ ⟨r0, t.outer_eq ▸ rad.2⟩
  filter_upwards [lists_le diag, eventually_fine hU pr] with X H' fine mem hX T e S χ J sT hS hχ T' Z g φ u y large swap ripe on du dy rel x
  clear diag diag'
  by_cases hx : x.1 ∈ b.home ∧ x.2.1 ∈ Y₀; swap; · simp only [hx, and_false, ofPred_false]; exact .empty_left
  obtain none | ⟨z₀, close, disc⟩ := eq_empty_or_nonempty {z | apart x.2.1 z ≤ t.modulus ∧ z.base ∈ P.disc q}; · simp only [none]; exact .empty
  replace close := blobs _ x.2.2 close
  have up {V θ ψ} {S : L.Fun} (h : Make.Source T e V θ ψ S) : Make.Source T' e V θ ψ S := { h with «on» := h.on.mono ((sT.trans large).trans le_sup_left) }
  have sub : above A₁ Ω ⊆ {z ∈ above A₀ Ω | z.base ∈ P.area.set 1} := fun z i => ⟨⟨i.1, suits.subset i.2⟩, in₂ i.2⟩
  have T₁ := term_of (F := D + B • border m + w • border m) (χ := fun z => max (max (ρ + 2 - low z D) (ρ + 2 - low z (D + B • border m))) (low z (D + B • border m + w • border m)))
    hF pw.1 lρ le_rfl rise sub (up hχ) (t.fractionData.on_narrow.mono (large.trans le_sup_left)) narrow (fun z _ => by rw [_root_.map_add]; linarith only [])
    fun _ => ⟨le_sup_of_le_left le_sup_right, le_sup_right⟩
  have T₂ := term_of (F := D + B • border m + w • border m) (χ := fun z => max (max (ρ + 2 - low z D) (ρ + 2 - low z (D + B • border m))) (low z (D + B • border m + w • border m)))
    hD pw.1 lρ zero_le_one rise sub (up hS) on ripe (fun z i => by
      have := mul_nonpos_of_nonneg_of_nonpos pw.1.le (low_border_le (log_ne_of_mem i le_rfl))
      simp only [_root_.map_add, _root_.map_smul, smul_eq_mul]; linarith only [this]) fun _ => ⟨le_sup_of_le_left le_sup_left, le_sup_right⟩
  obtain ⟨Φ, cut, sum⟩ := twin (φ := (cond · S χ)) (φ' := (cond · φ t.fractionData.narrow))
    (ψ := (cond · (fun z => low z D - P.rise q z - 0) fun z => low z (D + B • border m) - P.rise q z - 1)) (suits.subset.trans inside) (R.sites.trans (R.subset.trans large))
    (Bool.rec T₁ T₂) bd du dy
  have E := b.rep_eq (x := (x.1, x.2.1)) hx.1
  replace H' := H' (fun j => ⟨(fine j).1.trans inter_subset_right, fun z i => ⟨((hX j).2 z i).imp_right (in₁ ·), (fine j).2 i⟩⟩) Φ (J.mono (sT.trans large)).wide swap
    ⟨cut, fun j => have E := b.rep_eq (x := ((X.point j).1, (X.point j).2)) ((hX j).1 (X.point_mem j).1)
      ⟨b.rep ((X.point j).1, (X.point j).2), ⟨1, by simp [E, t.fractionData.fits.wide_pos.le]⟩, t.window (b.mem_baseRegion _), by simp [E, r0.le], _, t.fractionData.subset.2.trans large, _, _, _, _,
        reads ((X.point j).1, ⟨_, mem j (X.point_mem j).2⟩), (sum fun φ ψ u => g • (t.fractionData.cell _).read ψ * ((J.jets j).read φ * u)).trans <| by
          rw [mul_neg, mul_neg, add_neg_eq_zero]; exact rel j⟩⟩
  replace H' := H' (x.1, z₀) (b.rep (x.1, x.2.1)) (near.mem hx.2 (close.1.trans wide.1.le)) (t.window hx.1) ⟨1, by simpa [E, Cells.apart_comm z₀] using close.1⟩ _
    ⟨tiny.1, tiny.2.trans t.discs.inner_lt.le⟩ (-H - 2) fun z k => by
      have i := (P.disc_iff disc).1 k.2; have v := balls.mem (near.mem hx.2 (close.1.trans wide.1.le)) k.1
      refine ⟨in₁ i, by rw [E, norm_sub_rev]; exact le_trans (by simpa using Local.add_le (k.2.trans tiny.2) close.2) rad.1, ?_⟩
      rw [bound_eq_pw h₂ v hΔ, bd z (in₁ i), P.rise_eq i, Leaf.negPower_le_negPower]; linarith only [neg_le_of_abs_le (bound z v)]
  replace H' := H'.left _ (t.fractionData.subset.2.trans large) (reads x)
  rw [sum fun φ ψ u => op (g • (core x * (t.fractionData.cell x).read ψ) * u) • φ, mul_neg, op_neg, neg_smul, ← sub_eq_add_neg] at H'
  exact H'.of_le ((sep_subset ..).trans (smul_set_mono leaves)) (fun z k => ⟨Cells.apart_trans (Cells.apart_rev close.1) (blobs _ x.2.2 k.1).1, (P.disc_iff disc).2 k.2⟩)
    (by linarith only [lτ, loss])

end SteinbergForms.Filling.Stokes
