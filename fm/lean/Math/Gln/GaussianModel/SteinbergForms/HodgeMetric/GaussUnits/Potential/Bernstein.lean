import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.Harnack

noncomputable section
namespace SteinbergForms.Atom
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology Set Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt)
open SteinbergForms.Leaf.Potential (Affine Centred log_negPower)
open Filling.Cells (apart)
open Divisor (deg)
open scoped MatrixGroups NNReal Pointwise
set_option linter.unusedSectionVars false
variable [SteinbergRankThree.Datum] {m : ℕ} {K : Lin} [Tensor K] [ValuedField K] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I}
  {Γ : Subgroup (G × SL(m + 1, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {b : O → Leaf.Roots SteinbergRankThree.Half.Cl} {Y : Filled Γ V out b}
  {𝒜 : Set (Set (Pt (m + 1)))} {W : Finset (Wall (m + 1))} {f : I → G × Pt (m + 1) → ℝ} {u : (I → G × Pt (m + 1)) → ℝ} {κ : ℝ} {e : O → ℝ} {B D : Set (Pt (m + 1))}

theorem ball_shell (h : Leaf.Bounded B) (a c) : ∀ᶠ r in 𝓝[>] 0, ∀ y ∈ B, ∀ z, apart y z ≤ r → z ∈ Cells.shell a y c := by
  obtain ⟨C, k, l⟩ := ((Cells.shell_near h.tame).and (eventually_ge_atTop c)).exists
  filter_upwards [k a C, self_mem_nhdsWithin] with r k p y m z d
  exact Cells.antitone_shell _ _ l (k y m C (by simp) y (Cells.self_mem_shell h.tame m _ _) y z (by simpa [apart] using le_of_lt p) d)

open Leaf.Potential in
theorem fine_moves {C : Set SL(m + 1, ℚ_[ℓ])} {p : Set (Pt (m + 1)) → Prop} (b : Leaf.Bounded B) (c : IsCompact C) (h : ∀ᶠ V in fine (C • B), p V) :
    ∀ᶠ V in fine B, ∀ γ ∈ C, p (γ • V) :=
  let ⟨_, n, h⟩ := fine_iff.1 h
  fine_iff.2 ⟨_, close_smul b c n, fun _ x _ k γ m => h _ (smul_mem_smul m x) _ (forall_mem_image.2 fun z i => k z i γ m)⟩

variable [IsScaled V]

theorem Super.tendsto_along (h : Super Y 𝒜 W f u κ) (Z : Sized Y) : ∃ v : Y.Pt → ℝ, Bdd v ∧ 0 ≤ v ∧ ∀ x, Tidy Y x → v x = u (Y.pt x) ∧
    ∀ w : Walk O Γ, (∀ g, Tidy Y (w.next Y x g)) ∧ Tendsto (fun i => along out w f i (Y.pt x i)) 𝒰 (𝓝 (w.kernel Y x v)) := by
  obtain ⟨T, top⟩ := h.top
  let v (x) := max 0 (min T (u (Y.pt x)))
  have b : Bdd v := ⟨max 0 T, fun _ => by grind⟩
  have e {x} (t : Tidy Y x) : v x = u (Y.pt x) := by simp [v, h.nonneg t, le_of_tendsto' (h.tendsto _ (tidy_points t _)) fun _ => top ..]
  refine ⟨v, b, fun _ => le_sup_left, fun x t => ⟨e t, fun w => ?_⟩⟩
  obtain ⟨C, c, m⟩ := w.compact
  have n (g) : Tidy Y (w.next Y x g) := (Z.smul t.1 (c.image continuous_snd) (.of_forall fun i => ⟨_, m ((Y.pt x i).1 * g i), mul_one _⟩)).tidy
    ⟨_, c.image continuous_fst, .of_forall fun i => ⟨_, m ((Y.pt x i).1 * g i), rfl⟩⟩
  exact ⟨n, by simpa only [Walk.law, Weight.ofFinset_apply] using! w.tendsto_kernel f (fun g => e (n g) ▸ h.tendsto _ (tidy_points (n g) _)) b⟩

theorem Sized.integral_move (Z : Sized Y) {D a} {g : G × SL(m + 1, ℚ_[ℓ])} (h : Y.Integral D a) (int : ∀ i j, ‖g.2.1 i j‖ ≤ 1) (S : Y.Stationary)
    (e : Y.gauss.height (D.mapDomain (g.2 • ·)) = Y.gauss.height D) : Y.Integral (D.mapDomain (g.2 • ·)) (a ∘ Y.toric.move g) := by
  have m := Y.toric.move_mem g h.mem
  have := (Y.gauss.vanishes_iff_ae (t := 0) m).2 <| by
    filter_upwards [eventually_map.1 ((Z.ae_tidy S).choose_spec.2 g int), Y.gauss.ae_le ((Y.toric.tendsto_move g).eventually h.le)] with x t l
    exact Bop.deep_iff.1 (by simpa [Deep, e, t.1.weight] using l)
  exact ⟨m, by simpa [Frames.List.weight, Y.gauss_metric] using this.le⟩

theorem defect_spec {d} (h : d ∈ defects Y.toFibre) : Bdd d ∧ ∀ x, 0 ≤ d x := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨_, -, rfl⟩ := h; exact ⟨by fun_prop, fun _ => sub_nonneg.2 (Bop.rank_le_one _)⟩
  | zero => exact ⟨⟨0, by simp⟩, fun _ => le_rfl⟩
  | add _ _ _ _ a b => exact ⟨a.1.add b.1, fun x => add_nonneg (a.2 x) (b.2 x)⟩
  | smul c f _ h => have := h.1; exact ⟨show Bdd fun x => (c : ℝ) * f x by fun_prop, fun x => mul_nonneg c.coe_nonneg (h.2 x)⟩

theorem Poles.translate [Unbounded (𝒰 : Filter I)] (P : Poles Y 𝒜) (S : Y.Stationary) (Z : Sized Y) {a θ} {g : G × SL(m + 1, ℚ_[ℓ])} (h : Y.Integral (.std _ fun _ => κ) a)
    (int : ∀ i j, ‖g.2.1 i j‖ ≤ 1) (κ0 : 0 ≤ κ) (θ0 : 0 ≤ θ) : Graded Y 𝒜 (fun x => cost θ (a (Y.toric.move g x))) (2 * κ) := by
  have zero : Y.gauss.height ((Divisor.std _ fun _ => κ).mapDomain (g.2 • ·)) = 0 := by
    rw [Divisor.std_apply, Finsupp.mapDomain_finsetSum, map_sum]; refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finsupp.mapDomain_single, ← Finsupp.smul_single_one, map_smul, Z.height_eq ((norm_smul_wall int _).trans (by simp [Wall.coord, Pi.norm_single])), smul_zero]
  have dg (D : Divisor (m + 1)) : deg (D.mapDomain (g.2 • ·)) = deg D := Finsupp.linearCombination_mapDomain ..
  have := P.graded S Z (Z.integral_move h int S (by rw [zero]; simp only [Divisor.std_apply, map_sum, ← Finsupp.smul_single_one _ κ, map_smul, Y.gauss_height]; simp))
    le_rfl (Finsupp.mapDomain_nonneg (Divisor.std_nonneg fun _ => κ0)) θ0
  rwa [zero, dg, Divisor.deg_std, neg_zero, sub_zero, ← two_mul] at this

variable [NeZero m] [IsTopologicalGroup G] [LocallyCompactSpace (G × SL(m + 1, ℚ_[ℓ]))] [Unbounded (𝒰 : Filter I)] (X : SpectralGapData Γ) (Z : Sized Y) (e0 : ∀ o, 0 < e o)
  (small : Tendsto (e <| out ·) 𝒰 (𝓝 0)) (disc : ∀ i, ∃ (c : _) (q : ℚ), Y.disc i = {y | ‖y - c‖₊ ≤ Leaf.pw q})

theorem disc_small {r : O → ℝ≥0} (p : ∀ o, 0 < r o) : ∀ᶠ i in 𝒰, ∀ x ∈ Y.disc i, ∀ y ∈ Y.disc i, ‖y - x‖₊ ≤ r (out i) :=
  (Y.disc_subset (r := (r ·)) p).mono fun _ h _ a _ b => by simpa using Leaf.nn_sub_le (mem_ball_iff_norm.1 (h b)).le (mem_ball_iff_norm.1 (h a)).le

include Z e0 small disc

open Leaf.Potential in
theorem jensen_along (charts : ∀ B, Leaf.Bounded B → 𝒜 ∈ fine B) (b : Leaf.Bounded B) (A : Affine 1 B) {C} (C1 : 1 ≤ C) : ∀ᶠ s : ℕ in atTop, ∀ (y a : I → _),
    (∀ᶠ i in 𝒰, y i ∈ B ∧ (y i).base ∈ Y.disc i ∧ Centred 1 (y i) (Leaf.pw s) C (a i)) → ∀ {W f u κ : Bool → _}, (∀ k, Super Y 𝒜 (W k) (f k) (u k) (κ k)) → ∀ᶠ w in X.walks e, ∀ t,
      (∀ z : I → _, (∃ r < 1, ∀ᶠ i in 𝒰, ‖(z i).entry‖ ≤ r) → (∀ᶠ i in 𝒰, z i ∈ polydisc 1 (Y.disc i) (a i) s) →
        Gaussian Y z ∧ ∀ᶠ i in 𝒰, ∃ k, t ≤ along out w (f k) i (1, z i)) →
      ∀ ε > 0, ∃ k, ∀ᶠ i in 𝒰, ∀ z ∈ B ∩ polydisc 1 (Y.disc i) (a i) (s + 1), t - 5 * ε ≤ along out w (f k) i (1, z) := by
  obtain ⟨D, near, bD, aff⟩ := A.around b
  have ⟨R, R1, _, _, ent⟩ := bD
  have cpt := X.compact.image continuous_snd
  have : Nonempty (Pt (m + 1)) := ⟨.torsion _ 0⟩
  filter_upwards [jensen b A ((fine_moves (p := (· ∈ 𝒜)) b cpt (charts _ (b.compact_smul cpt))).and (fine_subset near)) C1] with s H y a centre W f u κ h
  choose r r0 S mem cont using fun k => (h k).along_near X Z e0 small
  choose δ δ0 _ contact using fun o => eventually_contact bD aff C (preimage_mem_comap (iInter_mem.2 fun k => Metric.closedBall_mem_nhds _ (r0 k o)))
  filter_upwards [eventually_all.2 mem, eventually_all.2 fun k => (h k).sub.along (e := e) X Z] with w hw sub t high ε ε0
  let P (i) := D ∩ polydisc 1 (Y.disc i) (a i) s
  replace high {z : I → _} (k : ∀ᶠ i in 𝒰, z i ∈ P i) := high z ⟨R, R1, k.mono fun _ k => (ent _ k.1).1⟩ (k.mono fun _ => And.right)
  have pts {z : I → Pt (m + 1)} (k : ∀ᶠ i in 𝒰, z i ∈ P i) (W) : (fun i => ((1 : G), z i)) ∈ points 𝒰 Y.disc W := by simpa using tidy_points ((@high z k).1.tidy (g := 1) ⟨{1}, by simp⟩) W
  obtain ⟨T, top⟩ := uniform_bound (𝒰 := 𝒰) (f := fun i => (P i).indicator fun z => min (along out w (f true) i (1, z)) (along out w (f false) i (1, z))) fun z => by
    by_cases k : ∀ᶠ i in 𝒰, z i ∈ P i; swap; · exact ⟨0, tendsto_nhds_of_eventually_eq ((Ultrafilter.eventually_not.2 k).mono fun _ k => indicator_of_notMem k _)⟩
    choose _ _ _ T using fun k => (h k).tendsto_along Z
    replace T (j) := ((T j _ ((high k).1.tidy (g := 1) ⟨{1}, by simp⟩)).2 w).2
    exact ⟨_, ((T true).min (T false)).congr' (k.mono fun _ k => by simp [k])⟩
  obtain ⟨d, far, d0⟩ := ((eventually_all.2 fun k => (W k).eventually_all.2 fun l _ => show ∀ᶠ d in 𝓝[>] 0, ∀ᶠ i in 𝒰, ∀ z ∈ P i, d ≤ l.abs z from
    nhdsWithin_le_nhds <| ((NNReal.continuous_coe.tendsto 0).eventually_lt_const (Real.rpow_pos_of_pos Leaf.ell_gt_zero (-Y.gauss.height (.single l 1)))).mono fun _ o =>
      Weight.eventually_forall fun _ => Ultrafilter.eventually_imp.2 fun k => (((high k).1.abs l).eventually_const_le o).mono fun _ => NNReal.coe_le_coe.1).and self_mem_nhdsWithin).exists
  replace cont (k) : ∀ᶠ i in 𝒰, ∀ z ∈ {z ∈ P i ×ˢ P i | ∃ γ : SL(m + 1, ℚ_[ℓ]), apart z.2 (γ • z.1) ≤ r k (out i)}, |along out w (f k) i (1, z.2) - along out w (f k) i (1, z.1)| ≤ ε :=
    Weight.eventually_forall fun z => Ultrafilter.eventually_imp.2 fun h =>
      cont k w (hw k) w (hw k) _ (pts (h.mono fun _ h => h.1.1) _) _ (pts (h.mono fun _ h => h.1.2) _) (h.mono fun _ => And.right) ε ε0
  replace high : ∀ᶠ i in 𝒰, ∀ z ∈ P i, ∃ k, t ≤ along out w (f k) i (1, z) := Weight.eventually_forall fun _ => Ultrafilter.eventually_imp.2 (high · |>.2)
  rw [← Ultrafilter.eventually_exists_iff]
  filter_upwards [centre, top, high, eventually_all.2 cont, eventually_all.2 fun k => (W k).eventually_all.2 (far k), eventually_all.2 (sub · R R1 d d0 ε ε0),
    disc_small (Y := Y) δ0, disc_small (Y := Y) fun _ => Leaf.negPower_pos s] with i ⟨yB, yD, centre⟩ top high cont far sub tiny inside
  refine (H _ yB _ centre _ (disc i) (inside _ yD) (P i) (fun _ h => inter_subset_inter_left _ h.2) (fun k z => -along out w (f k) i (1, z)) (ε - t) (-T) ε ε0 _ (δ0 (out i))
    (fun k => ⟨fun z m => neg_le_neg (((top z).trans (indicator_of_mem m _).le).trans (by cases k <;> simp)),
      fun U c l a => sub k U c.1 a (fun z m => ⟨(ent z (l m).1).1, (l m).2.1, (far k · · z (l m))⟩) 1⟩) fun c => ?_).imp fun k h z m => by linarith [h z m]
  by_cases ne : ∃ x ∈ P i, ∀ j, ‖Leaf.Potential.gap 1 j (c.1 j) x‖₊ ≤ δ (out i); swap; · exact ⟨true, fun z a b => (ne ⟨z, a, b⟩).elim⟩
  obtain ⟨x, hx, gx⟩ := ne
  refine (high x hx).imp fun k l z hz gz => ?_
  obtain ⟨γ, -, o⟩ := contact (out i) x hx.1 z hz.1 (tiny _ hx.2.1 _ hz.2.1) c.1 fun j => ⟨c.2 j, gx j, gz j⟩
  linarith [neg_le_of_abs_le (cont k (x, z) ⟨⟨hx, hz⟩, γ, (Cells.apart_comm ..).trans_le (mem_closedBall_zero_iff.1 (mem_iInter.1 o k))⟩)]

open Leaf.Potential in
set_option maxHeartbeats 500000 in
include X in
theorem bernstein (P : Poles Y 𝒜) (S : Y.Stationary) : Bernstein Y := by
  have : Nonempty (Pt (m + 1)) := ⟨.torsion _ 0⟩
  have := X.neBot e0
  obtain ⟨R, R1, tidy⟩ := Z.ae_tidy S
  obtain ⟨c, c0, off⟩ := Z.off
  have int : ∀ i j, ‖(1 : SL(m + 1, ℚ_[ℓ])).1 i j‖ ≤ 1 := by simp [Matrix.one_apply, apply_ite norm, ite_le_one]
  replace tidy : ∀ᶠ y in Y.gauss.mean.ae, Tidy Y y ∧ ∀ᶠ i in 𝒰, ‖(Y.pt y i).2.entry‖ ≤ R := by simpa [Y.toric.move_one] using tidy 1 int
  let B := {z : Pt (m + 1) | (‖z.entry‖ ≤ max (1 / 2) R ∧ c ≤ ‖Leaf.Roots.log z.base‖) ∧ ∀ k, 2⁻¹ ≤ (Wall.coord k 0).abs z}
  have b : Leaf.Bounded B := ⟨_, max_lt one_half_lt_one R1, c, c0, fun _ => And.left⟩
  have A : Affine 1 B := fun k => ⟨2⁻¹, by simp, fun z m => (m.2 k).trans (abs_eq_form (b.log_ne m) ..).ge⟩
  have half {z} (h : Gaussian Y z) : ∀ᶠ i in 𝒰, ∀ k, 2⁻¹ ≤ (Wall.coord k 0).abs (z i) :=
    eventually_all.2 fun k => (h.abs _).eventually_const_le (u := ((2⁻¹ : ℝ≥0) : ℝ)) (by norm_num [Y.gauss_height])
  have inB {z} (h : Gaussian Y z) : ∀ᶠ i in 𝒰, ‖(z i).entry‖ ≤ max (1 / 2) R → z i ∈ B := by filter_upwards [h.base, off, half h] with i a b c d using ⟨⟨d, b _ a⟩, c⟩
  obtain ⟨C, C2, centre⟩ : ∃ C ≥ 2, ∀ δ > 0, ∀ x, ∃ a, (∀ j ρ, Leaf.gauss ρ (a j) ≤ C) ∧ (x ∈ B → Centred 1 x δ C a) := by
    obtain ⟨C, h⟩ := exists_centred b A
    refine ⟨max C 2, le_sup_right, fun δ p x => ?_⟩
    by_cases m : x ∈ B; swap; · exact ⟨0, by simp [m]⟩
    obtain ⟨a, h, -⟩ := (h δ p).choose_spec x m
    exact ⟨a, fun j ρ => le_sup_of_le_left ((h j).1 ρ), fun _ j => (h j).imp_left fun h ρ => le_sup_of_le_left (h ρ)⟩
  obtain ⟨r, Cr, -⟩ := exists_btwn (lt_add_one C)
  obtain ⟨r, rfl⟩ := add_right_surjective 1 r; push_cast at Cr
  obtain ⟨R', R2, _, -, base⟩ := b.exists_steady.choose_spec.1.out
  replace base (z m) := (base z (b.exists_steady.choose_spec.2 m)).1
  let D := polydisc (1 : Axes m) {y | ‖y‖ ≤ max (1 / 2) R' ∧ c ≤ ‖Leaf.Roots.log y‖} 0 r
  have st : Leaf.Steady D := ⟨⟨_, max_lt one_half_lt_one R2, c, c0, fun _ => And.left⟩, fun γ _ => (smul_mem_polydisc γ).2⟩
  have Cr' := Cr.le.trans (Leaf.negPower_anti (lt_add_one _).le)
  have aff : Affine 1 D := affine_of_le st (fun _ => And.right) ((one_le_two.trans C2).trans Cr')
  obtain ⟨Λ, wall⟩ : ∃ Λ : ℕ, ∀ z ∈ D, ∀ k, Leaf.pw Λ ≤ (Wall.coord k 0).abs z := by
    choose c p l using id aff
    obtain ⟨k, h⟩ := Finite.exists_min c
    exact (Leaf.exists_nat_negPower_le (p k)).imp fun _ e z m j => by grw [e, h j, ← abs_eq_form (st.log_ne m)]; exact l j z m
  refine ⟨{g | ∀ i j, ‖g.2.1 i j‖ ≤ 1}, eventually_all.2 fun i => eventually_all.2 fun j => (((Filling.Ergodic.continuous_entry i j).comp continuous_snd).tendsto 1).eventually
    (p := (‖·‖ ≤ 1)) (mem_of_superset ((IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).mem_nhds (mem_closedBall_zero_iff.2 (int i j))) fun _ => mem_closedBall_zero_iff.1),
    fun U hU lev dep => ?_⟩
  obtain ⟨δ, shell, ball, δ0, δ1⟩ := ((ball_shell b lev dep).and ((Z.eventually_gaussian R1).and (Ioo_mem_nhdsGT one_half_pos))).exists
  obtain ⟨N, n, sub, cN⟩ := local_compact_nhds (prod_mem_nhds hU
    (Filling.Ergodic.eventually_dist (n := m + 1) (isCompact_singleton (x := 1)) (max_lt one_half_lt_one R1) δ0 |> inv_mem_nhds_one _))
  obtain ⟨ρ, ⟨ρ0, ρ1⟩, haar⟩ := exists_haar (𝒜 := 𝒜) X Z e0 small n
  obtain ⟨net, unit, near⟩ := polydisc_near b A st aff C δ0
  obtain ⟨s, near, jensen, rs⟩ := (((show Tendsto (fun s : ℕ => Leaf.pw s) atTop (𝓝 0) by
    simpa [Leaf.negPower_pow] using NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (Leaf.powNeg_lt_one_iff.2 one_pos)).eventually near).and
    ((jensen_along X Z e0 small disc P.mem b A (one_le_two.trans C2)).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (r : ℝ)))).exists
  obtain ⟨M, M1, eM⟩ : ∃ M ≥ (1 : ℝ), (s + 1 - r : ℝ) ^ (2 * m) = M := ⟨_, one_le_pow₀ (by linarith), rfl⟩
  refine ⟨4 * M * (Λ + 1) / ρ, by positivity, fun v hv θ θ0 ε ε0 => ?_⟩
  have mean (w : Walk O Γ) {a b : Y.Pt → ℝ} (bd : Bdd a) (bd' : Bdd b) (h : ∀ᶠ x in Y.large, Tidy Y x → a x = b x) : Y.gauss.mean (w.kernel Y · a) = w.mean Y 1 0 b := by
    obtain ⟨_, -, -, T⟩ := (Super.zero (Y := Y) (𝒜 := 𝒜) (W := ∅)).tendsto_along Z
    rw [← (w.mean Y 1 0).congr_ae ((w.ae_mean (Y.toric.vertex_zero ▸ tidy.mono fun x t => ((T x t.1).2 w).1)).mp (w.ae_le S 1 0 h))]
    simp [Y.toric.vertex_zero]
  obtain ⟨_, bv, stat, W₁, f₁, u₁, h₁, e₁⟩ := P.cost_exists_graded_of_mem_cone S Z hv θ0.le
  obtain ⟨v₁, b₁, p₁, T₁⟩ := h₁.tendsto_along Z
  obtain ⟨_, r₁, S₁, s₁, same₁⟩ := h₁.along_near X Z e0 small
  obtain ⟨w₁, m₁⟩ := Filter.nonempty_of_mem s₁
  refine ⟨(w₁.kernel Y · v₁), by fun_prop, fun _ => Weight.const_le _ p₁, by
    rw [mean w₁ b₁ bv (e₁.mono fun x e t => (T₁ x t).1.trans (e t)), stat]; linarith, tidy.mono fun y ⟨ty, ent⟩ => ?_⟩
  intro κ κ0 φ hφ F p hF one d hd t ω H
  clear ε0 ε
  choose a bd centre using fun i => centre _ (Leaf.negPower_pos (s + 1)) (Y.pt y i).2
  have yB := (ent.mono fun _ => le_sup_of_le_right).mp (inB ty.1)
  replace centre := yB.mono centre
  have shift {z : Pt (m + 1)} {i j R} (o : Leaf.Roots.log z.base ≠ 0) (n : z.form j.1 ((1 : Axes m) j.1 0) ≠ 0) (l : C ≤ R) :
      ‖Leaf.Potential.gap 1 j (a i j) z‖₊ ≤ R ↔ ‖Leaf.Potential.gap 1 j 0 z‖₊ ≤ R :=
    have := ((Leaf.Roots.leg_le_gauss _ (z.side_ne o j.1)).trans (bd i j _)).trans l
    ⟨fun h => (gap_le n h).2 (by simpa), fun h => (gap_le n h).2 (by simpa)⟩
  have inD : ∀ᶠ i in 𝒰, polydisc 1 (Y.disc i) (a i) r ⊆ D := by
    filter_upwards [yB, ty.base, off, Z.based.log_ne, disc_small (Y := Y) fun _ => one_half_pos] with i yB yD off o tiny z h
    exact ⟨⟨by simpa only [sub_add_cancel] using (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max (show _ ≤ (1 / 2 : ℝ) from tiny _ yD _ h.1) (base _ yB)), off _ h.1⟩,
      h.2.1, fun j => (shift (o _ h.1) (h.2.1 _) Cr').1 (h.2.2 j)⟩
  replace near {z : I → _} (h : ∀ᶠ i in 𝒰, z i ∈ polydisc 1 (Y.disc i) (a i) s) : ∃ γ : I → SL(m + 1, ℚ_[ℓ]), (Gaussian Y fun i => γ i • z i) ∧
      ∀ᶠ i in 𝒰, γ i • z i ∈ B ∧ apart (Y.pt y i).2 (γ i • z i) ≤ δ := by
    obtain ⟨γ, k⟩ := Eventually.choice (show ∀ᶠ i in 𝒰, ∃ γ : SL(m + 1, ℚ_[ℓ]), apart (Y.pt y i).2 (γ • z i) ≤ δ by
      filter_upwards [h, yB, ty.base, centre, inD, disc_small (Y := Y) fun _ => Leaf.negPower_pos s, net.eventually_all.2 fun l m => show ∀ᶠ i in 𝒰, 2⁻¹ < (Y.pt y i).2.wall 0 l from
        (ty.abs ⟨0, l, by rw [← norm_pos_iff, unit l m]; simp⟩).eventually_const_lt (u := ((2⁻¹ : ℝ≥0) : ℝ)) (by rw [Z.height_eq (unit l m)]; norm_num)] with i h yB yD c inD tiny far
      exact near _ yB (fun l m => (mul_le_of_le_one_right' ((abs_eq_form (b.log_ne yB) ..).trans_le (coord_le_one (b.log_ne yB) ..))).trans_lt (far l m)) _ (c.mono (by simp)) _
        (inD (polydisc_anti rs h)) (tiny _ yD _ h.1) h.2.2)
    have g := ball _ _ ty.1 (ent.and (k.and (h.mono fun _ h => by simpa using h.1)))
    use γ, g; filter_upwards [inB g, k, ent] with i h k e
    exact ⟨h (by simpa only [sub_add_cancel] using (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max (k.trans δ1.le) e)), k⟩
  obtain ⟨bdd, d0⟩ := defect_spec hd
  have bc : Bdd fun x => ∑ g ∈ F, p g * cost θ (φ (Y.toric.move g x)) := by unfold cost; fun_prop
  have ω0 : 0 ≤ Y.gauss.mean ω := Y.gauss.mean.const_le (f := ω) (fun x => add_nonneg (Finset.sum_nonneg fun g _ => mul_nonneg (p g).coe_nonneg (cost_potential_mem_Icc θ0.le _).1) (d0 x))
    (bc.add bdd)
  have m0 : 0 ≤ w₁.kernel Y y v₁ := Weight.const_le _ p₁
  rw [div_mul_eq_mul_div, le_div_iff₀ ρ0]
  refine le_of_forall_pos_le_add fun η η0 => ?_
  obtain ⟨ε, ε0, tiny⟩ := exists_pos_mul_lt η0 (2 * M * (Λ + 7) + 20)
  obtain ⟨d', gd, dd, md⟩ := P.defect S Z hd ε ε0
  obtain ⟨bw, stat, _, f₂, u₂, h₂, e₂⟩ : Graded Y 𝒜 (fun x => ∑ g ∈ F, p g * cost θ (φ (Y.toric.move g x)) + d' x) (2 * κ + ε) := by
    exact .add ((Graded.sum F fun g m => .const_mul (p g).coe_nonneg (P.translate S Z hφ (hF m) κ0.le θ0.le)).mono (by rw [← Finset.sum_mul, ← NNReal.coe_sum, one]; simp)) gd
  let T (i) := {x : G × Pt (m + 1) | (Y.pt y i).1⁻¹ * x.1 ∈ Prod.fst '' N ∧ apart (Y.pt y i).2 x.2 ≤ δ ∧ x.2.base ∈ Y.disc i}
  obtain ⟨E, cE, leaf⟩ := ty.compact
  have calm {x} (h : ∀ᶠ i in 𝒰, Y.pt x i ∈ T i) : Tidy Y x := ⟨ball _ _ ty.1 (ent.and (h.mono fun _ => And.right)), _, cE.mul (cN.image continuous_fst),
    (leaf.and h).mono fun _ h => ⟨_, h.1, _, h.2.1, by simp⟩⟩
  obtain ⟨_, f₃, u₃, h₃, e₃, huge⟩ := P.saturate S Z (A := fun i => {x ∈ T i | f₁ i x + f₂ i x ≤ t - ε}) (fun _ h => calm (h.mono fun _ => And.left)) (by
    filter_upwards [H, e₁, e₂] with x H e₁ e₂
    refine Ultrafilter.eventually_not.2 fun h => ?_
    have k := calm (h.mono fun _ => And.left)
    have := le_of_tendsto ((h₁.tendsto _ (tidy_points k _)).add (h₂.tendsto _ (tidy_points k _))) (h.mono fun _ => And.right)
    replace H := H <| by filter_upwards [h, yB] with i ⟨⟨⟨_, a, e⟩, l, _⟩, _⟩ yB using ⟨e ▸ (sub a).1, shell _ yB _ l⟩
    simp only [ω] at H; linarith [e₁ k, e₂ k, dd x]) t
  replace huge : ∀ᶠ i in 𝒰, ∀ x ∈ T i, t - 2 * ε ≤ (f₁ + (f₂ + f₃)) i x := by
    refine Weight.eventually_forall <| Y.pt.surjective.forall.2 fun x => Ultrafilter.eventually_imp.2 fun h => ?_
    have k := calm h
    filter_upwards [huge, h, ((h₁.add h₂).tendsto _ (tidy_points k _)).eventually_const_le ((neg_neg_of_pos ε0).trans_le ((h₁.add h₂).nonneg k)),
      (h₃.tendsto _ (tidy_points k _)).eventually_const_le ((neg_neg_of_pos ε0).trans_le (h₃.nonneg k))] with i huge h a b
    simp only [Pi.add_apply] at a ⊢; by_contra; linarith [huge _ ⟨h, by linarith⟩]
  replace h₂ := h₂.add h₃; generalize f₂ + f₃ = f at h₂ huge
  obtain ⟨v₂, b₂, -, T₂⟩ := h₂.tendsto_along Z
  obtain ⟨_, r₂, S₂, s₂, same₂⟩ := h₂.along_near X Z e0 small
  obtain ⟨S₃, s₃, haar⟩ := haar (h₁.add h₂)
  obtain ⟨w, jensen, psh, i₁, i₂, i₃⟩ := ((jensen _ a (yB.and (ty.base.and (centre.mono fun _ h => h.mono (by simp))))
    (W := (cond · _ _)) (f := (cond · _ _)) (u := (cond · _ _)) (κ := (cond · _ _)) (Bool.rec h₂ h₁)).and ((h₂.sub.along X Z).and (inter_mem s₁ (inter_mem s₂ s₃)))).exists
  have orbit {r : O → ℝ} (p : ∀ o, 0 < r o) {x y : I → G × Pt (m + 1)} (h : ∀ i, ∃ γ : SL(m + 1, ℚ_[ℓ]), γ • (x i).2 = (y i).2) :
      ∀ᶠ i in 𝒰, ∃ γ : SL(m + 1, ℚ_[ℓ]), apart (y i).2 (γ • (x i).2) ≤ r (out i) := .of_forall fun i => (h i).imp fun _ e => by simpa [e, apart] using (p _).le
  have pts {z} (h : Gaussian Y z) (W) : (fun i => ((1 : G), z i)) ∈ points 𝒰 Y.disc W := by simpa using tidy_points (h.tidy (g := 1) ⟨{1}, by simp⟩) W
  obtain ⟨k, high⟩ := jensen (ρ * t / 2 - 4 * ε) (fun z ⟨_, l, ent⟩ h => by
    obtain ⟨⟨γ, g, k⟩, _, b', mem⟩ := And.intro (near h) (Z.exists_bounded l)
    obtain ⟨C, cC, inC⟩ := b'.exists_isCompact b
    replace inC : ∀ᶠ i in 𝒰, γ i ∈ C := by filter_upwards [k, mem, ent, h] with i k mem e h using inC _ _ (mem _ e h.1) k.1
    refine ⟨by simpa only [inv_smul_smul] using Z.smul g cC.inv (inC.mono fun _ => inv_mem_inv.2), ?_⟩
    filter_upwards [k, h, inC, leaf, huge, haar _ (pts g _) (-ε) (Weight.eventually_forall fun v => Ultrafilter.eventually_imp.2 fun h => by
      have t := (Z.smul g (X.compact.image continuous_snd) (h.mono fun _ h => ⟨_, h, rfl⟩)).tidy ⟨_, X.compact.image continuous_fst, h.mono fun _ h => ⟨_, h, rfl⟩⟩
      simpa using ((h₁.add h₂).tendsto _ (tidy_points t _)).eventually_const_le ((neg_neg_of_pos ε0).trans_le ((h₁.add h₂).nonneg t))) _ (cE.prod (cC.inv.insert 1)) ε ε0]
      with i k h inC leaf huge ⟨μ, H⟩
    have a := neg_le_of_abs_le ((H (_, (γ i)⁻¹) ⟨leaf, .inr (inv_mem_inv.2 inC)⟩).1 w i₃ 1)
    have b := (H (_, 1) ⟨leaf, .inl rfl⟩).2 _ fun g m => huge _ ⟨⟨g, m, by simp⟩, Cells.apart_trans k.2 (by
      simpa only [inv_inv, one_mul, one_smul, dist_eq_norm, Prod.snd_mul, mul_smul, apart] using ((sub m).2 1 rfl _ k.1.1.1).le), by simpa using h.1⟩
    simp only [along, Pi.add_apply, mul_add, Finset.sum_add_distrib, inv_smul_smul] at a
    by_contra! n; have c := n true; have d := n false
    simp only [along, cond] at c d; linarith only [a, b, c, d, ε0, mul_le_of_le_one_left ε0.le ρ1]) (ε / 5) (by positivity)
  obtain _ | _ := k; swap
  · have : ρ * t / 2 - 6 * ε ≤ w₁.kernel Y y v₁ := ge_of_tendsto ((T₁ y ty).2 w₁).2 <| by
      filter_upwards [high, yB, ty.base, centre, same₁ w i₁ w₁ m₁ _ (tidy_points ty _) _ (pts ty.1 _) (orbit r₁ fun _ => ⟨1, one_smul ..⟩) ε ε0] with i h yB yD c l
      have := h _ ⟨yB, yD, A.ne yB, (c · |>.2.2)⟩; rw [cond] at this; linarith [le_of_abs_le l]
    have : w₁.kernel Y y v₁ ≤ M * (Λ + 1) * (w₁.kernel Y y v₁ + κ + Y.gauss.mean ω) :=
      le_trans (by linarith) (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le M1 (by simp)))
    linarith [show 0 ≤ M * (Λ + 7) * ε by positivity]
  obtain neg | pos := le_total (ρ * t / 2 - 6 * ε) 0
  · linarith [show 0 ≤ M * (Λ + 7) * ε + 2 * M * (Λ + 1) * (w₁.kernel Y y v₁ + κ + Y.gauss.mean ω) by positivity]
  have cpt := X.compact.image continuous_snd
  have := Y.gauss.mean.mono_ae (f := fun _ => (ρ * t / 2 - 6 * ε) / M - (2 * κ + ε) * Λ - 5 * ε) (g := (w.kernel Y · v₂)) <| tidy.mono fun x ⟨tx, _⟩ => by
    have := h₂.harnack Z (fun _ b => fine_moves (p := (· ∈ 𝒜)) b cpt (P.mem _ (b.compact_smul cpt))) disc psh bd st wall Λ.cast_nonneg pos ε0 (s := s + 1) (by push_cast; linarith only [rs]) inD
      (fun x hx h => by
        rw [Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at h
        obtain ⟨γ, g, k⟩ := near (z := fun i => (x i).2) (h.mono fun _ h => polydisc_anti (lt_add_one (s : ℝ)).le h)
        filter_upwards [high, k, h, same₂ w i₂ w i₂ x hx (fun i => (1, γ i • (x i).2)) (pts g _) (orbit (x := x) (y := fun i => (1, γ i • (x i).2)) r₂ fun i => ⟨γ i, rfl⟩) ε ε0] with i high k h l
        have := high (γ i • (x i).2) ⟨k.1, (smul_mem_polydisc _).2 h⟩; rw [cond] at this; linarith [le_of_abs_le l]) tx (by
        filter_upwards [tx.base, half tx.1, Z.based.off tx.proper] with i d h o
        have n (k) := (inv_pos.2 two_pos).trans_le ((h k).trans (abs_eq_form o ..).ge)
        refine ⟨d, (nnnorm_pos.1 <| n ·), fun j => (shift o (nnnorm_pos.1 (n _)) Cr.le).2 ?_⟩
        rw [Leaf.Potential.gap, nnnorm_div, zero_smul, sub_zero, div_le_iff₀ (n _), abs_eq_form o, abs_eq_form o]
        exact (coord_le_one o ..).trans ((mul_inv_cancel₀ two_ne_zero).ge.trans (mul_le_mul' (C2.le.trans Cr.le) (h _))))
      (fun x a y b h => same₂ w i₂ w i₂ x a y b (orbit r₂ h)) (((T₂ x tx).2 w).2.eventually_le_const (lt_add_of_pos_right _ ε0))
    push_cast at this; rw [eM] at this; linarith
  rw [mean w b₂ bw (by filter_upwards [e₂, e₃] with x a b t; simp [(T₂ x t).1, a t, b]), stat] at this
  have key : (ρ * t / 2 - 6 * ε) / M ≤ Y.gauss.mean ω + (2 * κ + ε) * Λ + 6 * ε := by
    rw [Weight.map_add] at this; simp only [ω]; rw [Weight.map_add]; rw [show ∀ c : ℝ, (Y.gauss.mean fun _ => c) = c by simp] at this; linarith only [this, md]
  rw [div_le_iff₀ (by positivity)] at key
  linarith only [key, tiny, ε0, show 0 ≤ M * (2 * ((Λ + 1) * w₁.kernel Y y v₁ + κ + Λ * Y.gauss.mean ω) + Y.gauss.mean ω + ε) by positivity]

end SteinbergForms.Atom
