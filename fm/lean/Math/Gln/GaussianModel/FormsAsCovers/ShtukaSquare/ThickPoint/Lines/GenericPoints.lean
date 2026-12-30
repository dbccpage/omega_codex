import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Lines.LineHeight
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Lines.LargeLattices

noncomputable section

namespace FormsAsCovers.Blur.Thick.Lines
open Grand Grand.Mirror GaussianFoundations.Galois Maass Filter Topology Finset 𝔸 FormsAsCovers.Blur.Gauss
open GaussianFoundations hiding Spot
open Far hiding res
open GaussianFoundations.Motives (Qbar)
open scoped BigOperators

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι σ : Type} [Finite ι] [Fintype σ] [DecidableEq σ] {β : Set (GL (Fin n) 𝔸)} {γ : GL (Fin n) 𝔸} {C R ε η : ℝ}
  {P : (σ → Qbar) → Prop} {p : Nat.Primes} {𝕜 : Residue (matrices L) p}

instance general_int : (comap (fun (h : σ → ℤ) j => (h j : Qbar)) (general σ)).NeBot := comap_neBot fun s ⟨Q, o, ⟨x, e⟩, l⟩ => by
  have (F : Finset σ) : ∃ a, Q a ∧ ∀ i ∈ F, ∃ m : ℤ, m = a i := by
    induction F using Finset.induction with
    | empty => exact ⟨x, e, by simp⟩
    | insert i F new ih =>
      obtain ⟨a, q, h⟩ := ih
      obtain ⟨m, b⟩ := (((sub_left_injective (b := a i)).comp Int.cast_injective).tendsto_cofinite.eventually (o _ q (Pi.single i 1))).exists
      exact ⟨_, b, (forall_mem_insert ..).2 ⟨⟨m, by simp⟩, fun j k => by simpa [ne_of_mem_of_not_mem k new] using h j k⟩⟩
  obtain ⟨a, q, h⟩ := this univ
  choose m e using fun i => h i (mem_univ i)
  exact ⟨m, l _ (by simpa only [e])⟩

instance : (general σ).NeBot := (tendsto_comap (f := fun (h : σ → ℤ) j => (h j : Qbar))).neBot

theorem tendsto_affine (a : σ → Qbar) {c : Qbar} (ne : c ≠ 0) : Tendsto (a + c • ·) (general σ) (general σ) := fun _ ⟨Q, o, ⟨x, e⟩, l⟩ =>
  ⟨fun x => Q (a + c • x), fun x q d => (o _ q (c • d)).mono fun _ q => by convert q using 1; module, ⟨c⁻¹ • (x - a), by simpa [ne]⟩, fun _ => l _⟩

theorem eventually_point {I : Type} (𝒰 : Ultrafilter I) (h : ∀ᶠ x in general σ, P x) (ε : I → Root p) (Λ : Lifts p σ η) (a i u) :
    ∀ᶠ h in comap (fun (h : σ → ℤ) j => (h j : Qbar)) (general σ), ∀ᶠ v in 𝒰, P ((ε v).point ((shift Λ h).lift a i) u) := by
  have all : ∀ᶠ x in general σ, ∀ᶠ c in (𝒰.map (ε · |>.val)).toFilter, P (x + c • (u · : σ → Qbar)) := by
    obtain l | ⟨c, e⟩ := (𝒰.map (ε · |>.val)).le_cofinite_or_eq_pure
    · exact h.imp fun Q ⟨o, e, k⟩ => ⟨o, e, fun x q => l ((o x q _).mono fun _ => k _)⟩
    · simpa [e, add_comm] using (tendsto_affine (c • (u · : σ → Qbar)) one_ne_zero).eventually h
  filter_upwards [((tendsto_affine (Λ.lift a i ·) (Nat.cast_ne_zero.2 p.2.ne_zero)).eventually all).comap _] with h k
  refine (eventually_map.1 k).mono fun v k => ?_
  convert k using 1; ext; simp [Root.point, Lifts.lift, shift, -ZMod.natCast_val]; ring

theorem exists_chart (card : Fintype.card σ + 1 = frank n) (Z : Cycle n 𝕜 σ) {P : _ → Prop} (h : ∀ᶠ α in directions Z.g, P α) :
    ∃ c : Qbar, c ≠ 0 ∧ ∀ᶠ x in general σ, P (c • chart Z.dir x) := by
  obtain ⟨Q, o, ⟨α, m, q⟩, l⟩ := h
  obtain ⟨B, -, span, -⟩ := exists_basis_linearAt Z.g
  have full := Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (Set.range_subset_iff.2 Z.mem)) <| by
    rw [finrank_span_eq_card (independent_of_has Z.has Z.indep), Fintype.card_option, card]
    exact (Submodule.finrank_mono fun α m => (Submodule.mem_span_range_iff_exists_fun _).2 (span α m)).trans ((finrank_range_le_card _).trans (by simp))
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (full.ge m)
  obtain ⟨c, q, ne⟩ := ((o _ q (Z.dir none)).and (eventually_cofinite_ne (-a none))).exists
  replace ne : a none + c ≠ 0 := by grind
  refine ⟨_, ne, fun x => Q ((a none + c) • chart Z.dir x), fun x q d => (o _ q ((a none + c) • ∑ j, d j • Z.dir j)).mono fun t q => ?_, ⟨fun j => a (some j) / (a none + c), ?_⟩,
    fun x => l _ (Submodule.smul_mem _ _ (add_mem (Z.mem _) (sum_mem fun _ _ => Submodule.smul_mem _ _ (Z.mem _))))⟩ <;> convert q using 1
  · simp only [chart, Pi.add_apply, Pi.smul_apply, add_smul (x _), smul_assoc, sum_add_distrib, ← smul_sum]; module
  · simp only [chart, smul_add, smul_sum, smul_smul, mul_div_cancel₀ _ ne, Fintype.sum_option]; module

theorem general_count_lt (card : Fintype.card σ + 1 = frank n) (Z : Cycle n 𝕜 σ) (t) (p : 0 < ε) :
    ∀ᶠ x in general σ, (Z.point x).count (matrices L) t < leastCount (matrices L) t Z.g + ε :=
  let ⟨_, ne, h⟩ := exists_chart card Z (directions_count_lt (matrices L) t Z.g p)
  h.mono fun x => lt_of_eq_of_lt (SameCounts.of_alike _ (fun w => by
    simpa only [FarModel.scale_zero] using! Growth.alike_smul (W := matrices L) (g := Z.g) (α := chart Z.dir x) ne 0 w) t).symm

theorem stages_side {P : ℝ → Prop} (h : ∀ᶠ X : ℕ in hyperfilter ℕ, P X) : ∀ᶠ S in stages L σ β γ C R, P S.X :=
  ((eventually_map.2 h).comap _).filter_mono (inf_le_left.trans inf_le_left)

theorem stages_ratio : Tendsto (fun S => ((S.p : ℕ) : ℝ) / S.X ^ n) (stages L σ β γ C R) atTop := tendsto_iff_comap.2 (inf_le_left.trans inf_le_right)

open Classical in
def fails (d : GenericityCondition L n) (x : Centre n 𝕜) : ℝ := if x.Meets d then 0 else 1

theorem stages_fails (d : GenericityCondition L n) : Tendsto (fun S => 𝔼 x, fails d (S.Y.centre x)) (stages L σ β γ C R) (𝓝 0) :=
  tendsto_iff_comap.2 (inf_le_right.trans (iInf_le _ d))

theorem eventually_batches {P : Batch L σ β γ C R → Prop}
    (h : ∀ᶠ S in stages L σ β γ C R, ∀ η Λ, ∀ᶠ h in comap (fun (h : σ → ℤ) j => (h j : Qbar)) (general σ), ∀ᶠ v in residuePlaces S, P ⟨S, η, shift Λ h, v⟩) : ∀ᶠ b in batchFilter L σ β γ C R, P b :=
  h.mono fun _ h => Eventually.of_forall (f := atTop) fun _ : ℕ => h _ _

theorem eventually_stages {P : Gauss.Stage (matrices L) n σ β γ C R → Prop} : (∀ᶠ b in batchFilter L σ β γ C R, P b.S) ↔ ∀ᶠ S in stages L σ β γ C R, P S := by
  simp only [batchFilter, eventually_bind, eventually_map, eventually_const]

theorem tendsto_side : Tendsto (·.S.X) (batchFilter L σ β γ C R) atTop := fun s m =>
  (eventually_stages (P := (·.X ∈ s))).2 (stages_side (Nat.hyperfilter_le_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_mem m)))

theorem tendsto_ratio : Tendsto (fun b => ((b.S.p : ℕ) : ℝ) / b.S.X ^ n) (batchFilter L σ β γ C R) atTop := fun _ m => eventually_stages.2 (stages_ratio.eventually_mem m)

theorem eventually_error_le (p : 0 < ε) : ∀ᶠ b in batchFilter L σ β γ C R, b.η ≤ ε := by
  simp only [batchFilter, eventually_bind, eventually_map, eventually_const]
  exact .of_forall fun _ => tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p

theorem computes_residuePlaces (S : Gauss.Stage (matrices L) n σ β γ C R) : Computes (residuePlaces S).toFilter S.𝕜.point := fun X Y θ =>
  (S.valued.choose_spec.2 X Y θ).mono_left (@Ultrafilter.of_le _ _ S.valued.choose_spec.1)

theorem eventually_spot {P : ∀ S : Gauss.Stage (matrices L) n σ β γ C R, Spot (matrices L) S.p → Prop} (h : ∀ S l, Computes l S.𝕜.point → ∀ᶠ v in l, P S v) :
    ∀ᶠ b in batchFilter L σ β γ C R, P b.S b.v := eventually_batches (.of_forall fun S _ _ => .of_forall fun _ => h S _ (computes_residuePlaces S))

theorem eventually_points {P : Gauss.Stage (matrices L) n σ β γ C R → (σ → Qbar) → Prop} (h : ∀ᶠ S in stages L σ β γ C R, ∀ᶠ x in general σ, P S x)
    (ε : ∀ S : Gauss.Stage (matrices L) n σ β γ C R, Spot (matrices L) S.p → Root S.p) :
    ∀ᶠ b in batchFilter L σ β γ C R, ∀ a i (J : Finset σ), P b.S ((ε b.S b.v).point (b.Λ.lift a i) (J.piecewise (b.Λ.u i) 0)) :=
  eventually_batches (h.mono fun S h _ Λ => (eventually_all.2 fun x : _ × Λ.H × Finset σ => eventually_point (residuePlaces S) h (ε S) Λ x.1 x.2.1 (x.2.2.piecewise (Λ.u x.2.1) 0)).mono
    fun _ h => (eventually_all.2 h).mono fun _ h a i J => h (a, i, J))

theorem eventually_right {P : Gauss.Stage (matrices L) n σ β γ C R → (σ → Qbar) → Prop} (h : ∀ S, ∀ᶠ x in general σ, P S x) :
    ∀ᶠ b in batchFilter L σ β γ C R, ∀ j k i, P b.S (b.S.right b.v b.Λ j k i) :=
  (eventually_points (.of_forall h) Gauss.Stage.root).mono fun _ h _ _ i => by simpa only [piecewise_univ] using! h _ i univ

theorem eventually_generic (card : Fintype.card σ + 1 = frank n) {P : FarPoint n → Prop} (h : ∀ᶠ x in generic (matrices L) n, P x) :
    ∀ᶠ b in batchFilter L σ β γ C R, ∀ a i (J : Finset σ), P (b.S.Y.point (b.v.ε.point (b.Λ.lift a i) (J.piecewise (b.Λ.u i) 0))) := by
  have cone := eventually_comap.1 ((tendsto_generic_smul (L := L) (x := Prod.fst (β := Qbarˣ)) tendsto_comap (·.2.ne_zero)).eventually h)
  have far : Tendsto (·.Y.g) (stages L σ β γ C R) (stableRecedingFilter n) := tendsto_stableRecedingFilter.2 ⟨(((tendsto_mul_recedingFilter γ).comp (tendsto_shrink_stableRecedingFilter.mono_right stableRecedingFilter_le)).comp
    (show Tendsto (·.X) (stages L σ β γ C R) atTop from fun _ m => stages_side (Nat.hyperfilter_le_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_mem m)))).congr (·.lattice.symm), .of_forall (·.Y.stable)⟩
  refine eventually_points (P := fun S x => P (S.Y.point x)) ((far.eventually (eventually_most _ cone)).mono fun S h => ?_) fun _ v => v.ε
  obtain ⟨c, ne, h⟩ := exists_chart card S.Y h
  exact h.mono fun x h => by simpa [ne] using! h (_, (Units.mk0 c ne)⁻¹) rfl

theorem eventually_left (card : Fintype.card σ + 1 = frank n) {P : FarPoint n → Prop} (h : ∀ᶠ x in generic (matrices L) n, P x) : ∀ᶠ b in batchFilter L σ β γ C R, ∀ ω, P (b.left ω) :=
  (eventually_generic card h).mono fun _ h ω => by simpa only [piecewise_univ] using! h _ ω.2 univ

theorem meets_of_defect_lt_min {d : GenericityCondition L n} {K} (x : Centre n 𝕜) (far : (p, x.g) ∈ d.S) (l : genericityDefect d.t.test (d.K ∪ K) 𝕜 x.g x.scale x.red < min d.δ 1) : x.Meets d := by
  unfold genericityDefect at l; split_ifs at l with inj
  · exact ⟨far, inj.mono fun _ => .inl, by clear * - l; grind⟩
  · simp at l

theorem stages_prime : Tendsto (·.p) (stages L σ β γ C R) cofinite := le_cofinite_iff_eventually_ne.2 fun p => (stages_ratio.eventually_gt_atTop (p : ℕ)).mono fun S l e =>
  l.not_ge ((div_le_self (by positivity) (one_le_pow₀ S.one_le)).trans_eq (congrArg (fun p : Nat.Primes => (p.1 : ℝ)) e))

theorem frequently_stages {P : Gauss.Stage (matrices L) n σ β γ C R → Prop} (h : ∀ (d : GenericityCondition L n), ∀ ε > 0, ∀ s : ℝ, ∀ᶠ X : ℝ in atTop, ∃ S, P S ∧ S.X = X ∧ s * S.X ^ n ≤ S.p ∧
    meanDefect d.t.test S (d.K ∪ ⋃ s, tsupport (d.t.test.label s).1) ≤ ε) : ∃ᶠ S in stages L σ β γ C R, P S := by
  classical
  have pos (d) (S : Gauss.Stage (matrices L) n σ β γ C R) : 0 ≤ 𝔼 x, fails d (S.Y.centre x) := expect_nonneg fun _ _ => by unfold fails; positivity
  have dir : Antitone fun d => comap (fun S : Gauss.Stage (matrices L) n σ β γ C R => 𝔼 x, fails d (S.Y.centre x)) (𝓝 0) := fun d e l => tendsto_iff_comap.1 <|
    squeeze_zero (pos d) (fun S => expect_le_expect fun x _ => by have := l _ _ (S.Y.centre x); unfold fails; grind) tendsto_comap
  intro no
  obtain ⟨_, a, _, b, e⟩ := mem_inf_iff_superset.1 no
  obtain ⟨_, ⟨U, u, lu⟩, _, v, e'⟩ := mem_inf_iff_superset.1 a
  obtain ⟨s, -, lv⟩ := (atTop_basis.comap _).mem_iff.1 v
  obtain ⟨d, b⟩ := (mem_iInf_of_directed dir.directed_ge _).1 b
  obtain ⟨ε, z, lb⟩ := (Metric.nhds_basis_closedBall.comap _).mem_iff.1 b
  obtain ⟨U₁, u₁, V, far, sub⟩ := mem_prod_iff.1 d.mem
  obtain ⟨p₁, large⟩ := (mem_cofinite.1 u₁ |>.image fun p => (p.1 : ℝ)).bddAbove
  have m := lt_min d.pos one_pos
  obtain ⟨X, ⟨⟨S, yes, eq, big, mean⟩, far⟩, mem⟩ := ((((h d _ (mul_pos z m) (s ⊔ (p₁ + 1))).and
    (((tendsto_mul_recedingFilter γ).comp (tendsto_shrink_stableRecedingFilter.mono_right stableRecedingFilter_le)) far)).natCast_atTop.filter_mono Nat.hyperfilter_le_atTop).and u).exists
  rw [← le_div_iff₀ (by have := S.one_le; positivity), max_le_iff] at big
  refine e ⟨e' ⟨lu (eq ▸ mem :  S.X ∈ U), lv big.1⟩, lb ?_⟩ yes
  rw [Set.mem_preimage, mem_closedBall_zero_iff, Real.norm_of_nonneg (pos ..)]
  refine le_of_mul_le_mul_right ((expect_mul ..).trans_le (le_trans (expect_le_expect fun x _ => ?_) mean)) m
  unfold fails; split_ifs with k
  · exact (zero_mul _).trans_le (flaw_mem_Icc ..).1
  exact (one_mul _).trans_le (not_lt.1 (mt (meets_of_defect_lt_min (S.Y.centre x) (sub ⟨by_contra fun k => by
    linarith [large ⟨_, k, rfl⟩, big.2.trans (div_le_self (by positivity) (one_le_pow₀ S.one_le))], show S.Y.g ∈ V by rwa [S.lattice, eq]⟩)) k))

variable (L) in
theorem exists_batches (card : Fintype.card σ + 1 = frank n) (cell : β ∈ 𝓝 1) : ∃ γ ∈ linearGL n, absDet γ = 1 ∧ ∃ C > 0, ∀ (d : GenericityCondition L n) (B), ∀ ε > 0, ∀ᶠ R in atTop,
    ∃ᶠ b in batchFilter L σ (β ∩ FormsAsCovers.Blur.True.special n) γ C R, ∃ bad : Finset (b.S.grid.P × (σ → Fin b.S.B)), (bad.dens : ℝ) ≤ ε ∧ ∀ j k, (j, k) ∉ bad →
      (b.S.Y.centre (b.S.grid.dir j)).Meets d ∧ (b.S.Z.centre (b.S.grid.slide j k)).Meets d ∧
        Linked (b.S.Y.centre (b.S.grid.dir j)) (b.S.Z.centre (b.S.grid.slide j k)) (β ∩ FormsAsCovers.Blur.True.special n) B := by
  classical
  obtain ⟨γ, lin, det, C, C0, h⟩ := eventually_stage (matrices L) card cell
  refine ⟨γ, lin, det, C, C0, fun d B ε z => ?_⟩
  obtain ⟨U, u, V, v, sub⟩ := mem_prod_iff.1 d.mem
  have m := lt_min d.pos one_pos
  have wide (d : GenericityCondition L n) (s) : tsupport (d.t.test.label s).1 ⊆ d.K ∪ ⋃ s, tsupport (d.t.test.label s).1 := fun _ m => .inr (Set.mem_iUnion_of_mem s m)
  have compact (d : GenericityCondition L n) := d.compact.union (isCompact_iUnion fun s => (d.t.test.label s).1.hasCompactSupport)
  obtain ⟨η, q, h⟩ := h d.t.test (wide d) (compact d) V v B _ (mul_pos z m)
  refine h.mono fun R h => ?_
  have often := frequently_stages (L := L) (σ := σ) (β := β ∩ FormsAsCovers.Blur.True.special n) (γ := γ) (C := C) (R := R) (P := fun S => S.Y.g ∈ V ∧ S.Z.g ∈ V ∧ (∀ j k, (S.grid.cross j k).Apart B) ∧
      (meanDefect d.t.test S (d.K ∪ ⋃ s, tsupport (d.t.test.label s).1) ≤ 24 * η → 𝔼 j, S.flaws d.t.test (d.K ∪ ⋃ s, tsupport (d.t.test.label s).1) j ≤ ε * min d.δ 1))
    fun e δ z s => (h _ (wide e) (compact e) (min η (δ / 24)) (by positivity) (min_le_left ..) s).mono fun X ⟨S, a, b, c⟩ => ⟨S, c, a, b.1, by linarith [b.2, min_le_right η (δ / 24)]⟩
  refine mt (eventually_stages (P := fun S => ¬∃ bad : Finset (S.grid.P × (σ → Fin S.B)), (bad.dens : ℝ) ≤ ε ∧ ∀ j k, (j, k) ∉ bad → (S.Y.centre (S.grid.dir j)).Meets d ∧
    (S.Z.centre (S.grid.slide j k)).Meets d ∧ Linked (S.Y.centre (S.grid.dir j)) (S.Z.centre (S.grid.slide j k)) (β ∩ FormsAsCovers.Blur.True.special n) B)).1 ?_
  refine (often.and_eventually ((stages_prime.eventually_mem u).and ((stages_fails ⟨d.t, _, compact d, _, univ_mem, η, q⟩).eventually_le_const q))).mono ?_
  rintro S ⟨⟨a, b, apart, mean⟩, mem, few⟩
  replace mean := mean <| (expect_le_expect (g := fun x => η + fails ⟨d.t, _, compact d, _, univ_mem, η, q⟩ (S.Y.centre x)) fun x _ => by
    unfold fails; split_ifs with k
    · rw [add_zero]; exact (ite_eq_left k.inj).trans_le (min_le_of_left_le (max_le (sub_le_iff_le_add'.2 k.le) q.le))
    · exact le_add_of_nonneg_of_le q.le (flaw_mem_Icc ..).2).trans (by rw [expect_add_distrib, Fintype.expect_const]; linarith)
  refine ⟨univ.filter (min d.δ 1 ≤ S.flaws d.t.test (d.K ∪ ⋃ s, tsupport (d.t.test.label s).1) ·),
    le_of_mul_le_mul_right (le_trans ?_ mean) m, fun j k out => ?_⟩
  · rw [nnratCast_dens, Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div, ← nsmul_eq_mul]; gcongr
    exact (card_nsmul_le_sum _ _ _ fun _ m => (mem_filter.1 m).2).trans (sum_le_univ_sum_of_nonneg fun _ => add_nonneg (flaw_mem_Icc ..).1 (flaw_mem_Icc ..).1)
  rw [mem_filter_univ, not_le] at out
  have link := S.grid.link j k
  refine ⟨meets_of_defect_lt_min _ (sub ⟨mem, a⟩) (lt_of_add_lt_of_nonneg_left out (flaw_mem_Icc ..).1), meets_of_defect_lt_min _ (sub ⟨mem, b⟩) (lt_of_add_lt_of_nonneg_right out (flaw_mem_Icc ..).1),
    _, S.grid.mem j k, _, link, S.lifts j k, apart j k, ?_⟩
  obtain ⟨_, agree, -⟩ := link.first
  change S.Y.scale * _ = S.Z.scale
  rw [S.scale_left, S.scale_right, agree.density_eq, S.lattice, ← density_shrink (one_pos.trans_le S.one_le)]; simp [density, det, link.det]

end FormsAsCovers.Blur.Thick.Lines
