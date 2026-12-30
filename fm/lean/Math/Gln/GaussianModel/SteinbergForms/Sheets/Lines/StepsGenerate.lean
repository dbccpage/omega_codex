import Gln.GaussianModel.SteinbergForms.Sheets.Lines.NonconstantLine
import Gln.GaussianModel.SteinbergForms.ConstantLabels.GroundFields
import Gln.GaussianModel.SteinbergRankThree.Line.Dilation.Main
import Gln.GaussianModel.SteinbergRankThree.Line.Box.Main
import Gln.GaussianModel.MaassForms.TwoLegs.Main
import Gln.GaussianModel.Foundations.Integers.Main

noncomputable section
namespace SteinbergForms.Sheets.Lines
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Maass.Legs Maass.Legs.Exact SteinbergRankThree Filter Topology MeasureTheory Set
open SteinbergRankThree.Line.Stretch (marked dial)

variable {L L' : Lin} [World L] [World L'] {A : ℝ → L.Sub Unit} {t : ℝ}

theorem ae_continuousAt (m : Monotone A) : ∀ᵐ t, ContinuousAt A t := by
  filter_upwards [(rk_strictMono.monotone.comp m).countable_not_continuousAt.ae_notMem volume] with t c
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun r => ?_) (tendsto_iff_dist_tendsto_zero.1 (not_not.1 c)))
  obtain l | l := le_total r t
  exacts [by rw [dist_of_le (m l), dist_comm]; exact le_abs_self _, by rw [dist_comm, dist_of_le (m l)]; exact le_abs_self _]

theorem map_step {F : SubField L} (ξ : PartialFieldEmb F L') {u : Label L ℝ} {v : Label L' ℝ} {B V} (w : u.IsUniform) (p : u.In F.toClass) (e : ∀ U, ξ (u U) = v U)
    {T} (o : u.In (On T)) (off : ∀ t, On Tᶜ (A t)) (a : Monotone A) (b : Monotone B) (h : u.HasIntegral A V) (k : v.HasIntegral B (ξ V)) (m : F V)
    (i : t ∈ Ioo 0 1) (c : ContinuousAt A t) : F (A t) ∧ ξ (A t) = B t := by
  let C (t) := ⨆ r : {r // r ≤ t ∧ F (A r)}, A r
  have eq (t) (m : F (A t)) : C t = A t := (iSup_le (a ·.2.1)).antisymm (le_iSup (fun r : {r // r ≤ t ∧ F (A r)} => A r) ⟨t, le_rfl, m⟩)
  have int : u.HasIntegral C _ := Label.hasIntegral_of_monotone (fun _ _ l => iSup_mono' fun r => ⟨⟨r, r.2.1.trans l, r.2.2⟩, le_rfl⟩) fun _ => o.off (on_iSup fun _ => off _)
  have mem := (h.mem_iff p).1 m
  rw [(int.eq_iff h).2 (mem.mono eq)] at int
  have same := ((int.value' (.ofPEmb ξ.toPartialRankEmbedding le_rfl ξ.map_perm) F.closed p e fun _ => F.iSup_mem (·.2.2)).eq_iff k).1 rfl
  rw [Label.law_eq_of_rk_eq (u := u) fun U => e U ▸ ξ.rk_eq (p U)] at same
  have dense := Measure.dense_of_ae (μ := volume) ((ae_restrict_iff' measurableSet_Ioc).1 (w ▸ mem.and same))
  have side {x y} (p : 0 ≤ x) (l : x < y) (q : y ≤ 1) (m : t ∈ Icc x y) : ∃ᶠ r in 𝓝 t, r ∈ Ioo x y ∧ F (A r) ∧ ξ (A r) = B r := by
    refine (mem_closure_iff_frequently.1 (closure_minimal (dense.open_subset_closure_inter isOpen_Ioo) isClosed_closure ((closure_Ioo l.ne).ge m))).mono fun r h => ?_
    have := h.2 ⟨p.trans_lt h.1.1, h.1.2.le.trans q⟩
    exact ⟨h.1, this.1, eq r this.1 ▸ this.2⟩
  have left := side le_rfl i.1 i.2.le ⟨i.1.le, le_rfl⟩
  have f : F (A t) := (F.closed _).mem_of_frequently_of_tendsto (left.mono fun _ h => h.2.1) c
  refine ⟨f, le_antisymm ?_ ?_⟩ <;> refine excess_eq_zero₂.1 (le_antisymm (le_of_forall_gt fun ε p => ?_) (exc_nonneg ..))
  · obtain ⟨r, h, d⟩ := (left.and_eventually (Metric.tendsto_nhds.1 c ε p)).exists
    grw [← b h.1.2.le, ← h.2.2, ξ.exc_apply_apply f h.2.1, excess_le_dist₂]; rwa [dist_comm]
  · obtain ⟨r, h, d⟩ := ((side i.1.le i.2 le_rfl ⟨le_rfl, i.2.le⟩).and_eventually (Metric.tendsto_nhds.1 c ε p)).exists
    grw [b h.1.1.le (a := t), ← h.2.2, ξ.exc_apply_apply h.2.1 f, excess_le_dist₂]; exact d

variable {O : Origin} (X : Marked ℚ O.L) (a : ℚ) {s D : ℝ} {Y : O.L.Sub Unit}

abbrev rational {τ} (W : AllFields τ L) := (W.wide (algebraMap ℚ Qbar)).toMatrices

theorem value_flows (u : Dial O.L) (top : X a = ⊤) (o : ∀ b, On u.sitesᶜ (X b)) : let V t := value (rational O.W) u X (Real.exp t) a
    (∀ t, O.codes.Θ.field (V t) ∧ ∀ z, O.codes.Θ.cover.act z (V t) = V (t + Flow.line.pos z)) ∧ ((∃ t, ¬Neutral (V t)) → O.codes.Θ.field ≤ fieldOf V) := by
  intro V
  have code := Flowing.isTwisted_value (X := ⟨(X <| a + ·), X.finite.preimage (add_right_injective a).injOn, fun _ => X.neutral _⟩) (frob := 1) (ExactLines.out _)
    (factors O.W (D := O.codes.Θ.primes) (fun _ => by rw [O.codes.primes_eq]) (algebraMap ℚ Qbar)) u (by simpa) (fun _ => o _) (fun _ => Subsingleton.elim ..) (.of_forall fun p => by
      have this (v) (m : v ∈ primesAbove ℚ p) : Ideles.pnorm v = p ∧ v.asIdeal = .span {(p.1 : NumberField.RingOfIntegers ℚ)} := by
        rw [primesAbove, Finite.mem_toFinset] at m
        obtain ⟨f, _, l, e⟩ := exists_pnorm_eq_pow m
        rw [show f = 1 by simp at l; omega, pow_one] at e
        obtain ⟨J, h⟩ := Ideal.dvd_span_singleton.2 m
        have := congr(Ideal.absNorm $h)
        rw [map_mul, show v.asIdeal.absNorm = _ from e, Ideal.absNorm_span_natCast] at this
        simp [NumberField.RingOfIntegers.rank, p.2.ne_zero] at this
        simp [e, h, this]
      exact ⟨(Finset.card_le_one.2 fun v a w b => IsDedekindDomain.HeightOneSpectrum.ext ((this v a).2.trans (this w b).2.symm)).trans one_le_two,
        fun v m => (this v m).1 ▸ Fields.isFrob_pnorm v⟩)
  replace code : Flowing.IsTwisted O.codes.Θ.primes 1 fun _ : ℚ ≃ₐ[ℚ] ℚ => V := by
    convert code using 3 with _ t
    exact (Box.value_affine (ExactLines.out _) u (Real.exp_pos t) top one_ne_zero (by simp)).symm
  constructor
  · obtain ⟨⟨Z, N⟩, mem, moves⟩ := (code.eventually_mem.and (code.eventually_moves code)).exists
    have act (z t) : N.act z (V t) = V (t + Z.pos z) := (moves z).elim fun _ h => h.1 1 t
    have field (t) := N.fixed (mem 1 t) fun z e => by rw [act, e, add_zero]
    obtain ⟨f, r⟩ := exists_restricts N O.codes.Θ.cover N.le
    exact fun t => ⟨field t, r.surjective.forall.2 fun z => by rw [r.act_eq z (field t), r.pos_eq, act]⟩
  rintro ⟨t, n⟩
  obtain ⟨Ω, c⟩ := exists_isClosure O.codes.Θ
  exact ((fieldOfIntegers.2 _ O.codes.Θ).2.1.between code.isCode ⟨Flow.real _ t, by simpa only [Flow.pos_real]⟩ c).1.trans
    (SubField.adjoin_comp_le (k := constants _) (A := V) _)

structure IsStep (s D : ℝ) (Y : O.L.Sub Unit) : Prop where
  s_pos : 0 < s
  D_pos : 0 < D
  mem : O.codes.Θ.field Y
  eq (S : O.Stretch) (z) : S.leg O.codes.Θ.cover (O.codes.Θ.cover.act z Y) = step (rational S.W) (marked S.Λ X) (Flow.line.exp z * s) a (Flow.line.exp z * D)
  near : ∀ δ > 0, ∃ γ > 0, ∀ (S : O.Stretch), ∀ q > 0,
    exc (step (rational S.W) (marked S.Λ X) (q * s) a (q * (D + γ))) (step (rational S.W) (marked S.Λ X) (q * s) a (q * (D - γ))) ≤ δ

variable {X a}

theorem IsStep.act (h : IsStep X a s D Y) (z) : IsStep X a (Flow.line.exp z * s) (Flow.line.exp z * D) (O.codes.Θ.cover.act z Y) :=
  have p : 0 < Flow.line.exp z := Real.exp_pos _
  ⟨mul_pos p h.s_pos, mul_pos p h.D_pos, O.codes.Θ.cover.act.mem z h.mem, fun S y => by
    rw [← O.codes.Θ.cover.act.mul_apply _ _ h.mem, h.eq]; congr 1 <;> simp [Flow.exp, Real.exp_add] <;> ring, fun δ q =>
    let ⟨γ, r, k⟩ := h.near δ q
    ⟨_, mul_pos p r, fun S q l => by simpa only [← mul_add, ← mul_sub, ← mul_assoc] using k S _ (mul_pos l p)⟩⟩

theorem nonempty_stretch (O : Origin) : Nonempty O.Stretch := by
  obtain ⟨L, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => O.L) (fun n => Nat.succPNat n) Nat.hyperfilter_le_atTop (by simp; intro; positivity)
  exact ⟨⟨hyperfilter ℕ, Nat.succPNat, (tendsto_add_atTop_nat 1).mono_left Nat.hyperfilter_le_atTop, L, Λ⟩⟩

theorem exists_dial (X : Marked ℚ L) : ∃ u : Dial L, ∀ b, On u.sitesᶜ (X b) := by
  obtain ⟨T, -, c, o⟩ := X.exists_on (R := univ) fun b => (exists_on (X b)).elim fun _ h => On.mono h.2 (subset_univ _)
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  obtain ⟨u, R, law, n, cR, d, on⟩ := exists_neutral_label (L := L) (volume.restrict (Ioc (0 : ℝ) 1)) (S := T) c
  exact ⟨⟨u, law, n, R, cR, on⟩, fun b => On.mono (o b) d.subset_compl_right⟩

theorem isStep (top : X a = ⊤) (n : X.support.Nonempty) (r : ℝ) (i : t ∈ Ioo 0 1) : let A t := step (rational O.W) X (Real.exp r) a (t * (Real.exp r * X.support.card))
    ContinuousAt A t → IsStep X a (Real.exp r) (t * (Real.exp r * X.support.card)) (A t) := by
  intro A c
  obtain ⟨u, o⟩ := exists_dial X
  have flows := (value_flows X a u top o).1
  have pos : 0 < Real.exp r * X.support.card := by positivity
  have mono : Monotone A := step_mono.comp (monotone_id.mul_const pos.le)
  let N := O.codes.Θ.cover
  have key (S : O.Stretch) (z) {t} (i : t ∈ Ioo 0 1) (c : ContinuousAt A t) : N.field (A t) ∧ S.leg N (N.act z (A t)) =
      step (rational S.W) (marked S.Λ X) (Flow.line.exp z * Real.exp r) a (Flow.line.exp z * (t * (Real.exp r * X.support.card))) := by
    have p : 0 < Flow.line.exp z * Real.exp r := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have e : S.leg N (N.act z (value (rational O.W) u X (Real.exp r) a)) = _ := (S.stretches N (N.act.mem z (flows r).1)).unique <|
      (Line.Stretch.to_value S.Λ O.W (algebraMap ℚ Qbar) u X p top o).congr <| .of_forall fun t => by
        simp only [N, (flows _).2]; congr 1; simp [Flow.exp, Real.exp_add, Real.exp_log]; ring
    have int := hasIntegral_value (X := marked S.Λ X) (rational S.W) (dial S.Λ u) a (fun b => SitedFieldEmbedding.on _ (o b)) p
    rw [← e, Line.Stretch.support_marked] at int
    rw [mul_left_comm, ← mul_assoc (Flow.line.exp z)]
    exact map_step ((S.leg N).comp (N.act z) fun _ _ _ => N.act.mem z) (v := (dial S.Λ u).toLabel) u.uniform (fun U => N.act.constants_le (u.neutral U))
      (fun U => (congrArg _ (N.act.const z (u.neutral U))).trans ((S.stretches N).const (u.neutral U))) u.on (fun _ => on_step o) mono
      (step_mono.comp (monotone_id.mul_const (by positivity))) (hasIntegral_value _ u a o (Real.exp_pos r)) int (flows r).1 i c
  obtain ⟨S₀⟩ := nonempty_stretch O
  refine ⟨Real.exp_pos r, mul_pos i.1 pos, (key S₀ 1 i c).1, fun S z => (key S z i c).2, fun δ p => ?_⟩
  obtain ⟨ρ, q, near⟩ := Metric.eventually_nhds_iff.1 ((Metric.tendsto_nhds.1 c _ (half_pos p)).and (Ioo_mem_nhds i.1 i.2))
  obtain ⟨γ, ⟨c₁, c₂⟩, g, l⟩ := (Measure.dense_of_ae (((measurePreserving_add_left volume t).quasiMeasurePreserving.ae (ae_continuousAt mono)).and
    ((Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae (ae_continuousAt mono)))).exists_between q
  have n₁ := @near (t + γ) (by simpa [abs_of_pos g]); have n₂ := @near (t - γ) (by simpa [abs_of_pos g])
  refine ⟨_, mul_pos g pos, fun S q l => ?_⟩
  have k₁ := key S (Flow.line.real q.log) n₁.2 c₁; have k₂ := key S (Flow.line.real q.log) n₂.2 c₂
  rw [Flow.exp_real, Real.exp_log l] at k₁ k₂
  rw [← add_mul, ← sub_mul, ← k₁.2, ← k₂.2, PartialRankEmbedding.exc_apply_apply _ (N.act.mem _ k₁.1) (N.act.mem _ k₂.1), PartialRankEmbedding.exc_apply_apply _ k₁.1 k₂.1]
  linarith [excess_le_dist₂ (A (t + γ)) (A (t - γ)), dist_triangle_right (A (t + γ)) (A (t - γ)) (A t), n₁.1, n₂.1]

theorem exists_steps (O : Origin) : ∃ (X : Marked ℚ O.L) (a : ℕ) (G : Type) (_ : Countable G) (A : G → O.L.Sub Unit), X a = ⊤ ∧
    (∀ b ∈ X.support, ∃ n : ℕ, n = b) ∧ (constants O.L).adjoin A = O.codes.Θ.field ∧ ∀ g, ∃ s D, IsStep X a s D (A g) := by
  obtain ⟨X, a, s, u, top, nat, p, o, moving⟩ := exists_moving O
  let A (Y : {Y // ∃ s D, IsStep X a s D Y}) := Y.1
  have n : X.support.Nonempty := Finset.card_ne_zero.1 fun e => moving (rk_eq_zero.1 ((rk_value (𝓜 := rational O.W) u o p top).trans (by simp [Marked.mean, Finset.card_eq_zero.1 e])) ▸ Neutral.bot)
  have le : O.codes.Θ.field ≤ (constants O.L).adjoin A := ((value_flows X a u top o).2 ⟨s.log, by simpa only [Real.exp_log p]⟩).trans <|
    SubField.adjoin_le_adjoin fun r => ((hasIntegral_value _ u _ o (Real.exp_pos r)).mem_iff fun U => SubField.adjoin_const (u.neutral U)).2 <| by
      filter_upwards [u.uniform.ae_mem, u.uniform ▸ ae_restrict_of_ae (ae_continuousAt ((step_mono (𝓜 := rational O.W) (X := X) (s := Real.exp r) (a := a)).comp
        (monotone_id.mul_const (a := Real.exp r * X.support.card) (by positivity))))] with t i c
      exact SubField.adjoin_self _ A ⟨_, _, _, isStep top n r i c⟩
  choose G c mem using fun r : ℚ => SubField.adjoin_countable (le (SubField.adjoin_self (constants _) O.codes.Θ.A r))
  refine ⟨X, a, ⋃ r, G r, (countable_iUnion c).to_subtype, (A ·), top, nat, le_antisymm (SubField.adjoin_le.2 ⟨le_sup_left, fun ⟨⟨_, _, _, h⟩, _⟩ => h.mem⟩) ?_, (·.1.2)⟩
  exact (SubField.adjoin_dense Rat.denseRange_cast O.codes.Θ.uniformContinuous.continuous).ge.trans (SubField.adjoin_le_adjoin fun r =>
    SubField.adjoin_comp_le (A := fun g : ⋃ r, G r => A g) (inclusion (subset_iUnion G r)) (mem r))

end SteinbergForms.Sheets.Lines
