import Gln.GaussianModel.Foundations.Motives.GaloisCurves.RegularTwists
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.DivisorCopies
import Gln.GaussianModel.Foundations.Integers.ExtensionPlaces

noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Lin.Sub Sheaf Places MeasureTheory Filter Topology Set Integers
variable {L : Lin} [World L] [Sheaves L] [Places L] {J E : L.Place → ℝ} {ι : Type} [Finite ι] {Z : Flow}

theorem tendsTo_unique {I} (h : TendsTo I J) (k : TendsTo I E) : J =ᵐ[volume] E := by
  have m : TendsTo I (J ⊓ E) := by simpa using h.sup k
  exact ((integral_eq_iff_of_ae_le m.integrable h.integrable (.of_forall fun _ => inf_le_left)).1 (tendsto_nhds_unique m.height h.height)).symm.trans
    ((integral_eq_iff_of_ae_le m.integrable k.integrable (.of_forall fun _ => inf_le_right)).1 (tendsto_nhds_unique m.height k.height))

variable (L) in
class Saturated : Prop where
  out {J : L.Place → ℝ} : Divisible J → ∃ V, 0 ≤ V ∧ order V =ᵐ[volume] J

theorem CopiesDivisors.saturated (c : CopiesDivisors L) (s : (Neutral : Class L).HasSwaps) : Saturated L := ⟨fun {J} j => by
  wlog p : 0 ≤ J generalizing J
  · have e : J =ᵐ[volume] J ⊔ 0 := j.regular.nonneg.mono fun _ h => (max_eq_left h).symm
    exact (this (j.congr e) le_sup_right).imp fun _ h => ⟨h.1, h.2.trans e.symm⟩
  obtain ⟨L', _, φ, u, k, s', -, h⟩ := exists_divisors L
  obtain ⟨pos, deg, h, -⟩ := h J j
  obtain ⟨I, t⟩ := j.regular
  choose q e using fun n => exists_pres (I n)
  obtain ⟨V, H⟩ := c φ k (s' s) (-u J j) (α := ℕ) fun
    | 0 => ⟨Unit, ⊤, fun _ => none⟩
    | 1 => ⟨Unit ⊕ Unit, ker (.fst - .snd), Sum.elim (fun _ => none) fun _ => some 0⟩
    | n + 2 => ⟨_, (q n).X.map (.pair (1 : Mat (q n).κ (q n).κ) (q n).f), Sum.elim (fun i => some (-(q n).V i)) fun _ => none⟩
  have el {α β γ δ : Type} (f : α → γ) (g : β → γ) (F : γ → δ) : (fun i => F (Sum.elim f g i)) = Sum.elim (fun a => F (f a)) fun b => F (g b) := Sum.comp_elim ..
  have a : ddeg V = -∫ v, J v := by simpa [deg] using H 0
  have b : ddeg (V ⊓ 0) = -∫ v, J v := by
    have := H 1
    simp only [el _ _ (Option.elim · V id), el _ _ (Option.elim · (-u J j) φ.div), Hom.map_comap, Lax.map_bot, Degrees.vol_diagonal] at this
    exact this.trans (show ddeg _ = _ by simp [inf_of_le_left (neg_nonpos.2 (pos p)), deg])
  have same : GaussianFoundations.Large.Same V (V ⊓ 0) := by simp [GaussianFoundations.Large.Same, abs_of_nonneg (sub_nonneg.2 (inf_le_left : V ⊓ 0 ≤ V)), a, b]
  have n : 0 ≤ -(V ⊓ 0) := neg_nonneg.2 inf_le_right
  refine ⟨_, n, tendsTo_unique ⟨integrable_order _, .of_forall (order_nonneg _), t.cork, squeeze_zero (by simp) (fun m => ?_) t.lenMod,
    by simpa [integral_order n, b] using t.height⟩ t⟩
  have := H (m + 2)
  simp only [el _ _ (Option.elim · V id), el _ _ (Option.elim · (-u J j) φ.div)] at this
  rw [← e, lenMod_pres n, sub_le_comm]
  exact (h _).trans (this.symm.trans (GaussianFoundations.Large.Same.vol_eq (by simpa) _)).le⟩

theorem Regular.of_dominated {F : ℕ → L.Place → ℝ} (h : ∀ n, Regular (F n)) (i : Integrable J) (l : ∀ n, F n ≤ᵐ[volume] J)
    (t : ∀ᵐ v, Tendsto (F · v) atTop (𝓝 (J v))) : Regular J := by
  refine .of_tendsto h i ((h 0).nonneg.trans (l 0)) ?_
  rw [← integral_zero L.Place ℝ (μ := volume)]
  refine tendsto_integral_of_dominated_convergence J (fun n => (i.sub (h n).integrable).abs.1) i (fun n => ?_)
    (t.mono fun v t => by simpa using (t.const_sub (J v)).abs)
  filter_upwards [l n, (h n).nonneg] with v a b using by simpa [abs_of_nonneg (sub_nonneg.2 a)]

variable [Saturated L] (D : PrimeDivisors L Nat.Primes) (p : Nat.Primes)

@[reducible] def parts : MeasurableSpace L.Place where
  MeasurableSet' S := MeasurableSet S ∧ Divisible (S.indicator (order (D.div p)))
  measurableSet_empty := ⟨.empty, by rw [indicator_empty]; exact .zero⟩
  measurableSet_compl S h := by
    obtain ⟨V, n, e⟩ := Saturated.out h.2
    have d := D.div_nonneg p
    have q := sub_nonneg.2 (inf_le_left : D.div p ⊓ V ≤ _)
    refine ⟨h.1.compl, (divisible_order q).congr ?_⟩
    filter_upwards [e, order_inf d n, order_add q (le_inf d n)] with v a b c
    rw [sub_add_cancel, b, a, min_eq_right (indicator_le_self' (s := S) (fun v _ => order_nonneg (D.div p) v) v)] at c
    rw [indicator_compl, Pi.sub_apply]; linarith
  measurableSet_iUnion S h := by
    have m := MeasurableSet.iUnion fun n => (h n).1
    refine ⟨m, fun c q => .of_dominated (F := partialSups fun n => c • (S n).indicator (order (D.div p))) (fun n => ?_)
      (((integrable_order _).indicator m).smul c) (fun n => .of_forall ?_) (.of_forall fun v => ?_)⟩
    · exact Finset.sup'_induction Finset.nonempty_Iic _ (fun _ a _ b => a.sup b) fun n _ => (h n).2 c q
    all_goals have le n : partialSups (fun n => c • (S n).indicator (order (D.div p))) n ≤ c • (⋃ n, S n).indicator (order (D.div p)) :=
      partialSups_le _ _ _ fun k _ => smul_le_smul_of_nonneg_left (indicator_le_indicator_of_subset (subset_iUnion S k) (order_nonneg _)) q
    · exact le n
    obtain ⟨k, e⟩ : ∃ k, (⋃ n, S n).indicator (order (D.div p)) v = (S k).indicator (order (D.div p)) v := by
      by_cases! e : ∃ k, v ∈ S k
      exacts [e.imp fun k h => by simp [h, e], by simp [e]]
    exact tendsto_atTop_of_eventually_const (i₀ := k) fun n l => (le n v).antisymm
      ((congrArg (c * ·) e).trans_le (le_partialSups_of_le (fun n => c • (S n).indicator (order (D.div p))) l v))

variable {D p} in
theorem parts_congr {S T : Set L.Place} (h : MeasurableSet[parts D p] S) (m : MeasurableSet T) (e : S =ᵐ[placesOver D p] T) : MeasurableSet[parts D p] T := by
  refine ⟨m, h.2.congr (((ae_withDensity_iff (measurable_order _).ennreal_ofReal).1 e.mem_iff).mono fun v h => ?_)⟩
  classical
  obtain z | z := (order_nonneg (D.div p) v).eq_or_lt
  exacts [by simp [indicator, ← z], if_congr (h (by simpa)) rfl rfl]

theorem parts_tail (F : L.Sheaf ι) : Measurable[parts D p] (share F) := by
  have lt {t} (l : sheafCorank F < t) : MeasurableSet[parts D p] {v | t < share F v} := by
    have m : MeasurableSet {v | t < share F v} := measurableSet_lt measurable_const (continuous_share F).measurable
    refine ⟨m, fun c q => ?_⟩
    have e : ∀ᵐ v, (c • {v | t < share F v}.indicator (order (D.div p))) v = if 0 < quantile F t v then c * order (D.div p) v else 0 := by
      filter_upwards [ae_tail_zero F, ae_lt_quantile_iff F] with v a b using by simp [indicator, b t l 0 le_rfl, a]
    refine .of_dominated (fun n => (divisible_order (D.div_nonneg p) c q).inf ((regular_quantile l).nsmul n)) (((integrable_order _).indicator m).smul c)
      (fun n => e.mono fun v e => ?_) (e.mono fun v e => ?_) <;> rw [e] <;> obtain z | z := (quantile_nonneg F t v).eq_or_lt
    · simp [← z]
    · simp [z]
    · simp [← z, mul_nonneg q (order_nonneg _ v)]
    · exact tendsto_nhds_of_eventually_eq (((tendsto_natCast_atTop_atTop.atTop_mul_const z).eventually_ge_atTop (c * order (D.div p) v)).mono (by simp [z]))
  refine measurable_of_Ioi fun t => ?_
  obtain l | l := lt_or_ge t (sheafCorank F)
  · rw [eq_univ_of_forall (s := share F ⁻¹' Ioi t) fun v => l.trans_le (cork_le_share_apply F v)]; exact .univ
  convert MeasurableSet.iUnion fun q : {q : ℚ // t < q} => lt (l.trans_lt q.2)
  ext v; simpa using ⟨exists_rat_btwn, fun ⟨_, a, b⟩ => a.trans b⟩

theorem parts_dist (X Y : L.Sub ι) : Measurable[parts D p] fun v : L.Place => dist (val v X) (val v Y) := by
  obtain ⟨B, b, t⟩ := mem_closure_iff_seq_limit.1 (Degrees.dense.prod Degrees.dense (X, Y))
  refine @measurable_of_tendsto_metrizable _ _ (parts D p) _ _ _ _ (fun n v => dist (val v (B n).1) (val v (B n).2)) _ (fun n => ?_)
    (tendsto_pi_nhds.2 fun v => .dist (((val v).continuous.tendsto X).comp t.fst_nhds) (((val v).continuous.tendsto Y).comp t.snd_nhds))
  convert (((parts_tail D p (sheaf (B n).1 ⊔ sheaf (B n).2)).const_sub (Nat.card ι)).const_mul 2).sub_const (rk (B n).1 + rk (B n).2) using 2
  rw [share_sup _ (b n).1 (b n).2]; ring

theorem parts_iUnion {I : Type*} [Nonempty I] {U : I → Set L.Place} (o : ∀ i, IsOpen (U i)) (m : ∀ i, MeasurableSet[parts D p] (U i)) :
    MeasurableSet[parts D p] (⋃ i, U i) := by
  classical
  obtain ⟨S, s, c, h⟩ := (placesOver D p).exists_ae_subset_biUnion_countable (C := range U) (forall_mem_range.2 fun i => (m i).1)
  have k : MeasurableSet[parts D p] (⋃₀ S) := .sUnion c fun _ t => by obtain ⟨i, rfl⟩ := s t; exact m i
  refine parts_congr k (isOpen_iUnion o).measurableSet (ae_eq_of_subset_of_measure_ge (sUnion_mono s) ?_ k.1.nullMeasurableSet (measure_ne_top _ _))
  rw [iUnion_eq_iUnion_finset]
  exact placesOver_iUnion_le D p (U := fun t : Finset I => ⋃ i ∈ t, U i) (fun _ => isOpen_biUnion fun i _ => o i) (Monotone.directed_le fun _ _ l => biUnion_subset_biUnion_left l) fun t =>
    measure_mono_ae (((eventually_all_finset t).2 fun i _ => h _ ⟨i, rfl⟩).mono fun v h m => let ⟨i, a, b⟩ := mem_iUnion₂.1 m; h i a b)

theorem parts_periods {F : Galois.SubField L} (ρ : Acts Z F) {S : Set Z} (s : IsCompact S) : MeasurableSet[parts D p] {v | ∃ u ∈ S, u ∈ ρ.periods v} := by
  have one {ι : Type} [Finite ι] {B : L.Sub ι} (b : F B) : MeasurableSet[parts D p] {v : L.Place | ∃ u ∈ S, val v (ρ u B) = val v B} := by
    obtain ⟨C, l, c, d⟩ := s.isSeparable.exists_countable_dense_subset
    convert MeasurableSet.iInter fun q : {q : ℚ // (0 : ℝ) < q} => .biUnion c fun u _ => parts_dist D p (ρ u B) B (measurableSet_Iio (a := (q.1 : ℝ)))
    ext v
    have k : Continuous fun u => dist (val v (ρ u B)) (val v B) := ((val v).continuous.comp (ρ.continuous b)).dist continuous_const
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    refine ⟨fun ⟨u, m, e⟩ q => (mem_closure_iff.1 (d m) _ (isOpen_lt k (continuous_const (y := (q.1 : ℝ)))) (by simpa [e] using q.2)).imp fun _ => And.symm, fun h => ?_⟩
    by_contra! n
    obtain ⟨a, a0, n⟩ := s.exists_forall_le' k.continuousOn fun u m => dist_pos.2 (n u m)
    obtain ⟨q, q0, q1⟩ := exists_rat_btwn a0
    obtain ⟨u, m, h⟩ := h ⟨q, q0⟩
    exact (n u (l m)).not_gt (lt_trans h q1)
  let I := Σ n, {B : L.Sub (Fin n) // F B}
  have mem (t : Finset I) : F (sigma fun i : t => i.1.2.1) := F.sigma fun i => i.1.2.2
  have iff (t : Finset I) (v : L.Place) u : val v (ρ u (sigma fun i : t => i.1.2.1)) = val v (sigma fun i : t => i.1.2.1) → ∀ i ∈ t, val v (ρ u i.2.1) = val v i.2.1 := by
    rw [PHom.map_sigma _ fun i : t => i.1.2.2, Lax.map_sigma, Lax.map_sigma, ← dist_eq_zero, dist_sigma, Finset.sum_eq_zero_iff_of_nonneg (by simp)]
    exact fun h i m => dist_eq_zero.1 (h ⟨i, m⟩ (by simp))
  convert (parts_iUnion D p (fun t => (isClosed_exists_val s (ρ.continuous (mem t)) (sigma fun i : t => i.1.2.1)).isOpen_compl) fun t => (one (mem t)).compl).compl
  ext v
  simp only [compl_iUnion, compl_compl, mem_iInter]
  refine ⟨fun ⟨u, m, h⟩ t => ⟨u, m, h _ _ (mem t)⟩, fun h => ?_⟩
  obtain ⟨u, m, h⟩ := s.inter_iInter_nonempty (fun i : I => {u | val v (ρ u i.2.1) = val v i.2.1})
    (fun i => isClosed_eq ((val v).continuous.comp (ρ.continuous i.2.2)) continuous_const) fun t => (h t).imp fun u h => ⟨h.1, mem_iInter₂.2 (iff t v u h.2)⟩
  refine ⟨u, m, fun ι _ B b => ?_⟩
  have : val v (ρ u (B.reindex (Finite.equivFin ι))) = val v (B.reindex _) := mem_iInter.1 h ⟨_, _, F.reindex b⟩
  rwa [PHom.map_reindex _ _ b, Lax.map_reindex, Lax.map_reindex, ← dist_eq_zero, dist_reindex, dist_eq_zero] at this

end GaussianFoundations.Motives.GaloisCurveConstruction
