import Gln.Reciprocity.FontaineMazur.Local.Kernel.Germs

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice

namespace FontaineMazurTheory.Local.Kernel

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {G : Ground Λ} {V : Places P law} {Q Q' : Form K} {κ : (Pt K → ℝ) → Λ} {f : Pt K → ℝ}

open Germs

theorem Germs.isDivisor_block {A : Set ℝ} {a : ℝ} (m : MeasurableSet A) (b : Bornology.IsBounded A) (ha : 0 ≤ a) :
    BaseCurve.IsDivisor (A.indicator fun _ => a) :=
  ⟨indicator_nonneg fun _ _ => ha, (integrable_indicator_iff m).2 (integrableOn_const b.measure_lt_top.ne)⟩

theorem Germs.below_block {A : Set ℝ} {a : ℝ} (mem : A ∈ 𝓝 0) (pos : 0 < a) :
    ∀ᶠ ξ in germs Q, ξ ≤ base (A.indicator fun _ => a) :=
  below (base_nonneg (indicator_nonneg fun _ _ => pos.le)) pos <| by
    filter_upwards [(Pt.continuous_u.tendsto (1 : Pt K)).eventually_mem mem] with x hx
    simp [hx]

namespace IsKernel

variable (h : IsKernel G V Q κ)
include h

theorem fermat (hf : Off f) {p j : ℕ} (hp : p.Prime) (hj : 0 < j) {a : ℝ} (le : ∀ k, a ≤ f ⟨j * log p, k⟩) :
    a • P p ≤ κ f := by
  have lim : Tendsto (fun b : ℝ => b • P p) (𝓝[<] a) (𝓝 (a • P p)) :=
    (Continuous.tendsto (by fun_prop) a).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto lim (eventually_nhdsWithin_of_forall fun b (lt : b < a) => ?_)
  rcases le_or_gt b 0 with neg | pos
  · exact (smul_nonpos_of_nonpos_of_nonneg neg (P.nonneg p)).trans (h.nonneg hf)
  obtain ⟨m, bm, ma⟩ := exists_between lt
  have t0 : 0 < (m - b) / 2 := by linarith
  have := hf.continuous
  have big : ∀ᶠ u : ℝ in 𝓝 0, ∀ k ∈ (univ : Set K), m < f ⟨u + j * log p, k⟩ :=
    isCompact_univ.eventually_forall_of_forall_eventually fun k _ =>
      ContinuousAt.eventually_lt (by fun_prop) (Continuous.continuousAt (by fun_prop)) (by simpa using ma.trans_le (le k))
  have room : ∀ᶠ u : ℝ in 𝓝 0, (m - b) / 2 + b / exp u < m :=
    ContinuousAt.eventually_lt (by fun_prop (disch := positivity)) (by fun_prop) (by simp; linarith)
  obtain ⟨r, r0, H⟩ := Metric.eventually_nhds_iff.1 (big.and room)
  have hA := isDivisor_block (A := Metric.ball (j * log p) r) measurableSet_ball Metric.isBounded_ball (pos.trans bm).le
  have hB := isDivisor_block (A := Metric.ball 0 r) measurableSet_ball Metric.isBounded_ball t0.le
  refine le_of_below h hf hB.base (below_block (Metric.ball_mem_nhds _ r0) t0) (smul_nonneg pos.le (P.nonneg p))
    (frequently h (.of_forall fun d S hS => ?_))
  have key := hS.fermat_base (L := 0) (j := j) hp ⟨le_rfl, integrable_zero ..⟩ hA hB (by omega) pos fun u hu => by
    have mem := mem_of_indicator_ne_zero hu.ne'
    rw [indicator_of_mem mem, indicator_of_mem (by simpa using mem),
      min_eq_left (exp_le_exp.2 (le_add_of_nonneg_right (by positivity)))]
    exact (H mem).2.le
  rw [zero_add, zero_add] at key
  refine (Bundle.Sub.red_mono (hS.anti hA.base hf.isDivisor fun x => ?_) _).trans key
  refine indicator_apply_le' (fun mem => ?_) fun _ => hf.nonneg x
  simpa using ((@H (x.u - j * log p) (by simpa [Real.dist_eq] using mem)).1 x.sheet trivial).le

theorem inf_prime_eq_zero (hf : Off f) {p : ℕ} (hp : p.Prime)
    (miss : ∀ x ∈ tsupport f, ∀ j : ℤ, x.u ≠ j * log p) : κ f ⊓ P p = 0 := by
  have := neBot h.hasCurve
  obtain ⟨c, ψ, hc, hψ, apart, le, ge⟩ : ∃ c ψ, BaseCurve.IsDivisor c ∧ BaseCurve.IsDivisor ψ ∧ BaseCurve.Apart p c ψ ∧
      f ≤ base c ∧ ∀ᶠ ξ in germs Q, ξ ≤ base ψ := by
    obtain ⟨M, M0, le⟩ := hf.exists_le
    have cpt := hf.hasCompactSupport.isCompact.image Pt.continuous_u
    have cont : Continuous fun u : ℝ => (u : AddCircle (log p)) := AddCircle.continuous_mk' _
    have o := (Metric.isOpen_ball (x := (0 : ℝ)) (ε := 1)).sdiff ((cpt.image cont).isClosed.preimage cont)
    refine ⟨_, _, isDivisor_block cpt.measurableSet cpt.isBounded M0.le,
      isDivisor_block o.measurableSet (Metric.isBounded_ball.subset fun _ h => h.1) zero_le_one, fun u j => ?_, fun x => ?_,
      below_block (o.mem_nhds ⟨by simp, ?_⟩) one_pos⟩
    · refine or_iff_not_imp_left.2 fun ne => indicator_of_notMem (fun mem => mem.2 ⟨u, mem_of_indicator_ne_zero ne, ?_⟩) _
      exact QuotientAddGroup.eq.2 ⟨j, by simp⟩
    · exact le_indicator_apply (fun _ => le x) fun no => (image_eq_zero_of_notMem_tsupport fun mem => no ⟨x, mem, rfl⟩).le
    · rintro ⟨_, ⟨x, mem, rfl⟩, e⟩
      obtain ⟨j, e⟩ := (AddCircle.coe_eq_zero_iff _).1 e
      exact miss x mem j (by simpa using e.symm)
  refine (Depth.eq_of_le_of_size_le (le_inf (h.nonneg hf) (P.nonneg p)) (le_of_forall_pos_le_add fun ε pos => ?_)).symm
  obtain ⟨d, d0, big, e, near⟩ := ((eventually_gt_atTop 0).and ((eventually_gt_atTop (Weil.deg (c + ψ))).and
    ((relVal_eq G V Q hf).and (lengthMod_near h hf pos)))).exists
  obtain ⟨S, hS⟩ := h.hasCurve.exists_curve d0
  obtain ⟨ξ, t, ξ0, ge, e, near⟩ := (tame.and (positive.and (ge.and ((e hS).and (near hS))))).exists
  have zero := hS.unramified_base (L := 0) hp ⟨le_rfl, integrable_zero ..⟩ hc hψ one_pos apart
  have top := pair_sup hS .zero hc.base hψ.base (fun y => by simpa using apart y.u 0)
    (by rw [zero_add]; exact admissible_base (hc.integrable.add hψ.integrable) big)
  simp only [zero_add, one_smul, hS.map_zero] at zero top
  have key := contact_le_of_ge (P.nonneg p) (hS.anti hf.isDivisor hc.base le) (hS.anti t.isDivisor hψ.base ge)
  rw [zero, top, zero_add] at key
  have none := (key.trans (mul_nonpos_of_nonneg_of_nonpos (size_nonneg (P.nonneg p)) (sub_nonpos.2 (val_mono le_top)))).antisymm
    (contact_nonneg (P.nonneg p) ..)
  have near := (abs_le.1 (near _ (P.nonneg p))).2
  rw [lengthMod_eq, none, sub_zero, mul_left_comm, e, inf_comm] at near
  exact le_of_mul_le_mul_left (by rw [size_zero]; linarith) ξ0

end IsKernel

end FontaineMazurTheory.Local.Kernel
