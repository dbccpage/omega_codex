import Gln.Reciprocity.FontaineMazur.Local.Fibres.SectionValues
import Gln.Reciprocity.FontaineMazur.Fibres.IntersectionOfConditions

noncomputable section

open MeasureTheory Set Real MetricLattice RealFiltration

namespace FontaineMazurTheory.Local

open Cover FontaineMazurTheory.Fibres Bundle

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K} {T : Sites K Λ}
  {z : Marking G g} {N : ℝ → ℝ} {U : G.Sub}
  {bad : Finset ℕ} {Q : g.Form} {d M R : ℝ} {S : (Pt K → ℝ) → G.Sub}

namespace Marking

theorem IsSections.eq_bot (hU : z.IsSections S U) (h : T.IsCurve bad Q d S) (hN : Weil.IsTest N) (nonneg : 0 ≤ N)
    (avoids : z.Avoids (base N)) (le : U ≤ G.tensor.left (S (base N))) (room : d - Weil.deg N ≤ 3 * z.room) : U = ⊥ := by
  have hL : g.IsDivisor (base N) := Gauge.isDivisor_base hN nonneg
  have each i : g.IsDivisor ((1 / 4 : ℝ) • z.divisor i) := (z.isDivisor i).smul (by norm_num)
  have sum (s : Finset z.Cell) := Gauge.IsDivisor.sum (s := s) fun i _ => each i
  have key (s : Finset z.Cell) : U ≤ G.tensor.left (S (base N + ∑ i ∈ s, (1 / 4 : ℝ) • z.divisor i)) := by
    induction s using Finset.cons_induction with
    | empty => simpa using le
    | cons i s hi ih =>
      rw [Finset.sum_cons, add_comm (_ • _), ← add_assoc, h.map_add (hL.add (sum s)) (each i), map_inf]
      · have := hU i (1 / 4) (by norm_num)
        rw [le_const_iff.1 (z.le_const i) _ (by norm_num), map_bot, sup_bot_eq] at this
        exact le_inf ih this
      intro x
      by_cases e : z.divisor i x = 0
      · simp [e]
      right
      rw [Pi.add_apply, (avoids i x).resolve_left e, zero_add, Finset.sum_apply]
      exact Finset.sum_eq_zero fun j hj => by simp [(z.disjoint (ne_of_mem_of_not_mem hj hi) x).resolve_right e]
  have := key .univ
  rwa [h.eq_bot (hL.add (sum _)), map_bot, le_bot_iff] at this
  rw [integral_add' hL.integrable (sum _).integrable, integral_base]
  simp only [Finset.sum_apply]
  rw [integral_finset_sum _ fun i _ => (each i).integrable]
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, ← Finset.mul_sum]
  linarith [z.room_le]

theorem HasSize.sum_integral_le_sq (size : z.HasSize M) : ∑ i, ∫ x, z.divisor i x ≤ M ^ 2 := by
  have := size.nonneg
  grw [size.toHasOrder.sum_integral_le, size.span_le, sq]

variable (z S d R U) in
def HasLevels : Prop :=
  ∀ {R' θ e : ℝ} {N : ℝ → ℝ}, R ≤ R' → Weil.IsTest N → 0 ≤ N → z.Avoids (base N) → d - Weil.deg N ≤ R' →
    θ ∈ Icc (0 : ℝ) 1 → exp z.high ≤ e → Weil.Q N ≤ e → (∀ u, Weil.zeroTerm N u ≤ θ * exp u + e) →
    ∃ V ≤ U, z.IsLevel S V N θ (R' ^ 7 * e) ∧ d * val (G.tensor.left (S (base N)) ⊓ U) ≤ d * val V + R'⁻¹

theorem hasLevels_inf (h : T.IsCurve bad Q d S) (conductor : Q.ConductorLE M) (size : z.HasSize M) (two : 2 ≤ M)
    (hR : M ≤ R) {q : ℕ} (hq : q ≤ R) {σ : ℕ → ℝ} (hσ : ∀ j < q, σ j ∈ Icc (0 : ℝ) 1) {Y : z.Cell → ℕ → G.Sub}
    (hY : ∀ i j, (Y i j).DegGE (-(M * exp z.high * q))) (hU : z.IsSections S U)
    (eq : U = (Finset.univ ×ˢ Finset.range q).inf fun i =>
      G.tensor.left (S (σ i.2 • z.divisor i.1)) ⊔ G.tensor.right (Y i.1 i.2)) : z.HasLevels U d R S := by
  intro R' θ e N hR' hN nonneg avoids deg_le hθ he hQ null
  replace hR := hR.trans hR'; replace hq := hq.trans hR'
  have two' := two.trans hR; have e0 := (exp_pos _).trans_le he; have d0 := h.pos
  have hL : g.IsDivisor (base N) := Gauge.isDivisor_base hN nonneg
  suffices ∃ V ≤ G.tensor.left (S (base N)) ⊓ U, SlopesGE Sub.deg ⊥ V (-Weil.wt N - R' ^ 7 * e) ∧
      val (G.tensor.left (S (base N)) ⊓ U) - R'⁻¹ / d ≤ val V by
    obtain ⟨V, le, slopes, val_le⟩ := this
    rw [le_inf_iff] at le
    refine ⟨V, le.2, ⟨hN, nonneg, avoids, fun u => (null u).trans ?_, hU.mono le.2, le.1, slopes⟩, ?_⟩
    · gcongr; exact le_mul_of_one_le_left e0.le (one_le_pow₀ (by linarith))
    · rw [sub_le_comm, le_div_iff₀ d0] at val_le; linarith
  rcases le_or_gt (d - Weil.deg N) (3 * z.room) with room | room
  · rw [(hU.mono inf_le_right).eq_bot h hN nonneg avoids inf_le_left room]
    exact ⟨⊥, le_rfl, .refl (by fin_deg), sub_le_self _ (by positivity)⟩
  have lt : Weil.deg N < d := by linarith [z.room_pos]
  have slopes := h.slopesLE_base hN nonneg lt
  have fin : (S (base N)).FinDeg := by fin_deg
  have mem {i : z.Cell × ℕ} (hi : i ∈ Finset.univ ×ˢ Finset.range q) := hσ i.2 (by simpa using hi)
  have smul_le {i : z.Cell × ℕ} (hi : i ∈ Finset.univ ×ˢ Finset.range q) : σ i.2 • z.divisor i.1 ≤ z.divisor i.1 :=
    fun x => mul_le_of_le_one_left ((z.isDivisor _).nonneg x) (mem hi).2
  obtain ⟨fin', le⟩ := slopeExcess_conditions_le G.tensor (Finset.univ ×ˢ Finset.range q)
    (B := fun i => S (base N + σ i.2 • z.divisor i.1)) (a := (R' + 1 + R' * R') * e + e - Weil.wt N) fin (fun i hi =>
      (h.slopesLE_base_add conductor (by linarith) hθ.1 hN nonneg null lt.le ((z.isDivisor _).smul (mem hi).1)
        (fun x => (smul_le hi x).trans (size.le _ x))
        (((size.lipschitz _).smul (mem hi).1).mono (mul_le_of_le_one_left size.nonneg (mem hi).2))
        ((((z.admissible _).mono (smul_le hi)).base_add hN.integrable).mono_degree (by linarith [z.room_pos]))
        fun x hx => (exp_le_exp.2 (z.mem_range (right_ne_zero_of_mul hx.ne')).2).trans he).mono
          (by gcongr; exact hθ.2)) fun i _ => hY i.1 i.2
  have same : (G.tensor.left (S (base N)) ⊓ (Finset.univ ×ˢ Finset.range q).inf fun i =>
      G.tensor.left (S (base N + σ i.2 • z.divisor i.1)) ⊔ G.tensor.right (Y i.1 i.2)) =
      G.tensor.left (S (base N)) ⊓ U := eq_of_forall_le_iff fun V => by
    simp only [eq, le_inf_iff, Finset.le_inf_iff]
    refine and_congr_right fun le => forall₂_congr fun i hi => ?_
    rw [avoids.map_add h hL _ (mem hi).1, G.tensor.left_inf_sup_right, le_inf_iff, and_iff_right (le_sup_of_le_left le)]
  rw [same] at fin' le
  have sum : d * ∑ i ∈ Finset.univ ×ˢ Finset.range q, relVal (S (base N)) (S (base N + σ i.2 • z.divisor i.1)) ≤
      R' * R' ^ 2 := calc
    _ ≤ ∑ i ∈ Finset.univ ×ˢ Finset.range q, ∫ x, z.divisor i.1 x := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have k := (z.isDivisor i.1).smul (mem hi).1
      grw [h.relVal_le hL (hL.add k) (le_add_of_nonneg_right k.nonneg), integral_add' hL.integrable k.integrable,
        add_sub_cancel_left]
      exact integral_mono k.integrable (z.isDivisor _).integrable (smul_le hi)
    _ = q * ∑ i, ∫ x, z.divisor i x := by simp [Finset.sum_product_right]
    _ ≤ _ := by grw [size.sum_integral_le_sq, hR, hq]
  replace le := (mul_le_mul_of_nonneg_left ((le_slopeExcess Sub.deg _ (G.tensor.finDeg_left fin) inf_le_left le_rfl).trans le)
    d0.le).trans (c := R' * R' ^ 2 * (R' * e * R')) (by rw [← Finset.sum_mul, ← mul_assoc]; gcongr)
  have left : SlopesLE Sub.deg ⊥ (G.tensor.left (S (base N))) (-Weil.wt N) := by
    simpa using G.tensor.slopesLE_left slopes
  have le_left : G.tensor.left (S (base N)) ⊓ U ≤ G.tensor.left (S (base N)) := inf_le_left
  generalize G.tensor.left (S (base N)) ⊓ U = V at le fin' le_left ⊢
  refine exists_slopesGE (left.sub fin' bot_le le_left) (by positivity) (le_of_mul_le_mul_left ?_ d0)
  have val_eq := h.val_eq hL
  rw [integral_base, max_eq_left (by linarith)] at val_eq
  rw [G.tensor.deg_left fin, G.tensor.val_left, G.dim_eq] at le
  have a0 : 0 ≤ (R' + 1 + R' * R') * e + e := by positivity
  have poly : 1 + R' * (R' + 2 + R' ^ 2) + R' ^ 5 ≤ R' ^ 6 := by
    obtain ⟨t, t0, rfl⟩ := exists_nonneg_add_of_le two'
    rw [← sub_nonneg]; ring_nf; positivity
  rw [mul_sub, show d * (R' ^ 7 * e * (R'⁻¹ / d)) = R' ^ 6 * e by field_simp]
  linear_combination le + hQ - h.deg_base hN nonneg lt + ((R' + 1 + R' * R') * e + e - Weil.wt N) * val_eq + e * poly +
    mul_le_mul_of_nonneg_left deg_le a0 + mul_nonneg a0 (mul_nonneg d0.le (CompleteMetricLattice.val_nonneg V))

theorem exists_hasLevels (h : T.IsCurve bad Q d S) (conductor : Q.ConductorLE M) (size : z.HasSize M) (two : 2 ≤ M)
    (hR : M ≤ R) : ∃ U, z.HasLevels U d R S ∧ d + z.mean - 4 * M ^ 2 / R ≤ d * val U := by
  obtain ⟨q, hq, hq'⟩ : ∃ q : ℕ, q ≤ R ∧ R ≤ 2 * q :=
    ⟨⌊R⌋₊, Nat.floor_le (by linarith), by linarith [Nat.lt_floor_add_one R]⟩
  have q0 : (0 : ℝ) < q := by linarith
  have d0 := h.pos
  choose Y mono hY le sum using fun i => exists_steps G.dim_eq (inv_pos.2 q0) (size.htLE i)
    ((z.le_const i).trans (const_mono (by norm_num)))
  have each i (j : ℕ) : g.IsDivisor ((j / q : ℝ) • z.divisor i) := (z.isDivisor i).smul (by positivity)
  refine ⟨_, hasLevels_inf h conductor size two hR hq (σ := fun j => (j + 1 : ℕ) / q) (Y := Y)
    (fun j hj => ⟨by positivity, (div_le_one q0).2 (mod_cast hj)⟩) (by simpa using hY) (fun i σ hσ => ?_) rfl, ?_⟩
  · obtain rfl | lt := hσ.2.eq_or_lt
    · simp [const_le_iff.1 (z.const_le i) _ le_rfl]
    have k := mul_nonneg hσ.1 q0.le
    refine (Finset.inf_le (b := (i, ⌊σ * q⌋₊)) (by simpa using (Nat.floor_lt k).2 (mul_lt_of_lt_one_left q0 lt))).trans
      (sup_le_sup (G.tensor.left_mono (h.anti ((z.isDivisor i).smul hσ.1) (each i _) fun x => ?_))
        (G.tensor.right_mono ((le i _).trans ((z.value i).antitone_step (neg_le_neg ((mul_inv_le_iff₀ q0).2 (Nat.floor_le k)))))))
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ q0).2 (Nat.lt_succ_floor _).le) ((z.isDivisor i).nonneg x)
  rw [Finset.inf_product_left]
  have key i : d * relVal ⊤ ((Finset.range q).inf fun j => G.tensor.left (S (((j + 1 : ℕ) / q : ℝ) • z.divisor i)) ⊔
      G.tensor.right (Y i j)) ≤ (∫ x, z.divisor i x) * (2 * (q : ℝ)⁻¹ - (z.value i).mean) := by
    have : 0 ≤ ∫ x, z.divisor i x := integral_nonneg (z.isDivisor i).nonneg
    grw [relVal_conditions_le G.tensor (A := fun j : ℕ => S ((j / q : ℝ) • z.divisor i)) (by simp [h.map_zero]) (mono i),
      ← sum i q, Finset.mul_sum, Finset.mul_sum, G.dim_eq]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((h.relVal_le (each i _) (each i _) fun x =>
      mul_le_mul_of_nonneg_right (by gcongr; simp) ((z.isDivisor i).nonneg x)).trans_eq ?_)
      (by simpa using val_mono (le_top (a := Y i j)))
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]; push_cast; ring
  have total := Finset.sum_le_sum (s := .univ) fun i _ => key i
  grw [← Finset.mul_sum, ← relVal_finset_inf_le_sum, relVal_of_ge le_top] at total
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at total
  grw [size.sum_integral_le_sq, show val (⊤ : G.Sub) = 1 from G.dim_eq] at total
  have : M ^ 2 * (2 * (q : ℝ)⁻¹) ≤ 4 * M ^ 2 / R := by
    rw [le_div_iff₀ (by linarith)]; grw [hq']; apply le_of_eq; field_simp; ring
  unfold mean; linarith

end Marking

end FontaineMazurTheory.Local
