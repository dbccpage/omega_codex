import Gln.GaussianModel.SteinbergForms.Local.ChartDefs

noncomputable section
namespace SteinbergForms.Local
open SteinbergRankThree SteinbergRankThree.Half Filter Set Topology Matrix
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf SteinbergForms.Leaf.Roots
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {S α : Type} {Y : Set S} {u : α → S → Cl} {r c ε B : ℝ} {j : ℕ}

def short (j : ℕ) (z : Shtuka Cl n) (x : Pt (Fin n)) (i : Fin n) : ℂ_[ℓ] := form (.of (wedge z x i)) j

def long (j : ℕ) (z : Shtuka Cl n) (x : Pt (Fin n)) : ℝ := z.base.leg (∑ i : Fin n, j ^ i.1 * cofactorNumerator z x i)

theorem norm_nat_pow_le (j k : ℕ) : ‖(j : ℂ_[ℓ]) ^ k‖ ≤ 1 := mod_cast IsUltrametricDist.norm_natCast_le_one ℂ_[ℓ] (j ^ k)

theorem Touch.short_le {z : Shtuka Cl n} {x δ} (h : Touch z x ε δ) (j i) : ‖short j z x i‖ ≤ ε := by
  have p := (norm_nonneg _).trans (h.1 0 0 0)
  rw [short, form]; refine sum_le p fun _ _ => sum_le p fun _ _ => ?_
  grw [of_apply, norm_mul, norm_mul, norm_nat_pow_le, norm_nat_pow_le, h.1]; simp

theorem Touch.long_le {z : Shtuka Cl n} {x δ} (h : Touch z x ε δ) (j) : long j z x ≤ δ := leg_sum_le (le_trans (by simp) (h.2 0)) fun i _ => by
  have : z.base.leg (j ^ i.1) ≤ 1 := z.base.leg.integer.pow_mem (natCast_mem _ j) _
  grw [map_mul, this, one_mul, h.2]

theorem wedge_le {z : Shtuka Cl n} {x} (p : 0 ≤ ε) (b : ∀ i k, ‖z.log i k‖ ≤ B) (h : ∀ i ≠ 0, ‖short j z x i‖ ≤ ε) (i i' k) :
    ‖form (.of z.log) j‖ * ‖wedge z x i i' k‖ ≤ B * ε := by
  obtain ⟨α, π, e⟩ := z.exists_log
  let l (v : Fin n → ℂ_[ℓ]) := ∑ i : Fin n, j ^ i.1 * v i
  have s (i) : short j z x i = (toC (α i) * l (log <| x ·) - l (toC <| α ·) * log (x i)) * l (toC <| π ·) := by
    simp only [l, short, form, of_apply]; rw [Finset.mul_sum _ _ (toC _), Finset.sum_mul _ _ (log _), ← Finset.sum_sub_distrib, Finset.sum_mul_sum]
    exact Fintype.sum_congr _ _ fun _ => Fintype.sum_congr _ _ fun _ => by simp only [wedge, Shtuka.log, e, map_mul]; ring
  have f : toC (form (.of z.log) j) = l (toC <| α ·) * l (toC <| π ·) := by
    simp only [l, Finset.sum_mul_sum, form, of_apply, map_sum, map_mul, map_pow, map_natCast, Shtuka.log, e]
    exact Fintype.sum_congr _ _ fun _ => Fintype.sum_congr _ _ fun _ => by ring
  have o : l (short j z x) = (l (toC <| α ·) * l (log <| x ·) - l (log <| x ·) * l (toC <| α ·)) * l (toC <| π ·) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Fintype.sum_congr _ _ fun _ => by rw [s]; ring
  have H (i) : ‖short j z x i‖ ≤ ε := by
    obtain rfl | k := eq_or_ne i 0
    swap; · exact h i k
    rw [mul_comm (l _), sub_self, zero_mul] at o
    have := eq_neg_of_add_eq_zero_left ((Finset.add_sum_erase _ _ (Finset.mem_univ 0)).trans o)
    rw [Fin.val_zero, pow_zero, one_mul] at this
    rw [this, norm_neg]; exact sum_le p fun i m => by grw [norm_mul, norm_nat_pow_le, h i (Finset.ne_of_mem_erase m), one_mul]
  rw [← norm_toC (form ..), ← norm_mul, show toC (form (.of z.log) j) * wedge z x i i' k = toC (z.log i' k) * short j z x i - toC (z.log i k) * short j z x i' by
    rw [f]; simp only [s, wedge, Shtuka.log, e, map_mul]; ring]
  exact sub_le (norm_mul_le_of_le (by simp [b]) (H _)) (norm_mul_le_of_le (by simp [b]) (H _))

theorem leg_form_mul {z : Shtuka Cl n} (y : z.base ≠ 0) (j : ℕ) (x : Fin n → Curve) (k) : z.base.leg (form z.mat.adjugate j) * z.base.leg ((z.mat.adjugate *ᵥ x) k) =
    z.base.leg (∑ i, z.mat.adjugate k i * j ^ i.1) * z.base.leg (∑ i : Fin n, j ^ i.1 * (z.mat.adjugate *ᵥ x) i) := by
  let f := Ideal.Quotient.mk z.base.leg.supp
  have := (rankOne_adjugate (M := f.mapMatrix z.mat) ((f.map_det z.mat).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (leg_det y)))).form_mul j (f ∘ x) k
  rw [← f.map_adjugate, ← map_form] at this
  replace this := this.trans (mul_comm ..)
  simp only [RingHom.mapMatrix_apply, ← RingHom.map_mulVec, map_apply] at this
  rw [← map_mul, ← map_mul]
  exact congrArg (z.base.leg.onQuot le_rfl) (show f _ = f _ by simpa using this)

theorem cofactorNumerator_le {z : Shtuka Cl n} (y : z.base ≠ 0) (j : ℕ) (x k) :
    (z.base.leg (form z.mat.adjugate j) * z.base.leg (cofactorNumerator z x k) : ℝ) = z.base.leg (∑ i, z.mat.adjugate k i * j ^ i.1) * long j z x := by
  simp only [long, cofactorNumerator, ← NNReal.coe_mul, leg_form_mul y]

theorem Moving.isCut {z : S → Shtuka Cl n} (h : Moving Y u z) (p : 0 < c) (l : ∀ s ∈ Y, c ≤ margin j (z s)) (o : 0 < r) :
    ∀ᶠ C in atTop, IsCut Y u (fun s => tube (z s) r) C := by
  classical
  obtain ⟨c, p, l⟩ : ∃ c > 0, ∀ s ∈ Y, c ≤ ‖form (.of (z s).log) j‖ ∧ c ≤ (z s).base.leg (form (z s).mat.adjugate j) ∧ c ≤ (third j).leg (z s).mat.det := by
    obtain ⟨⟨A, _, a⟩, ⟨B, _, b⟩, D, _, d⟩ := And.intro (h.abs_first j).bdd (And.intro (h.abs_second j).bdd (h.abs_third j).bdd)
    refine ⟨min (c / (B * D)) (min (c / (A * D)) (c / (A * B))), by positivity, fun s m => ⟨min_le_of_left_le ?_,
      min_le_of_right_le (min_le_of_left_le ?_), min_le_of_right_le (min_le_of_right_le ?_)⟩⟩ <;> grw [div_le_iff₀ (by positivity), l s m, margin]
    · grw [← b s m, ← d s m]
    · grw [← a s m, ← d s m, mul_left_comm]
    · grw [← a s m, ← b s m, ← mul_rotate']
  have M {s} (m : s ∈ Y) := mem_image_of_mem z m
  obtain ⟨R, R1, b⟩ := h.tame.bdd
  obtain ⟨L, L0, lg⟩ := exists_log_le Cl R1
  have sec := h.saturated.abs_leg (n := n) (Shtuka.family_base h.family) h.le_base
  choose B B0 lb using fun k => (sec.1 _ (sum_mem_families fun i => mul_mem_families (adjugate_mem_families h.family k i) (const_mem_families (j ^ i.1)))).bdd
  obtain ⟨g, gi, ge⟩ := h.saturated.exists_norm_inv (h.abs_third j) p fun s m => (l s m).2.2
  have w := third_ne j
  obtain ⟨a, a0, a1⟩ := exists_norm_btwn ℂ_[ℓ] (inv_pos.2 (p_rpow_pos _)) (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_p (size_pos w)))
  obtain ⟨Q, q0, q1⟩ := exists_between (max_lt R1 one_pos)
  rw [max_lt_iff] at q0
  obtain ⟨d, d1, dq⟩ := exists_norm_btwn ℂ_[ℓ] one_pos ((one_lt_div q0.2).2 q1)
  obtain ⟨δ₀, δp, sm⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (h.tame.cofactorNumerator_small (y := fun _ => third j) (norm_pos_iff.2 w) (size_pos w) (fun _ _ => le_rfl) (fun _ _ => ⟨le_rfl, le_rfl⟩) p)
  obtain ⟨δ, N, δ0, δl⟩ := (h.tame.near.and (Ioo_mem_nhdsGT (lt_min δp q0.2))).exists
  rw [lt_min_iff] at δl
  have dl := (div_lt_one (one_pos.trans d1)).2 d1
  obtain ⟨ε, e, I⟩ := h.tame.isolated dl δ0
  have cof (R) (l : R < 1) (k) : (fun p => cofactorNumerator (z p.1) p.2 k) ∈ families (mixed _ u) (balls _ Y R) := sum_mem_families fun i =>
    mul_mem_families (adjugate_mem_families (fun i k => (h.saturated.fst _ R).family (h.family i k)) k i) (fn_mem (family_snd l i))
  obtain ⟨s₀, ev⟩ := eventually_atTop.1 (eventually_rpow_le o e)
  obtain ⟨D, D1, D2⟩ := ((exists_le_rpow (L / c)).and (eventually_all.2 fun k => (tendsto_id.atTop_div_const o).eventually (exists_le_rpow (B k / c)))).exists
  filter_upwards [h.tame.close o δ0, eventually_ge_atTop 0, eventually_ge_atTop D, eventually_ge_atTop (s₀ + D)] with C cl C0 CD Cs
  refine ⟨fun i p => if i = 0 then long j (z p.1) p.2 else ‖short j (z p.1) p.2 i‖, fun i => if i = 0 then r⁻¹ else 1, Fin n ⊕ Fin n, inferInstance,
    Sum.elim (fun k p => ‖p.2 k‖ * ‖d‖) fun k p => (third j).leg (cofactorNumerator (z p.1) p.2 k) * ‖g p.1 * a‖, fun i => ?_, ?_, _, dl, fun y m s k x => ?_⟩
  · by_cases e : i = 0 <;> simp only [e, ite_true, ite_false, short, form, of_apply, wedge]
    · exact ⟨fun R l => sec.2 R l _ (sum_mem_families fun i => mul_mem_families (const_mem_families _) (cof R l i)), by positivity⟩
    refine ⟨fun R l => isAbs_norm (limits.sum fun a _ => limits.sum fun b _ => limits.mul (limits.mul (limits.const _) ?_) (limits.const _)), one_pos⟩
    apply limits.sub <;> exact limits.mul ((h.saturated.fst _ R).limit (h.log_mem ..)) (limits.log (family_snd l _))
  · rintro (k | k) R l
    · exact (isAbs_family (family_snd l k)).mul (isAbs_norm (limits.const d)) (by simp) (by simp)
    · exact ((h.saturated.abs_leg (.const (third j)) ⟨_, norm_pos_iff.2 w, fun _ _ => le_rfl⟩).2 R l _ (cof R l k)).mul
        (isAbs_norm (limits.mul ((h.saturated.fst _ R).limit gi) (limits.const a))) (by simp) fun _ => norm_nonneg _
  obtain ⟨l1, l2, l3⟩ := l y m
  have t0 := p.trans_le l3
  have sel (v) (i : ‖x - columnSpanMap (z y) v‖ ≤ δ) (k) : max ((third j).leg (cofactorNumerator (z y) x k) : ℝ) ((third j).leg (z y).mat.det) =
      max (‖v k‖ ^ (third j).size) 1 * (third j).leg (z y).mat.det := by
    have := (sm (mem_closedBall_zero_iff.2 (i.trans δl.1.le)) _ (M m) k).trans l3
    rw [max_mul_of_nonneg _ _ t0.le, one_mul, ← leg_smul w, Algebra.smul_def, mul_comm, ← cofactorNumerator_columnCombination]
    rw [cofactorNumerator_sub] at this
    have a := (third j).leg.map_add (cofactorNumerator (z y) x k - cofactorNumerator (z y) (columnSpanMap (z y) v) k) (cofactorNumerator (z y) (columnSpanMap (z y) v) k)
    have b := (third j).leg.map_sub (cofactorNumerator (z y) x k) (cofactorNumerator (z y) x k - cofactorNumerator (z y) (columnSpanMap (z y) v) k)
    simp only [sub_add_cancel, sub_sub_cancel, ← NNReal.coe_le_coe, NNReal.coe_max] at a b
    clear * - a b this; grind
  have strict (i : Close (z y) x δ) : (∀ k, ‖x k‖ * ‖d‖ < 1) ∧ ∀ k, (third j).leg (cofactorNumerator (z y) x k) * ‖g y * a‖ < 1 := by
    obtain ⟨v, v1, i⟩ := i
    refine ⟨fun k => lt_of_le_of_lt ?_ ((lt_div_iff₀' q0.2).1 dq), fun k => lt_of_le_of_lt ?_ a1⟩
    · grw [norm_le_pi_norm x k, ← sub_add_cancel x (columnSpanMap (z y) v), add_le (i.trans δl.2.le) (by grw [norm_columnCombination_le _ v1, b _ (M m), q0.1.le])]
    · have := sel v i k
      rw [max_eq_right (Real.rpow_le_one (norm_nonneg _) ((norm_le_pi_norm v k).trans v1) (size_pos w).le), one_mul, max_eq_right_iff] at this
      grw [this, norm_mul, ge y m, mul_inv_cancel_left₀ t0.ne']
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun i => ⟨(strict (cl _ (M m) x (antitone_tube _ o (by linarith) i))).imp (forall_imp fun _ => le_of_lt) (forall_imp fun _ => le_of_lt), fun t => ?_⟩,
    fun ⟨A, F⟩ E => ?_⟩
  · have := (antitone_tube _ o (show s ≤ s + C by linarith) i).2
    split; exacts [inv_mul_eq_div r s ▸ this.long_le j, (one_mul s).symm ▸ this.short_le j t]
  have X : ‖x‖ ≤ 1 / ‖d‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => (le_div_iff₀ (one_pos.trans d1)).2 (A k)
  have T : Touch (z y) x ((ℓ : ℝ) ^ (-(s - D))) ((ℓ : ℝ) ^ (-((s - D) / r))) := by
    refine ⟨fun i i' k => le_trans ?_ (D1 _), fun k => le_trans ?_ (D2 k _)⟩ <;> rw [div_mul_eq_mul_div, le_div_iff₀' p]
    · grw [l1, sub_add_cancel]
      exact wedge_le (p_rpow_pos _).le (fun _ _ => lg _ ((entry_le ..).trans (b _ (M m)))) (fun i e => by simpa [e] using E i) ..
    · grw [l2, cofactorNumerator_le (h.tame.base_ne (M m)), id, ← add_div, sub_add_cancel]
      exact mul_le_mul (lb k y m) (by simpa [inv_mul_eq_div] using E 0) NNReal.zero_le_coe (B0 k).le
  obtain ⟨v, i⟩ := I _ (M m) x X (T.mono (ev _ (by linarith)).1 (ev _ (by linarith)).2)
  have V : Close (z y) x δ := by
    refine ⟨v, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => (Padic.norm_le_pow_iff_norm_lt_pow_add_one _ 0).2 (not_le.1 fun o => ?_), i⟩
    have a' := a1.le
    have : max (‖v k‖ ^ (third j).size) 1 * (third j).leg (z y).mat.det * ‖g y * a‖ ≤ 1 := by
      rw [← sel v i k, max_mul_of_nonneg _ _ (norm_nonneg _)]; exact max_le (F k) (by rwa [norm_mul, ge y m, mul_inv_cancel_left₀ t0.ne'])
    rw [norm_mul, ge y m, mul_assoc, mul_inv_cancel_left₀ t0.ne'] at this
    refine ((inv_lt_iff_one_lt_mul₀' (p_rpow_pos _)).1 a0).not_ge (le_trans ?_ this)
    exact mul_le_mul_of_nonneg_right (le_max_of_le_left (Real.rpow_le_rpow p_pos.le (by simpa using o) (size_pos w).le)) (norm_nonneg _)
  exact ⟨antitone_tube _ o (by linarith) (show x ∈ tube (z y) r (s - D) from ⟨N _ (M m) x V, T⟩), X, strict V⟩

end SteinbergForms.Local
