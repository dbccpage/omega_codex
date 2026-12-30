import Gln.GaussianModel.SteinbergRankThree.Frobenius.ProjectivePlane.ParahoricOrbits

namespace SteinbergRankThree.Frobenius.Unif
open Finset Matrix
noncomputable section

variable {p : ℕ} [Fact p.Prime] {ϖ : Unif p} {w : ϖ.group → ℝ} {g : ϖ.group}

def NoMargin (w : ϖ.group → ℝ) : Prop := ∀ (ι : Type) (s : Finset ι) (t : ι → ϖ.group) (a b : ℝ),
  (∀ k ∈ ϖ.B, ∑ i ∈ s, w (k * t i) = a) → (∀ k ∈ ϖ.K, k ∉ ϖ.B → ∑ i ∈ s, w (k * t i) = b) → b ≤ a

theorem NoMargin.mul_right (n : NoMargin w) (x) : NoMargin fun g => w (g * x) := fun ι s t => by simpa only [mul_assoc] using n ι s (t · * x)

theorem point_mul (y z b c) : ϖ.point y z * ϖ.point b c = ϖ.point (y + b) (z + c) := Subtype.ext (Units.ext (by simp [point, add_comm]))

theorem point_zero : ϖ.point 0 0 = 1 := Subtype.ext (Units.ext one_fin_three.symm)

theorem continuous_point : Continuous fun v : ℚ_[p] × ℚ_[p] => ϖ.point v.1 v.2 := by
  have c : Continuous fun v : ℚ_[p] × ℚ_[p] => (!![1, v.1, v.2; 0, 1, 0; 0, 0, 1] : Matrix _ _ ℚ_[p]) :=
    continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  exact continuous_induced_rng.2 (Units.continuous_iff.2 ⟨c, c.matrix_adjugate⟩)

variable (ϖ) in
def zoom (n : ℤ) (y z : ℚ_[p]) : ϖ.group :=
  ⟨.mkOfDetNeZero !![1, y, z; 0, ϖ.val.1 ^ n, 0; 0, 0, ϖ.val.1 ^ n] (by simp [det_fin_three, zpow_ne_zero]), n + n,
    Units.ext (by simp [det_fin_three, _root_.zpow_add])⟩

theorem val_zoom (n y z) : (ϖ.zoom n y z).1.1 = !![1, y, z; 0, ϖ.val.1 ^ n, 0; 0, 0, ϖ.val.1 ^ n] := rfl

namespace IsWeight
variable (h : IsWeight w)
include h

theorem sum_mul_right {ι : Type*} (s : Finset ι) (t : ι → ϖ.group) : IsWeight fun g => ∑ i ∈ s, w (g * t i) := by
  obtain ⟨H, o, f⟩ := h.smooth
  refine ⟨fun x g a b => by simp only [mul_assoc, h.left x _ a b, mul_sum], ⨅ i : s, H.comap (MulAut.conj (t i)⁻¹).toMonoidHom, ?_, fun g k m => ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i => o.preimage (f := fun g => (t i)⁻¹ * g * (t i)⁻¹⁻¹) (by fun_prop)
  · exact sum_congr rfl fun i l => by simpa [mul_assoc] using f (g * t i) _ (Subgroup.mem_iInf.1 m ⟨i, l⟩)

theorem eq_of_noMargin (n : NoMargin w) (m : g ∈ ϖ.K) (a : ∀ k ∈ ϖ.B, w (k * g) = w g) (b : ∀ k ∈ ϖ.B, w k = w 1) : w g = w 1 := by
  classical
  obtain ⟨H, o, f⟩ := h.smooth
  have : CompactSpace ϖ.K := isCompact_iff_compactSpace.1 isCompact_K
  have := (H.subgroupOf ϖ.K).quotient_finite_of_isOpen (o.preimage continuous_subtype_val)
  have : (H.subgroupOf ϖ.K).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let N := (H.subgroupOf ϖ.K).normalCore
  have := Fintype.ofFinite (ϖ.K ⧸ N)
  let F g (q : ϖ.K ⧸ N) := w (g * q.out)
  have e g (k : ϖ.K) : F g k = w (g * k) := by
    obtain ⟨l, e⟩ := QuotientGroup.mk_out_eq_mul N k
    simp only [F, e, Subgroup.coe_mul, ← mul_assoc]
    exact f _ _ ((H.subgroupOf ϖ.K).normalCore_le l.2)
  have t g (k : ϖ.K) q : F (g * k) q = F g (k * q) := by
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_mul, e, e, mul_assoc]; rfl
  have t1 (k : ϖ.K) q : F k q = F 1 (k * q) := by rw [← t, one_mul]
  let C := (ϖ.B.subgroupOf ϖ.K).map (QuotientGroup.mk' N)
  let s : Finset (ϖ.K ⧸ N) := {q | q ∈ C}
  suffices ∀ u : ϖ.K, (∀ k ∈ ϖ.B, w (k * u) = w u) → Fintype.card (ϖ.K ⧸ N) * w u = ∑ q, F 1 q from
    mul_left_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ((this ⟨g, m⟩ a).trans (this 1 (by simpa using b)).symm)
  intro u c
  let W g := ∑ q ∈ s, F g (q * u)
  have fix : Fixes ϖ.B W := fun g k m => by
    have : ((⟨k, m.1⟩ : ϖ.K) : ϖ.K ⧸ N) ∈ C := ⟨⟨k, m.1⟩, m, rfl⟩
    exact sum_equiv (.mulLeft ((⟨k, m.1⟩ : ϖ.K) : ϖ.K ⧸ N)) (by simp [s, C.mul_mem_cancel_left this]) fun q _ => by
      simpa [mul_assoc] using t g ⟨k, m.1⟩ (q * u)
  have near k (m : k ∈ ϖ.B) : W k = W 1 := by simpa using fix 1 k m
  have far k : k ∈ ϖ.K → k ∉ ϖ.B → W k = W ϖ.farPoint := (h.sum_mul_right s fun q => (q * u).out).eq_far fix
  have rest k (m : k ∈ ϖ.K) : ∑ q ∈ sᶜ, F k (q * u) = ∑ q, F 1 q - W k := by
    rw [eq_sub_iff_add_eq, sum_compl_add_sum]
    exact Fintype.sum_equiv ((Equiv.mulRight (u : ϖ.K ⧸ N)).trans (.mulLeft ((⟨k, m⟩ : ϖ.K) : ϖ.K ⧸ N))) _ _ fun q => t1 ⟨k, m⟩ (q * u)
  have l := n _ s (fun q => (q * u).out) _ _ near far
  have r := n _ sᶜ (fun q => (q * u).out) (∑ q, F 1 q - W 1) (∑ q, F 1 q - W ϖ.farPoint)
    (fun k m => (rest k m.1).trans (by rw [near k m])) fun k m x => (rest k m).trans (by rw [far k m x])
  have all x : ∑ q ∈ s, F 1 (x * (q * u)) = #s * w u := by
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
    have : W k = W 1 := by
      by_cases x : k.1 ∈ ϖ.B
      exacts [near _ x, by linarith [far k k.2 x]]
    simp only [← t1]
    rw [← nsmul_eq_mul]
    refine this.trans (sum_eq_card_nsmul fun q m => ?_)
    obtain ⟨k, i, rfl⟩ := (mem_filter.1 m).2
    exact (e 1 (k * u)).trans (by simpa using c k i)
  have := sum_congr (s₁ := univ) rfl fun x _ => all x
  rw [sum_comm, sum_congr rfl fun (q : ϖ.K ⧸ N) _ => Fintype.sum_equiv (.mulRight (q * u)) (fun x => F 1 (x * (q * u))) (F 1) fun _ => rfl] at this
  simp only [sum_const, nsmul_eq_mul, card_univ] at this
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (card_ne_zero_of_mem (mem_filter.2 ⟨mem_univ _, C.one_mem⟩ : 1 ∈ s))) (by rw [this]; ring)

theorem next_radius (n : NoMargin w) (i : ℤ)
    (a : ∀ y z b c, ‖b‖ < ‖ϖ.val.1 ^ i‖ → ‖c‖ < ‖ϖ.val.1 ^ i‖ → w (ϖ.point (y + b) (z + c)) = w (ϖ.point y z))
    (y z b c) (l : ‖b‖ ≤ ‖ϖ.val.1 ^ i‖) (r : ‖c‖ ≤ ‖ϖ.val.1 ^ i‖) : w (ϖ.point (y + b) (z + c)) = w (ϖ.point y z) := by
  have v := val_zoom (ϖ := ϖ) i
  have t0 := zpow_ne_zero i ϖ.val.ne_zero
  generalize ϖ.val.1 ^ i = t at *
  have o := norm_pos_iff.2 t0
  have s y z : ϖ.scale (ϖ.zoom i y z) = ‖t‖ * ‖t‖ := by simp [scale_apply, v, det_fin_three]
  have e y z k (m : k ∈ ϖ.B) : w (k * ϖ.zoom i y z) = ‖t‖ * ‖t‖ * w (ϖ.point y z) := by
    have c := norm_corner m
    have c0 : k.1.1 0 0 ≠ 0 := norm_ne_zero_iff.1 (by simp [c])
    rw [← a y z (k.1.1 0 1 / k.1.1 0 0 * t) (k.1.1 0 2 / k.1.1 0 0 * t) (by simp [c, t0, mem_B.1 m]) (by simp [c, t0, mem_B.1 m])]
    refine (h.of_row (scale_special _ _) (k.1.1 0 0) ?_).trans (by rw [map_mul, scale_of_mem m.1, one_mul, s]; rfl)
    simp [v, Fin.forall_fin_succ, Matrix.mul_apply, Fin.sum_univ_three, mul_add, ← mul_assoc, mul_div_cancel₀ _ c0]
  have e1 y z := one_mul (ϖ.zoom i y z) ▸ e y z 1 (one_mem _)
  have m : ϖ.point (b / t) (c / t) * ϖ.zoom i y z = ϖ.zoom i (y + b) (z + c) := Subtype.ext (Units.ext (by simp [point, v, t0]))
  have k : IsWeight fun g => w (g * ϖ.zoom i y z) := by simpa using h.sum_mul_right {ϖ.zoom i y z} id
  have := k.eq_of_noMargin (n.mul_right _) (g := ϖ.point (b / t) (c / t)) (by simp [point, special_mem, Fin.forall_fin_succ, div_le_one o, l, r])
    (fun k x => by rw [mul_assoc, m, e _ _ k x, e1]) fun k x => by rw [e _ _ k x, one_mul, e1]
  simpa [m, e1, t0] using this

theorem point_of_noMargin (n : NoMargin w) (b c) : w (ϖ.point b c) = w 1 := by
  obtain ⟨H, o, f⟩ := h.smooth
  obtain ⟨ε, e, s⟩ := Metric.isOpen_iff.1 (o.preimage continuous_point) 0 (by simp [point_zero])
  obtain ⟨i, l, -⟩ := exists_mem_Ioc_zpow e (one_lt_prime (p := p))
  have k (j : ℕ) : ∀ y z b c, ‖b‖ ≤ (p : ℝ) ^ (i + j) → ‖c‖ ≤ (p : ℝ) ^ (i + j) → w (ϖ.point (y + b) (z + c)) = w (ϖ.point y z) := by
    induction j with
    | zero =>
      intro y z b c u v
      rw [Nat.cast_zero, add_zero] at u v
      rw [← point_mul]
      exact f _ _ (s (a := (b, c)) (by simp [u.trans_lt l, v.trans_lt l]))
    | succ j k =>
      have e : ‖ϖ.val.1 ^ (-(i + j + 1))‖ = (p : ℝ) ^ (i + j + 1) := by rw [norm_zpow, ϖ.norm_val, _root_.inv_zpow', neg_neg]
      have := h.next_radius n (-(i + j + 1))
      simp only [e, ← Padic.norm_le_pow_iff_norm_lt_pow_add_one] at this
      simpa only [Nat.cast_succ, add_assoc] using this k
  obtain ⟨j, l⟩ := pow_unbounded_of_one_lt (max ‖b‖ ‖c‖ / (p : ℝ) ^ i) (one_lt_prime (p := p))
  rw [div_lt_iff₀' (zpow_pos prime_pos i), ← _root_.zpow_natCast, ← zpow_add₀ prime_pos.ne', max_lt_iff] at l
  simpa [point_zero] using k j 0 0 b c l.1.le l.2.le

theorem const_of_noMargin (n : NoMargin w) (g) : w g = ϖ.scale g * w 1 := by
  have k (g x : ϖ.group) (c : g.1.1 0 0 ≠ 0) : w (g * x) = ϖ.scale g * w x := by
    have i : IsWeight fun g => w (g * x) := by simpa using h.sum_mul_right {x} id
    rw [i.chart c, i.point_of_noMargin (n.mul_right x), one_mul]
  let m (a b : ℚ_[p]) := ϖ.special !![1, 0, 0; a, 1, 0; b, 0, 1]
  obtain ⟨a, b, c⟩ : ∃ a b, (g * m a b).1.1 0 0 ≠ 0 := by
    by_contra! c
    have x := c 0 0; have y := c 1 0; have z := c 0 1
    simp [m, Matrix.mul_apply, Fin.sum_univ_three] at x y z
    rw [x, zero_add] at y z
    exact g.1.det.ne_zero (by simp [det_fin_three, x, y, z])
  have u := k (m a b) (m a b)⁻¹ (by simp [m])
  have v := k _ (m a b)⁻¹ c
  simp only [m, mul_inv_cancel, mul_inv_cancel_right, map_mul, scale_special, one_mul, mul_one] at u v
  rw [u, v]

theorem exists_margin (n : w g ≠ ϖ.scale g * w 1) : ∃ (l : Multiset ϖ.group) (a b : ℝ), a < b ∧
    (∀ k ∈ ϖ.B, (l.map fun h => w (k * h)).sum ≤ a) ∧ ∀ k ∈ ϖ.K, k ∉ ϖ.B → b ≤ (l.map fun h => w (k * h)).sum := by
  by_contra c
  refine n (h.const_of_noMargin (fun ι s t a b u v => not_lt.1 fun l => c ⟨s.1.map t, a, b, l, ?_⟩) g)
  simp only [Multiset.map_map]
  exact ⟨fun k m => (u k m).le, fun k m x => (v k m x).ge⟩

end IsWeight
end
end SteinbergRankThree.Frobenius.Unif
