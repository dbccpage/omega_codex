import Gln.Reciprocity.FontaineMazur.Local.Fibres.MarkingSections

noncomputable section

open MeasureTheory Set Real MetricLattice RealFiltration

namespace FontaineMazurTheory.Local

open Cover FontaineMazurTheory.Fibres Bundle

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K} {T : Sites K Λ}
  {z : Marking G g} {N : ℝ → ℝ} {U : G.Sub}
  {bad : Finset ℕ} {Q : g.Form} {d w : ℝ} {S : (Pt K → ℝ) → G.Sub}

namespace Sites.IsCurve

variable (h : T.IsCurve bad Q d S)
include h

theorem relVal_sup_le {L D D' : Pt K → ℝ} {Z : G.Sub} (hL : g.IsDivisor L) (hD : g.IsDivisor D) (hD' : g.IsDivisor D')
    (le : U ≤ G.tensor.left (S (L + D')) ⊔ G.tensor.right Z) :
    d * relVal U (G.tensor.left (S (L + D ⊔ D'))) ≤
      d * relVal U (G.tensor.left (S (L + D))) + (∫ x, (D ⊔ D') x - D x) * val Z := by
  have d0 := h.pos; have Z0 := CompleteMetricLattice.val_nonneg Z
  have key := G.tensor.relVal_le_of_le_sup inf_le_right
    (show U ⊓ G.tensor.left (S (L + D)) ≤ G.tensor.left (S (L + D ⊔ D')) ⊔ G.tensor.right Z by
      rw [add_sup, h.map_sup (hL.add hD) (hL.add hD'), G.tensor.left_inf_sup_right]
      exact le_inf (inf_le_right.trans le_sup_left) (inf_le_left.trans le))
  have dim := h.relVal_le (hL.add hD) (hL.add (hD.sup hD')) (add_le_add le_rfl le_sup_left)
  rw [← integral_sub (hL.add (hD.sup hD')).integrable (hL.add hD).integrable] at dim
  simp only [Pi.add_apply, add_sub_add_left_eq_sub] at dim
  grw [relVal_triangle U (U ⊓ G.tensor.left (S (L + D))), key, ← dim, inf_comm, relVal_inf_eq_of_le le_rfl]
  linarith

theorem exists_raise {m : ℕ} {V : ℕ → G.Sub} {L : ℕ → Pt K → ℝ} {P F : Pt K → ℝ} (hL : ∀ k, g.IsDivisor (L k))
    (hP : g.IsDivisor P) (w0 : 0 < w) (thin : ∀ x, P x ≤ w ^ 2) (hF : Continuous F) {s : Set (Pt K)}
    (sub : s ⊆ Function.support P) (good : ∀ x ∈ s, ∃ Z : ℕ → G.Sub,
      (∀ k < m, V k ≤ G.tensor.left (S (L k + w ^ 2 • g.plateau x w)) ⊔ G.tensor.right (Z k)) ∧
      ∀ y, g.dist x y ≤ 2 * w → ∑ k ∈ Finset.range m, val (Z k) ≤ F y) :
    ∀ D ≤ P, g.IsDivisor D → ∃ D' ∈ Icc D P, g.IsDivisor D' ∧ (∀ x ∈ closure s, P x ≤ D' x) ∧
      ∑ k ∈ Finset.range m, d * relVal (V k) (G.tensor.left (S (L k + D'))) - ∫ x, D' x * F x ≤
      ∑ k ∈ Finset.range m, d * relVal (V k) (G.tensor.left (S (L k + D))) - ∫ x, D x * F x := by
  refine (hP.hasCompactSupport.isCompact.of_isClosed_subset isClosed_closure (closure_mono sub)).induction_on
    (fun D le hD => ⟨D, ⟨le_rfl, le⟩, hD, by simp, le_rfl⟩)
    (fun s t sub H D le hD => (H D le hD).imp fun _ k => ⟨k.1, k.2.1, fun x hx => k.2.2.1 x (sub hx), k.2.2.2⟩)
    (fun s t H H' D le hD => ?_) fun y hy => ?_
  · obtain ⟨D₁, m₁, h₁, on₁, le₁⟩ := H D le hD
    obtain ⟨D₂, m₂, h₂, on₂, le₂⟩ := H' D₁ m₁.2 h₁
    exact ⟨D₂, ⟨m₁.1.trans m₂.1, m₂.2⟩, h₂, fun x hx => hx.elim (fun hx => (on₁ x hx).trans (m₂.1 x)) (on₂ x), le₂.trans le₁⟩
  obtain ⟨x, near, hx⟩ := mem_closure_iff.1 hy _ (g.isOpen_ball y w) (by simpa [Gauge.ball])
  obtain ⟨Z, hZ, price⟩ := good x hx
  have hB := (g.isDivisor_plateau (x := x) w0).smul (sq_nonneg w)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds ((g.isOpen_ball x w).mem_nhds ((g.dist_comm ..).trans_lt near)), fun D le hD =>
    ⟨_, ⟨le_sup_left, sup_le le inf_le_left⟩, hD.sup (hP.inf hB), fun y hy => by
      simp [Gauge.plateau_eq_one w0 (le_of_lt hy), thin], ?_⟩⟩
  have sum := Finset.sum_le_sum fun k hk => h.relVal_sup_le (hL k) hD (hP.inf hB) ((hZ k (Finset.mem_range.1 hk)).trans
    (sup_le_sup_right (G.tensor.left_mono (h.anti ((hL k).add (hP.inf hB)) ((hL k).add hB) (add_le_add le_rfl inf_le_right))) _))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum _ fun k => val (Z k), ← integral_mul_const] at sum
  have int {D} (h : g.IsDivisor D) : Integrable fun x => D x * F x :=
    (h.continuous.mul hF).integrable_of_hasCompactSupport h.hasCompactSupport.mul_right
  have hD' := hD.sup (hP.inf hB)
  have := integral_mono ((hD'.integrable.sub hD.integrable).mul_const (∑ k ∈ Finset.range m, val (Z k)))
    ((int hD').sub (int hD)) fun y => by
      simp only [Pi.sub_apply, ← sub_mul]
      rcases le_or_gt ((w ^ 2 • g.plateau x w) y) 0 with e | e
      · rw [Pi.sup_apply, Pi.inf_apply, sup_of_le_left (inf_le_right.trans (e.trans (hD.nonneg y)))]; simp
      · exact mul_le_mul_of_nonneg_left (price y (dist_le_of_smul_plateau_pos w0 y e)) (sub_nonneg.2 le_sup_left)
  rw [integral_sub' (int hD') (int hD)] at this
  simp only [Pi.sub_apply] at this
  linarith

omit h in
theorem sum_val_step_le {y : RealFiltration G.Sub} (ge : const (-1) ≤ y) {α : ℝ} (pos : 0 < α) (m : ℕ) :
    α * ∑ k ∈ Finset.range m, val (y.step (k * α - 1)) ≤ (y ⊓ const (m * α - 1)).mean + 1 + α := by
  grw [← mean_mono (inf_le_inf_left y (const_mono (sub_le_self (m * α - 1) pos.le)))]
  induction m with
  | zero => rw [inf_of_le_right ((const_mono (by simp [pos.le])).trans ge), mean_const_of G.dim_eq]; simp; linarith
  | succ k ih =>
    rw [Finset.sum_range_succ, show (k + 1 : ℕ) * α - 1 - α = k * α - 1 by push_cast; ring]
    linarith [le_mean_inf_const_sub y (sub_le_self (k * α - 1) pos.le)]

theorem count {V : ℝ → G.Sub} {m : ℕ} {t₀ c ε : ℝ} (hN : Weil.IsTest N) (nonneg : 0 ≤ N) (one : Weil.deg N = 1)
    (w0 : 0 < w) (many : 1 ≤ m * w) (thin : ∀ u, d * N u ≤ m * w ^ 2) (ht : t₀ ∈ Ioc (0 : ℝ) 1)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, V t ≤ G.tensor.left (S (base ((t * d) • N))) ⊓ U ∧
      val (G.tensor.left (S (base ((t * d) • N))) ⊓ U) ≤ val (V t) + w / m)
    {f : Pt K → ℝ} (hf : Continuous f) {s : Set (Pt K)} (c0 : 0 < c) (ε0 : 0 ≤ ε) (large : ∀ x ∈ s, c ≤ N x.u)
    (all : ∀ x : Pt K, N x.u ≠ 0 → ∃ y, Holds G.tensor (Icc 0 1) V (fun t => S (base ((t * d) • N) + w ^ 2 • g.plateau x w)) y ∧
      ∀ x', g.dist x x' ≤ 2 * w → (y ⊓ const (t₀ - 1)).mean ≤ f x')
    (low : ∀ x ∈ s, ∃ y, Holds G.tensor (Icc 0 1) V (fun t => S (base ((t * d) • N) + w ^ 2 • g.plateau x w)) y ∧
      ∀ x', g.dist x x' ≤ 2 * w → (y ⊓ const (t₀ - 1)).mean ≤ f x' - ε) :
    val U + ε * (c * volume.real s) ≤
      val (G.tensor.left (S (base ((t₀ * d) • N))) ⊓ U) + 1 + (∫ x, N x.u * f x) + 2 * w := by
  have d0 := h.pos
  have m0 : (0 : ℝ) < m := pos_of_mul_pos_left (one_pos.trans_le many) w0.le
  obtain ⟨α, α0, rfl⟩ : ∃ α > 0, m * α = t₀ := ⟨t₀ / m, div_pos ht.1 m0, by field_simp⟩
  have div {t : ℝ} (ht : 0 ≤ t) : g.IsDivisor (base ((t * d) • N)) :=
    (Gauge.isDivisor_base hN nonneg).smul (mul_nonneg ht d0.le)
  have mem {k : ℕ} (hk : k < m) : k * α ∈ Icc (0 : ℝ) 1 := ⟨by positivity, le_trans (by gcongr) ht.2⟩
  have raise {f : Pt K → ℝ} (hf : Continuous f) {s : Set (Pt K)} (sub : ∀ x ∈ s, N x.u ≠ 0)
      (good : ∀ x ∈ s, ∃ y, Holds G.tensor (Icc 0 1) V (fun t => S (base ((t * d) • N) + w ^ 2 • g.plateau x w)) y ∧
        ∀ x', g.dist x x' ≤ 2 * w → (y ⊓ const (m * α - 1)).mean ≤ f x') :=
    h.exists_raise (m := m) (V := fun k => V (k * α)) (F := fun x => α⁻¹ * (f x + (1 + α))) (s := s)
      (fun k : ℕ => div (t := k * α) (by positivity)) (div α0.le) w0
      (fun x => by show α * d * N x.u ≤ _; nlinarith [thin x.u, ht.2, sq_nonneg w]) (by fun_prop)
      (fun x hx => mul_ne_zero (mul_pos α0 d0).ne' (sub x hx)) fun x hx => by
        obtain ⟨y, holds, le⟩ := good x hx
        exact ⟨fun k => y.step (k * α - 1), fun k hk => holds.le _ (mem hk), fun x' near =>
          (le_inv_mul_iff₀ α0).2 (by linarith [sum_val_step_le holds.const_le α0 m, le x' near])⟩
  obtain ⟨D₁, m₁, h₁, on₁, le₁⟩ := raise (f := fun x => f x - ε) (by fun_prop)
    (fun x hx => (c0.trans_le (large x hx)).ne') low 0 (div α0.le).nonneg .zero
  obtain ⟨D₂, m₂, h₂, on₂, le₂⟩ := raise hf (s := {x | N x.u ≠ 0}) (fun _ h => h) all D₁ m₁.2 h₁
  obtain rfl := m₂.2.antisymm fun x => by
    by_cases e : N x.u = 0
    exacts [by simpa [base, e] using h₂.nonneg x, on₂ x (subset_closure e)]
  have expand {D} (h : g.IsDivisor D) (a : ℝ) : ∫ x, D x * (α⁻¹ * (f x + a)) = α⁻¹ * ((∫ x, D x * f x) + (∫ x, D x) * a) := by
    simp only [mul_left_comm _ α⁻¹, integral_const_mul]
    rw [← integral_mul_const, ← integral_add _ (h.integrable.mul_const _)]
    · simp only [mul_add]
    · exact (h.continuous.mul hf).integrable_of_hasCompactSupport h.hasCompactSupport.mul_right
  simp only [sub_add_eq_add_sub, add_sub_assoc (f _), expand h₁, Pi.zero_apply, zero_mul, integral_zero, add_zero] at le₁
  have start : ∑ k ∈ Finset.range m, d * relVal (V (k * α)) (G.tensor.left (S (base ((k * α * d) • N)))) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      rw [relVal_eq_zero_iff.2 ((hV _ (mem (Finset.mem_range.1 hk))).1.trans inf_le_left), mul_zero]
  rw [expand h₁, expand h₂, integral_base, Weil.deg_smul, one, ← Finset.mul_sum,
    show ∫ x, base ((α * d) • N) x * f x = α * d * ∫ x, N x.u * f x by simp [base, mul_assoc, integral_const_mul]] at le₂
  have markov : α * d * c * volume.real s ≤ ∫ x, D₁ x := by
    grw [← mul_meas_ge_le_integral_of_nonneg (.of_forall h₁.nonneg) h₁.integrable (α * d * c)]
    exact mul_le_mul_of_nonneg_left (measureReal_mono (fun x hx => (mul_le_mul_of_nonneg_left (large x hx)
      (by positivity)).trans (on₁ x (subset_closure hx))) (h₁.integrable.measure_ge_lt_top (by positivity)).ne) (by positivity)
  have steps : ∑ k ∈ Finset.range m, (val (G.tensor.left (S (base ((k * α * d) • N))) ⊓ U) -
      val (G.tensor.left (S (base (((k + 1 : ℕ) * α * d) • N))) ⊓ U)) ≤ ∑ k ∈ Finset.range m,
      (relVal (V (k * α)) (G.tensor.left (S (base ((k * α * d) • N) + base ((α * d) • N)))) + w / m) :=
    Finset.sum_le_sum fun k hk => by
      obtain ⟨le, val_le⟩ := hV _ (mem (Finset.mem_range.1 hk))
      rw [show base ((k * α * d) • N) + base ((α * d) • N) = base (K := K) (((k + 1 : ℕ) * α * d) • N) by
        ext; simp [base]; ring, relVal, inf_comm (V _)]
      linarith [val_mono (inf_le_inf_left (G.tensor.left (S (base (((k + 1 : ℕ) * α * d) • N)))) (le.trans inf_le_right))]
  rw [Finset.sum_range_sub' fun k : ℕ => val (G.tensor.left (S (base ((k * α * d) • N))) ⊓ U), Finset.sum_add_distrib,
    show base (((0 : ℕ) * α * d) • N) = (0 : Pt K → ℝ) by ext; simp [base], h.map_zero, map_top, top_inf_eq,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ m0.ne'] at steps
  have small : α ≤ w := le_of_mul_le_mul_left (ht.2.trans many) m0
  refine le_of_mul_le_mul_left ?_ d0
  linear_combination le₁ + le₂ + start + d * steps + d * small + ε * α⁻¹ * markov +
    d * ((∫ x, N x.u * f x) + 1 + α - ε * c * volume.real s) * mul_inv_cancel₀ α0.ne'

end Sites.IsCurve

end FontaineMazurTheory.Local
