import Gln.Reciprocity.FontaineMazur.Local.Transport.LocalMaximumPrinciple
import Gln.Reciprocity.FontaineMazur.Local.Transport.RegularFamilies
import Gln.Reciprocity.FontaineMazur.Local.Transport.Generic
import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.Main
import Gln.Reciprocity.FontaineMazur.Local.Lipschitz.Main

noncomputable section

open MeasureTheory Set Real Filter Topology Function NumberField
open scoped NNReal

namespace FontaineMazurTheory.Local.Tower

open Transport Principle

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} [Registers G] {T : Tower K Ω G} {q : ℕ} {v : T.Place} {𝔔 : Ideal (𝓞 Ω)}
  {N : ℕ → Level Ω} {M : ℕ → ℝ≥0} {V W : ℕ → Type} [∀ k, Finite (V k)] [∀ k, Nonempty (V k)] [∀ k, Finite (W k)]
  [∀ k, Nonempty (W k)] {y : ∀ k, Pt K → G.points.Point (V k)} {z : ∀ k, Pt K → G.points.Point (W k)}

omit [Registers G] in
theorem regular_smul {g : Gauge K} {ε M : ℝ} {y : Pt K → RealFiltration G.Sub} (h : T.IsRegular g ε M y) {t : ℝ≥0}
    (t0 : 0 < t) (t1 : (t : ℝ) ≤ 1) : T.IsRegular g (t * ε) M fun x => t • y x := by
  have ⟨pos, one, ⟨c, u₀, height⟩, ⟨u₁, continuous⟩, u₂, congruent⟩ := h
  have near {x x' : RealFiltration G.Sub} (h : dist x x' ≤ ε) : dist (t • x) (t • x') ≤ t * ε := by
    grw [EuclideanCone.dist_smul_smul, h]
  refine ⟨by positivity, one, ⟨t * c, u₀, fun x hx => ?_⟩, ⟨u₁, fun x x' hx h => near (continuous x x' hx h)⟩, u₂,
    fun x hx η hη => (congruent x hx (η / t ^ 2) (by positivity)).imp fun u h X hX A hA fin mem => ?_⟩
  · obtain ⟨z, d, b, ht⟩ := height x hx
    exact ⟨t • z, near d, (b.smul t).mono (mul_le_of_le_one_left (by positivity) t1), mul_assoc (t : ℝ) .. ▸ ht.smul t⟩
  have hδ : 0 ≤ (x.freq / M) • T.depth A := smul_nonneg (by positivity)
    (T.chart.nonneg ((integrable_indicator_iff hA).2 (integrableOn_const fin)) (indicator_nonneg fun _ _ => zero_le_one))
  calc _ ≤ t ^ 2 * defect ((x.freq / M) • T.depth A) (y X) (y x) := by
        simp only [defect, pairing_smul_left hδ, EuclideanCone.norm_smul]
        grw [pairing_smul_right hδ, ← mul_pairing_le_pairing_smul hδ _ _ t.coe_nonneg t1]
        apply le_of_eq; ring
    _ ≤ _ := by
      grw [h X hX A hA fin mem]
      apply le_of_eq; field_simp

theorem IsRegularFamily.exists_precision (h : T.IsRegularFamily N M y) (conductor : T.rank = 0 ∧ M = 1 ∨ T.LogConductor) :
    ∃ M' : ℕ → ℝ≥0, (∀ k, M' k ≤ M k) ∧ (∀ k, M' k = 0 ∨ T.LogConductor) ∧ T.IsRegularFamily N M' y := by
  obtain ⟨rank, rfl⟩ | conductor := conductor
  swap
  · exact ⟨M, fun _ => le_rfl, fun _ => .inr conductor, h⟩
  obtain ⟨ε, C, h⟩ := h
  refine ⟨0, by simp, by simp, ε, C + 1, ?_⟩
  filter_upwards [h, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 : ℝ)] with k h two
  refine Sites.IsRegular.mono (M := 2 * k ^ C) ?_ le_rfl (by rw [pow_succ']; gcongr)
  generalize (k : ℝ) ^ C = L at h
  have ⟨pos, one, _, ⟨u₁, continuous⟩, u₂, congruent⟩ := h
  have near {x x'} (h : (T.gauge (N k) 0).dist x x' ≤ (2 * L)⁻¹) : (T.gauge (N k) 1).dist x x' ≤ L⁻¹ := by
    have zero a : T.lieDist a 1 = 0 := (T.lieDist_eq_zero ..).2 (Matrix.ext fun i => (rank ▸ i).elim0)
    simp only [Gauge.dist, gauge_len, zero, mul_inv, NNReal.coe_zero, NNReal.coe_one] at h ⊢
    split_ifs at h ⊢ <;> linarith
  refine ⟨pos, by linarith, (h.mono le_rfl (by linarith)).height, ⟨u₁, fun x x' hx h => continuous x x' hx (near h)⟩, u₂,
    fun x hx η hη => (congruent x hx (2 * η) (by positivity)).imp fun u h X hX A hA fin mem => ?_⟩
  have hδ : 0 ≤ (x.freq / L) • T.depth A := smul_nonneg (by positivity)
    (T.chart.nonneg ((integrable_indicator_iff hA).2 (integrableOn_const fin)) (indicator_nonneg fun _ _ => zero_le_one))
  have := h X hX A hA fin fun v hv => (mem v hv).imp_right near
  rw [show x.freq / (2 * L) = 2⁻¹ * (x.freq / L) by ring, mul_smul]
  simp only [defect, size_smul] at this ⊢
  linarith [mul_pairing_le_pairing_smul hδ (Registers.Point.filt (y k X)) (Registers.Point.filt (y k x)) (t := 2⁻¹)
    (by norm_num) (by norm_num)]

theorem IsRegularFamily.eventually_isAnalytic (h : T.IsRegularFamily N M y) (conductor : ∀ k, M k = 0 ∨ T.LogConductor) :
    ∀ᶠ C : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
      IsAnalytic T.toSites (T.gauge (N k) (M k)) 1 (k ^ C) fun x => Registers.Point.filt ((C : ℝ≥0)⁻¹ • y k x) := by
  obtain ⟨ε, C₀, h⟩ := h
  obtain ⟨c, two, doubling⟩ := T.exists_doubling
  obtain ⟨c', -, curves⟩ := T.exists_curves
  filter_upwards [eventually_gt_atTop C₀, tendsto_natCast_atTop_atTop.eventually_ge_atTop ε] with C lt le
  filter_upwards [h, tendsto_natCast_atTop_atTop.eventually_ge_atTop c] with k h large
  have C0 : 0 < C := by omega
  have k1 : (1 : ℝ) ≤ k := by linarith
  replace large := large.trans (le_self_pow₀ k1 C0.ne')
  obtain ⟨S, measures, -, bounded⟩ := curves (N k) (M k) (conductor k)
  obtain ⟨B, h₁, h₂⟩ := ((eventually_ge_atTop (c' * (1 + logRootDiscr (N k).Fixed + log (1 + M k)))).and
    ((eventually_all_finset (Primes.ramified (N k).Fixed)).2 fun p _ => eventually_ge_atTop (p : ℝ))).exists
  refine ⟨le_rfl, two.trans large, ⟨S, B, bounded B h₁ h₂, measures⟩, fun r a b => (doubling _ _ r a b).trans (by gcongr),
    (regular_smul h (t := (C : ℝ≥0)⁻¹) (by positivity) (by simpa using Nat.cast_inv_le_one C)).mono
      ?_ (pow_le_pow_right₀ k1 lt.le)⟩
  simpa using inv_mul_le_one_of_le₀ le C.cast_nonneg

variable (y z) in
abbrev triple (k : ℕ) (u : ℝ) (φ₁ φ₂ : Pt K) (g₀ g₁ g₂ : K) : G.points.Point (V k × W k × W k) :=
  G.points.sum (y k (.central u * ⟨0, g₀⟩)) (G.points.sum (z k (.central u * φ₁ * ⟨0, g₁⟩)) (z k (.central u * φ₂ * ⟨0, g₂⟩)))

theorem IsCentre.compares (centre : T.IsCentre q v 𝔔) (conductor : T.rank = 0 ∧ M = 1 ∨ T.LogConductor) (one_le : ∀ k, 1 ≤ M k)
    (hy : T.IsRegularFamily N 1 y) (hz : T.IsRegularFamily N M z) (φ : Fin 2 → ℕ → Pt K)
    (mem : ∀ i k, φ i k ∈ localSet (T.kernel v)) (nonneg : ∀ i k, 0 ≤ (φ i k).u)
    (far : ∀ i, ∀ᶠ k in atTop, (M k : ℝ) ^ T.rank ^ 2 ≤ (φ i k).freq) (test : ∀ k, G.points.Point (V k × W k × W k)) :
    ∃ c : ℕ, T.Compares q v N fun k x x' => ∃ g g' : Fin 3 → T.adicInertia 𝔔,
      (G.pairingAt x'.2).pair (test k) (triple y z k x'.1 1 1 (g' 0) (g' 1) (g' 2)) ≤
        (G.pairingAt x.2).pair (test k) (triple y z k x.1 (φ 0 k) (φ 1 k) (g 0) (g 1) (g 2)) + c * ‖test k‖ := by
  obtain ⟨c, principle⟩ := three_variables
  obtain ⟨M₀, le₀, curves₀, hy⟩ := hy.exists_precision (conductor.imp_left fun h => ⟨h.1, rfl⟩)
  obtain ⟨M', le, curves, hz⟩ := hz.exists_precision conductor
  obtain ⟨C, C0, hy, hz⟩ := ((eventually_gt_atTop 0).and
    ((hy.eventually_isAnalytic curves₀).and (hz.eventually_isAnalytic curves))).exists
  have C1 : (1 : ℝ) ≤ C := mod_cast C0
  have move i := centre.eventually_isMove N le one_le (mem i) (nonneg i) (far i) (C * c) C1
  refine ⟨C * c, ?_⟩
  filter_upwards [hy, hz, centre.eventually_isMove N (M := 1) (x := fun _ => 1) le₀ (fun _ => le_rfl) (fun _ => .inl rfl)
    (fun _ => le_rfl) (by simp) (C * c) C1, move 0, move 1] with k hy hz m₀ m₁ m₂
  rw [show ((k : ℝ) ^ (C * c))⁻¹ = (1 / k ^ C) ^ c by simp [pow_mul]] at m₀ m₁ m₂
  filter_upwards [m₀, m₁, m₂] with ψ m₀ m₁ m₂
  filter_upwards [m₀, m₁, m₂] with A m₀ m₁ m₂ band nice r r0
  have apart : 0 + 1 / 2 ≤ ψ.u := (m₀ nice r r0).apart
  refine (principle (y₀ := fun x => (C : ℝ≥0)⁻¹ • y k x) (y₁ := fun x => (C : ℝ≥0)⁻¹ • z k x) (y₂ := fun x => (C : ℝ≥0)⁻¹ • z k x)
    band.measurableSet band.real_pos (by positivity) (by gcongr _ * exp ?_; linarith [margin_nonneg k])
    hy (m₀ nice r r0) hz (m₁ nice r r0) hz (m₂ nice r r0)).mono fun u h => ?_
  obtain ⟨j₀, a₀, j₁, a₁, j₂, a₂, k₀, b₀, k₁, b₁, k₂, b₂, h⟩ := h (test k)
  have scale (t : ℝ) (a : G.points.Point (V k)) (b b' : G.points.Point (W k)) :
      (G.pairingAt ((exp u * (C * exp t)) • T.depth A)).pair (test k)
        (G.points.sum ((C : ℝ≥0)⁻¹ • a) (G.points.sum ((C : ℝ≥0)⁻¹ • b) ((C : ℝ≥0)⁻¹ • b'))) =
      (G.pairingAt (exp (u + t) • T.depth A)).pair (test k) (G.points.sum a (G.points.sum b b')) / C := by
    have pos := band.smul_pos (δ := exp u * (C * exp t)) (by positivity)
    rw [← G.points.smul_sum, ← G.points.smul_sum, Ground.pairingAt_pair pos, Ground.pairingAt_pair (band.smul_pos (exp_pos _)), div_div]
    refine congrArg₂ _ ((pairing_smul_right pos.le _ (Registers.Point.filt _) _).trans ?_) (by simp only [size_smul, exp_add]; ring)
    rw [smul_smul, exp_add]
    congr 2
    push_cast; field_simp
  replace h := ((scale ..).symm.trans_le h).trans_eq (congrArg (· + _) (scale ..))
  rw [div_add' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity)] at h
  refine ⟨![⟨k₀, b₀⟩, ⟨_, (centre.conj_mem (mem 0 k) (nonneg 0 k) b₁).2⟩, ⟨_, (centre.conj_mem (mem 1 k) (nonneg 1 k) b₂).2⟩],
    ![⟨j₀, a₀⟩, ⟨j₁, a₁⟩, ⟨j₂, a₂⟩], ?_⟩
  have e₁ (j : K) : (⟨u, j⟩ * .central ψ.u : Pt K) = .central (u + ψ.u) * ⟨0, j⟩ := by ext <;> simp
  have e₂ (j : K) (x : Pt K) : ⟨u, j⟩ * x = .central u * x * ⟨0, x.sheet⁻¹ * j * x.sheet⟩ := by ext <;> simp [mul_assoc]
  rw [e₁, e₁, e₁, e₂ k₀, e₂ k₁, e₂ k₂, ← add_sub_assoc, ← add_sub_assoc, ← sub_eq_add_neg, mul_one (c : ℝ), ← mul_rotate (C : ℝ)] at h
  simpa [triple] using h

end FontaineMazurTheory.Local.Tower
