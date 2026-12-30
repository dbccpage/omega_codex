import Gln.Reciprocity.FontaineMazur.BaseCurve.SectionSlopes
import Gln.Reciprocity.FontaineMazur.BaseCurve.SlabDepth
import Gln.Reciprocity.FontaineMazur.Ground.Slope.HarderNarasimhanSteps
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory

open Weil BaseCurve

variable {Λ : DepthSpace} {E : Bundle Λ} {P : PrimeDepths Λ} {S : (ℝ → ℝ) → E.Sub} {A B D G ψ : ℝ → ℝ}
  {d m x K ε : ℝ}

namespace BaseCurve

structure NullAtEnds (G : ℝ → ℝ) : Prop where
  smooth : IsSmooth G
  exists_test : ∃ L, IsTest L ∧ IsNull (G - L)

theorem NullAtEnds.of_isNull (hN : IsNull G) (hs : IsSmooth G) : NullAtEnds G := ⟨hs, 0, .zero, by simpa⟩

theorem NullAtEnds.add (hG : NullAtEnds G) (hD : IsTest D) : NullAtEnds (G + D) :=
  let ⟨L, hL, h⟩ := hG.2
  ⟨hG.1.add hD.isSmooth, L + D, hL.add hD, by simpa⟩

theorem NullAtEnds.exists_completion (hG : NullAtEnds G) (hd : deg G < d) (lt : m < fibreSlope d G x) :
    ∃ B, IsSmooth B ∧ 0 ≤ B ∧ (∀ u, dist u x ≤ 1 → B u = 0) ∧ IsNull (G + B) ∧ deg (G + B) < d ∧
      m + wt (G + B) < finiteTerm B x := by
  obtain ⟨smooth, L, hL, null⟩ := hG
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt (lt_min (sub_pos.2 hd) (sub_pos.2 lt)) (2 + 3 * exp x)
  rw [lt_min_iff] at small
  obtain ⟨r, hr, r0, rv, rd, -, rn⟩ := hL.exists_high_completion hε (x + 1)
  obtain ⟨ν, hν, νd, νw, νv⟩ := exists_low_balanced (c := d - ε - deg G - deg r)
    (by linarith [mul_pos (exp_pos x) hε]) hε (x - 1)
  have vanish : ∀ u, dist u x ≤ 1 → ν u + r u = 0 := fun u hu => by
    have := abs_le.1 hu
    rw [νv u (by linarith), rv u (by linarith), add_zero]
  have hB := hν.smooth.add hr
  have null : IsNull (G + (ν + r)) := by convert (null.add rn).add hν.isNull using 1; abel
  have dg : deg (G + (ν + r)) = d - ε := by
    rw [deg_add smooth.regular hB.regular, deg_add hν.regular hr.regular]; linarith
  refine ⟨ν + r, hB, add_nonneg hν.nonneg r0, vanish, null, by linarith, ?_⟩
  have e := null.pairing_eq (smooth.add hB) x
  rw [Weil.pairing_add smooth hB, dg, Weil.pairing.eq_1 (ν + r)] at e
  have arch := archTerm_add_le (u := x) hν.regular hr.regular hν.nonneg r0 fun v hv =>
    vanish v (hv.le.trans (by linarith [log_two_lt_d9]))
  rw [fibreSlope] at small
  linarith [mul_le_mul_of_nonneg_left rd (exp_pos x).le]

theorem continuous_fibreSlope (hG : IsSmooth G) (d : ℝ) : Continuous (fibreSlope d G) :=
  (continuous_exp.const_mul d).sub hG.continuous_pairing

theorem test_induction {Good : (ℝ → ℝ) → Prop}
    (add : ∀ ψ ψ', IsTest ψ → 0 ≤ ψ → IsTest ψ' → 0 ≤ ψ' → Good ψ → Good ψ' → Good (ψ + ψ'))
    (near : ∀ x : ℝ, ∃ r > 0, ∀ ψ, IsTest ψ → 0 ≤ ψ → (∀ u, ψ u ≠ 0 → dist u x ≤ r) → Good ψ)
    (hD : IsTest D) (h0 : 0 ≤ D) : Good D := by
  choose r hr near using near
  have zero : Good 0 := near 0 0 .zero le_rfl (by simp)
  obtain ⟨w, hw, cover⟩ := lebesgue_number_lemma_of_metric (c := fun x => Metric.ball x (r x)) hD.hasCompactSupport
    (fun _ => Metric.isOpen_ball) fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (hr x)⟩
  have hv := half_pos hw
  have test (a b : ℝ) := (isTest_plateau hv a b).mul hD
  have nonneg {a b : ℝ} (h : a ≤ b) := mul_nonneg (plateau_nonneg hv h) h0
  have one (a : ℝ) : Good (plateau (w / 2) a (a + w / 2) * D) := by
    have le : a ≤ a + w / 2 := by linarith
    have supp : ∀ u, (plateau (w / 2) a (a + w / 2) * D) u ≠ 0 → a < u ∧ u < a + w / 2 + w / 2 := fun u hu =>
      ⟨not_le.1 (mt (plateau_of_le hv le) (left_ne_zero_of_mul hu)),
        not_le.1 (mt (plateau_of_ge hv le) (left_ne_zero_of_mul hu))⟩
    by_cases h : plateau (w / 2) a (a + w / 2) * D = 0
    · rwa [h]
    obtain ⟨v, hv⟩ := Function.ne_iff.1 h
    obtain ⟨x, sub⟩ := cover v (subset_tsupport D (right_ne_zero_of_mul hv))
    refine near x _ (test _ _) (nonneg le) fun u hu => le_of_lt (sub (show |u - v| < w from abs_lt.2 ⟨?_, ?_⟩)) <;>
      linarith [supp u hu, supp v hv]
  have many (a : ℝ) (n : ℕ) : Good (plateau (w / 2) a (a + n * (w / 2)) * D) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      have := add _ _ (test _ _) (nonneg (le_add_of_nonneg_right (by positivity))) (test _ _)
        (nonneg (le_add_of_nonneg_right hv.le)) ih (one (a + n * (w / 2)))
      rwa [← add_mul, plateau_add_plateau, add_assoc, ← add_one_mul, ← Nat.cast_succ] at this
  obtain ⟨R, -, vanish⟩ := hD.exists_eq_zero
  obtain ⟨n, hn⟩ := exists_nat_ge ((2 * R + w) / (w / 2))
  rw [div_le_iff₀ hv] at hn
  convert many (-R - w) n using 1
  ext u
  rcases le_or_gt R |u| with h | h
  · simp [vanish u h]
  · rw [abs_lt] at h
    rw [Pi.mul_apply, plateau_eq_one hv (by linarith) (by linarith), one_mul]

theorem eventually_mul_lt (c : ℝ) (hε : 0 < ε) : ∀ᶠ h in 𝓝[>] 0, h * c < ε :=
  nhdsWithin_le_nhds (((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).eventually_lt_const hε)

theorem eventually_smul_le (hD : IsTest D) (hε : 0 < ε) : ∀ᶠ h in 𝓝[>] 0, ∀ u, h * D u ≤ ε := by
  obtain ⟨C, hC⟩ := hD.exists_abs_le
  filter_upwards [eventually_mul_lt C hε, self_mem_nhdsWithin] with h lt (pos : 0 < h) u
  exact (mul_le_mul_of_nonneg_left (abs_le.1 (hC u)).2 pos.le).trans lt.le

end BaseCurve

namespace IsBaseCurve

variable (hS : IsBaseCurve P S)

include hS

theorem exists_forces (hB : IsSmooth B) (h0 : 0 ≤ B) (lt : m < finiteTerm B x) (M : ℝ → ℝ) :
    ∃ δ : Λ, 0 ≤ δ ∧ m < size δ ∧ Forces S M B x δ := by
  obtain ⟨C, hC⟩ := hB.regular
  obtain ⟨n, hn⟩ := (eventually_abs_finiteTerm_sub_le C |x| (half_pos (sub_pos.2 lt))).exists
  have := Reach.sum (S := S) (M := M) (B := B) (x := x) (f := fun p => primeTerm p B x) (P.apart n.primesBelow) fun p hp => by
    have hp := Nat.prime_of_mem_primesBelow hp
    simpa using FermatBelow.reach_primeTerm (P := P) (b := 1) (x := x) (by simpa using hS.fermatBelow hp (M + B)) hp one_pos
      (hS.rochBelow (M + B)) hB.regular h0 hB.continuous
  obtain ⟨δ, -, -, hδ, -, h⟩ := this m (by linarith [(abs_le.1 (hn B hC x le_rfl)).2])
  exact ⟨δ, hδ, h⟩

theorem slopeDeficit_slab_le_liouville (hG : Regular G) (G0 : 0 ≤ G) (hψ : Regular ψ) (ψ0 : 0 ≤ ψ) (hB : Regular B) (B0 : 0 ≤ B)
    (disj : ∀ u, ψ u = 0 ∨ B u = 0) (hd : deg (G + B) + deg ψ ≤ E.dim)
    (ht : (S (G + B)).DegGE (-((E.dim - deg (G + B)) * wt (G + B) + K))) {δ : Λ} (hδ : 0 ≤ δ)
    (sz : m + wt (G + B) ≤ size δ) (red : (S (G + B)).red δ ≤ (S (G + ψ)).red δ) (s : ℝ) :
    slopeDeficit Bundle.Sub.deg (S (G + ψ)) (S G) s ≤ max (s - m) 0 * deg ψ + K := by
  have dG := IsDivisor.of_regular hG G0
  have dψ := IsDivisor.of_regular hψ ψ0
  have dB := IsDivisor.of_regular hB B0
  have := dψ.deg_nonneg
  have := dB.deg_nonneg
  have := dG.deg_add dB
  refine slopeDeficit_le (hS.finLE_of_regular_of_le hG G0 (hG.add hψ) dψ.le_add_right) fun X hX l l' => ?_
  have sup := hS.sup_of_disjoint dG dψ dB disj (by rwa [add_right_comm, (dG.add dB).deg_add dψ])
  have e : S (G + B) ⊔ X = S G :=
    le_antisymm (sup_le (le_sup_right.trans sup.le) l') (by rw [← sup, sup_comm]; gcongr)
  have h := liouville ht.1 hX hδ
  rw [contact_of_red_le (red.trans (Bundle.Sub.red_mono l δ)), relVal_eq_val_sup_sub, e] at h
  have h' := hS.deg_le_of_le (hG.add hB) (add_nonneg G0 B0) (ht.1.inf hX) inf_le_left
  rw [eq_sub_of_add_eq' (val_sup_add_val_inf (S (G + B)) X), e, hS.val_of_le (dG.add dB) (by linarith)] at h'
  have y0 := sub_nonneg.2 (val_mono l')
  have y1 : val (S G) - val X ≤ deg ψ := by
    have := val_mono l
    rw [hS.val_of_le (dG.add dψ) (by rw [dG.deg_add dψ]; linarith), dG.deg_add dψ] at this
    rw [hS.val_of_le dG (by linarith)]
    linarith
  linarith [ht.2, mul_le_mul_of_nonneg_right sz y0, mul_le_mul (le_max_left (s - m) 0) y1 y0 (le_max_right _ _)]

theorem eventually_slopeDeficit_thin_slab_le (hG : NullAtEnds G) (hd : deg G < E.dim) (lt : m < fibreSlope E.dim G x) (s : ℝ) :
    ∃ r > 0, ∀ ψ, IsTest ψ → 0 ≤ ψ → (∀ u, ψ u ≠ 0 → dist u x ≤ r) → ∀ A, IsTest A → ∀ ε > 0,
      ∀ᶠ h : ℝ in 𝓝[>] 0, 0 ≤ G + h • A →
        slopeDeficit Bundle.Sub.deg (S (G + h • A + h • ψ)) (S (G + h • A)) s ≤ h * (max (s - m) 0 * deg ψ + ε) := by
  obtain ⟨K, rough⟩ := hS.exists_rough
  obtain ⟨B, hB, B0, vanish, null, hd, lt⟩ := hG.exists_completion hd lt
  obtain ⟨δ, hδ, sz, f⟩ := hS.exists_forces hB B0 lt (G + 2)
  obtain ⟨r, f, hr, r1⟩ := (Eventually.and f (Ioo_mem_nhdsGT one_pos)).exists
  refine ⟨r, hr, fun ψ hψ ψ0 supp A hA ε hε => ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_smul_le hψ hr, eventually_smul_le hA hr,
    eventually_mul_lt (K * Q A) hε, eventually_mul_lt (wt A) (sub_pos.2 sz),
    eventually_mul_lt (deg A + deg ψ) (sub_pos.2 hd)] with h (pos : 0 < h) ψr Ar hQ hw hdeg nonneg
  have rA := hA.regular.smul h
  have reg := hG.1.regular.add rA
  have dψ := (IsDivisor.of_isTest hψ ψ0).smul pos.le
  have dg : deg (G + h • A + B) + deg (h • ψ) < E.dim := by
    rw [add_right_comm G, deg_add null.regular rA, deg_smul, deg_smul]; linarith
  refine (hS.slopeDeficit_slab_le_liouville (m := m) reg nonneg (hψ.regular.smul h) dψ.1 hB.regular B0
    (fun u => or_iff_not_imp_left.2 fun ne => vanish u ((supp u (right_ne_zero_of_mul ne)).trans r1.le)) dg.le
    (rough _ (reg.add hB.regular) (add_nonneg nonneg B0) (by linarith [dψ.deg_nonneg])) hδ ?_
    (f _ _ (.of_regular reg nonneg) ⟨dψ, ψr, fun u hu => supp u (right_ne_zero_of_mul hu.ne')⟩ fun u => ?_) s).trans ?_
  · rw [add_right_comm G, wt_add null.regular rA, wt_smul]; linarith
  · change G u + h * A u + h * ψ u ≤ G u + 2
    linarith [ψr u, Ar u]
  · rw [add_right_comm G, null.Q_add_left rA, Q_smul, deg_smul]
    linarith [mul_lt_mul_of_pos_left hQ pos]

theorem eventually_slopeDeficit_layer (hG : NullAtEnds G) (hd : deg G < E.dim) (hD : IsTest D) (h0 : 0 ≤ D)
    (hA : IsTest A) {s : ℝ} (lt : ∫ u, D u * max (s - fibreSlope E.dim G u) 0 < m) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 0 ≤ G + h • A →
      slopeDeficit Bundle.Sub.deg (S (G + h • A + h • D)) (S (G + h • A)) s ≤ h * m := by
  have cont := continuous_fibreSlope hG.1 E.dim
  obtain ⟨θ, hθ, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) (deg D)
  obtain ⟨g, hg, e⟩ : ∃ g, Continuous g ∧ ∀ u, g u = max (s - fibreSlope E.dim G u) 0 + θ := ⟨_, by fun_prop, fun _ => rfl⟩
  refine test_induction (Good := fun ψ => ∀ A, IsTest A → ∀ m, ∫ u, ψ u * g u < m → ∀ᶠ h : ℝ in 𝓝[>] 0, 0 ≤ G + h • A →
    slopeDeficit Bundle.Sub.deg (S (G + h • A + h • ψ)) (S (G + h • A)) s ≤ h * m) ?_ (fun x => ?_) hD h0 A hA m ?_
  · intro ψ ψ' hψ ψ0 hψ' ψ0' H H' A hA m lt
    simp only [Pi.add_apply, add_mul] at lt
    rw [integral_add (hψ.integrable_mul hg) (hψ'.integrable_mul hg), ← lt_sub_iff_add_lt] at lt
    obtain ⟨m₁, l, l'⟩ := exists_between lt
    filter_upwards [self_mem_nhdsWithin, H A hA m₁ l, H' _ (hA.add hψ) (m - m₁) (by linarith)] with h (pos : 0 < h) H H' nonneg
    simp only [smul_add, ← add_assoc] at H' ⊢
    have r₀ := hG.1.regular.add (hA.regular.smul h)
    have r₁ := r₀.add (hψ.regular.smul h)
    have n₁ := add_nonneg nonneg (smul_nonneg pos.le ψ0)
    linarith [H nonneg, H' n₁, slopeDeficit_le_add Bundle.Sub.deg
      (hS.finLE_of_regular_of_le r₁ n₁ (r₁.add (hψ'.regular.smul h)) (le_add_of_nonneg_right (smul_nonneg pos.le ψ0')))
      (hS.finLE_of_regular_of_le r₀ nonneg r₁ (le_add_of_nonneg_right (smul_nonneg pos.le ψ0))) s]
  · obtain ⟨r, hr, H⟩ := hS.eventually_slopeDeficit_thin_slab_le hG hd (x := x) (sub_lt_self _ (half_pos hθ)) s
    obtain ⟨r', hr', near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
      ((hg.tendsto x).eventually_const_lt (u := max (s - (fibreSlope E.dim G x - θ / 2)) 0) (by rw [e]; grind))
    refine ⟨min r r', by positivity, fun ψ hψ ψ0 supp A hA m lt => ?_⟩
    have : max (s - (fibreSlope E.dim G x - θ / 2)) 0 * deg ψ ≤ ∫ u, ψ u * g u := by
      rw [mul_comm, deg, ← integral_mul_const]
      refine integral_mono (hψ.integrable.mul_const _) (hψ.integrable_mul hg) fun u => ?_
      by_cases z : ψ u = 0
      · simp [z]
      · exact mul_le_mul_of_nonneg_left (near ((supp u z).trans (min_le_right _ _))).le (ψ0 u)
    simpa only [add_sub_cancel] using
      H ψ hψ ψ0 (fun u hu => (supp u hu).trans (min_le_left _ _)) A hA _ (sub_pos.2 (this.trans_lt lt))
  · simp only [e, mul_add]
    rw [integral_add (hD.integrable_mul (by fun_prop)) (hD.integrable.mul_const _), integral_mul_const]
    exact lt_sub_iff_add_lt'.1 small

end IsBaseCurve

end FontaineMazurTheory
