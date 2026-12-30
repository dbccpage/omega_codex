import Gln.Reciprocity.FontaineMazur.BaseCurve.ExactHeights
import Gln.Reciprocity.FontaineMazur.BaseCurve.FermatInequality

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.BaseCurve

open Weil

variable {L D : ℝ → ℝ} {ε : ℝ}

theorem eventually_abs_pairing_sub_cutoff_le (hD : IsSmooth D) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u, |Weil.pairing D u - Weil.pairing (cutoff n D) u| ≤ ε * (exp u + 1) := by
  obtain ⟨K, hK, bound⟩ := exists_abs_zeroTerm_le
  filter_upwards [hD.regular.converges_cutoff.tendsto_weilNorm.eventually_le_const (half_pos hε),
    hD.tendsto_derivs_sub_cutoff.eventually_le_const (div_pos (half_pos hε) hK)] with n small derivs u
  have smooth := hD.sub (hD.isTest_cutoff n).isSmooth
  rw [weilNorm_sub_comm] at small
  have half : exp (u / 2) ≤ exp u + 1 := by
    rw [show exp u = exp (u / 2) * exp (u / 2) by rw [← exp_add, add_halves]]; nlinarith [exp_pos (u / 2)]
  have z : |zeroTerm (D - cutoff n D) u| ≤ ε / 2 * (exp u + 1) := calc
    _ ≤ K * (exp u + 1) * (ε / 2 / K) := (bound _ smooth u).trans (by gcongr)
    _ = _ := by field_simp
  have d := (abs_deg_le_weilNorm _).trans small
  have w := (abs_wt_le_weilNorm _).trans small
  rw [← Weil.pairing_sub hD (hD.isTest_cutoff n).isSmooth, smooth.pairing_eq]
  rw [abs_le] at z d w ⊢
  constructor <;> nlinarith [exp_pos u]

theorem eventually_integral_cutoff_le (hL : IsSmooth L) (hD : IsSmooth D) (h0 : 0 ≤ D) {d : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x y, f y ≤ f x + |x - y|) (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, 0 < D u → f (fibreSlope d (L + t • D) u) ≤ 0)
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ∫ u, cutoff n D u * max (f (fibreSlope d (cutoff n L + t • cutoff n D) u)) 0 ≤ ε := by
  obtain ⟨θ, hθ, small⟩ := exists_pos_mul_lt hε (2 * (wt D + deg D))
  filter_upwards [eventually_abs_pairing_sub_cutoff_le hL hθ, eventually_abs_pairing_sub_cutoff_le hD hθ] with n eL eD t ht
  refine (integral_mono_of_nonneg (.of_forall fun u => mul_nonneg (cutoff_nonneg h0 n u) (le_max_right _ _))
    ((hD.regular.integrable_exp_mul.fun_add hD.integrable).const_mul (2 * θ)) (.of_forall fun u => ?_)).trans ?_
  · rcases (show 0 ≤ D u from h0 u).eq_or_lt with e | pos
    · simp [← e, cutoff_of_eq_zero e.symm]
    have near : |fibreSlope d (L + t • D) u - fibreSlope d (cutoff n L + t • cutoff n D) u| ≤ 2 * θ * (exp u + 1) := by
      rw [fibreSlope, fibreSlope, Weil.pairing_add hL (hD.smul t),
        Weil.pairing_add (hL.isTest_cutoff n).isSmooth ((hD.isTest_cutoff n).isSmooth.smul t), Weil.pairing_smul,
        Weil.pairing_smul, abs_le]
      have a := abs_le.1 (eL u)
      have b := abs_le.1 (eD u)
      constructor <;> nlinarith [ht.1, ht.2]
    exact (mul_le_mul (cutoff_le h0 n u) (max_le ((hf _ _).trans (add_le_add (h t ht u pos) near)) (by positivity))
      (le_max_right _ _) pos.le).trans_eq (by ring)
  · rw [integral_const_mul, integral_add hD.regular.integrable_exp_mul hD.integrable, ← wt, ← deg]
    linarith

end FontaineMazurTheory.BaseCurve

namespace FontaineMazurTheory.IsBaseCurve

open Weil BaseCurve

variable {Λ : DepthSpace} {E : Bundle Λ} {P : PrimeDepths Λ} {S : (ℝ → ℝ) → E.Sub} {L D : ℝ → ℝ} {a : ℝ}
  (hS : IsBaseCurve P S)
include hS

theorem deg_add_deg_add_form_le {A B : ℝ → ℝ} (hL : Regular L) (L0 : 0 ≤ L) (hA : Regular A) (A0 : 0 ≤ A)
    (hB : Regular B) (B0 : 0 ≤ B) (cont : Continuous B) (disj : ∀ u, A u = 0 ∨ B u = 0) (hd : deg (L + A + B) ≤ E.dim) :
    (S (L + A)).deg + (S (L + B)).deg + (form B A - archForm B A) ≤ (S L).deg + (S (L + A + B)).deg := by
  obtain ⟨C, hC⟩ := hA.exists_abs_le
  refine le_of_tendsto' ((tendsto_sum_primeForm hB hA).const_add _) fun n => ?_
  simpa only [one_mul] using fermat_inequality_primes (hS.rochBelow _) (.of_regular hL L0) (.of_regular hA A0)
    (.of_regular hB B0) disj hd (hS.finDeg (hL.add hA) (add_nonneg L0 A0)) (hS.finDeg (hL.add hB) (add_nonneg L0 B0))
    (fun u => (abs_le.1 (hC u)).2) (P := P) one_pos hA hB cont (s := n.primesBelow) fun p hp =>
      ⟨Nat.prime_of_mem_primesBelow hp, by simpa using hS.fermatBelow (Nat.prime_of_mem_primesBelow hp) _⟩

theorem deg_regular (hD : Regular D) (h0 : 0 ≤ D) (lt : deg D < E.dim) : (S D).deg = -exactHeight E.dim D := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (hS.degGE hD h0 lt.le).2
  obtain ⟨θ, small, hθ, room⟩ := ((eventually_mul_lt (5 + 2 * wt D) hε).and (Ioo_mem_nhdsGT (sub_pos.2 lt))).exists
  obtain ⟨F, hF, lim⟩ := hD.exists_test_below h0
  obtain ⟨k, hk⟩ := (((Converges.const hD).sub lim).tendsto_Q.eventually_lt_const (by simpa using hθ)).exists
  obtain ⟨hA, A0, le⟩ := hF k
  generalize F k = A at *
  obtain ⟨c, Av⟩ := eventually_atTop.1 hA.eventually_atTop
  obtain ⟨B, hB, B0, Bv, Bd, -, BQ⟩ := hA.exists_test_completion hθ (c + log 2)
  have rA := hA.regular
  have rB := hB.regular
  have rL := hD.sub rA
  have L0 := sub_nonneg.2 le
  have w := mul_le_mul (wt_mono rA hD le) Bd (deg_nonneg B0) (wt_nonneg h0)
  obtain ⟨L, rfl⟩ : ∃ L, D = L + A := ⟨D - A, by simp⟩
  rw [add_sub_cancel_right] at rL L0 hk
  have hd : deg (L + A + B) ≤ E.dim := by rw [deg_add hD rB]; linarith
  have lower {D} (hD : Regular D) (h0 : 0 ≤ D) (le : deg D ≤ E.dim) :=
    hS.val_of_le (.of_regular hD h0) le ▸ hS.deg_le_of_le hD h0 (hS.finDeg hD h0) le_rfl
  have key := hS.deg_add_deg_add_form_le rL L0 rA A0 rB B0 hB.continuous
    (fun u => (le_total c u).imp (Av u) fun h => Bv u (by linarith [log_pos one_lt_two])) hd
  have h₁ := lower (hD.add rB) (add_nonneg h0 B0) hd
  have h₂ := lower rL L0 (by linarith [deg_add rL rA, deg_nonneg A0])
  have h₃ := (hS.degGE (rL.add rB) (add_nonneg L0 B0) (by linarith [deg_add rL rA, deg_add rL rB, deg_nonneg A0])).2
  have q := Q_add_le rL (rA.add rB)
  rw [archForm_comm rB rA, form_comm rB rA, form_eq rA rB] at key
  simp only [exactHeight, deg_add, wt_add, Q_add, polar_add_right, hD, rL, rA, rB, rA.add rB] at h₁ h₃ q BQ w small ⊢
  linarith [archForm_le rA rB A0 B0 (fun v hv => Av v hv.le) fun v hv => Bv v hv.le]

theorem tendsto_sections_cutoff (hD : Regular D) (h0 : 0 ≤ D) (lt : deg D < E.dim) :
    Tendsto (fun n => S (cutoff n D)) atTop (𝓝 (S D)) ∧
      Tendsto (fun n => (S (cutoff n D)).deg) atTop (𝓝 (S D).deg) := by
  have lim := hD.converges_cutoff
  refine ⟨hS.tendsto (.of_forall fun n => .of_regular (hD.cutoff n) (cutoff_nonneg h0 n)) (.of_regular hD h0)
    lim.tendsto_integral_abs, ?_⟩
  rw [hS.deg_regular hD h0 lt]
  exact (((lim.tendsto_deg.const_sub E.dim).mul lim.tendsto_wt).add lim.tendsto_Q).neg.congr'
    ((lim.tendsto_deg.eventually_lt_const lt).mono fun n hn => (hS.deg_regular (hD.cutoff n) (cutoff_nonneg h0 n) hn).symm)

theorem deg_le_of_cutoff (hL : Regular L) (hL0 : 0 ≤ L) (hD : Regular D) (h0 : 0 ≤ D) (lt : deg (L + D) < E.dim)
    {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀))
    (h : ∀ ε > 0, ∀ᶠ n in atTop, deg (cutoff n L + cutoff n D) < E.dim → ∀ X : E.Sub, X.FinDeg →
      S (cutoff n L + cutoff n D) ≤ X → X ≤ S (cutoff n L) → X.deg ≤ c n + a * val X + ε)
    {X : E.Sub} (hX : X.FinDeg) (l : S (L + D) ≤ X) (l' : X ≤ S L) : X.deg ≤ c₀ + a * val X := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨lim, lim'⟩ := hS.tendsto_sections_cutoff (hL.add hD) (add_nonneg hL0 h0) lt
  have const := tendsto_const_nhds (x := X) (f := (atTop : Filter ℕ))
  have := IsDegree.le_of_tendsto Bundle.Sub.deg (const.inf_nhds lim) ((lim'.const_add X.deg).sub
    ((hc.add (((continuous_val.tendsto _).comp (const.sup_nhds lim)).const_mul a)).add_const ε)) ?_
  · rw [inf_of_le_right l, sup_of_le_left l] at this
    linarith [this.2]
  filter_upwards [h ε hε, (hL.add hD).converges_cutoff.tendsto_deg.eventually_lt_const lt] with n h lt
  simp only [cutoff_add, Function.comp_apply] at lt ⊢
  have fin := hS.finLE_of_regular_of_le (hL.cutoff n) (cutoff_nonneg hL0 n) ((hL.cutoff n).add (hD.cutoff n))
    (le_add_of_nonneg_right (cutoff_nonneg h0 n))
  refine ⟨hX.inf fin.finDeg_left, ?_⟩
  linarith [IsDegree.supermodular Bundle.Sub.deg hX fin.finDeg_left, h lt _ (hX.sup fin.finDeg_left) le_sup_right
    (sup_le (l'.trans (hS.finLE_of_regular_of_le (hL.cutoff n) (cutoff_nonneg hL0 n) hL (cutoff_le hL0 n)).le) fin.le)]

theorem deg_smooth (hD : IsSmooth D) (h0 : 0 ≤ D) (lt : deg D < E.dim) : (S D).deg = -exactHeight E.dim D :=
  hS.deg_regular hD.regular h0 lt

theorem slopesLE_smooth (hL : IsSmooth L) (hL0 : 0 ≤ L) (hD : IsSmooth D) (h0 : 0 ≤ D) (lt : deg (L + D) < E.dim)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, 0 < D u → fibreSlope E.dim (L + t • D) u ≤ a) :
    SlopesLE Bundle.Sub.deg (S (L + D)) (S L) a := by
  have fin := hS.finLE_of_regular_of_le hL.regular hL0 (hL.add hD).regular (le_add_of_nonneg_right h0)
  obtain ⟨lim, lim'⟩ := hS.tendsto_sections_cutoff (hL.add hD).regular (add_nonneg hL0 h0) lt
  refine ⟨fin.1, fin.2, fin.3, fun hX l l' => ?_⟩
  have := hS.deg_le_of_cutoff (a := a) hL.regular hL0 hD.regular h0 lt
    (lim'.sub (((continuous_val.tendsto _).comp lim).const_mul a)) (fun ε hε => ?_) hX l l'
  · linarith
  filter_upwards [eventually_integral_cutoff_le hL hD h0 (f := (· - a)) (fun x y => by linarith [neg_le_abs (x - y)])
    (fun t ht u hu => sub_nonpos.2 (h t ht u hu)) hε] with n int lt X hX l l'
  have tL := hL.isTest_cutoff n
  have tD := hD.isTest_cutoff n
  have L0 := cutoff_nonneg hL0 n
  have D0 := cutoff_nonneg h0 n
  simp only [cutoff_add, Function.comp_apply]
  linarith [hS.deg_le_path_add ⟨tL.isSmooth, _, tL, by simpa using .zero⟩ L0 tD D0 lt int hX l l',
    hS.deg_eq (tL.add tD) (add_nonneg L0 D0) lt,
    hS.deg_eq tL L0 (by linarith [deg_add tL.regular tD.regular, deg_nonneg D0])]

theorem slopesGE_smooth (hL : IsSmooth L) (hL0 : 0 ≤ L) (hD : IsSmooth D) (h0 : 0 ≤ D) (lt : deg (L + D) < E.dim)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, 0 < D u → a ≤ fibreSlope E.dim (L + t • D) u) :
    SlopesGE Bundle.Sub.deg (S (L + D)) (S L) a := by
  have fin := hS.finLE_of_regular_of_le hL.regular hL0 (hL.add hD).regular (le_add_of_nonneg_right h0)
  obtain ⟨lim, lim'⟩ := hS.tendsto_sections_cutoff hL.regular hL0 (by linarith [deg_add hL.regular hD.regular, deg_nonneg h0])
  refine ⟨fin.1, fin.2, fin.3, fun hX l l' => ?_⟩
  have := hS.deg_le_of_cutoff (a := a) hL.regular hL0 hD.regular h0 lt
    (lim'.sub (((continuous_val.tendsto _).comp lim).const_mul a)) (fun ε hε => ?_) hX l l'
  · linarith
  filter_upwards [eventually_integral_cutoff_le hL hD h0 (f := (a - ·)) (fun x y => by linarith [le_abs_self (x - y)])
    (fun t ht u hu => sub_nonpos.2 (h t ht u hu)) hε] with n int lt X hX l l'
  have tL := hL.isTest_cutoff n
  rw [Function.comp_apply]
  linarith [le_slopeDeficit Bundle.Sub.deg a hX l l', hS.slopeDeficit_path ⟨tL.isSmooth, _, tL, by simpa using .zero⟩
    (cutoff_nonneg hL0 n) (hD.isTest_cutoff n) (cutoff_nonneg h0 n) lt (α := ε) (β := 0)
    fun t ht => (int t ht).trans (by simp)]

end FontaineMazurTheory.IsBaseCurve
