import Gln.Reciprocity.FontaineMazur.BaseCurve.Basic
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Contact
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Basic
import Gln.Reciprocity.FontaineMazur.WeilPairing.Approximation
import Gln.Reciprocity.FontaineMazur.WeilPairing.SmoothFunctions
import Gln.Reciprocity.FontaineMazur.Primes.Main

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory

open Weil BaseCurve

variable {Λ : DepthSpace} {E : Bundle Λ} {P : PrimeDepths Λ} {S : (ℝ → ℝ) → E.Sub} {D : ℝ → ℝ} {c K : ℝ}

theorem BaseCurve.exists_well_below (hD : IsTest D) (lt : c < wt D) : ∃ D', Regular D' ∧ 0 ≤ D' ∧ c < wt D' ∧
    ∃ η > 0, ∀ v w, 0 < D' v → dist w v ≤ η → η + D' v ≤ D w := by
  obtain ⟨χ, hχ, χ0, one⟩ := exists_test_ge (D := fun u => if D u = 0 then 0 else 1) (C := 1)
    (hD.hasCompactSupport.comp_left (g := fun x : ℝ => if x = 0 then (0 : ℝ) else 1) (by simp))
    fun u => by split_ifs <;> norm_num
  obtain ⟨θ, hθ, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) (wt χ)
  obtain ⟨r, hr, near⟩ := Metric.uniformContinuous_iff_le.1
    (hD.hasCompactSupport.uniformContinuous_of_continuous hD.continuous) _ (half_pos hθ)
  have reg := hD.regular.sub (hχ.regular.smul θ)
  refine ⟨(D - θ • χ) ⊔ 0, reg.sup .zero, le_sup_right, ?_, min r (θ / 2), by positivity, fun v w pos le => ?_⟩
  · refine lt_of_lt_of_le ?_ (wt_mono reg (reg.sup .zero) le_sup_left)
    rw [wt_sub hD.regular (hχ.regular.smul θ), wt_smul]
    linarith
  have pos : 0 < D v - θ * χ v := by simpa using pos
  have ne : D v ≠ 0 := by linarith [mul_nonneg hθ.le (χ0 v)]
  have : 1 ≤ χ v := by simpa [ne] using one v
  have d := (abs_le.1 (near (le.trans (min_le_left _ _)))).1
  change _ + max (D v - θ * χ v) 0 ≤ _
  rw [max_eq_left pos.le]
  nlinarith [min_le_right r (θ / 2)]

namespace IsBaseCurve

variable (hS : IsBaseCurve P S)

include hS

theorem degGE_of_test
    (h : ∀ D, IsTest D → 0 ≤ D → deg D < E.dim → (S D).DegGE (-((E.dim - deg D) * wt D + K * Q D)))
    (hD : Regular D) (h0 : 0 ≤ D) (lt : deg D < E.dim) : (S D).DegGE (-((E.dim - deg D) * wt D + K * Q D)) := by
  obtain ⟨F, hF, lim⟩ := hD.exists_test_below h0
  have := IsDegree.le_of_tendsto Bundle.Sub.deg
    (hS.tendsto (.of_forall fun n => .of_isTest (hF n).1 (hF n).2.1) (.of_regular hD h0) lim.tendsto_integral_abs)
    (((lim.tendsto_deg.const_sub E.dim).mul lim.tendsto_wt).add (lim.tendsto_Q.const_mul K)).neg
    ((lim.tendsto_deg.eventually_lt_const lt).mono fun n hn =>
      let ⟨a, b⟩ := h _ (hF n).1 (hF n).2.1 hn
      ⟨a, b⟩)
  exact ⟨this.1, this.2⟩

theorem exists_rough : ∃ K, ∀ D, Regular D → 0 ≤ D → deg D < E.dim →
    (S D).DegGE (-((E.dim - deg D) * wt D + K * Q D)) := hS.rough.imp fun _ h _ => hS.degGE_of_test h

theorem finDeg (hD : Regular D) (h0 : 0 ≤ D) : (S D).FinDeg := by
  rcases lt_or_ge (deg D) E.dim with lt | le
  · exact (hS.exists_rough.choose_spec D hD h0 lt).1
  · simp [hS.eq_bot (.of_regular hD h0) le]

theorem finLE_of_regular_of_le {L : ℝ → ℝ} (hL : Regular L) (h0 : 0 ≤ L) (hD : Regular D) (le : L ≤ D) : FinLE (S D) (S L) :=
  ⟨hS.anti (.of_regular hL h0) (.of_regular hD (h0.trans le)) le, hS.finDeg hD (h0.trans le), hS.finDeg hL h0⟩

theorem eventually_le_deg (hD : Regular D) (h0 : 0 ≤ D) (hc : c < 0) :
    ∀ᶠ a in atBot, c ≤ (S (translate a D)).deg := by
  have div := (IsDivisor.of_regular hD h0).translate
  rcases lt_or_ge (deg D) E.dim with lt | le
  · obtain ⟨K, h⟩ := hS.exists_rough
    have lim := tendsto_exp_atBot.mul_const (-((E.dim - deg D) * wt D + K * Q D))
    rw [zero_mul] at lim
    filter_upwards [lim.eventually_const_lt hc] with a ha
    have := (h _ (hD.translate a) (div a).1 (by simpa)).2
    rw [deg_translate, wt_translate, Q_translate] at this
    linarith
  · exact .of_forall fun a => by simpa [hS.eq_bot (div a) (by simpa)] using hc.le

theorem eventually_low_depth (hD : IsTest D) (h0 : 0 ≤ D) (lt : c < wt D) : ∃ η > 0, ∀ᶠ a in atBot,
    ∃ δ : Λ, 0 ≤ δ ∧ c ≤ size δ ∧ ∀ L ψ, IsDivisor L → IsDivisor ψ → (∀ u, ψ u ≤ η) →
      (∀ u, 0 < ψ u → u ∈ Icc a (a + η)) → (S (L + D)).red δ ≤ (S (L + ψ)).red δ := by
  obtain ⟨D', reg, nonneg, lt, η, hη, below⟩ := exists_well_below hD lt
  obtain ⟨R, -, h⟩ := Primes.hasDensity_one.eventually_exists_sum_wt (.inl reg) nonneg (c := c) (by simpa)
  refine ⟨η, hη, h.mono fun a ha => ?_⟩
  set s := Primes.between (exp (-a - R)) (exp (-a + R))
  have prime : ∀ p ∈ s, p.Prime := fun p hp => (Primes.mem_between.1 hp).1
  have apart := (P.apart s).smul (f := fun p : ℕ => exp a * D' (a + log p)) fun p _ => mul_nonneg (exp_pos a).le (nonneg _)
  refine ⟨_, apart.sum_nonneg, ?_, fun L ψ hL hψ le supp => Bundle.Sub.red_le_depth_sum apart fun p hp => ?_⟩
  · rw [P.size_sum_smul prime]
    exact ha.le.trans (Finset.sum_le_sum fun p _ => by linarith)
  rcases (show 0 ≤ D' (a + log p) from nonneg _).eq_or_lt with e | pos
  · simp [← e]
  refine hS.fermat (prime p hp) hL (.of_isTest hD h0) hψ one_ne_zero (by positivity) fun u hu => ?_
  obtain ⟨u₁, u₂⟩ := supp u hu
  rw [Int.cast_one, one_mul, min_eq_left (exp_le_exp.2 (le_add_of_nonneg_right (log_natCast_nonneg p)))]
  refine le_trans (add_le_add (le u) ?_) (below _ _ pos (abs_le.2 ⟨by linarith, by linarith⟩))
  rw [div_le_iff₀' (exp_pos u)]
  gcongr

theorem deg_le_of_lt_wt (hD : IsTest D) (h0 : 0 ≤ D) (lt : c < wt D) {X : E.Sub} (hX : X.FinDeg) (le : X ≤ S D) :
    X.deg + c * val X ≤ 0 := by
  have := hS.isNeutral
  obtain ⟨η, hη, low⟩ := hS.eventually_low_depth hD h0 lt
  obtain ⟨ψ, hψ, ψ0, pos, thin, supp⟩ : ∃ ψ, Regular ψ ∧ 0 ≤ ψ ∧ 0 < deg ψ ∧ (∀ u, ψ u ≤ η) ∧
      ∀ u, ψ u ≠ 0 → u ∈ Icc 0 η := by
    refine ⟨η • block 0 η, (Regular.block ..).smul η, smul_nonneg hη.le (block_nonneg 0 η),
      by simp [deg_block hη.le, hη], fun u => ?_, fun u => ?_⟩ <;>
      simp only [Pi.smul_apply, block_apply, smul_eq_mul, mem_Icc, mul_ite, mul_one, mul_zero] <;> grind
  have div (i : ℕ) := ((IsDivisor.of_regular hψ ψ0).smul i.cast_nonneg).translate
  have fin (i : ℕ) (a : ℝ) := hS.finDeg ((hψ.smul i).translate a) (div i a).1
  have key : ∀ i : ℕ, ∀ ε > 0, ∀ᶠ a in atBot, X.deg + c * val X ≤
      (X ⊓ S (translate a ((i : ℝ) • ψ))).deg + c * val (X ⊓ S (translate a ((i : ℝ) • ψ))) + ε := by
    intro i
    induction i with
    | zero =>
      refine fun ε hε => .of_forall fun a => ?_
      rw [show translate a (((0 : ℕ) : ℝ) • ψ) = 0 by ext; simp, hS.map_zero, inf_top_eq]
      linarith
    | succ i ih =>
      intro ε hε
      obtain ⟨b, vanish⟩ := eventually_atBot.1 hD.eventually_atBot
      filter_upwards [ih _ (half_pos hε), low, eventually_le_atBot (b - η), hS.eventually_le_deg (hψ.smul (i + 1 : ℕ))
        (smul_nonneg (Nat.cast_nonneg _) ψ0) (neg_neg_of_pos (half_pos hε))] with a ih ⟨δ, hδ, sz, red⟩ ab small
      have e : translate a ((i : ℝ) • ψ) + translate a ψ = translate a (((i + 1 : ℕ) : ℝ) • ψ) := by
        ext; simp [add_mul]
      have dψ := (IsDivisor.of_regular hψ ψ0).translate a
      have red := red _ _ (div i a) dψ (fun u => thin _) fun u hu => by
        have := supp (u - a) hu.ne'
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      have inf := hS.inf_of_disjoint .zero (div i a) (.of_isTest hD h0) fun u => or_iff_not_imp_left.2 fun ne =>
        vanish _ (by linarith [(supp (u - a) (right_ne_zero_of_mul ne)).2])
      simp only [zero_add] at inf
      rw [e, ← inf, inf_comm] at red
      have h := liouville (hX.inf (fin i a)) (fin (i + 1) a) hδ
      rw [contact_of_red_le ((Bundle.Sub.red_mono (inf_le_inf_right _ le) δ).trans red)] at h
      have h' := mul_le_mul_of_nonneg_right sz
        (relVal_nonneg (X ⊓ S (translate a ((i : ℝ) • ψ))) (S (translate a (((i + 1 : ℕ) : ℝ) • ψ))))
      rw [relVal, inf_assoc, inf_of_le_right (hS.anti (div i a) (div (i + 1) a) (e ▸ dψ.le_add_right))] at h h'
      linarith [Bundle.IsNeutral.deg_nonpos ((hX.inf (fin i a)).sup (fin (i + 1) a))]
  obtain ⟨n, hn⟩ := exists_nat_ge (E.dim / deg ψ)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a, h⟩ := (key n ε hε).exists
  rw [hS.eq_bot (div n a) (by rwa [deg_translate, deg_smul, ← div_le_iff₀ pos])] at h
  simpa using h

theorem deg_le_of_le (hD : Regular D) (h0 : 0 ≤ D) {X : E.Sub} (hX : X.FinDeg) (le : X ≤ S D) :
    X.deg + wt D * val X ≤ 0 := by
  obtain ⟨F, hF, lim⟩ := hD.exists_test_below h0
  have cont : Continuous fun c => X.deg + c * val X := by fun_prop
  refine le_of_tendsto (x := 𝓝[<] wt D) (tendsto_nhdsWithin_of_tendsto_nhds (cont.tendsto _))
    (eventually_nhdsWithin_of_forall fun c hc => ?_)
  obtain ⟨n, hn⟩ := (lim.tendsto_wt.eventually_const_lt hc).exists
  exact hS.deg_le_of_lt_wt (hF n).1 (hF n).2.1 hn hX (le.trans (hS.finLE_of_regular_of_le (hF n).1.regular (hF n).2.1 hD (hF n).2.2).le)

theorem slopesLE_sections (hD : Regular D) (h0 : 0 ≤ D) : SlopesLE Bundle.Sub.deg ⊥ (S D) (-wt D) :=
  ⟨bot_le, .bot, hS.finDeg hD h0, fun hX _ le => by
    rw [Bundle.Sub.deg_bot, Bundle.val_bot]; linarith [hS.deg_le_of_le hD h0 hX le]⟩

end IsBaseCurve

end FontaineMazurTheory
