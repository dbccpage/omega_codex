import Gln.Reciprocity.FontaineMazur.BaseCurve.TailFamily.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Degree
import Gln.Reciprocity.FontaineMazur.Primes.Main
import Gln.Reciprocity.FontaineMazur.WeilPairing.Approximation

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

variable {Λ : DepthSpace} {E : Bundle Λ} {P : PrimeDepths Λ} {A : ℝ → E.Sub} {M M' N : E.Sub}
  {u s s' e e₀ c c₀ : ℝ} {D D₀ : ℝ → ℝ}

private theorem tendsto_log_nat : Tendsto (fun p : ℕ => log p) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem relVal_le_dist' (S T : E.Sub) : relVal S T ≤ dist S T := by
  linarith [dist_eq_relVal_add_relVal S T, relVal_nonneg T S]

theorem eventually_contact_prime_le (P : PrimeDepths Λ) (S T : E.Sub) (hs : 0 < s) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → contact (s • P p) S T ≤ ε * (s * log p) := by
  obtain ⟨C, -, hC⟩ := exists_contact_le S T (half_pos pos)
  filter_upwards [((tendsto_log_nat.const_mul_atTop hs).const_mul_atTop (half_pos pos)).eventually_ge_atTop C]
    with p large hp
  have := hC (s • P p) (smul_nonneg hs.le (P.nonneg p))
  rw [size_smul, P.size_eq hp] at this
  linarith

namespace Vanishes

theorem zero : Vanishes P A M u 0 e := fun _ _ => .of_forall fun _ _ => by simp

theorem of_red_le (hs : 0 ≤ s) (h : ∀ p : ℕ, p.Prime → ∃ B : E.Sub, relVal (A (u + log p)) B ≤ e ∧
    B.red ((s * exp u) • P p) ≤ M.red ((s * exp u) • P p)) : Vanishes P A M u s e := by
  refine fun e' lt => .of_forall fun p hp => ?_
  obtain ⟨B, near, le⟩ := h p hp
  refine (relVal_mono le_rfl le).trans ((lengthMod_le (smul_nonneg (by positivity) (P.nonneg p)) _ _).trans ?_)
  rw [size_smul, P.size_eq hp, mul_comm]
  gcongr
  linarith

theorem of_relVal_le (hs : 0 ≤ s) (h : ∀ y, relVal (A y) M ≤ e) : Vanishes P A M u s e :=
  of_red_le hs fun _ _ => ⟨M, h _, le_rfl⟩

theorem mono (h : Vanishes P A M u s e) (le : M ≤ M') (he : e ≤ e₀) : Vanishes P A M' u s e₀ := fun e' lt =>
  (h e' (he.trans_lt lt)).mono fun _ h hp => (lengthMod_mono le_rfl le_rfl le).trans (h hp)

theorem of_order_le (h : Vanishes P A M u s e) (nonneg : 0 ≤ s') (le : s' ≤ s) : Vanishes P A M u s' e := by
  obtain rfl | pos := nonneg.eq_or_lt
  · exact zero
  have hs := pos.trans_le le
  refine fun e' lt => (h e' lt).mono fun p h hp => le_of_mul_le_mul_left ?_ (mul_pos hs (exp_pos u))
  refine (mul_lengthMod_smul_le (P.nonneg p) (by positivity) (by gcongr) _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left (h hp) (by positivity)).trans_eq (by ring)

theorem inf (h : Vanishes P A M u s e) (h' : Vanishes P A M' u s e₀) (hs : 0 ≤ s) :
    Vanishes P A (M ⊓ M') u s (e + e₀) := by
  obtain rfl | pos := hs.eq_or_lt
  · exact zero
  intro e' lt
  obtain ⟨ε, hε, rfl⟩ : ∃ ε > 0, e' = e + e₀ + 3 * ε := ⟨(e' - e - e₀) / 3, by linarith, by ring⟩
  filter_upwards [h (e + ε) (by linarith), h' (e₀ + ε) (by linarith),
    eventually_contact_prime_le P M M' (mul_pos pos (exp_pos u)) hε] with p h₁ h₂ h₃ hp
  refine (lengthMod_inf_le (smul_nonneg (by positivity) (P.nonneg p)) _ _ _).trans ?_
  linarith [h₁ hp, h₂ hp, h₃ hp]

theorem block {a b : ℝ} (h : a < u → u ≤ b → Vanishes P A M u s e) : Vanishes P A M u ((s • block a b) u) e := by
  by_cases mem : u ∈ Set.Ioc a b
  · simpa [Weil.block, Set.indicator_of_mem mem] using h mem.1 mem.2
  · simpa [Weil.block, Set.indicator_of_notMem mem] using zero

end Vanishes

theorem eventually_lengthMod_le_of_vanishes (hA : UniformContinuous A) (hD : Continuous D) (nonneg : 0 ≤ D)
    (h : ∀ u, Vanishes P A M u (D u) e) {K : Set ℝ} (hK : IsCompact K) {η : ℝ} (pos : 0 < η) :
    ∀ᶠ p : ℕ in atTop, ∀ u ∈ K, p.Prime →
      lengthMod ((D u * exp u) • P p) (A (u + log p)) M ≤ (e * (D u * exp u) + η * exp u) * log p := by
  suffices ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝ˢ K, z.1.Prime → lengthMod ((D z.2 * exp z.2) • P z.1) (A (z.2 + log z.1)) M ≤
      (e * (D z.2 * exp z.2) + η * exp z.2) * log z.1 from this.curry.mono fun _ h => h.self_of_nhdsSet
  refine hK.mem_prod_nhdsSet_of_forall fun v _ => ?_
  have f₀ (u) : 0 ≤ D u * exp u := mul_nonneg (nonneg u) (exp_pos u).le
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt (mul_pos pos (exp_pos v)) (2 * (D v * exp v))
  obtain ⟨θ, hθ, near⟩ := Metric.uniformContinuous_iff.1 hA ε hε
  have room : ∀ᶠ u in 𝓝 v, (e + 2 * ε) * (D v * exp v) + |D u * exp u - D v * exp v| * E.dim <
      e * (D u * exp u) + η * exp u :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp; linarith)
  filter_upwards [(h v (e + ε) (by linarith)).prod_mk (room.and (Metric.ball_mem_nhds v hθ))]
  rintro ⟨p, u⟩ ⟨h₁, room, close⟩ hp
  dsimp only at *
  have d₀ (u) : 0 ≤ (D u * exp u) • P p := smul_nonneg (f₀ u) (P.nonneg p)
  have h₂ := lengthMod_le_add (d₀ v) (A (u + log p)) M (A (v + log p)) M
  have h₃ := (abs_le.1 (abs_lengthMod_depth_sub_le (d₀ u) (d₀ v) (A (u + log p)) M)).2
  rw [size_smul, P.size_eq hp, relVal_eq_zero_iff.2 (le_refl M), add_zero] at h₂
  rw [← sub_smul, _root_.norm_smul, norm_eq_size (P.nonneg p), P.size_eq hp, Real.norm_eq_abs] at h₃
  have r₂ : relVal (A (u + log p)) (A (v + log p)) ≤ ε :=
    (relVal_le_dist' _ _).trans (near (by simpa using close)).le
  have r₃ : relVal (A (u + log p)) M ≤ E.dim := by
    have := val_mono (le_top (a := A (u + log p)))
    have := CompleteMetricLattice.val_nonneg (A (u + log p) ⊓ M)
    unfold relVal Bundle.dim; linarith
  have l₀ := log_natCast_nonneg p
  linarith [h₁ hp, mul_le_mul_of_nonneg_left r₂ (mul_nonneg (f₀ v) l₀), mul_le_mul_of_nonneg_right room.le l₀,
    mul_le_mul_of_nonneg_left r₃ (mul_nonneg (abs_nonneg (D u * exp u - D v * exp v)) l₀)]

theorem eventually_exists_depth_of_vanishes (hA : UniformContinuous A) (hD : Regular D) (nonneg : 0 ≤ D)
    (h : ∀ u, Vanishes P A M u (D u) e) (hc : 0 ≤ c) (lt : c < deg D) {η : ℝ} (pos : 0 < η) :
    ∀ᶠ y in atTop, ∃ δ : Λ, 0 ≤ δ ∧ size δ = c * exp y ∧ lengthMod δ (A y) M ≤ (c * e + η) * exp y := by
  obtain ⟨D, hD, nonneg, h, lt⟩ :
      ∃ D : ℝ → ℝ, Continuous D ∧ 0 ≤ D ∧ (∀ u, Vanishes P A M u (D u) e) ∧ c < deg D := by
    obtain ⟨F, hF, lim⟩ := hD.exists_test_below nonneg
    obtain ⟨n, hn⟩ := (lim.tendsto_deg.eventually_const_lt lt).exists
    obtain ⟨test, ge, le⟩ := hF n
    exact ⟨F n, test.contDiff.continuous, ge, fun u => (h u).of_order_le (ge u) (le u), hn⟩
  obtain ⟨R, hR, sum⟩ := Primes.hasDensity_one.eventually_exists_sum_deg (.inr hD) nonneg (c := c) (by linarith)
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt pos (4 * (2 * R + 1))
  obtain ⟨p₀, uniform⟩ := eventually_atTop.1
    (eventually_lengthMod_le_of_vanishes hA hD nonneg h (isCompact_Icc (a := -R) (b := R)) hε)
  filter_upwards [sum, eventually_ge_atTop (p₀ + R)] with y sum large
  set s := Primes.between (exp (y - R)) (exp (y + R))
  set w := ∑ p ∈ s, log p / p * 1 * D (y - log p) with hw
  have mem {p} (hp : p ∈ s) := Primes.mem_between_exp.1 hp
  have exp_eq {p} (hp : p ∈ s) : exp (y - log p) = exp y / p := by
    rw [exp_sub, exp_log (mod_cast (mem hp).1.pos)]
  have apart : Depth.Apart s fun p => (D (y - log p) * exp (y - log p)) • P p :=
    (P.apart s).smul fun p _ => mul_nonneg (nonneg _) (exp_pos _).le
  set δ := ∑ p ∈ s, (D (y - log p) * exp (y - log p)) • P p with hδ
  have size_eq : size δ = w * exp y := by
    rw [hδ, P.size_sum_smul fun p hp => (mem hp).1, hw, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp => by rw [exp_eq hp]; ring
  have length : lengthMod δ (A y) M ≤ (w * e + (∑ p ∈ s, log p / p) * ε) * exp y := by
    simp only [hδ, lengthMod_sum apart, hw, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨prime, ge, le⟩ := mem hp
    have big : (p₀ : ℝ) ≤ p := by linarith [log_le_self p.cast_nonneg]
    have := uniform p (mod_cast big) (y - log p) ⟨by linarith, by linarith⟩ prime
    rw [sub_add_cancel] at this
    exact this.trans_eq (by rw [exp_eq hp]; ring)
  have few : ∑ p ∈ s, log p / p ≤ 4 * (2 * R + 1) :=
    Primes.sum_weight_le (u := y - R) (by linarith) fun p hp => ⟨(mem hp).1, (mem hp).2.1, by linarith [(mem hp).2.2]⟩
  have w₀ : 0 < w := hc.trans_lt sum
  have le_one : c / w ≤ 1 := (div_le_one w₀).2 sum.le
  refine ⟨(c / w) • δ, smul_nonneg (by positivity) apart.sum_nonneg, by rw [size_smul, size_eq]; field_simp, ?_⟩
  calc _ ≤ c / w * lengthMod δ (A y) M := lengthMod_smul_le apart.sum_nonneg (by positivity) le_one _ _
    _ ≤ c / w * ((w * e + η) * exp y) := by grw [length, few, small]
    _ = (c * e + c / w * η) * exp y := by field_simp
    _ ≤ _ := by grw [le_one, one_mul]

theorem eventually_relVal_le_of_congruent (hA : UniformContinuous A)
    (h : ∀ ε > (0 : ℝ), ∃ s > (0 : ℝ), ∀ p : ℕ, p.Prime → ∃ B : E.Sub,
      (A u).red (s • P p) ≤ B.red (s • P p) ∧ relVal B (A (u + log p)) ≤ ε)
    (M : E.Sub) {η : ℝ} (pos : 0 < η) : ∀ᶠ y in atTop, relVal (A u) M ≤ relVal (A y) M + η := by
  have hε : 0 < η / 3 := by positivity
  obtain ⟨s, hs, h⟩ := h _ hε
  obtain ⟨θ, hθ, near⟩ := Metric.uniformContinuous_iff.1 hA _ hε
  obtain ⟨p₀, good⟩ := eventually_atTop.1 (eventually_contact_prime_le P (A u) M hs hε)
  have far : Tendsto (fun y => exp (y - u)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ (-u) tendsto_id)
  filter_upwards [far.eventually (Primes.hasDensity_one.eventually_exists_prime (one_lt_exp_iff.2 (half_pos hθ))),
    far.eventually_ge_atTop p₀] with y ⟨p, hp, ge, le, _⟩ large
  have p_pos : (0 : ℝ) < p := mod_cast hp.pos
  have good := good p (mod_cast large.trans ge) hp
  rw [← le_log_iff_exp_le p_pos] at ge
  rw [← exp_add, ← log_le_iff_le_exp p_pos] at le
  obtain ⟨B, red, hB⟩ := h p hp
  have length : lengthMod (s • P p) (A u) M ≤ size (s • P p) * relVal B M :=
    (relVal_mono red le_rfl).trans (lengthMod_le (smul_nonneg hs.le (P.nonneg p)) _ _)
  rw [lengthMod_eq, size_smul, P.size_eq hp] at length
  have : relVal (A u) M ≤ relVal B M + η / 3 :=
    le_of_mul_le_mul_left (by linarith) (mul_pos hs (log_pos (mod_cast hp.one_lt : (1 : ℝ) < p)))
  have close : dist (A (u + log p)) (A y) < η / 3 := near (abs_lt.2 ⟨by linarith, by linarith⟩)
  linarith [relVal_triangle B (A (u + log p)) M, relVal_triangle (A (u + log p)) (A y) M,
    relVal_le_dist' (A (u + log p)) (A y)]

variable [E.IsNeutral]

theorem exists_liouville_twice (M N : E.Sub) {ε : ℝ} (pos : 0 < ε) :
    ∃ C, ∀ (B : E.Sub) (δ δ₀ : Λ), B.FinDeg → 0 ≤ δ → 0 ≤ δ₀ →
      B.deg + size δ * relVal B M + size δ₀ * (relVal B N - relVal B M) ≤
        lengthMod δ B M + lengthMod δ₀ B N + C + ε * (size δ + 2 * size δ₀) := by
  obtain ⟨M', (hM : M'.FinDeg), nearM⟩ := E.dense_finDeg.exists_dist_lt M pos
  obtain ⟨N', (hN : N'.FinDeg), nearN⟩ := E.dense_finDeg.exists_dist_lt N pos
  refine ⟨-M'.deg - N'.deg, fun B δ δ₀ hB hδ hδ₀ => ?_⟩
  have first := liouville hB hM hδ
  have second := liouville (hB.inf hM) hN hδ₀
  have c₁ := (abs_le.1 (abs_contact_sub_le hδ B M B M')).2
  have c₂ := (abs_le.1 (abs_contact_sub_le hδ₀ (B ⊓ M') N (B ⊓ M') N')).2
  rw [dist_self, zero_add] at c₁ c₂
  have rank : relVal B N - relVal B M - ε ≤ relVal (B ⊓ M') N := by
    have : relVal B (B ⊓ M') = relVal B M' := by simp [relVal]
    linarith [relVal_triangle B (B ⊓ M') N, relVal_triangle B M M', relVal_le_dist' M M']
  have : lengthMod δ₀ (B ⊓ M') N ≤ lengthMod δ₀ B N := lengthMod_mono le_rfl inf_le_left le_rfl
  linarith [lengthMod_eq δ B M, lengthMod_eq δ₀ (B ⊓ M') N, Bundle.IsNeutral.deg_nonpos (hB.sup hM),
    Bundle.IsNeutral.deg_nonpos ((hB.inf hM).sup hN), Bundle.IsNeutral.deg_nonpos ((hB.inf hM).inf hN),
    mul_le_mul_of_nonneg_left rank (size_nonneg hδ₀), mul_le_mul_of_nonneg_left nearM.le (size_nonneg hδ),
    mul_le_mul_of_nonneg_left nearN.le (size_nonneg hδ₀)]

theorem bezout_of_vanishes {H m x : ℝ} (hA : UniformContinuous A) (height : ∀ y, (A y).DegGE (-(H * exp y)))
    (hD₀ : Regular D₀) (nonneg₀ : 0 ≤ D₀) (hN : ∀ u, Vanishes P A N u (D₀ u) e₀) (lt₀ : c₀ < deg D₀)
    (misses : ∀ᶠ y in atTop, m ≤ relVal (A y) N)
    (hD : Regular D) (nonneg : 0 ≤ D) (hM : ∀ u, Vanishes P A M u (D u) e) (lt : c < deg D)
    (hc₀ : 0 ≤ c₀) (le : c₀ ≤ c) (hx : ∀ η > 0, ∀ᶠ y in atTop, x ≤ relVal (A y) M + η) :
    (c - c₀) * x ≤ H + c * e + c₀ * (e₀ - m) := by
  refine le_of_forall_pos_le_add fun η pos => ?_
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt pos (3 + 2 * c + c₀)
  obtain ⟨C, hC⟩ := exists_liouville_twice M N hε
  refine (eventually_const (f := (atTop : Filter ℝ))).1 ?_
  filter_upwards [eventually_exists_depth_of_vanishes hA hD nonneg hM (hc₀.trans le) lt hε,
    eventually_exists_depth_of_vanishes hA hD₀ nonneg₀ hN hc₀ lt₀ hε, misses, hx ε hε,
    (tendsto_exp_atTop.const_mul_atTop hε).eventually_ge_atTop C]
    with y ⟨δ, hδ, s, l⟩ ⟨δ₀, hδ₀, s₀, l₀⟩ misses hx large
  have main := hC (A y) δ δ₀ (height y).finDeg hδ hδ₀
  rw [s, s₀] at main
  have : (c - c₀) * relVal (A y) M + c₀ * relVal (A y) N ≤ H + c * e + c₀ * e₀ + ε * (3 + c + 2 * c₀) :=
    le_of_mul_le_mul_right (by linarith [(height y).le]) (exp_pos y)
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 le), mul_le_mul_of_nonneg_left misses hc₀]

end FontaineMazurTheory.FirstCurve
