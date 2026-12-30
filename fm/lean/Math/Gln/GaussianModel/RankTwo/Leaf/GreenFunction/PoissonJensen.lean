import Gln.GaussianModel.RankTwo.Leaf.GreenFunction.CriticalLevel

noncomputable section
namespace RankTwoForms.Leaf.Green
open GaussianFoundations Filter Topology Finset MeasureTheory

variable {τ : Maass.Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {V : Place 𝓕 K} {D : Degrees V}
  {α : Type} {I : Ideal FldInt} {v : ℕ} {n ρ ε : ℝ} {s t t' t'' : ℚ} {T : ℕ → ℚ} {Q : ℚ → Orbit} {φ : ℚ → 𝕋} {M : System D n}

def ev (Q : ℚ → Orbit) (φ : ℚ → 𝕋) (f : Fun) (t : ℚ) : C(𝕋, ℝ) := rot (φ t) (f (Q t))

theorem Split.lipschitz (h : Split D Q I ρ φ) (ne : I ≠ ⊥) {f} (z : 0 ∈ M) (mem : f ∈ M) (p : ρ < s) (l : s ≤ t) :
    ∫ θ, |torsionAverage I (ev Q φ f t) θ - torsionAverage I (ev Q φ f s) θ| ≤ 2 * n * (t - s) := by
  obtain rfl | l := l.eq_or_lt
  · simp
  obtain ⟨N, m⟩ := M.exists_multiples mem z
  convert integral_iSup_le (I := I) (f := ![torsionAverage I (ev Q φ f t - ev Q φ f s), torsionAverage I (ev Q φ f s - ev Q φ f t)]) (by simp [periodic_torsionAverage, -map_sub]) fun χ a b => _ using 3
  · simp [← sup'_univ_eq_ciSup, Fin.univ_succ, abs]
  have := h (m := 1) N ⟨fun _ => s, fun _ => t, fun _ => l, monotone_const, monotone_const⟩ (fun _ θ => (χ 1 - χ 0) θ • f) (by simpa using m 0) (fun _ => p) fun _ =>
    ⟨by fun_prop, fun ω e θ => by simp [b _ ω e], fun θ => sub_zero f ▸ m _ (by have := a θ; simp [simplex] at this ⊢; grind)⟩
  have e (t) : ∫ θ, ((χ 1 - χ 0) θ • f) (Q t) (θ + φ t) = avg ((χ 1 - χ 0) * ev Q φ f t) := rfl
  simp only [e] at this
  simp [Chain.zeros, div_le_iff₀, l, sub_mul] at this
  simp [mul_sub, (b _).avg_mul ne]; linarith

def Tame (Q : ℚ → Orbit) (φ : ℚ → 𝕋) (f : Fun) : Prop := ∃ S, IsCompact S ∧ ∀ t, ev Q φ f t ∈ S

def Steady (Q : ℚ → Orbit) (φ : ℚ → 𝕋) (f : Fun) (t : ℚ) : Prop := Tendsto (fun s : ℚ => avg ((ev Q φ f s - ev Q φ f t) ^ 2) / (s - t)) (𝓝[>] t) (𝓝 0)

theorem avg_sq_le (x y : C(𝕋, ℝ)) (δ : ℝ) : avg ((x + δ • y) ^ 2) ≤ 2 * avg (x ^ 2) + 2 * δ ^ 2 * avg (y ^ 2) := by
  simpa using show avg ((x + δ • y) ^ 2) ≤ avg ((2 : ℝ) • x ^ 2 + (2 * δ ^ 2) • y ^ 2) from
    integral_mono integrable integrable fun θ => by simp; nlinarith [sq_nonneg (x θ - δ * y θ)]

theorem Steady.tendsto {f} (h : Steady Q φ f t) (c : ℝ) :
    Tendsto (fun s : ℚ => avg ((ev Q φ f s - ev Q φ f t) ^ 2) / (s - t) + (s - t) * c) (𝓝[>] t) (𝓝 0) := by
  simpa using Tendsto.add h ((Continuous.tendsto (f := fun s : ℚ => (s - t) * c) (by fun_prop) t).mono_left nhdsWithin_le_nhds)

theorem Steady.congr {f g} (h : Steady Q φ f t) (l : t < t') (y) (e : ∀ s, t ≤ s → s ≤ t' → ev Q φ g s = ev Q φ f s + (s - t : ℝ) • y) : Steady Q φ g t := by
  refine squeeze_zero_norm' (eventually_of_mem (Ioc_mem_nhdsGT l) fun s b => ?_) (mul_zero (2 : ℝ) ▸ (h.tendsto (avg (y ^ 2))).const_mul 2)
  have q : (0 : ℝ) < s - t := by simpa using b.1
  grw [Real.norm_of_nonneg (div_nonneg (a := avg _) (integral_nonneg fun _ => by simp [sq_nonneg]) q.le), e s b.1.le b.2, e t le_rfl l.le, sub_self, zero_smul, add_zero,
    add_sub_right_comm, avg_sq_le]
  apply le_of_eq; field

theorem Units.lipschitz (o : ∀ t, (Q t).Over V 0 t) (E : Units D 1 T) (h : Split D Q ⊤ D.critical φ) (h' : Split D Q V.ideal (D.critical - 1) φ) {f} (z : 0 ∈ M)
    (mem : f ∈ M) (c : Tame Q φ f) (p : D.critical - 1 < s) (l : s ≤ t) : ∫ θ, |ev Q φ f t θ - ev Q φ f s θ| ≤ 2 * n * (t - s) := by
  have one (g) : torsionAverage ⊤ g = g := (per_top g).torsionAverage_eq_self_of_periodic top_ne_bot
  have ne := V.p.ideal.ne_bot
  have low (t : ℚ) (l : t ≤ D.critical) : torsionAverage V.ideal (ev Q φ f t) = ev Q φ f t := by rw [ev, torsionAverage_rot, (E.per o z mem l).torsionAverage_eq_self_of_periodic ne]
  obtain a | a := lt_or_ge D.critical s
  · simpa [one] using Split.lipschitz h top_ne_bot z mem a l
  obtain b | b := le_or_gt (t : ℝ) D.critical
  · simpa [low, a, b] using Split.lipschitz h' ne z mem p l
  obtain ⟨r, -, gt, lim⟩ := Real.exists_seq_rat_strictAnti_tendsto D.critical
  obtain ⟨S, c, i⟩ := c
  obtain ⟨g, -, j, mono, e⟩ := c.tendsto_subseq fun j => i (r j)
  replace lim := lim.comp mono.tendsto_atTop
  have closed {P : C(𝕋, ℝ) → ℝ → ℝ} (h : ∀ r : ℚ, D.critical < r → r ≤ t → P (ev Q φ f r) r ≤ 0) (c : Continuous fun x : _ × _ => P x.1 x.2) : P g D.critical ≤ 0 :=
    le_of_tendsto ((c.tendsto _).comp (e.prodMk_nhds lim)) ((lim.eventually_le_const b).mono fun _ l => h _ (gt _) (by simpa using l))
  have per : Per V.ideal g := per_of_coef ne fun k d => by
    have := closed (P := fun g' r => avg (mode k (coef k g) * g') - ‖coef k g‖ * ((n + n) * |r - D.level k|)) (fun r _ _ => by
      grw [← E.norm_le o (by rintro rfl; simp at d) (M.isSingleModeAmplitude_coef z mem k) (o r), ← avg_rot (φ := -φ r),
        show rot (-φ r) (mode k (coef k g) * ev Q φ f r) = rot (-φ r) (mode k (coef k g)) * f (Q r) by ext; simp [ev], rot_mode, avg_mode_mul, Complex.re_le_norm]
      simp) (by fun_prop)
    simpa [avg_mode_mul, D.level_of_notMem d, Complex.conj_mul', ← Complex.ofReal_pow] using this
  have u := closed (P := fun g r => (∫ θ, |ev Q φ f t θ - g θ|) - 2 * n * (t - r)) (fun r p l => by simpa [one] using Split.lipschitz h top_ne_bot z mem p l) (by fun_prop)
  have v := closed (P := fun g r => (∫ θ, |torsionAverage V.ideal g θ - ev Q φ f s θ|) - 2 * n * (r - s))
    (fun r q _ => by simpa [low s a] using Split.lipschitz h' ne z mem p (Rat.cast_le.1 (a.trans q.le))) (by fun_prop)
  rw [per.torsionAverage_eq_self_of_periodic ne] at v
  grw [integral_mono integrable integrable fun θ => abs_sub_le (ev Q φ f t θ) (g θ) (ev Q φ f s θ), integral_add integrable integrable]; linarith

theorem Tame.steady {f} (c : Tame Q φ f) (h : ∀ s, t ≤ s → ∫ θ, |ev Q φ f s θ - ev Q φ f t θ| ≤ n * (s - t)) : Steady Q φ f t := by
  obtain ⟨S, c, i⟩ := c
  refine (tendsto_iff_ultrafilter ..).2 fun 𝒰 l => ?_
  obtain ⟨g, -, e : Tendsto (ev Q φ f) 𝒰 _⟩ := c.ultrafilter_le_nhds (𝒰.map (ev Q φ f)) (tendsto_principal.2 (.of_forall i))
  have p : ∀ᶠ s in 𝒰, t < s := l self_mem_nhdsWithin
  have := le_of_tendsto_of_tendsto ((Continuous.tendsto (f := fun g : C(𝕋, ℝ) => ∫ θ, |g θ - ev Q φ f t θ|) (by fun_prop) g).comp e)
    ((Continuous.tendsto' (f := fun s : ℚ => n * (s - t)) (by fun_prop) t 0 (by simp)).mono_left (l.trans nhdsWithin_le_nhds)) (p.mono fun s p => h s p.le)
  obtain rfl : g = ev Q φ f t := by ext θ; simpa [sub_eq_zero] using eq_zero_of_integral (fun _ => abs_nonneg _) this θ
  refine squeeze_zero_norm' (p.mono fun s p => ?_) (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 e).mul_const n)
  have q : (0 : ℝ) < s - t := by simpa
  grw [norm_div, Real.norm_of_nonneg q.le, div_le_iff₀ q, mul_assoc, ← h s p.le, ← integral_const_mul]
  refine norm_integral_le_of_norm_le integrable (.of_forall fun θ => ?_)
  grw [← ContinuousMap.norm_coe_le_norm _ θ]; simp [sq]

def Free (D : Degrees V) (T : ℕ → ℚ) (Q : ℚ → Orbit) (Ψ : ℕ → α → Fun) : Prop := ∃ (N : ℝ) (u : ℕ → Orbit → ℝ),
  (∀ᶠ j in atTop, ∃ M : System D N, 0 ∈ M ∧ (fun x => .const _ (-u j x)) ∈ M ∧ ∀ i, Ψ j i ∈ M) ∧
  ∀ s, Tendsto (fun j => (u j (Q (T j)) - u j (Q s)) / (T j - s)) atTop (𝓝 N)

theorem Free.add {Ψ Ψ' : ℕ → α → Fun} : Free D T Q Ψ → Free D T Q Ψ' → Free D T Q (Ψ + Ψ') := fun ⟨N, u, h, l⟩ ⟨N', u', h', l'⟩ => by
  refine ⟨N + N', u + u', (h.and h').mono fun j ⟨⟨M, a, b, c⟩, M', a', b', c'⟩ => (M.exists_add M').imp fun P p =>
    ⟨by simpa using p _ a _ a', ?_, fun i => p _ (c i) _ (c' i)⟩, fun s => ((l s).add (l' s)).congr fun j => by simp; ring⟩
  convert p _ b _ b' using 1; ext; simp [add_comm]

open Classical in
def Inverts (D : Degrees V) (I : Ideal FldInt) (t : ℚ) (Δ : C(𝕋, ℝ) →L[ℝ] C(𝕋, ℝ)) : Prop :=
  ∀ k a, k ∈ I → Δ (mode k a) = if k = 0 then 0 else (t - D.level k)⁻¹ • mode k a

variable [Fintype α] {Δ : C(𝕋, ℝ) →L[ℝ] C(𝕋, ℝ)} {χ ψ : α → C(𝕋, ℝ)} {f L : α → Fun}

instance : CompactSpace (simplex α) := isCompact_iff_compactSpace.1 <| (isCompact_Icc (a := 0) (b := 1)).of_isClosed_subset
  ((isClosed_Ici (a := (0 : α → ℝ))).inter (isClosed_eq (by fun_prop) continuous_const))
  fun _ h => ⟨h.1, fun i => (single_le_sum (fun i _ => h.1 i) (mem_univ i)).trans h.2.le⟩

def soft (ε : ℝ) (v : α → C(𝕋, ℝ)) : ℝ := ∫ θ, ⨅ x : simplex α, ∑ i, (x.1 i * v i θ + ε * x.1 i ^ 2)

@[fun_prop] theorem continuous_weight {X : Type*} [TopologicalSpace X] {x : X → simplex α} (h : Continuous x) (i) : Continuous fun a => (x a).1 i :=
  (continuous_apply i).comp h.subtype_val

theorem continuous_soft : Continuous (soft (α := α) ε) := by unfold soft; fun_prop

theorem le_soft (p : 0 < ε) (h : ∀ θ, (χ · θ) ∈ simplex α) (d : α → C(𝕋, ℝ)) :
    soft ε (fun i => (-2 * ε) • χ i) + avg (∑ i, (χ i * d i - (4 * ε)⁻¹ • d i ^ 2)) ≤ soft ε fun i => (-2 * ε) • χ i + d i := by
  have : Nonempty (simplex α) := ⟨_, h 0⟩
  rw [soft, avg_apply, ← integral_add integrable integrable]
  refine integral_mono integrable integrable fun θ => le_ciInf fun x => ?_
  dsimp only
  grw [ciInf_le (isCompact_range (by fun_prop)).bddBelow ⟨_, h θ⟩, ContinuousMap.sum_apply, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp; field_simp; nlinarith [sq_nonneg (2 * ε * (x.1 i - χ i θ) + d i θ)]

variable (o : ∀ t, (Q t).Over V 0 t) (E : Units D 1 T) (ne : V.HasOrd I v) (h : Split D Q I (D.critical - v) φ) (l : D.critical - v < t) (inv : Inverts D I t Δ)
include o E ne h l inv

theorem exists_free (mem : ∀ i, ψ i ∈ trigonometricPolynomials₂ I) : ∃ Ψ, Free D T Q Ψ ∧
    ∀ i (s : ℚ), t ≤ s → Tendsto (fun j => ev Q φ (Ψ j i) s) atTop (𝓝 (ψ i + (s - t : ℝ) • Δ (ψ i))) := by
  classical
  let P (ψ : α → C(𝕋, ℝ)) := ∃ Ψ, Free D T Q Ψ ∧ ∀ i (s : ℚ), t ≤ s → Tendsto (fun j => ev Q φ (Ψ j i) s) atTop (𝓝 (ψ i + (s - t : ℝ) • Δ (ψ i)))
  have key (k) (d : k ∈ I) (a : α → ℂ) : P fun i => mode k (a i) := by
    obtain rfl | z := eq_or_ne k 0
    · refine ⟨fun _ i _ => .const _ (a i).re, ⟨0, 0, .of_forall fun _ => (exists_const D).imp fun M h => ⟨h 0, h (-0), fun _ => h _⟩, by simp⟩, fun i s _ => ?_⟩
      simp [inv 0 _ d, ev]; ext; simp [mode_apply]
    let U := E.dilate z
    have le : D.level k ≤ D.critical - v := by
      exact sub_le_sub_left (Nat.cast_le.2 ((V.mem_pow_iff z).1 (ne.1 d))) _
    have ne : t - D.level k ≠ 0 := by linarith
    obtain ⟨a, rfl⟩ : ∃ b, (t - D.level k) • b = a := ⟨_, smul_inv_smul₀ ne a⟩
    obtain ⟨σ, b, lim⟩ := E.green o U (Split.mono h (I.span_singleton_le_iff_mem.2 d) le_rfl) le
    obtain ⟨N, p, q⟩ : ∃ N, 0 < N ∧ ‖a‖ * 3 ≤ N := ⟨‖a‖ * 3 + 1, by positivity, by simp⟩
    refine ⟨fun j i => scaledMode k (U.c j) (a i * σ j), ⟨N * 1, N • U.u, b.mono fun j b => ((U.M j).exists_smul p.le).imp fun M h =>
      ⟨by simpa using h _ (U.zero j), ?_, fun i => ?_⟩, fun s => ?_⟩, fun i s r => ?_⟩
    · convert h _ (U.whole j) using 1; ext; simp
    · convert h _ (U.mem j (N⁻¹ • (a i * σ j)) (by grw [norm_smul_of_nonneg (by positivity), norm_mul, b, norm_le_pi_norm, q]; simp [p.ne'])) using 1
      funext x; simp only [scaledMode, Pi.smul_apply, smul_mul_assoc, map_smul, smul_inv_smul₀ p.ne']
    · convert ((U.slack_arbitrarily_small o s).const_sub 1).const_mul N using 2 <;> simp [Units.slack]; ring
    · convert ((mode k).continuous.tendsto _).comp ((lim s (l.trans_le (by simpa))).const_mul (a i)) using 2
      · simp [ev, scaledMode, rot_mode, Units.amp, mul_assoc]
      · rw [inv k _ d, ite_eq_right z, mul_comm, ← Complex.real_smul]; simp only [Pi.smul_apply, map_smul]; match_scalars; field
  have zero : P 0 := by simpa using! key 0 I.zero_mem 0
  have add (ψ ψ') : P ψ → P ψ' → P (ψ + ψ') := fun ⟨Ψ, a, b⟩ ⟨Ψ', a', b'⟩ => ⟨_, a.add a', fun i s r => by
    convert (b i s r).add (b' i s r) using 2 <;> simp [ev]; module⟩
  refine univ_sum_single ψ ▸ sum_induction _ P add zero fun i _ => AddSubmonoid.closure_induction (motive := fun g _ => P (Pi.single i g)) ?_ (by simpa)
    (fun _ _ _ _ a b => by simpa [Pi.single_add] using add _ _ a b) (mem i)
  rintro _ ⟨k, a, d, rfl⟩
  simpa [Pi.apply_single (fun _ => mode k) (by simp)] using key k d (Pi.single i a)

variable (zero : 0 ∈ M) (mf : ∀ i, f i ∈ M) (mL : ∀ i, L i ∈ M) (sim : ∀ θ, (χ · θ) ∈ simplex α) (per : ∀ i, Per I (χ i))
include zero mf mL sim per

def slopes (Q : ℚ → Orbit) (φ : ℚ → 𝕋) (f L : Fun) (t t' t'' : ℚ) : C(𝕋, ℝ) :=
  (t' - t : ℝ)⁻¹ • (ev Q φ f t' - ev Q φ L t' - (ev Q φ f t - ev Q φ L t)) + (t'' - t : ℝ)⁻¹ • (ev Q φ L t'' - ev Q φ L t)

theorem schwarz (r : t < s ∧ s ≤ t' ∧ t' ≤ t'') (ε) (p : ∀ i, Per I (ψ i)) :
    (soft ε (fun i => ev Q φ (f i) s + (ψ i + (s - t : ℝ) • Δ (ψ i))) - soft ε (fun i => ev Q φ (f i) t + ψ i) -
      ∑ i, avg (χ i * (ev Q φ (f i) s - ev Q φ (f i) t))) / (s - t) + ∑ i, avg (χ i * slopes Q φ (f i) (L i) t t' t'') ≤ n := by
  have c := continuous_soft (α := α) (ε := ε)
  have : Nonempty (simplex α) := ⟨_, sim 0⟩
  replace p := (mem_closure_pi (I := .univ)).2 fun i _ => (p i).mem_closure ne.ne_bot
  have dense {S} (g : (α → C(𝕋, ℝ)) → ℝ) (c : Continuous g) (h : ∀ ψ ∈ S, g ψ ≤ n) : ∀ ψ ∈ closure S, g ψ ≤ n := closure_minimal h (isClosed_le c continuous_const)
  revert ψ; apply dense; fun_prop
  intro ψ p
  obtain ⟨Ψ, ⟨N, u, sys, deep⟩, lim⟩ := exists_free o E ne h l inv fun i => p i trivial
  replace lim (s r) := (c.tendsto _).comp (tendsto_pi_nhds.2 fun i => (lim i s r).const_add (ev Q φ (f i) s))
  have lim' := lim t le_rfl
  simp only [sub_self, zero_smul, add_zero] at lim'
  refine le_of_add_le_add_right (a := N) <| le_of_tendsto ((((((lim s r.1.le).sub lim').sub_const _).div_const _).add_const _).add (deep t)) ?_
  filter_upwards [sys, E.deep.eventually_ge_atTop t''] with j ⟨U, z, w, m⟩ d
  obtain ⟨P, p⟩ := M.exists_add U
  obtain ⟨G, mG, e⟩ := P.exists_inf (fun x : simplex α => P.add_const_mem
    (P.convex.sum_mem (fun i _ => x.2.1 i) x.2.2 fun i _ => p _ (mf i) _ (m i)) (∑ i, ε * x.1 i ^ 2))
    (.add (by fun_prop) (continuous_pi fun _ => ContinuousMap.continuous_const'.comp (by fun_prop)))
  obtain ⟨R, q⟩ := P.exists_sub mG
  let g : Fin 4 → α → Fun := ![f, L, 0, fun _ x => .const _ (-u j x)]
  have mg (a i) : g a i ∈ P := by
    have (f) (h : f ∈ M) : f ∈ P := add_zero f ▸ p _ h _ z
    fin_cases a; exacts [this _ (mf i), this _ (mL i), this _ zero, by simpa using! p _ zero _ w]
  have := h R ⟨fun _ => t, ![s, t', t'', T j], by simp [Fin.forall_fin_succ] at d ⊢; grind, monotone_const, by simpa [r] using d⟩
    (fun a θ => ∑ i, χ i θ • g a i - G) (by simpa using q _ mG) (fun _ => l) fun a =>
    ⟨by fun_prop, fun ω e θ => by simp [per _ ω e], fun θ => q _ (P.convex.sum_mem (fun i _ => (sim θ).1 i) (sim θ).2 fun i _ => mg a i)⟩
  have v (a s) : ∫ θ, (∑ i, χ i θ • g a i - G) (Q s) (θ + φ s) = ∑ i, avg (χ i * ev Q φ (g a i) s) - soft ε fun i => ev Q φ (f i) s + ev Q φ (Ψ j i) s := by
    rw [← map_sum, soft, avg_apply, ← integral_sub integrable integrable]; simp [e, ev, sum_add_distrib, mul_add]
  have k (s) : ∑ i, avg (χ i * ev Q φ (fun x => .const _ (-u j x)) s) = -u j (Q s) := by rw [← map_sum, avg_apply]; simp [ev, ← sum_mul, (sim _).2]
  have k' (s) : ev Q φ 0 s = 0 := rfl
  simp only [v] at this
  simp [Chain.zeros, Fin.sum_univ_four, g, k, k'] at this
  simp [slopes, mul_add, mul_sub, sum_add_distrib, ← mul_sum]
  linear_combination this

theorem poisson (r : t < t') (r' : t' ≤ t'') (p : ∀ i, Per I (f i (Q t))) (steady : ∀ i, Steady Q φ (f i) t) :
    ∑ i, avg (χ i * (slopes Q φ (f i) (L i) t t' t'' - Δ (ev Q φ (f i) t))) ≤ n := by
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε => n + 2 * ε * ∑ i, avg (χ i * Δ (χ i)))
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun ε (pos : 0 < ε) => ?_)
  let ψ (i) := (-2 * ε) • χ i - ev Q φ (f i) t
  have lim := (tendsto_finsetSum univ fun i _ => ((steady i).tendsto (avg (Δ (ψ i) ^ 2))).div_const (2 * ε)).const_add (n + 2 * ε * ∑ i, avg (χ i * Δ (χ i)))
  simp only [add_zero, zero_div, sum_const_zero] at lim
  refine ge_of_tendsto lim (eventually_of_mem (Ioc_mem_nhdsGT r) fun s b => ?_)
  have q : (0 : ℝ) < s - t := by simpa using b.1
  have := le_soft pos sim fun i => ev Q φ (f i) s - ev Q φ (f i) t + (s - t : ℝ) • Δ (ψ i)
  grw [← schwarz (ψ := ψ) o E ne h l inv zero mf mL sim per ⟨b.1, b.2, r'⟩ ε fun i ω e θ => by simp [ψ, ev, add_right_comm θ ω, per _ ω e, p _ ω e]]
  have e (i) : ev Q φ (f i) t + ψ i = (-2 * ε) • χ i := add_sub_cancel ..
  have e' (i g) : ev Q φ (f i) s + (ψ i + g) = (-2 * ε) • χ i + (ev Q φ (f i) s - ev Q φ (f i) t + g) := by rw [← e]; abel
  simp only [e, e']
  grw [← this, add_sub_cancel_left]
  simp only [map_sum, mul_sum, sum_div, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have a : avg (χ i * Δ (ev Q φ (f i) t)) = -2 * ε * avg (χ i * Δ (χ i)) - avg (χ i * Δ (ψ i)) := by simp [ψ, mul_sub]
  rw [mul_sub, map_sub, a]
  generalize ev Q φ (f i) s - ev Q φ (f i) t = x, Δ (ψ i) = y, (s - t : ℝ) = δ at q ⊢
  simp only [map_sub, map_add, map_smul, mul_add, mul_smul_comm, smul_eq_mul]
  grw [avg_sq_le]; apply le_of_eq; field

end RankTwoForms.Leaf.Green
