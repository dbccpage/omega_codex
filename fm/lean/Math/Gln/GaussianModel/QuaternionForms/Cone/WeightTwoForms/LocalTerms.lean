import Gln.GaussianModel.QuaternionForms.Cone.WeightTwoForms.FunctionalEquationPairing
import Gln.GaussianModel.QuaternionForms.Cone.WeightTwoForms.Defs
import Gln.GaussianModel.QuaternionForms.Cone.ExplicitFormula.MutuallySingular

noncomputable section
namespace QuaternionForms.Cone.Forms
open Complex Set MeasureTheory Filter Topology GaussianFoundations Zeros LFun Statement Motives.Conductors ComplexConjugate Sees
open scoped ContDiff
variable {a b : ℝ → ℂ} {c : ℕ → ℂ} {N M r d q : ℕ} {Λ : ℂ → ℂ} {s : ℂ}

def euler (c : ℕ → ℂ) (N q : ℕ) (s : ℂ) : ℂ := 1 - c q / √q * (q : ℂ) ^ (-s) + (if q ∣ N then 0 else 1) * ((q : ℂ) ^ (-s)) ^ 2

theorem euler_roots (c : ℕ → ℂ) (N q) : ∃ x y : ℂ, euler c N q = fun s => (1 - x * (q : ℂ) ^ (-s)) * (1 - y * (q : ℂ) ^ (-s)) := by
  obtain ⟨w, e⟩ := IsAlgClosed.exists_pow_nat_eq ((c q / √q) ^ 2 - 4 * if q ∣ N then 0 else 1) two_pos
  exact ⟨(c q / √q + w) / 2, (c q / √q - w) / 2, funext fun s => by rw [euler]; linear_combination ((q : ℂ) ^ (-s)) ^ 2 / 4 * e⟩

theorem differentiable_euler (p : q.Prime) : Differentiable ℂ (euler c N q) := by
  have : NeZero (q : ℂ) := ⟨mod_cast p.ne_zero⟩
  unfold euler; fun_prop

theorem eventually_euler (p : q.Prime) : ∀ᶠ x : ℝ in atTop, euler c N q x ≠ 0 := by
  have : Tendsto (fun x : ℝ => (q : ℂ) ^ (-x : ℂ)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 <| by
    simpa [norm_natCast_cpow_of_pos p.pos, Function.comp_def] using (tendsto_rpow_atBot_of_base_gt_one q (mod_cast p.one_lt)).comp tendsto_neg_atTop_atBot
  exact (((this.const_mul _).const_sub 1).add ((this.pow 2).const_mul _)).eventually_ne (by simp)

theorem _root_.QuaternionForms.Cone.WeightTwo.centred (w : WeightTwo c N) : ∃ (Λ : ℂ → ℂ) (ε B A : ℂ) (x : ℝ), Differentiable ℂ Λ ∧ (∀ s, Λ s = ε * Λ (1 - s)) ∧
    ∀ s : ℂ, x < s.re → HasProd (fun q : Nat.Primes => (euler c N q s)⁻¹) (Λ s / (Gammaℂ (s + 1 / 2) * exp (B * s + A))) := by
  obtain ⟨Λ, ε, B, x, d, f, h⟩ := w.completed
  refine ⟨fun s => Λ (s + 1 / 2), ε, B + log (2 * Real.pi), (B + log (2 * Real.pi)) / 2 - log 2, x, by fun_prop, fun s => (f _).trans (by ring_nf), fun s l => ?_⟩
  convert h (s + 1 / 2) (by simp; linarith) using 2 with q
  · have n : (q : ℂ) ≠ 0 := mod_cast q.2.ne_zero
    rw [euler, Real.sqrt_eq_rpow, ofReal_cpow (by simp), ← cpow_nat_mul, neg_add, cpow_add _ _ n, cpow_neg _ (1 / 2)]
    push_cast; split_ifs <;> ring_nf
  · rw [Gammaℂ_def, cpow_def_of_ne_zero (by simp), show B * (s + 1 / 2) = log 2 + log (2 * Real.pi) * -(s + 1 / 2) +
      ((B + log (2 * Real.pi)) * s + ((B + log (2 * Real.pi)) / 2 - log 2)) by ring]
    simp only [exp_add, exp_log two_ne_zero]; ring

theorem conj_logL (a : ℝ → ℂ) (s : ℂ) : conj (logLocalFactorProduct a (conj s)) = logLocalFactorProduct (star a) s := by
  simp only [logLocalFactorProduct, map_add, LSeries, conj_tsum, LFun.arch, ← integral_conj]
  congr 2 <;> ext n
  · by_cases z : n = 0
    · simp [z]
    simp [z, logCoeff, cpow_def_of_ne_zero (Nat.cast_ne_zero.2 z), ← exp_conj, ← natCast_log]
  · simp [k0, ← exp_conj, map_ofNat]

structure Even (b : ℝ → ℂ) : Prop where
  measurable : Measurable b
  bound : ∃ d, ∀ ξ, ‖b ξ‖ ≤ d
  out : ∃ (Λ : ℂ → ℂ) (r : ℕ) (B A : ℂ), Differentiable ℂ Λ ∧ (∀ s, Λ (1 - s) = Λ s) ∧
    ∀ s, 1 < s.re → Λ s = (s * (s - 1)) ^ r * exp (logLocalFactorProduct b s + (B * s + A))

theorem even_add_star (h : Completes a r Λ) : Even (a + star a) := by
  obtain ⟨m, ⟨d, l⟩, ent, -, ⟨ε, f⟩, B, A, e⟩ := id h
  have m' : Measurable (star a) := continuous_star.measurable.comp m
  have l' (ξ) : ‖star a ξ‖ ≤ d := by simpa using l ξ
  have l₂ (ξ) : ‖(a + star a) ξ‖ ≤ d + d := norm_add_le_of_le (l ξ) (l' ξ)
  have n : ε ≠ 0 := left_ne_zero_of_mul (f 1 ▸ h.one)
  refine ⟨m.add m', ⟨_, l₂⟩, fun s => Λ s * Λ (1 - s), r + r, B + conj B, A + conj A + log ε, by fun_prop, by simp [mul_comm], fun s p => ?_⟩
  have := logLocalFactorProduct_sub (m.add m') m' l₂ l' p
  rw [add_sub_cancel_right, eq_sub_iff_add_eq] at this
  simp only [f (1 - s), map_sub, map_one, sub_sub_cancel, e s p, e (conj s) p, map_mul, map_pow, conj_conj, ← exp_conj, map_add, conj_logL, ← this]
  simp only [exp_add, add_mul, exp_log n]; ring

theorem Even.ratio (h : Even b) (w : WeightTwo c N) (large : ∀ q ≥ M, q.Prime → ∀ s : ℂ, 1 < s.re → factorAt b q s = (euler c N q s)⁻¹ ^ d) :
    ∃ (f g : ℂ → ℂ) (ε : ℂ), Arch b f ∧ Arch (decay (1 / 2) + decay (1 / 2 + 1)) g ∧
      let R (s) := f s * (g s)⁻¹ ^ d * ∏ q ∈ M.primesBelow, factorAt b q s * euler c N q s ^ d
      ∀ s : ℂ, s.re ∈ Ioo 0 1 → R s = ε * R (1 - s) := by
  obtain ⟨m, ⟨C, bd⟩, Λ, r, B, A, ent, sym, eq⟩ := h
  obtain ⟨Λ', ε, B', A', x, ent', sym', prod⟩ := w.centred
  have F : Arch b fun s => exp (LFun.arch k0 b s + (B * s + A)) := ⟨m, ⟨C, bd⟩, B, A, fun _ _ => rfl⟩
  have G := (Arch.gammaℂ (κ := 1 / 2) (by simp)).mul (b := 0) (g := fun s => exp (B' * s + A')) ⟨measurable_const, ⟨0, by simp⟩, B', A', by simp [LFun.arch]⟩
  refine ⟨_, _, ε ^ d, F, add_zero (_ + _ : ℝ → ℂ) ▸ G, ?_⟩
  intro R
  have dR : DifferentiableOn ℂ R {s | 0 < s.re} := (F.differentiableOn.mul ((G.differentiableOn.inv fun _ => G.ne_zero).pow d)).mul <|
    .fun_finsetProd fun q k => have p := Nat.prime_of_mem_primesBelow k
      (differentiableOn_loc (b := fun j => b (j * Real.log q)) p fun _ _ => bd _).cexp.mul ((differentiable_euler p).pow d).differentiableOn
  let X (s) := (s * (s - 1)) ^ r * Λ' s ^ d
  have dX : Differentiable ℂ X := by fun_prop
  obtain ⟨y, l, ne⟩ := ((eventually_gt_atTop (max x 1)).and (M.primesBelow.eventually_all.2 fun q k =>
    eventually_euler (c := c) (N := N) (Nat.prime_of_mem_primesBelow k))).exists
  have E : EqOn Λ (fun s => X s * R s) {s | 0 < s.re} := by
    refine (ent.differentiableOn.analyticOnNhd (isOpen_re 0)).eqOn_of_preconnected_of_eventuallyEq (z₀ := y)
      ((dX.differentiableOn.mul dR).analyticOnNhd (isOpen_re 0)) (convex_halfSpace_re_gt 0).isPreconnected (by simp; grind) ?_
    filter_upwards [(isOpen_re _).mem_nhds (x := (y : ℂ)) l, M.primesBelow.eventually_all.2 fun q k =>
      (differentiable_euler (Nat.prime_of_mem_primesBelow k)).continuous.continuousAt.eventually_ne (ne q k)] with s l ne
    obtain ⟨l, p⟩ := max_lt_iff.1 l
    have small := hasProd_prod_of_ne_finset_one (L := .unconditional _) (s := M.primesBelow.subtype Nat.Prime)
      (f := fun q : Nat.Primes => if q.1 < M then factorAt b q s * euler c N q s ^ d else 1) fun q k =>
        ite_eq_right fun l => k (Finset.mem_subtype.2 (Nat.mem_primesBelow.2 ⟨l, q.2⟩))
    have := (hasSum_loc bd p).cexp.unique ((((prod s l).pow d).mul small).congr_fun fun q => ?_)
    · erw [Finset.prod_subtype_of_mem (fun q => if q < M then factorAt b q s * euler c N q s ^ d else 1) fun _ => Nat.prime_of_mem_primesBelow,
        Finset.prod_ite_of_true fun _ => Nat.lt_of_mem_primesBelow] at this
      simp only [eq s p, logLocalFactorProduct, add_assoc, exp_add (LSeries ..), this, X, R, Pi.mul_apply]; ring
    change factorAt b q s = _
    split_ifs with k
    · have := ne q (Nat.mem_primesBelow.2 ⟨k, q.2⟩); rw [inv_pow]; field_simp
    · rw [large q (not_lt.1 k) q.2 s p, mul_one]
  have o : IsOpen (re ⁻¹' Ioo 0 1) := isOpen_Ioo.preimage continuous_re
  have flip {s : ℂ} (k : s.re ∈ Ioo 0 1) : 0 < (1 - s).re := by simpa using k.2
  obtain z | z := (dX.differentiableOn.analyticOnNhd o).eq_zero_or_eq_zero_of_mul_eq_zero (g := fun s => R s - ε ^ d * R (1 - s))
    (((dR.mono fun _ k => k.1).sub ((dR.comp (by fun_prop) fun _ => flip).const_mul _)).analyticOnNhd o) (fun s k => by
      have := (E k.1).symm.trans ((sym s).symm.trans (E (flip k)))
      simp only [X, sym' (1 - s), sub_sub_cancel, show (1 - s) * (1 - s - 1) = s * (s - 1) by ring] at this ⊢
      linear_combination this) ((convex_Ioo 0 1).linear_preimage reLm).isPreconnected
  · have := (ent.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ (1 / 2))
      ((o.eventually_mem (by norm_num)).mono fun s k => by simp [E k.1, z s k]) (mem_univ 2)
    norm_num [eq 2] at this
  · exact fun s k => sub_eq_zero.1 (z s k)

theorem Even.weightTwo_local_terms_sum_eq_zero (h : Even b) (w : WeightTwo c N) (large : ∀ q ≥ M, q.Prime → ∀ s : ℂ, 1 < s.re → factorAt b q s = (euler c N q s)⁻¹ ^ d) :
    ∃ σ > (0 : ℝ), ∀ A, Probe A → (∀ q ∈ M.primesBelow, q ∣ N ∧ ‖c q / √q‖ ≤ 1 ∨ ∀ j : ℤ, A (j * Real.log q) = 0) →
      (∫ ξ in Ioi 0, b ξ * k2 σ ξ * A ξ) + d * -(∫ ξ in Ioi 0, (decay (1 / 2) + decay (1 / 2 + 1)) ξ * k2 σ ξ * A ξ) +
        ∑ q ∈ M.primesBelow, ((term A σ q fun j => b (j * Real.log q)) + d * -term A σ q ((c q / √q) ^ ·)) = 0 := by
  obtain ⟨f, g, ε, F, G, e⟩ := h.ratio w large
  choose x y xy using euler_roots c N
  obtain ⟨σ, m, k⟩ := ((Ioo_infinite (zero_lt_one' ℝ)).frequently_cofinite.and_eventually (M.primesBelow.eventually_all.2 fun q k =>
    have p := Nat.prime_of_mem_primesBelow k; (root p (x q)).and (root p (y q)))).exists
  refine ⟨σ, m.1, fun A W v => ?_⟩
  have S := ((Sees.arch (W := W) F m).mul ((Sees.arch G m).inv.pow d)).mul (.prod (s := M.primesBelow) fun q i =>
    have p := Nat.prime_of_mem_primesBelow i
    (factor p h.bound.choose_spec m).mul (.pow (R := euler c N q) (x := -term A σ q ((c q / √q) ^ ·)) (by
      obtain ⟨u, l⟩ | v := v q i
      · convert small (W := W) p l m; simp [euler, u]
      · simpa [xy, term, show ∀ j : ℕ, A (j * Real.log q) = 0 from (v ·)] using ((k q i).1 A W v).mul ((k q i).2 A W v)) d))
  obtain ⟨_, _, n, -⟩ := id S
  exact Pairs.eq_zero S fun t => div_eq_of_eq_mul (div_ne_zero_iff.1 (n t).1).2 (e _ (by simpa using m))

theorem finite_multiples (M : ℕ) (x : ℝ) : {ξ | ξ ∈ Metric.ball x 1 ∧ ∃ q ∈ M.primesBelow, ∃ j : ℤ, j * Real.log q = ξ}.Finite := by
  refine (M.primesBelow.finite_toSet.biUnion fun q _ => Metric.finite_isBounded_inter_isClosed (s := (AddSubgroup.zmultiples (Real.log q) : Set ℝ))
    (isDiscrete_iff_discreteTopology.2 (inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples _)))) (Metric.isBounded_ball (x := x) (r := 1))
      AddSubgroup.isClosed_of_discreteTopology).subset ?_
  exact fun ξ ⟨m, q, k, j, e⟩ => mem_biUnion k ⟨m, j, by simpa⟩

theorem exists_window (M : ℕ) {x : ℝ} (p : 0 < x) : ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ Ioi 0 ∧ ∀ q ∈ M.primesBelow, ∀ j : ℤ, j * Real.log q ∈ U → j * Real.log q = x :=
  ⟨_, ((isOpen_Ioi (a := 0)).inter (Metric.isOpen_ball (x := x) (ε := 1))).sdiff ((finite_multiples M x).sdiff (t := {x})).isClosed, by simpa, fun _ m => m.1.1,
    fun q k j m => by_contra fun n => m.2 ⟨⟨m.1.2, q, k, j, rfl⟩, n⟩⟩

variable (h : Even b) (w : WeightTwo c N) (large : ∀ᶠ q in atTop, q.Prime → ∀ s : ℂ, 1 < s.re → factorAt b q s = (euler c N q s)⁻¹ ^ d)
include h w large

theorem Even.infinity : ∀ᵐ ξ, 0 < ξ → b ξ = d * (decay (1 / 2) + decay (1 / 2 + 1)) ξ := by
  obtain ⟨M, large⟩ := eventually_atTop.1 large
  obtain ⟨σ, p, e⟩ := h.weightTwo_local_terms_sum_eq_zero w large
  have G := Arch.gammaℂ (κ := 1 / 2) (by simp)
  have i := dom_k2.integrable_mul (s := σ) h.measurable h.bound.choose_spec p
  have j := dom_k2.integrable_mul (s := σ) G.measurable G.bound.choose_spec p
  let T := ⋃ q ∈ M.primesBelow, (AddSubgroup.zmultiples (Real.log q) : Set ℝ)
  have o : IsOpen (Ioi 0 \ T) := isOpen_Ioi.sdiff (isClosed_biUnion_finset fun _ _ => AddSubgroup.isClosed_of_discreteTopology)
  have := o.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((Integrable.sub i (j.const_mul d)).locallyIntegrable.locallyIntegrableOn _) fun A k c s => ?_
  · filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 this, (M.primesBelow.countable_toSet.biUnion fun q _ => countable_range _ : T.Countable).ae_notMem _]
      with ξ e n l
    refine mul_right_cancel₀ (b := k2 σ ξ) (div_ne_zero (by simp [l.ne']) (mod_cast (primeDensity_pos l).ne')) ?_
    simpa [sub_eq_zero, mul_assoc] using e l ⟨l, n⟩
  have v (q) (m : q ∈ M.primesBelow) (j : ℤ) : A (j * Real.log q) = 0 := image_eq_zero_of_notMem_tsupport fun n => (s n).2 (mem_biUnion m ⟨j, by simp⟩)
  have := e A (exists_testDatum k c fun _ m => (s m).1).some fun q m => .inr (v q m)
  rw [Finset.sum_eq_zero fun q m => by simp [term, show ∀ j : ℕ, A (j * Real.log q) = 0 from (v q m ·)]] at this
  obtain ⟨C, l⟩ := c.exists_bound_of_continuous k.continuous
  have int {f : ℝ → ℂ} (i : IntegrableOn f (Ioi 0)) := i.mul_bdd (g := fun ξ => (A ξ : ℂ)) (c := C) (continuous_ofReal.comp k.continuous).aestronglyMeasurable
    (.of_forall (by simpa using l))
  rw [← this, mul_neg, add_zero, ← sub_eq_add_neg, ← integral_const_mul, ← integral_sub (int i) ((int j).const_mul _)]
  congr 1; ext; simp; ring

theorem Even.prime {p j : ℕ} (hp : p.Prime) (dvd : p ∣ N) (le : ‖c p / √p‖ ≤ 1) (pos : 0 < j) : b (j * Real.log p) = d * (c p / √p) ^ j := by
  obtain ⟨M, lt, k⟩ := ((eventually_gt_atTop p).and (eventually_forall_ge_atTop.2 large)).exists
  obtain ⟨σ, -, e⟩ := h.weightTwo_local_terms_sum_eq_zero w k
  have m := Nat.mem_primesBelow.2 ⟨lt, hp⟩
  have l := hp.log_pos
  obtain ⟨U, o, u, s, only⟩ := exists_window M (x := j * Real.log p) (by positivity)
  obtain ⟨A, k, cs, t, -, one⟩ := Zeta.exists_cutoff isCompact_singleton o (singleton_subset_iff.2 u)
  have v (q) (m : q ∈ M.primesBelow) (n : q ≠ p) (i : ℤ) : A (i * Real.log q) = 0 := image_eq_zero_of_notMem_tsupport fun x => n <| congrArg Subtype.val <|
    eq_of_mul_log (p := ⟨p, hp⟩) (q := ⟨q, Nat.prime_of_mem_primesBelow m⟩) (n := j) (by omega) (only q m i (t x))
  have single (f) : term A σ p f = f j * (((p : ℂ) ^ (-σ : ℂ)) ^ j * (j * Real.log p) ^ 2 / j) := by
    rw [term, tsum_eq_single j fun i n => ?_, one _ rfl]
    · push_cast; ring
    rw [image_eq_zero_of_notMem_tsupport (f := A) fun x => n (by simpa [l.ne', -Real.log_eq_zero] using only p m i (t x))]; simp
  have := e A (exists_testDatum k cs (t.trans s)).some fun q m => (eq_or_ne q p).imp (by rintro rfl; exact ⟨dvd, le⟩) (v q m)
  rw [Finset.sum_eq_single_of_mem p m fun q m n => by simp [term, show ∀ j : ℕ, A (j * Real.log q) = 0 from (v q m n ·)], single, single, mul_neg,
    ← integral_const_mul, setIntegral_congr_ae measurableSet_Ioi ((h.infinity w large).mono fun ξ e l => show b ξ * k2 σ ξ * A ξ =
      d * ((decay (1 / 2) + decay (1 / 2 + 1)) ξ * k2 σ ξ * A ξ) by
      rw [e l, mul_assoc (d : ℂ), mul_assoc (d : ℂ)])] at this
  refine mul_right_cancel₀ (b := ((p : ℂ) ^ (-σ : ℂ)) ^ j * (j * Real.log p) ^ 2 / j) ?_ (by linear_combination this)
  simp [pos.ne', hp.ne_zero, l.ne', -natCast_log, -Real.log_eq_zero]

end QuaternionForms.Cone.Forms
