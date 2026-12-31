import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.LocalTestFunctions

noncomputable section

namespace SteinbergRankThree.Analysis.Standard

open NumberField GaussianFoundations.Ideles Filter Topology Set Function Metric
open MeasureTheory hiding integral

variable [Datum]

namespace Deep

section
variable {K : Type} [NormedField K] [ProperSpace K] [IsUltrametricDist K] [Algebra E K]

theorem norm_eq {a b : K} (o : ‖a‖ = 1) (l : ‖b - a‖ < 1) : ‖b‖ = 1 := by
  rw [← sub_add_cancel b a, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (o ▸ l.ne), o, max_eq_right l.le]

theorem eventually_norm_nrd_eq_one : ∀ᶠ x : Alg K in 𝓝 1, ‖reducedNorm₂ x‖ = 1 :=
  (continuous_reducedNorm₂.continuousAt.eventually (eventually_norm_sub_lt _ one_pos)).mono fun _ => norm_eq (by simp)

theorem isCompact_ball (r) : IsCompact {x : Alg K | ‖Alg.coords x‖ ≤ r} := by
  simpa [preimage] using (Alg.coords (R := K)).toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 r)

theorem exists_stationary {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [SecondCountableTopology V] [LocallyCompactSpace V]
    [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure] {f : V → ℂ} (c : Continuous f) (i : Integrable f) (n : ∫ x, f x ≠ 0)
    {B : Set V} (k : IsCompact B) (p : B ∈ 𝓝 0) {g : V → V} (d : Continuous g) : ∃ y, ∫ u in B, f (y + g u) ≠ 0 := by
  by_contra! z
  have := isFiniteMeasure_restrict.2 (k.measure_ne_top (μ := volume))
  have e := integral_integral_swap (μ := volume.restrict B) (ν := volume) (f := fun u y => f (y + g u)) <| by
    rw [integrable_prod_iff (Continuous.aestronglyMeasurable (by unfold uncurry; fun_prop))]
    simp only [uncurry_apply_pair, integral_add_right_eq_self (‖f ·‖)]
    exact ⟨.of_forall fun u => i.comp_add_right (g u), integrable_const _⟩
  simp only [z, integral_add_right_eq_self, integral_zero, setIntegral_const] at e
  exact smul_ne_zero (ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds volume p).ne' k.measure_ne_top).ne' n e

theorem eq_one_of_integral {l : Alg K → ℂ} {r} (h : ∀ u w, ‖Alg.coords u‖ ≤ r → ‖Alg.coords w‖ ≤ r → l (u + w) = l u * l w)
    (n : ∫ u in {u : Alg K | ‖Alg.coords u‖ ≤ r}, l u ≠ 0) {u} (m : ‖Alg.coords u‖ ≤ r) : l u = 1 := by
  rw [← integral_indicator (isCompact_ball r).measurableSet] at n
  rw [← mul_eq_right₀ n, ← integral_const_mul, eq_comm, ← integral_add_left_eq_self _ u]
  have k {u w : Alg K} (a : ‖Alg.coords u‖ ≤ r) (b : ‖Alg.coords w‖ ≤ r) : ‖Alg.coords (u + w)‖ ≤ r :=
    map_add Alg.coords u w ▸ (IsUltrametricDist.norm_add_le_max ..).trans (max_le a b)
  congr 1; ext w
  have : ‖Alg.coords (u + w)‖ ≤ r ↔ ‖Alg.coords w‖ ≤ r := ⟨fun b => by simpa using k (u := -u) (by simpa) b, k m⟩
  simp +contextual only [indicator, mem_ofPred, this, h u w m, mul_ite, mul_zero]

def Trivial (χ : Char K) (π : K) : Prop := ∀ u : Kˣ, ‖u.1‖ = 1 → ‖u.1 - 1‖ ≤ ‖π‖ → χ u = 1

theorem Trivial.congr {χ} {π : K} (h : Trivial χ π) (l : ‖π‖ < 1) {a b z : K} (o : ‖a‖ = 1) (s : ‖z‖ ≤ 1) (e : b - a = π * z) : quasi χ 0 b = quasi χ 0 a := by
  have d : ‖b - a‖ ≤ ‖π‖ := e ▸ (norm_mul_le_of_le le_rfl s).trans (mul_one _).le
  have p := norm_eq o (d.trans_lt l)
  lift a to Kˣ using Ne.isUnit (by rintro rfl; simp at o)
  lift b to Kˣ using Ne.isUnit (by rintro rfl; simp at p)
  simpa [quasi_val, div_eq_one, Circle.coe_inj] using h (b / a) (by simp [o, p]) (by rwa [Units.val_div_eq_div_val, div_sub_one a.ne_zero, norm_div, o, div_one])

theorem small {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] {s : Set X} (k : IsCompact s) (f : K → X → V) {ε} (p : 0 < ε)
    (c : Continuous fun z : K × X => f z.1 z.2) (z : ∀ x, f 0 x = 0) : ∀ᶠ π in 𝓝 0, ∀ x ∈ s, ‖f π x‖ < ε :=
  k.eventually_forall_of_forall_eventually fun x _ => c.norm.continuousAt.eventually_lt_const (by simpa [z])

theorem eventually_phase {b : Alg K → ℂ} (k : HasCompactSupport b) (Y : IsCompact (tsupport fun g : (Alg K)ˣ => b g)) (o : ∀ x, b x ≠ 0 → ‖reducedNorm₂ x‖ = 1)
    {ρ} (z : 0 < ρ) (per : ∀ x u, ‖Alg.coords u‖ < ρ → b (x + u) = b x) {ψ : AddChar K Circle} (d : Continuous ψ) {Ω : Set (Alg K)} (c : IsCompact Ω) :
    ∀ᶠ π : K in 𝓝 0, ∀ χ, Trivial χ π → Continuous (fun x => b x * quasi χ 0 (reducedNorm₂ x)) → ∀ ξ, transform ψ (fun x => b x * quasi χ 0 (reducedNorm₂ x)) ξ ≠ 0 →
      ∃ y, ‖reducedNorm₂ y‖ = 1 ∧ ∀ x ∈ Ω, quasi χ 0 (1 + π * trd x) * ψ (trd (x * (y * π • ξ))) = 1 := by
  obtain ⟨r, q, big⟩ := ((c.prod Y).image (f := fun z => Alg.coords (z.1 * z.2.1)) (by fun_prop)).isBounded.exists_pos_norm_le
  have B := isCompact_ball (K := K) r
  obtain ⟨S, X, mem⟩ : ∃ S, IsCompact S ∧ ∀ u : Alg K, ‖Alg.coords u‖ ≤ r → ∀ y ∈ tsupport fun g : (Alg K)ˣ => b g, u * y⁻¹.1 ∈ S :=
    ⟨_, (B.prod Y).image (f := fun z => z.1 * z.2⁻¹.1) (by fun_prop), fun u a y b => ⟨(u, y), ⟨a, b⟩, rfl⟩⟩
  filter_upwards [eventually_norm_sub_lt (0 : K) one_pos, small B (fun π u => Alg.coords (π • u)) z (by fun_prop) (by simp),
    small X (fun π x => π * (reducedMiddleCoeff x + π * reducedNorm₂ x)) one_pos (by fun_prop) (by simp),
    small (X.prod X) (fun π x => π * (trd x.1 + trd x.2)) one_pos (by fun_prop) (by simp),
    small (X.prod X) (fun π x => π * trd x.1 * trd x.2) one_pos (by fun_prop) (by simp)] with π l s₁ s₂ s₃ s₄ χ h U ξ n
  rw [sub_zero] at l
  have c : Continuous fun x : Alg K => b x * quasi χ 0 (reducedNorm₂ x) * ψ (trd (x * ξ)) := U.mul (continuous_subtype_val.comp (d.comp (by fun_prop)))
  obtain ⟨y, n⟩ := exists_stationary c (c.integrable_of_hasCompactSupport k.mul_right.mul_right) n B
    (((Alg.coords (R := K)).continuous.norm.tendsto 0).eventually_le_const (u := r) (by simpa)) (continuous_const_smul π)
  have z : b y ≠ 0 := fun z => n (setIntegral_eq_zero_of_forall_eq_zero fun u m => by simp [per y _ (s₁ u m), z])
  obtain ⟨y : (Alg K)ˣ, rfl⟩ := isUnit_reducedNorm.1 (norm_ne_zero_iff.1 (ne_zero_of_eq_one (o y z))).isUnit
  have my : y ∈ tsupport fun g : (Alg K)ˣ => b g := subset_tsupport _ z
  let Λ (u : Alg K) := quasi χ 0 (1 + π * trd (u * y⁻¹.1)) * ψ (trd (π • u * ξ))
  rw [setIntegral_congr_fun (g := fun u => b y * quasi χ 0 (reducedNorm₂ y.1) * ψ (trd (y.1 * ξ)) * Λ u) B.measurableSet fun u m => ?_, integral_const_mul] at n
  swap
  · have e : y.1 + π • u = (1 + π • (u * y⁻¹.1)) * y := by simp [add_mul]
    have := h.congr l (b := reducedNorm₂ y.1 * (1 + π * trd (u * y⁻¹.1))) (o _ (per y _ (s₁ u m) ▸ z))
      ((norm_mul_le_of_le ((norm_neg _).trans (o _ z)).le (s₂ _ (mem u m y my)).le).trans (mul_one _).le) 
      (by rw [e, reducedNorm₂.map_mul, reducedNorm_one_add_smul]; ring)
    simp only [Λ, per y _ (s₁ u m), ← this, quasi_mul, add_mul _ _ ξ, map_add, AddChar.map_add_eq_mul, Circle.coe_mul]; ring
  have one (u) := eq_one_of_integral (l := Λ) (r := r) (u := u) (fun u w a b => by
    have m := mk_mem_prod (mem u a y my) (mem w b y my)
    replace s₃ := s₃ _ m
    replace s₄ := s₄ _ m
    dsimp only at s₃ s₄
    have := h.congr l (b := (1 + π * trd (u * y⁻¹.1)) * (1 + π * trd (w * y⁻¹.1))) (a := 1 + π * (trd (u * y⁻¹.1) + trd (w * y⁻¹.1)))
      (norm_eq norm_one (by rw [add_sub_cancel_left]; exact s₃)) s₄.le (by ring)
    simp only [Λ, smul_add, add_mul (R := Alg K), map_add, ← this, quasi_mul, AddChar.map_add_eq_mul, Circle.coe_mul]; ring) (right_ne_zero_of_mul n)
  exact ⟨y, o _ z, fun x m => by simpa [Λ, mul_assoc] using one (x * y) (big _ ⟨(x, y), ⟨m, my⟩, rfl⟩)⟩

end

variable {v : Place E}

local notation "K" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E v

theorem exists_shape : ∃ (Ω : Set (Alg K)) (d : ℝ), IsCompact Ω ∧ 0 < d ∧ ∀ (ζ : Alg K) (θ : K → ℂ), (∀ x ∈ Ω, (Local.prime v).e (trd (x * ζ)) = θ (trd x)) →
    (∀ z, ‖z‖ ≤ 1 → θ z = 1) → (∃ z, ‖z‖ ≤ pnorm v ∧ θ z ≠ 1) → ‖reducedNorm₂ ζ‖ = d ^ 3 := by
  obtain ⟨C, ann⟩ := exists_annihilator v
  obtain ⟨d, p, iff⟩ : ∃ d : K, 0 < ‖d‖ ∧ ∀ a : K, (∀ u : K, ‖u‖ ≤ 1 → (Local.prime v).e (u * a) = 1) ↔ ‖d * a‖ ≤ 1 :=
    ⟨_, norm_ev_pos v _, fun _ => Automorphic.Tate.psi_local_iff⟩
  obtain ⟨r, q, near⟩ := NormedAddGroup.nhds_zero_basis_norm_lt.eventually_iff.1
    ((((Alg.coords (R := K)).symm.continuous.const_add 1).tendsto' 0 1 (by simp)).eventually eventually_norm_nrd_eq_one)
  obtain ⟨m, big⟩ := NormedField.exists_lt_norm K (‖d‖ * C / r)
  refine ⟨_, ‖d‖⁻¹, (isCompact_ball ‖m‖).union (((isCompact_closedBall 0 (pnorm v)).union ((isCompact_ball ‖m‖).image continuous_reducedTrace)).image
    (f := fun z : K => (z / 3) • (1 : Alg K)) (by fun_prop)), inv_pos.2 p, fun ζ θ h one ⟨z, l, n⟩ => ?_⟩
  obtain ⟨a, e⟩ : ∃ a : K, trd ζ = 3 * a := ⟨trd ζ / 3, by ring⟩
  have k (z : K) (m : z ∈ closedBall 0 (pnorm v) ∪ trd '' {x : Alg K | ‖Alg.coords x‖ ≤ ‖m‖}) : ((Local.prime v).e (z * a) : ℂ) = θ z := by
    simpa [e, ← mul_assoc] using h _ (.inr ⟨z, m, rfl⟩)
  have o : ‖d * a‖ = 1 := le_antisymm ((iff a).1 fun u l =>
      Circle.ext ((k u (.inl (mem_closedBall_zero_iff.2 (l.trans (one_lt_pnorm' v).le)))).trans (one u l))) <| not_lt.1 fun s => n <| by
    have := (iff (z * a)).2 (mul_left_comm z d a ▸ (norm_mul_le_of_le l (norm_lt_one_iff.1 s)).trans mul_inv_le_one) 1 norm_one.le
    rw [← k z (.inl (mem_closedBall_zero_iff.2 l)), ← one_mul (z * a), this]; rfl
  rw [norm_mul] at o
  have b := ann m (ζ - a • 1) fun x l => by
    rw [mul_sub, map_sub, AddChar.map_sub_eq_div, div_eq_one]
    exact Circle.ext ((h x (.inl l)).trans (by simpa [mul_comm] using (k _ (.inr ⟨x, l, rfl⟩)).symm))
  have := @near (Alg.coords (a⁻¹ • (ζ - a • 1))) <| by
    rw [mem_ofPred, map_smul, norm_smul, norm_inv, inv_eq_of_mul_eq_one_left o]
    rw [div_lt_iff₀ q] at big
    exact lt_of_mul_lt_mul_left (by nlinarith) (norm_nonneg m)
  have z : a ≠ 0 := norm_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one o)
  rw [Alg.coords.symm_apply_apply, smul_sub, inv_smul_smul₀ z, add_sub_cancel, reducedNorm_smul, norm_mul] at this
  simpa [inv_eq_of_mul_eq_one_right o] using eq_inv_of_mul_eq_one_right this

theorem exists_shell {b} (T : (Local.prime v).IsTest b) (o : ∀ x : Alg K, b x ≠ 0 → ‖reducedNorm₂ x‖ = 1) : ∃ d > 0, ∀ᶠ π : K in 𝓝 0, ∀ χ,
    (Trivial χ π ∧ ∃ u : Kˣ, ‖u.1 - 1‖ ≤ pnorm v * ‖π‖ ∧ χ u ≠ 1) →
      ∀ ξ : Alg K, transform (Local.prime v).e (fun x => b x * quasi χ 0 (reducedNorm₂ x)) ξ ≠ 0 → ‖reducedNorm₂ (π • ξ)‖ = d ^ 3 := by
  obtain ⟨Ω, d, c, p, shape⟩ := exists_shape (v := v)
  obtain ⟨ρ, z, per⟩ := T.exists_period
  refine ⟨d, p, ?_⟩
  filter_upwards [eventually_norm_sub_lt (0 : K) one_pos, eventually_phase T.compact T.compact_units o z per (Local.prime v).continuous_e c]
    with π l k χ ⟨h, u, s, n⟩ ξ z
  obtain ⟨y, o, e⟩ := k χ h (Local.IsTest.mul_quasi (p := .inl v) T χ 0).continuous ξ z
  rw [← shape (y * π • ξ) (fun z => (quasi χ 0 (1 + π * z))⁻¹) (fun x m => eq_inv_of_mul_eq_one_right (e x m)) fun z s => ?_, reducedNorm₂.map_mul, norm_mul, o, one_mul]
  · have : π ≠ 0 := by rintro rfl; exact n (by simp [show u = 1 by simpa [sub_eq_zero] using s])
    exact ⟨(u - 1) / π, by rwa [norm_div, div_le_iff₀ (norm_pos_iff.2 this)], by simpa [mul_div_cancel₀ _ this, quasi_val, Circle.coe_eq_one]⟩
  · rw [h.congr (sub_zero π ▸ l) norm_one s (add_sub_cancel_left ..)]; simp [quasi]

theorem exists_test {F : (Alg K)ˣ → ℂ} (c : Continuous F) (n : F 1 ≠ 0) :
    ∃ b : Alg K → ℂ, (Local.prime v).IsTest b ∧ (∀ x, b x ≠ 0 → ‖reducedNorm₂ x‖ = 1) ∧ ∫ g : (Alg K)ˣ, b g * F g ≠ 0 := by
  have : ∀ᶠ g in 𝓝 1, ‖reducedNorm₂ g.1‖ = 1 ∧ ‖F g - F 1‖ < ‖F 1‖ / 2 := ((Units.continuous_val.tendsto 1).eventually eventually_norm_nrd_eq_one).and
    (c.continuousAt.eventually (eventually_norm_sub_lt _ (by simpa)))
  obtain ⟨b : Alg K → ℝ, T : (Local.prime v).IsTest _, p, o : ∫ g : (Alg K)ˣ, b g = 1, s⟩ := exists_bump (.inl v) this
  have i := integrable_of_integral_eq_one o
  refine ⟨_, T, fun x z => ?_, fun z => (half_lt_self (norm_pos_iff.2 n)).not_ge ?_⟩
  · obtain ⟨g, m, rfl⟩ := s (subset_tsupport _ (Complex.ofReal_ne_zero.1 z)); exact m.1
  have := norm_integral_le_of_norm_le (f := fun g : (Alg K)ˣ => b g * F g - b g * F 1) (i.mul_const (‖F 1‖ / 2)) <| .of_forall fun g => by
    obtain z | z := eq_or_ne (b g) 0
    · simp [z]
    · rw [← mul_sub]; exact norm_mul_le_of_le (Complex.norm_of_nonneg (p _)).le (Units.val_injective.mem_set_image.1 (s (subset_tsupport _ z))).2.le
  rw [integral_sub (f := fun g : (Alg K)ˣ => b g * F g) (g := fun g : (Alg K)ˣ => b g * F 1)
    (((T.continuous.comp Units.continuous_val).mul c).integrable_of_hasCompactSupport T.compact_units.mul_right) (i.ofReal.mul_const _),
    z, integral_mul_const, integral_mul_const, integral_complex_ofReal, o] at this
  simpa using this

end Deep

open Deep in
theorem Local.Solves.deep {v : Place E} {γ : Char (v.adicCompletion E) → ℂ} (h : (prime v).Solves γ) : ∃ n : ℕ, ∀ χ, n ≤ depth v χ →
    ∃ k : ℝ, k ≤ depth v χ * Real.log (pnorm v) + n ∧ ∀ t : ℝ, γ (twist χ t) = γ χ * Complex.exp (-(3 * k * t * Complex.I)) := by
  obtain ⟨F, H, n, h⟩ := h
  obtain ⟨b, T, o, n⟩ := exists_test F.continuous n
  obtain ⟨d, p, shell⟩ := exists_shell T o
  obtain ⟨ϖ, e⟩ : ∃ ϖ : v.adicCompletion E, ‖ϖ‖ = (pnorm v : ℝ)⁻¹ := ⟨_, norm_ev_primeIdele v⟩
  obtain ⟨N, k⟩ := eventually_atTop.1 ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_lt_one_iff.2 e.le)).eventually shell)
  refine ⟨N + 1 + ⌈Real.log d⌉₊, fun χ l => ⟨depth v χ * Real.log (pnorm v) + Real.log d, by gcongr; exact Nat.ceil_le.1 le_add_self, fun t => ?_⟩⟩
  replace k := k (depth v χ) (by omega) χ⁻¹ ⟨fun u a b => inv_eq_one.2 (Nat.sInf_mem (exists_pow_trivial χ) u a (by rwa [norm_pow, e] at b)), by
    obtain ⟨m, s⟩ := Nat.exists_eq_add_one.2 (show 0 < depth v χ by omega)
    have := Nat.notMem_of_lt_sInf (show m < depth v χ by omega)
    simp only [mem_ofPred, not_forall] at this
    obtain ⟨u, -, a, b⟩ := this
    exact ⟨u, by rwa [norm_pow, e, s, pow_succ', mul_inv_cancel_left₀ (pnorm_pos v).ne'], inv_ne_one.2 b⟩⟩
  have s (t) : ∫ g, dual (prime v).e (twist χ t) (-5) (fun x => b x * quasi χ⁻¹ 0 (reducedNorm₂ x)) g * H g = γ (twist χ t) * ∫ g : (prime v).G, b g * F g := by
    refine (h _ _ (IsTest.mul_quasi (p := .inl v) T χ⁻¹ 0)).trans ?_
    congr! 4 with g
    show b g * quasi χ⁻¹ 0 (det g).1 * _ = _
    obtain z | z := eq_or_ne (b g) 0
    · simp [z]
    · rw [quasi_val]; simp [weight, coe_twist, o _ z, show χ⁻¹ (det g) = (χ (det g))⁻¹ from rfl]
  apply mul_right_cancel₀ n
  rw [← s, mul_right_comm, ← congrArg γ (twist_zero χ), ← s, ← integral_mul_const, twist_zero, dual_twist]
  congr 1; ext g
  rw [dual_add, mul_right_comm]
  refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  have := congrArg Real.log (k _ (left_ne_zero_of_mul (left_ne_zero_of_mul z)))
  rw [reducedNorm_smul, norm_mul, Real.log_mul (by simp [e, v.ne_bot, Ideal.absNorm_eq_zero_iff]) (by simp)] at this
  simp only [norm_pow, e, Real.log_pow, Real.log_inv, reducedNorm_unit_inv, norm_inv, Nat.cast_ofNat] at this
  rw [Complex.cpow_def_of_ne_zero (by simp), ← Complex.ofReal_log (norm_nonneg _),
    show Real.log ‖reducedNorm₂ g.1‖ = -(3 * (depth v χ * Real.log (pnorm v) + Real.log d)) by linarith]
  push_cast; ring_nf

end SteinbergRankThree.Analysis.Standard
