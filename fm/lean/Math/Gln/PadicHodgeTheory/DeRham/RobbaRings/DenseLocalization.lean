import Gln.PadicHodgeTheory.DeRham.RobbaRings.Basic

noncomputable section

namespace DeRhamLocal.ActionAux

open WittVector Filter Topology

section General

variable {A B C : Type} [CommRing A] [NormedCommRing B]

def DenseFrac (j : A →+* B) (π : A) : Prop :=
  ∀ (b : B) (η : ℝ), 0 < η → ∃ (a : A) (k : ℕ) (b' : B), j π ^ k * b' = j a ∧ ‖b - b'‖ ≤ η

theorem DenseFrac.induction {j : A →+* B} {π : A} (hd : DenseFrac j π) {P : B → Prop}
    (hc : IsClosed {b | P b}) (h : ∀ a k b', j π ^ k * b' = j a → P b') (b : B) : P b := by
  change b ∈ {b | P b}
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro η pos
  obtain ⟨a, k, b', h₁, h₂⟩ := hd b (η / 2) (half_pos pos)
  exact ⟨b', h a k b' h₁, by rw [dist_eq_norm]; linarith⟩

theorem DenseFrac.ext [CommRing C] [TopologicalSpace C] [T2Space C] {j : A →+* B} {π : A}
    (hd : DenseFrac j π) (hu : IsUnit (j π)) {F G : B →+* C} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ a, F (j a) = G (j a)) (b : B) : F b = G b := by
  refine hd.induction (isClosed_eq hF hG) (fun a k b' e => ?_) b
  refine ((hu.map F).pow k).mul_left_cancel ?_
  have e₁ := congrArg F e
  have e₂ := congrArg G e
  rw [map_mul, map_pow] at e₁ e₂
  rw [e₁, h π, e₂, h]

theorem continuous_of_norm_le [NormedCommRing C] (F : B →+* C) (h : ∀ b, ‖F b‖ ≤ ‖b‖) : Continuous F :=
  AddMonoidHomClass.continuous_of_bound F 1 fun b => by simpa using h b

theorem DenseFrac.exists_extend [NormedCommRing C] [CompleteSpace C] {j : A →+* B} {π : A}
    (hd : DenseFrac j π) (hu : IsUnit (j π)) (f : A →+* C) (hf : IsUnit (f π))
    (bound : ∀ a k b' c', j π ^ k * b' = j a → f π ^ k * c' = f a → ‖c'‖ ≤ ‖b'‖) :
    ∃ F : B →+* C, (∀ b, ‖F b‖ ≤ ‖b‖) ∧ ∀ a, F (j a) = f a := by
  let J : Localization.Away π →+* B := IsLocalization.Away.lift π hu
  let Φ : Localization.Away π →+* C := IsLocalization.Away.lift π hf
  have hJ : ∀ a, J (algebraMap A _ a) = j a := IsLocalization.Away.lift_eq π hu
  have hΦ : ∀ a, Φ (algebraMap A _ a) = f a := IsLocalization.Away.lift_eq π hf
  have le : ∀ x, ‖Φ x‖ ≤ ‖J x‖ := fun x => by
    obtain ⟨k, a, e⟩ := IsLocalization.Away.surj π x
    refine bound a k _ _ ?_ ?_
    · rw [← hJ, ← hJ, ← e, map_mul, map_pow, mul_comm]
    · rw [← hΦ, ← hΦ, ← e, map_mul, map_pow, mul_comm]
  have hker : RingHom.ker J.rangeRestrict ≤ RingHom.ker Φ := fun x hx => by
    have h0 : J x = 0 := congrArg Subtype.val (RingHom.mem_ker.1 hx)
    have := le x
    rw [h0, norm_zero] at this
    exact norm_le_zero_iff.1 this
  let G : J.range →+* C := J.rangeRestrict.liftOfSurjective J.rangeRestrict_surjective ⟨Φ, hker⟩
  have hG : ∀ x, G (J.rangeRestrict x) = Φ x := fun x =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ ⟨Φ, hker⟩ x
  have Gle : ∀ y : J.range, ‖G y‖ ≤ ‖(y : B)‖ := fun y => by
    obtain ⟨x, rfl⟩ := J.rangeRestrict_surjective y
    rw [hG]; exact le x
  have uG : UniformContinuous G :=
    (AddMonoidHomClass.lipschitz_of_bound G 1 fun y => by simpa using Gle y).uniformContinuous
  have ui : IsUniformInducing J.range.subtype := isUniformEmbedding_subtype_val.isUniformInducing
  have dr : DenseRange J.range.subtype := fun b => by
    refine hd.induction (P := fun b => b ∈ closure (Set.range J.range.subtype)) isClosed_closure
      (fun a k b' e => subset_closure ?_) b
    refine ⟨J.rangeRestrict (algebraMap A _ a * IsLocalization.Away.invSelf π ^ k), ?_⟩
    refine (hu.pow k).mul_left_cancel ?_
    change _ * J _ = _
    rw [e, ← hJ π, ← map_pow, ← map_mul, mul_left_comm, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow,
      mul_one, hJ]
  let F : B →+* C := IsDenseInducing.extendRingHom ui dr uG
  have hF : ∀ y : J.range, F y = G y := fun y =>
    (ui.isDenseInducing dr).extend_eq uG.continuous y
  have cF : Continuous F := (uniformContinuous_uniformly_extend ui dr uG).continuous
  refine ⟨F, fun b => dr.induction_on b (isClosed_le cF.norm continuous_norm) fun y =>
    (congrArg norm (hF y)).trans_le (Gle y), fun a => ?_⟩
  rw [← hJ, ← hΦ, ← hG]; exact hF (J.rangeRestrict _)

end General

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

def toAlg {B C : Type} [CommRing B] [CommRing C] [Algebra ℚ_[p] B] [Algebra ℚ_[p] C] (F : B →+* C)
    (h : ∀ c : ℤ_[p], F (algebraMap ℚ_[p] B c) = algebraMap ℚ_[p] C c) : B →ₐ[ℚ_[p]] C :=
  { F with
    commutes' := fun c => DFunLike.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p])
      (j := F.comp (algebraMap ℚ_[p] B)) (k := algebraMap ℚ_[p] C) (RingHom.ext h)) c }

theorem q_pos : 0 < 𝐪 := inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)
theorem q_lt_one : 𝐪 < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

theorem pFlat_ne_zero : pF p ≠ 0 := fun h => by
  have := nrm_eq_zero.2 h
  rw [tiltNorm_pFlat] at this
  exact q_pos.ne' this

theorem isom_ne_zero (e : Isom p) {x : Flat p} (h : x ≠ 0) : e.hom x ≠ 0 := fun h' =>
  h (nrm_eq_zero.1 (by rw [← e.nrm_eq]; exact nrm_eq_zero.2 h'))

variable (p) in
abbrev piA : Ainf p := p * teichmuller p (pF p)

theorem isUnit_toInterval_p_mul_teichmuller {x : Flat p} (h : x ≠ 0) : IsUnit (ainfToRobbaInterval p (p * teichmuller p x)) := by
  rw [map_mul, map_natCast, ← map_natCast (algebraMap ℚ_[p] (ExtendedRobbaInterval p))]
  exact ((Ne.isUnit (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).map _).mul (isUnit_toInterval_teichmuller h)

theorem isUnit_toRobba_p_mul_teichmuller {x : Flat p} (h : x ≠ 0) : IsUnit (ainfToRobbaField p (p * teichmuller p x)) := (isUnit_toInterval_p_mul_teichmuller h).map (res p)

theorem denseB : DenseFrac (ainfToRobbaField p) (piA p) := fun b η pos => by
  obtain ⟨a, k, h⟩ := exists_norm_sub_toRobba_div_le b pos
  exact ⟨a, k, _, mul_div_cancel₀ _ ((isUnit_toRobba_p_mul_teichmuller pFlat_ne_zero).pow k).ne_zero, h⟩

theorem denseI : DenseFrac (ainfToRobbaInterval p) (piA p) := fun b _ pos => exists_fraction_norm_sub_le_robbaInterval b pos

theorem map_p_mul_teichmuller_pFlat (e : Flat p →+* Flat p) : WittVector.map e (piA p) = p * teichmuller p (e (pF p)) := by
  rw [map_mul, map_natCast, map_teichmuller]

theorem norm_toRobba_map (e : Isom p) (a : Ainf p) : ‖ainfToRobbaField p (WittVector.map e.hom a)‖ = ‖ainfToRobbaField p a‖ := by
  refine eq_of_forall_ge_iff fun c => ?_
  simp only [norm_toRobba_le_iff, map_coeff, ← map_root₂, e.nrm_eq]

theorem frobenius_map (e : Flat p →+* Flat p) (a : Ainf p) :
    frobenius (WittVector.map e a) = WittVector.map e (frobenius a) := by
  refine WittVector.ext fun n => ?_
  simp only [coeff_frobenius_charP, map_coeff, map_pow]

theorem root_one_root_eq_root_succ (n : ℕ) (x : Flat p) : rt 1 (rt n x) = rt (n + 1) x := by
  rw [← root_succ_pow₃ n x, map_pow]
  simpa using root_pow₂ 1 (rt (n + 1) x)

theorem exists_expansion (a : Ainf p) (N : ℕ) : ∃ b : Ainf p,
    a = ∑ n ∈ Finset.range N, p ^ n * teichmuller p (rt n (a.coeff n)) + p ^ N * b ∧
      ∀ n, b.coeff n = rt N (a.coeff (n + N)) := by
  induction N with
  | zero => exact ⟨a, by simp, fun n => by simpa using (root_pow₂ 0 (a.coeff n)).symm⟩
  | succ N ih =>
    obtain ⟨b, h₁, h₂⟩ := ih
    obtain ⟨c, h₃, h₄⟩ := exists_eq_teichmuller_add b
    refine ⟨c, ?_, fun n => by rw [h₄, h₂, root_one_root_eq_root_succ, add_assoc, add_comm 1 N]⟩
    rw [h₂ 0, zero_add] at h₃
    rw [Finset.sum_range_succ]
    linear_combination h₁ + (p : Ainf p) ^ N * h₃

theorem tendsto_expansion {C : Type} [NormedField C] (f : Ainf p →+* C) (hf : ∀ a, ‖f a‖ ≤ 1)
    (hp : ‖(p : C)‖ = 𝐪) (a : Ainf p) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, (p : C) ^ n * f (teichmuller p (rt n (a.coeff n)))) atTop
      (𝓝 (f a)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (q_pos (p := p)).le q_lt_one)
  obtain ⟨b, h, -⟩ := exists_expansion a N
  have h' := congrArg f h
  simp only [map_add, map_sum, map_mul, map_pow, map_natCast] at h'
  rw [norm_sub_rev, sub_eq_of_eq_add' h', norm_mul, norm_pow, hp]
  exact mul_le_of_le_one_right (pow_pos q_pos N).le (hf b)

theorem norm_theta_le_of {a : Ainf p} {c : ℝ} (hc : 0 ≤ c) (h : ∀ n, 𝐪 ^ n * nrm (rt n (a.coeff n)) ≤ c) :
    ‖theta p a‖ ≤ c := by
  refine le_of_tendsto' (tendsto_expansion (theta p) norm_theta_le norm_p_C a).norm fun N => ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc fun n _ => ?_
  rw [norm_mul, norm_pow, norm_p_C]
  exact h n

theorem le_max_rpow {t r s : ℝ} (ht : 0 ≤ t) (hr : r ≤ 1) (hs : 1 ≤ s) : t ≤ max (t ^ r) (t ^ s) := by
  rcases le_total t 1 with h | h
  · rcases ht.eq_or_lt with rfl | pos
    · exact le_max_of_le_left (Real.rpow_nonneg le_rfl _)
    · exact le_max_of_le_left (by simpa using Real.rpow_le_rpow_of_exponent_ge pos h hr)
  · exact le_max_of_le_right (by simpa using Real.rpow_le_rpow_of_exponent_le h hs)

theorem frobenius_teich (x : Flat p) : frobenius (teichmuller p x) = teichmuller p (x ^ p) := by
  refine WittVector.ext fun n => ?_
  rw [coeff_frobenius_charP]
  rcases n.eq_zero_or_pos with rfl | pos
  · rw [teichmuller_coeff_zero, teichmuller_coeff_zero]
  · rw [teichmuller_coeff_pos p _ n pos, teichmuller_coeff_pos p _ n pos, zero_pow (Fact.out : p.Prime).ne_zero]

theorem norm_theta_p_mul_teichmuller_pFlat : ‖theta p (piA p)‖ = 𝐪 * 𝐪 := by
  rw [map_mul, map_natCast, norm_mul, norm_p_C]
  exact congrArg _ tiltNorm_pFlat

theorem theta_bound (a : Ainf p) (k : ℕ) (b : ExtendedRobbaInterval p) (c : ℂ_[p]) (hb : ainfToRobbaInterval p (piA p) ^ k * b = ainfToRobbaInterval p a)
    (hc : theta p (piA p) ^ k * c = theta p a) : ‖c‖ ≤ ‖b‖ := by
  have q0 := q_pos (p := p)
  have qk := pow_pos q0 k
  have h₁ : ‖ainfToRobbaField p a‖ ≤ 𝐪 ^ k * (𝐪 ^ k) ^ rad p * ‖b‖ := by
    rw [← res_toInterval, ← hb, map_mul, map_pow, res_toInterval, norm_mul, norm_pow, map_mul, map_natCast, norm_mul, norm_p_B,
      norm_toRobba_teichmuller, tiltNorm_pFlat, mul_pow, Real.rpow_pow_comm q0.le]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have h₂ : ‖ainfToRobbaField p (frobenius a)‖ ≤ 𝐪 ^ k * (𝐪 ^ k) ^ (p * rad p) * ‖b‖ := by
    rw [← frob_toInterval, ← hb, map_mul, map_pow, frob_toInterval, norm_mul, norm_pow, map_mul, map_mul, map_natCast,
      map_natCast, norm_mul, norm_p_B, frobenius_teich, norm_toRobba_teichmuller, nrm_pow, tiltNorm_pFlat, mul_pow,
      ← Real.rpow_natCast_mul q0.le, Real.rpow_pow_comm q0.le]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have h₃ : ‖theta p a‖ ≤ (𝐪 * 𝐪) ^ k * ‖b‖ := by
    refine norm_theta_le_of (by positivity) fun n => ?_
    have e₁ := (norm_toRobba_le_iff _ _).1 h₁ n
    have e₂ := (norm_toRobba_le_iff _ _).1 h₂ n
    have x0 := nrm_nonneg (rt n (a.coeff n))
    rw [coeff_frobenius_charP, map_pow, nrm_pow, ← Real.rpow_natCast_mul x0] at e₂
    generalize nrm (rt n (a.coeff n)) = x at *
    have key : ∀ s : ℝ, 𝐪 ^ n * x ^ s ≤ 𝐪 ^ k * (𝐪 ^ k) ^ s * ‖b‖ → 𝐪 ^ n * (x / 𝐪 ^ k) ^ s ≤ 𝐪 ^ k * ‖b‖ :=
      fun s h => by
        rw [Real.div_rpow x0 qk.le, ← mul_div_assoc, div_le_iff₀ (Real.rpow_pos_of_pos qk s)]
        linarith
    have one : 1 ≤ p * rad p := by
      have := (inv_lt_rad (p := p)).le
      rwa [inv_le_iff_one_le_mul₀' (Nat.cast_pos.2 (Fact.out : p.Prime).pos)] at this
    have : 𝐪 ^ n * (x / 𝐪 ^ k) ≤ 𝐪 ^ k * ‖b‖ := by
      refine (mul_le_mul_of_nonneg_left (le_max_rpow (div_nonneg x0 qk.le) (rad_lt_one (p := p)).le one)
        (pow_pos q0 n).le).trans ?_
      rw [mul_max_of_nonneg _ _ (pow_pos q0 n).le]
      exact max_le (key _ e₁) (key _ e₂)
    rw [← mul_div_assoc, div_le_iff₀ qk] at this
    rw [mul_pow]
    linarith
  rw [← hc, norm_mul, norm_pow, norm_theta_p_mul_teichmuller_pFlat] at h₃
  exact le_of_mul_le_mul_left h₃ (by positivity)

theorem omega_ne_zero : omega p ≠ 0 := fun h => by
  have h' := congrArg (fun a => ‖ainfToRobbaField p a‖) (sub_eq_zero.1 h)
  simp only [norm_toRobba_teichmuller, tiltNorm_pFlat, map_natCast, norm_p_B] at h'
  have := Real.rpow_lt_rpow_of_exponent_gt (q_pos (p := p)) q_lt_one (rad_lt_one (p := p))
  rw [Real.rpow_one, h'] at this
  exact lt_irrefl _ this

theorem frobenius_ne_zero {a : Ainf p} (h : a ≠ 0) : frobenius a ≠ 0 := fun h' => h <| WittVector.ext fun n => by
  have := congrArg (fun x => x.coeff n) h'
  simp only [coeff_frobenius_charP, zero_coeff] at this ⊢
  exact eq_zero_of_pow_eq_zero this

theorem isClosed_dvd {a : Ainf p} (h : a ≠ 0) : IsClosed {b : ExtendedRobbaInterval p | ainfToRobbaInterval p a ∣ b} := by
  have n₁ : ainfToRobbaField p a ≠ 0 := (map_ne_zero_iff _ toRobba_injective).2 h
  have n₂ : ainfToRobbaField p (frobenius a) ≠ 0 := (map_ne_zero_iff _ toRobba_injective).2 (frobenius_ne_zero h)
  have anti : AntilipschitzWith (max ‖(ainfToRobbaField p a)⁻¹‖₊ ‖(ainfToRobbaField p (frobenius a))⁻¹‖₊) (AddMonoidHom.mulLeft (ainfToRobbaInterval p a)) := by
    refine AddMonoidHomClass.antilipschitz_of_bound _ fun c => ?_
    change ‖c‖ ≤ max ‖(ainfToRobbaField p a)⁻¹‖ ‖(ainfToRobbaField p (frobenius a))⁻¹‖ * ‖ainfToRobbaInterval p a * c‖
    refine max_le ?_ ?_
    · have : res p c = (ainfToRobbaField p a)⁻¹ * res p (ainfToRobbaInterval p a * c) := by rw [map_mul, res_toInterval, inv_mul_cancel_left₀ n₁]
      change ‖res p c‖ ≤ _
      rw [this, norm_mul]
      exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) (by positivity)
    · have : frob p c = (ainfToRobbaField p (frobenius a))⁻¹ * frob p (ainfToRobbaInterval p a * c) := by
        rw [map_mul, frob_toInterval, inv_mul_cancel_left₀ n₂]
      change ‖frob p c‖ ≤ _
      rw [this, norm_mul]
      exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity)
  have := anti.isClosed_range (AddMonoidHomClass.lipschitz_of_bound _ ‖ainfToRobbaInterval p a‖ fun c =>
    norm_mul_le (ainfToRobbaInterval p a) c).uniformContinuous
  convert this using 1
  ext b
  exact ⟨fun ⟨c, e⟩ => ⟨c, e.symm⟩, fun ⟨c, e⟩ => ⟨c, e.symm⟩⟩

variable (p) in
def fixing : Filter (Isom p) where
  sets := {U | ∃ S, ∀ e : Isom p, e.Fixes S → e ∈ U}
  univ_sets := ⟨∅, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨S, h⟩ le => ⟨S, fun e he => le (h e he)⟩
  inter_sets := fun ⟨S, h⟩ ⟨T, h'⟩ => by
    classical
    exact ⟨S ∪ T, fun e he => ⟨h e (he.mono Finset.subset_union_left), h' e (he.mono Finset.subset_union_right)⟩⟩

theorem tendsto_fixing {B : Type} [NormedAddCommGroup B] {u : Isom p → B} {b : B} :
    Tendsto u (fixing p) (𝓝 b) ↔ ∀ η > 0, ∃ S, ∀ e : Isom p, e.Fixes S → ‖u e - b‖ ≤ η := by
  rw [Metric.nhds_basis_closedBall.tendsto_right_iff]
  simp only [mem_closedBall_iff_norm]
  rfl

theorem continuous_orbit {B : Type} [NormedRing B] [MulSemiringAction (PadicAbsoluteGaloisGroup₃ p) B] (iso : ∀ (g : PadicAbsoluteGaloisGroup₃ p) (b : B), ‖g • b‖ = ‖b‖)
    (b : B) (h : ∀ η > 0, ∃ S, ∀ g : PadicAbsoluteGaloisGroup₃ p, (Isom.gal g).Fixes S → ‖g • b - b‖ ≤ η) :
    Continuous fun g : PadicAbsoluteGaloisGroup₃ p => g • b := by
  refine continuous_iff_continuousAt.2 fun g₀ => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun η pos => ?_
  obtain ⟨S, hS⟩ := h η pos
  have t : Tendsto (fun g : PadicAbsoluteGaloisGroup₃ p => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) :=
    (continuous_const.mul continuous_id).tendsto' _ _ (inv_mul_cancel g₀)
  filter_upwards [t (stabilizer_mem_nhds S)] with g hg
  rw [mem_closedBall_iff_norm, ← iso g₀⁻¹, smul_sub, inv_smul_smul, ← mul_smul]
  exact hS _ (Isom.gal_fixes hg)

theorem map_gal_one (a : Ainf p) : WittVector.map (Isom.gal (1 : PadicAbsoluteGaloisGroup₃ p)).hom a = a :=
  WittVector.ext fun n => one_smul (PadicAbsoluteGaloisGroup₃ p) (a.coeff n)

theorem map_gal_mul (g h : PadicAbsoluteGaloisGroup₃ p) (a : Ainf p) : WittVector.map (Isom.gal (g * h)).hom a =
    WittVector.map (Isom.gal g).hom (WittVector.map (Isom.gal h).hom a) :=
  WittVector.ext fun n => mul_smul g h (a.coeff n)

end DeRhamLocal.ActionAux
