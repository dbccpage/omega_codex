import Gln.GaussianModel.QuaternionForms.ModularCurves.Galois.CohomologyLattice
import Gln.GaussianModel.QuaternionForms.ModularCurves.Galois.Valuations

noncomputable section
namespace QuaternionForms.Modular
open CongruenceSubgroup Finset Filter Topology Matrix
open GaussianFoundations.Motives (GalQ Qbar IsFrobenius InInertia)

variable {N r ℓ n p : ℕ} [Fact ℓ.Prime]

def padicAdditiveCharacter (n : ℕ) : AddChar ℤ_[ℓ] ℂ := ZMod.stdAddChar.compAddMonoidHom (PadicInt.toZModPow n).toAddMonoidHom

theorem padicAdditiveCharacter_eq_iff {x y : ℤ_[ℓ]} : padicAdditiveCharacter n x = padicAdditiveCharacter n y ↔ x.toZModPow n = y.toZModPow n := ZMod.injective_stdAddChar.eq_iff

theorem wave_natCast_eq_cis (k : ℕ) : padicAdditiveCharacter n (k : ℤ_[ℓ]) = cis (k / ℓ ^ n) := by simpa [padicAdditiveCharacter, cis, mul_div_assoc] using ZMod.stdAddChar_coe (N := ℓ ^ n) k

theorem padicAdditiveCharacter_mul (c x : ℤ_[ℓ]) : padicAdditiveCharacter n (c * x) = padicAdditiveCharacter n x ^ (c.toZModPow n).val := by
  rw [← AddChar.map_nsmul_eq_pow, padicAdditiveCharacter_eq_iff, map_nsmul, map_mul, nsmul_eq_mul, ZMod.natCast_zmod_val]

theorem wave_pow_prime_pow_eq_one (x : ℤ_[ℓ]) : padicAdditiveCharacter n x ^ ℓ ^ n = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, ← (padicAdditiveCharacter (ℓ := ℓ) n).map_zero_eq_one, padicAdditiveCharacter_eq_iff, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]

theorem wave_succ_pow (x : ℤ_[ℓ]) : padicAdditiveCharacter (n + 1) x ^ ℓ = padicAdditiveCharacter n x := by
  obtain ⟨k, e⟩ := ZMod.natCast_zmod_surjective (x.toZModPow (n + 1))
  rw [← map_natCast (PadicInt.toZModPow (n + 1))] at e
  rw [← padicAdditiveCharacter_eq_iff.2 e, (padicAdditiveCharacter_eq_iff (n := n) (x := x) (y := k)).2 (by simp only [← PadicInt.cast_toZModPow n (n + 1) n.le_succ, e]), wave_natCast_eq_cis, wave_natCast_eq_cis, cis_pow]
  have := NeZero.ne ℓ
  congr 1; field_simp; ring

theorem padicAdditiveCharacter_sum {ι : Type*} (s : Finset ι) (x : ι → ℤ_[ℓ]) : padicAdditiveCharacter n (∑ i ∈ s, x i) = ∏ i ∈ s, padicAdditiveCharacter n (x i) := by
  induction s using Finset.cons_induction <;> simp [AddChar.map_add_eq_mul, *]

theorem continuous_mod (n : ℕ) : Continuous (PadicInt.toZModPow (p := ℓ) n) :=
  IsLocallyConstant.continuous <| (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    filter_upwards [Metric.closedBall_mem_nhds x (zpow_pos (Nat.cast_pos.2 (NeZero.pos ℓ)) (-n))] with y l
    rwa [mem_closedBall_iff_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff] at l

variable [NeZero N] {χ χ' : Gamma0 N → ℂ}

theorem Conj.exists_algebraic {σ} (c : Conj σ χ χ') : ∃ w w', Has χ w ∧ Has χ' w' ∧ ex w' = mapCoeff σ (ex w) ∧ ∀ α, ∃ x, embed x = (ex w).coeff α := by
  have ⟨_, _, h, _⟩ := c
  obtain ⟨w, h, fin⟩ := h.exists_finite
  obtain ⟨w', k, e⟩ := c.exists_has h
  exact ⟨w, w', h, k, e, fun α => exists_embed <| algebraic_of_finite ((fin.image (·.coeff α)).subset (Set.range_subset_iff.2 fun σ => ⟨_, ⟨σ, rfl⟩, rfl⟩))⟩

theorem Conj.congr {σ τ} (c : Conj σ χ χ') (e : ∀ x, σ (embed x) = τ (embed x)) : Conj τ χ χ' :=
  let ⟨w, w', h, k, c, a⟩ := c.exists_algebraic; ⟨w, w', h, k, by ext α; obtain ⟨x, a⟩ := a α; simp [c, ← a, e]⟩

theorem Conj.eventually {g} (c : Conj (extend g) χ χ') : ∀ᶠ g in 𝓝 g, Conj (extend g) χ χ' := by
  have ⟨_, _, h, _⟩ := c
  obtain ⟨w, h, fin⟩ := h.exists_finite
  obtain ⟨w', k, e⟩ := c.exists_has h
  have this (F : Ser) : ∀ᶠ g in 𝓝 g, mapCoeff (extend g) (ex w) = F → ex w' = F := by
    by_cases n : ex w' = F; · simp [n]
    obtain ⟨α, n⟩ := Function.ne_iff.1 (mt HahnSeries.ext n)
    obtain ⟨x, a⟩ := exists_embed (z := (ex w).coeff α) <|
      algebraic_of_finite ((fin.image (·.coeff α)).subset (Set.range_subset_iff.2 fun σ => ⟨_, ⟨σ, rfl⟩, rfl⟩))
    filter_upwards [(GaussianFoundations.Motives.GalQ.isOpen_apply x (g x)).mem_nhds rfl] with g' (q : g' x = g x) f
    simp [e, ← f, ← a, q] at n
  exact (fin.eventually_all.2 fun F _ => this F).mono fun g q => ⟨w, w', h, k, q _ ⟨(exists_extend g).choose, rfl⟩ rfl⟩

namespace Frame
variable (B : Frame N r) {x y : Fin r → ℤ_[ℓ]}

def char (n : ℕ) (x : Fin r → ℤ_[ℓ]) : Gamma0 N → ℂ := B.torus (padicAdditiveCharacter n ∘ x)

omit [NeZero N] in
theorem char_apply (γ) : B.char n x γ = padicAdditiveCharacter n (∑ i, (B.coord γ i : ℤ_[ℓ]) * x i) := by
  simp only [char, torus, Function.comp, ← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, padicAdditiveCharacter_sum]

theorem exists_act (σ) (x : Fin r → ℤ_[ℓ]) : ∃ y : Fin r → ℤ_[ℓ], ∀ n, Conj σ (B.char n x) (B.char n y) := by
  refine Set.nonempty_iInter.1 (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => {y | Conj σ (B.char n x) (B.char n y)})
    (fun n y c => ?_) (fun n => ?_) (IsClosed.isCompact (?closed 0)) ?closed)
  case closed =>
    exact fun n => (isClosed_discrete {y : Fin r → ZMod (ℓ ^ n) | Conj σ (B.char n x) (B.torus (ZMod.stdAddChar ∘ y))}).preimage
      (continuous_pi fun i => (continuous_mod n).comp (continuous_apply i))
  · simpa only [char, torus_pow, Pi.pow_def (_ ∘ _), Function.comp_apply, wave_succ_pow] using! Conj.pow c ℓ
  · obtain ⟨z, o, c⟩ := B.exists_conj (z := padicAdditiveCharacter n ∘ x) (NeZero.ne (ℓ ^ n)) (funext fun _ => wave_pow_prime_pow_eq_one _) σ
    choose k _ e using fun i => (Complex.isPrimitiveRoot_exp _ (NeZero.ne (ℓ ^ n))).eq_pow_of_pow_eq_one (congrFun o i)
    refine ⟨(k ·), show Conj σ _ (B.torus _) from ?_⟩
    convert! c; ext i
    simp only [Function.comp, ← e, wave_natCast_eq_cis, cis, ← Complex.exp_nat_mul]; push_cast; ring_nf

theorem act_unique {σ} {χ : ℕ → Gamma0 N → ℂ} (h : ∀ n, Conj σ (χ n) (B.char n x)) (k : ∀ n, Conj σ (χ n) (B.char n y)) : x = y :=
  funext fun i => PadicInt.ext_of_toZModPow.1 fun n => padicAdditiveCharacter_eq_iff.1 (by simpa [char] using congrFun ((h n).unique (k n)) (B.loop i))

variable (ℓ) in
theorem exists_action : ∃ ρ : GalQ →* Matrix (Fin r) (Fin r) ℤ_[ℓ], ∀ g x n, Conj (extend g) (B.char n x) (B.char n (ρ g *ᵥ x)) := by
  choose A h using fun g => B.exists_act (ℓ := ℓ) (extend g)
  have add (n) (x y : Fin r → ℤ_[ℓ]) : B.char n (x + y) = B.char n x * B.char n y := by
    ext; simp [char_apply, mul_add, sum_add_distrib, AddChar.map_add_eq_mul]
  have smul (n) (c : ℤ_[ℓ]) (x : Fin r → ℤ_[ℓ]) : B.char n (c • x) = B.char n x ^ (c.toZModPow n).val := by
    rw [char, char, torus_pow]; congr 1; exact funext fun _ => padicAdditiveCharacter_mul _ _
  let L (g) : Module.End ℤ_[ℓ] (Fin r → ℤ_[ℓ]) :=
    ⟨⟨A g, fun x y => B.act_unique (h g _) fun n => by simpa only [add] using (h g x n).mul (h g y n)⟩,
      fun c x => B.act_unique (h g _) fun n => by simpa only [smul, RingHom.id_apply] using (h g x n).pow _⟩
  refine ⟨.comp LinearMap.toMatrixAlgEquiv'.toRingEquiv.toMonoidHom ⟨⟨L, LinearMap.ext fun x => B.act_unique (h 1 x) fun n => ?_⟩,
    fun g g' => LinearMap.ext fun x => B.act_unique (h _ x) fun n => ((h g' x n).trans (h g _ n)).congr (by simp)⟩, fun g x n => ?_⟩
  · obtain ⟨w, _, a, _⟩ := h 1 x n
    exact Conj.congr (σ := .id _) ⟨w, w, a, a, rfl⟩ (by simp)
  · exact (LinearMap.toMatrix'_mulVec (L g) x).substr (p := fun y => Conj _ _ (B.char n y)) (h g x n)

def hecke (t : Gamma0 N → Option (Fin p) → Gamma0 N) : Matrix (Fin r) (Fin r) ℤ := .of fun k j => ∑ i, B.coord (t (B.loop k) i) j

variable (ℓ) in
theorem exists_representation : ∃ ρ : GalQ →* Matrix (Fin r) (Fin r) ℤ_[ℓ], Continuous ρ ∧ ∀ p g, p.Prime → ¬ p ∣ 6 * (ℓ * N) →
    (InInertia p g → ρ g = 1) ∧ (IsFrobenius p g → ∀ t : Gamma0 N → Option (Fin p) → Gamma0 N, IsHecke t → p + ρ g * ρ g = (B.hecke t).map ((↑) : ℤ → ℤ_[ℓ]) * ρ g) := by
  obtain ⟨ρ, h⟩ := B.exists_action ℓ
  have o (n) (x : Fin r → ℤ_[ℓ]) : B.char n x ^ ℓ ^ n = 1 := B.torus_order (funext fun _ => wave_pow_prime_pow_eq_one _)
  have eq {A A' : Matrix (Fin r) (Fin r) ℤ_[ℓ]} (h : ∀ x i n, padicAdditiveCharacter n ((A *ᵥ x) i) = padicAdditiveCharacter n ((A' *ᵥ x) i)) : A = A' :=
    ext_iff_mulVec.2 fun x => funext fun i => PadicInt.ext_of_toZModPow.1 fun n => padicAdditiveCharacter_eq_iff.1 (h x i n)
  have loop (n) (x : Fin r → ℤ_[ℓ]) (i) : B.char n x (B.loop i) = padicAdditiveCharacter n (x i) := B.torus_loop i
  refine ⟨ρ, continuous_matrix fun i j => Metric.continuous_iff'.2 fun g ε e => ?_, fun p g hp d => ?_⟩
  · obtain ⟨n, l⟩ := PadicInt.exists_pow_neg_lt ℓ e
    refine (h g (Pi.single j 1) n).eventually.mono fun g' c => lt_of_le_of_lt ?_ l
    rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff, ← padicAdditiveCharacter_eq_iff]
    simpa [loop] using congrFun ((h g' _ n).unique c) (B.loop i)
  replace d (n) : ¬ p ∣ 6 * (ℓ ^ n * N) := by have := hp.dvd_of_dvd_pow (m := ℓ) (n := n); simp only [hp.dvd_mul] at d ⊢; tauto
  refine ⟨fun k => ?_, fun k t ht => ?_⟩
  · obtain ⟨v, -, u, c⟩ := exists_congruence hp (n := 1) (g := g) (by simpa [InInertia] using k)
    exact eq fun x i n => by simpa [loop] using (congrFun ((h g x n).inertia (u _ (d n)) (o n x) (by simpa using c)) (B.loop i)).symm
  · obtain ⟨v, l, u, c⟩ := exists_congruence hp k
    refine eq fun x i n => ?_
    convert congrFun ((h g x n).frobenius (u _ (d n)) (o n x) (h g _ n) hp l c B.torus_shift ht) (B.loop i) using 1
    · simp [loop, add_mulVec, AddChar.map_add_eq_mul, ← AddChar.map_nsmul_eq_pow]
    · simp only [char_apply, ← mulVec_mulVec, ← padicAdditiveCharacter_sum]
      generalize ρ g *ᵥ x = y
      refine congrArg (padicAdditiveCharacter n) ?_
      simp only [hecke, mulVec, dotProduct, map_apply, of_apply, Int.cast_sum, Finset.sum_mul]; exact sum_comm

end Frame
end QuaternionForms.Modular
