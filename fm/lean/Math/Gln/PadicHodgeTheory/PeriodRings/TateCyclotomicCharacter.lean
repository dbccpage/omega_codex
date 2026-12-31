import Gln.PadicHodgeTheory.PeriodRings.SenTheorem
import Gln.PadicHodgeTheory.PeriodRings.GaussNormRamification

open WittVector
noncomputable section
namespace PeriodRingTheory

variable (p : ℕ) [Fact p.Prime] (O K : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
  [CharP (IsLocalRing.ResidueField O) p] [PerfectField (IsLocalRing.ResidueField O)]

local notation "Ω" => AlgebraicClosure K
local notation "𝒪" => AlgClosureIntegers O K
local notation "𝐂" => CompletedAlgebraicClosure O K

instance : IsDomain (DeRhamPeriodRingPlus₂ p 𝒪) := isDomain_deRhamPlus 𝐂

instance : IsDiscreteValuationRing (DeRhamPeriodRingPlus₂ p 𝒪) := isDiscreteValuationRing_deRhamPlus 𝐂

theorem sharp_tiltGaloisAction (g : GalK K) (x : PreTilt 𝒪 p) :
    sharp p 𝒪 𝐂 (tiltGaloisAction₂ p O K g x) = g • sharp p 𝒪 𝐂 x := sharp_smul g x

variable {p O K} in
theorem smul_tiltRoot (g : GalK K) (n : ℕ) (x : PreTilt 𝒪 p) : g • rt n x = rt n (g • x) :=
  iterateFrobenius_inj _ p n (by simp only [iterateFrobenius_def, ← smul_pow', tiltRoot_pow₃])

theorem eq_one_of_fixed {ε : ℕ → PreTilt 𝒪 p} (hε : ∀ n, ε (n + 1) ^ p = ε n)
    (h1 : sharp p 𝒪 𝐂 (ε 0) = 1) (U : Subgroup (GalK K)) (hU : IsOpen (U : Set (GalK K)))
    (h : ∀ g ∈ U ⊓ inertia O K, ∀ n, g • sharp p 𝒪 𝐂 (ε n) = sharp p 𝒪 𝐂 (ε n)) : ε 0 = 1 := by
  have hn : ∀ n, rt n (ε 0) = ε n := fun n => by
    induction n with
    | zero => simp [rt]
    | succ n ih => exact frobenius_inj _ p (by simp only [frobenius_def, tiltRoot_succ_pow₂, hε, ih])
  have hfix : ∀ g ∈ U ⊓ inertia O K, tiltGaloisAction₂ p O K g (ε 0) = ε 0 := fun g hg =>
    eq_of_sharp_tiltRoot (C := CompletedAlgebraicClosure O K) (x := g • ε 0) fun n => by
      rw [← smul_tiltRoot, sharp_smul, hn, h g hg]
  by_contra h0
  have e := norm_sharp_kbar (mem_kbar_of_fixed U hU (x := ε 0 - 1) fun g hg => by
    rw [map_sub, hfix g hg, map_one]) (sub_ne_zero.2 h0)
  exact e.not_lt (norm_sharp_sub_lt.2 (by simp [h1]))

theorem exists_chi : ∃ (χ : GalK K →* ℤ_[p]ˣ) (t : DeRhamPeriodRingPlus₂ p 𝒪), Continuous χ ∧ IsCyclotomicPeriod₃ p 𝒪 t ∧
    fil p 𝒪 1 = Ideal.span {t} ∧ (∀ g, deRhamPlusAction p 𝒪 g t = qp p 𝒪 (χ g : ℤ_[p]) * t) ∧
    ∀ (U : Subgroup (GalK K)) (n : ℤ), IsOpen (U : Set (GalK K)) →
      (∀ g ∈ U, g ∈ inertia O K → χ g ^ n = 1) → n = 0 := by
  obtain ⟨ε, t, hε, hprim, h1, ht, hfil⟩ := exists_eps (p := p) (R := AlgClosureIntegers O K) 𝐂
  let χ := (cyclotomicCharacter Ω p).comp (MulSemiringAction.toRingAut (GalK K) Ω)
  have hc : Continuous χ := cyclotomicCharacter.continuous p K Ω
  have hχ : ∀ (g : GalK K) n, g • sharp p 𝒪 𝐂 (ε n) =
      sharp p 𝒪 𝐂 (ε n) ^ (PadicInt.toZModPow n (χ g : ℤ_[p])).val := fun g n => by
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ n)
    have := NeZero.mk (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
    have hζ' : IsPrimitiveRoot (toC O K ζ) (p ^ n) := hζ.map_of_injective (toC O K).injective
    obtain ⟨i, -, hi⟩ := hζ'.eq_pow_of_pow_eq_one (hprim n).pow_eq_one
    rw [← hi, ← map_pow, smul_toCompletion, ← map_pow]
    congr 1
    exact cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ Ω g) (ζ ^ i)
      (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
  refine ⟨χ, t, hc, ⟨_, h1, ht⟩, hfil, fun g => deRhamPlusAction_cyclotomicPeriod 𝐂 hε ht g _ (hχ g), fun U n hU h => ?_⟩
  by_contra hn
  have hfin : {x : ℤ_[p] | x ^ n.natAbs = 1 ∧ x ≠ 1}.Finite :=
    (Polynomial.nthRootsFinset n.natAbs (1 : ℤ_[p])).finite_toSet.subset fun x hx => by
      simpa [Polynomial.mem_nthRootsFinset (Int.natAbs_pos.2 hn)] using hx.1
  obtain ⟨E, hE, hle⟩ := (krullTopology_mem_nhds_one_iff K Ω _).1
    ((hfin.isClosed.isOpen_compl.preimage (Units.continuous_val.comp hc)).mem_nhds (by simp))
  refine h1 (eq_one_of_fixed p O K hε (by simpa using hprim 0) (U ⊓ E.fixingSubgroup)
    (hU.inter E.fixingSubgroup_isOpen) fun g hg m => ?_)
  have e : (χ g : ℤ_[p]) = 1 := by
    by_contra e
    refine hle hg.1.2 ⟨?_, e⟩
    have := pow_natAbs_eq_one.2 (h g hg.1.1 hg.2)
    simpa using congrArg Units.val this
  rw [hχ, e, map_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ (hprim m).pow_eq_one, pow_one]

variable {p O K}

def gl1 {G : Type} [Group G] (ψ : G →* ℚ_[p]ˣ) : G →* GL (Fin 1) ℚ_[p] :=
  (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp ψ

@[simp] theorem glOne_apply {G : Type} [Group G] (ψ : G →* ℚ_[p]ˣ) (g : G) (i j : Fin 1) :
    gl1 ψ g i j = ψ g := by
  simp [gl1, Matrix.GeneralLinearGroup.scalar, Subsingleton.elim i j]

theorem continuous_glOne {G : Type} [Group G] [TopologicalSpace G] {ψ : G →* ℚ_[p]ˣ}
    (h : Continuous ψ) : Continuous (gl1 ψ) :=
  (Continuous.units_map _ (continuous_id.matrix_diagonal.comp
    (continuous_pi fun _ => continuous_id))).comp h

theorem sen_one (H : Subgroup (GalK K)) (hH : IsOpen (H : Set (GalK K)))
    (ψ : GalK K →* ℚ_[p]ˣ) (hψ : Continuous ψ) {c : 𝐂} (hc : c ≠ 0)
    (h : ∀ g ∈ H ⊓ inertia O K, qC p 𝒪 𝐂 (ψ g) * g • c = c) :
    ∃ U : Subgroup (GalK K), IsOpen (U : Set (GalK K)) ∧
      ∀ g ∈ U, g ∈ inertia O K → ψ g = 1 := by
  obtain ⟨U, hU, h⟩ := sen p (qC p 𝒪 𝐂) (fun _ => norm_padicToCompletion_le_one) (H ⊓ inertia O K)
    ((H.isClosed_of_isOpen hH).inter (isClosed_inertia (p := p)))
    (Filter.mem_of_superset (hH.mem_nhds H.one_mem) fun g hg hI => ⟨hg, hI⟩)
    (gl1 (ψ.comp (Subgroup.subtype _))) (continuous_glOne (hψ.comp continuous_subtype_val)) !![c]
    (by simpa) fun g => by
      ext i j
      simpa [Matrix.mul_apply] using h g g.2
  refine ⟨U ⊓ H, hU.inter hH, fun g hg hI => Units.ext ?_⟩
  simpa using congrArg (fun M : GL (Fin 1) ℚ_[p] => M 0 0) (h ⟨g, hg.2, hI⟩ hg.1 hI)

def unitsQ : ℤ_[p]ˣ →* ℚ_[p]ˣ := Units.map PadicInt.Coe.ringHom.toMonoidHom

theorem continuous_unitsQ : Continuous (unitsQ (p := p)) :=
  Continuous.units_map _ continuous_subtype_val

theorem unitsQ_injective : Function.Injective (unitsQ (p := p)) :=
  Units.map_injective Subtype.val_injective

theorem irreducible_of_fil {t : DeRhamPeriodRingPlus₂ p 𝒪} (hfil : fil p 𝒪 1 = Ideal.span {t}) : Irreducible t := by
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, ← hfil]
  refine (IsLocalRing.eq_maximalIdeal ?_).symm
  rw [← (exists_thetaP p 𝒪 𝐂).choose_spec.2]
  exact RingHom.ker_isMaximal_of_surjective _ thetaP_surjective

theorem exists_zpow_of_period {χ : GalK K →* ℤ_[p]ˣ} {t : DeRhamPeriodRingPlus₂ p 𝒪} (hχ : Continuous χ)
    (hfil : fil p 𝒪 1 = Ideal.span {t}) (ht : ∀ g, deRhamPlusAction p 𝒪 g t = qp p 𝒪 (χ g : ℤ_[p]) * t)
    (H : Subgroup (GalK K)) (hH : IsOpen (H : Set (GalK K)))
    (ψ : GalK K →* ℚ_[p]ˣ) (hψ : Continuous ψ) {x : BdR p 𝒪} (hx : x ≠ 0)
    (h : ∀ g ∈ H ⊓ inertia O K, toB p 𝒪 (qp p 𝒪 (ψ g)) * act p 𝒪 g x = x) :
    ∃ (n : ℤ) (u : (DeRhamPeriodRingPlus₂ p 𝒪)ˣ) (U : Subgroup (GalK K)), x = toB p 𝒪 u * toB p 𝒪 t ^ n ∧
      IsOpen (U : Set (GalK K)) ∧ ∀ g ∈ U, g ∈ inertia O K → ψ g * unitsQ (χ g) ^ n = 1 := by
  obtain ⟨n, u, rfl⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible (irreducible_of_fil hfil) hx
  rw [Units.smul_def, Algebra.smul_def] at *
  have t0 : toB p 𝒪 t ^ n ≠ 0 := right_ne_zero_of_mul hx
  obtain ⟨U, hU, h⟩ := sen_one H hH (ψ * (unitsQ.comp χ) ^ n)
    (hψ.mul ((continuous_unitsQ.comp hχ).zpow n)) (u.isUnit.map (thetaP p 𝒪 𝐂)).ne_zero
    fun g hg => by
      rw [← theta_deRhamPlusAction, qC, RingHom.comp_apply, ← map_mul]
      congr 1
      apply IsFractionRing.injective _ (BdR p 𝒪)
      apply mul_right_cancel₀ t0
      have e := h g hg
      rw [map_mul, map_zpow₀, act_toB, act_toB, ht, map_mul, mul_zpow] at e
      refine Eq.trans ?_ e
      have : toB p 𝒪 (qp p 𝒪 (unitsQ (χ g) ^ n : ℚ_[p]ˣ)) = toB p 𝒪 (qp p 𝒪 (χ g : ℤ_[p])) ^ n := by
        rw [Units.val_zpow_eq_zpow_val]
        exact map_zpow₀ ((toB p 𝒪).comp (qp p 𝒪)) _ _
      simp only [MonoidHom.mul_apply, MonoidHom.zpow_apply, MonoidHom.comp_apply, Units.val_mul,
        map_mul, this]
      ring
  exact ⟨n, u, U, rfl, hU, h⟩

theorem exists_unit_of_fixed (H : Subgroup (GalK K)) (hH : IsOpen (H : Set (GalK K)))
    {x : BdR p 𝒪} (hx : x ≠ 0) (h : ∀ g ∈ H ⊓ inertia O K, act p 𝒪 g x = x) :
    ∃ u : (DeRhamPeriodRingPlus₂ p 𝒪)ˣ, x = toB p 𝒪 u := by
  obtain ⟨χ, t, hχ, -, hfil, ht, hn⟩ := exists_chi p O K
  obtain ⟨n, u, U, e, hU, h⟩ := exists_zpow_of_period hχ hfil ht H hH 1 continuous_const hx
    (by simpa using h)
  obtain rfl := hn U n hU fun g hg hI => unitsQ_injective (by simpa using h g hg hI)
  exact ⟨u, by simpa using e⟩

theorem eq_zero_of_fixed_fil (H : Subgroup (GalK K)) (hH : IsOpen (H : Set (GalK K)))
    {x : DeRhamPeriodRingPlus₂ p 𝒪} (hx : thetaP p 𝒪 𝐂 x = 0) (h : ∀ g ∈ H ⊓ inertia O K, deRhamPlusAction p 𝒪 g x = x) :
    x = 0 := by
  have inj := IsFractionRing.injective (DeRhamPeriodRingPlus₂ p 𝒪) (BdR p 𝒪)
  by_contra h0
  obtain ⟨u, hu⟩ := exists_unit_of_fixed H hH ((map_ne_zero_iff _ inj).2 h0)
    fun g hg => by rw [act_toB, h g hg]
  exact (u.isUnit.map (thetaP p 𝒪 𝐂)).ne_zero (inj hu ▸ hx)

theorem fixed_BdR (H : Subgroup (GalK K)) (hH : IsOpen (H : Set (GalK K))) {x : BdR p 𝒪}
    (h : ∀ g ∈ H, act p 𝒪 g x = x) : ∃ y : Ω, x = toB p 𝒪 (emb p O K y) := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  obtain ⟨u, rfl⟩ := exists_unit_of_fixed H hH hx fun g hg => h g hg.1
  have hu : ∀ g ∈ H, deRhamPlusAction p 𝒪 g u = u := fun g hg =>
    IsFractionRing.injective _ (BdR p 𝒪) ((act_toB g _).symm.trans (h g hg))
  have hc : ∀ g ∈ H, g • thetaP p 𝒪 𝐂 u = thetaP p 𝒪 𝐂 u := fun g hg => by
    rw [← theta_deRhamPlusAction, hu g hg]
  obtain ⟨y, hy⟩ := exists_eq_of_fixed p H hH hc
  refine ⟨y, congrArg _ (sub_eq_zero.1 (eq_zero_of_fixed_fil H hH (by simp [hy]) fun g hg => ?_))⟩
  rw [map_sub, hu g hg.1, deRhamPlusAction_embedding, (toC O K).injective
    ((smul_toCompletion g y).symm.trans (hy ▸ hc g hg.1))]

theorem fixed_BdR_iff {x : BdR p 𝒪} : (∀ g : GalK K, act p 𝒪 g x = x) ↔
    ∃ a : K, x = toB p 𝒪 (emb p O K (algebraMap K Ω a)) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := fixed_BdR ⊤ isOpen_univ fun g _ => h g
    obtain ⟨a, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) y).2 fun g =>
      ((toB p 𝒪).comp (emb p O K)).injective (by simpa [act_toB, deRhamPlusAction_embedding] using h g)
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩ g
    rw [act_toB, deRhamPlusAction_embedding, AlgEquiv.commutes]

theorem isIntegral_emb_iota (x : 𝒪) : (iota p 𝒪).IsIntegralElem (emb p O K x) := by
  obtain ⟨P, hP, h⟩ := isIntegral_emb (p := p) x
  exact ⟨P.map _, hP.map _, by rwa [Polynomial.eval₂_map]⟩

theorem emb_mem_Bcris {x : Ω} (h : toB p 𝒪 (emb p O K x) ∈ Bst p 𝒪) :
    toB p 𝒪 (emb p O K x) ∈ Bcris p 𝒪 := by
  have hp : ‖(p : 𝐂)‖ < 1 := IsC.norm_p 𝒪
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp).mul_const
    ‖toC O K x‖).eventually_le_const (u := 1) (by simp) |>.exists
  have hx : IsIntegral O ((p : Ω) ^ k * x) := norm_toCompletion_le_one_iff.1 (by simpa using hk)
  exact mem_Bcris_of_isIntegral 𝐂 h (pow_ne_zero k (NeZero.ne p))
    (by simpa using isIntegral_emb_iota (p := p) ⟨_, hx⟩)

include p in
theorem exists_norm_pow {c : 𝐂} (hc : c ≠ 0) :
    ∃ (e : ℕ) (m : ℤ), e ≠ 0 ∧ ‖c‖ ^ e = ‖(p : 𝐂)‖ ^ m := by
  obtain ⟨x, hx⟩ := exists_toCompletion_near c (norm_pos_iff.2 hc)
  have e : ‖toC O K x‖ = ‖c‖ := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := c) (y := -(c - toC O K x))
      (by simpa only [norm_neg] using hx.ne')
    rwa [norm_neg, max_eq_left hx.le, neg_sub, add_sub_cancel] at this
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) x)
  obtain ⟨r, h0, h1, hr⟩ := exists_norm_zpow (O := O) (IntermediateField.adjoin K {x})
  obtain ⟨m, hm⟩ := hr x (IntermediateField.mem_adjoin_simple_self K x)
    (by rintro rfl; simp at hx)
  obtain ⟨n, hn⟩ := hr p (natCast_mem _ p) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [map_natCast] at hn
  have hp : ‖(p : 𝐂)‖ < 1 := IsC.norm_p 𝒪
  have : 0 < n := (zpow_lt_one_iff_right_of_lt_one₀ h0 h1).1 (hn ▸ hp)
  lift n to ℕ using this.le
  refine ⟨n, m, by omega, ?_⟩
  rw [← e, hm, hn, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

theorem norm_of_mem_Bst {x : Ω} (h : toB p 𝒪 (emb p O K x) ∈ Bst p 𝒪) (hx : x ≠ 0) :
    ∃ n : ℤ, ‖toC O K x‖ = ‖(p : 𝐂)‖ ^ n := by
  have hp1 : ‖(p : 𝐂)‖ < 1 := IsC.norm_p 𝒪
  have hp0 : 0 < ‖(p : 𝐂)‖ := norm_pos_iff.2 (NeZero.ne _)
  obtain ⟨k, m, k0, hk⟩ := exists_norm_pow (p := p) ((map_ne_zero (toC O K)).2 hx)
  obtain ⟨i, j, rfl⟩ : ∃ i j : ℕ, m = j - i := ⟨(-m).toNat, m.toNat, by omega⟩
  have hp : (p : Ω) ≠ 0 := NeZero.ne _
  have hz : ‖toC O K (x ^ k * p ^ i / p ^ j)‖ = 1 := by
    simp [hk, zpow_sub₀ hp0.ne', hp0.ne']
  obtain ⟨z, hz⟩ : ∃ z : 𝒪ˣ, ((z : 𝒪) : Ω) * p ^ j = x ^ k * p ^ i :=
    ⟨(isUnit_algClosureIntegers.2 hz : IsUnit (⟨_, norm_toCompletion_le_one_iff.1 hz.le⟩ : 𝒪)).unit, by simp [hp]⟩
  have e : emb p O K (z : 𝒪) * emb p O K (z⁻¹ : 𝒪ˣ).1 = 1 := by
    rw [← map_mul, ← MulMemClass.coe_mul, z.mul_inv, OneMemClass.coe_one, map_one]
  obtain ⟨ϖ, hϖ⟩ := exists_sharp (p := p) (R := AlgClosureIntegers O K) (p : 𝐂) hp1.le
  obtain ⟨r, c, n, hr, hc⟩ := exists_norm_eq_rpow hϖ (emb_mem_Bcris h) (i := i) (j := j) k0
    (by simpa using congrArg (emb p O K) hz) e (isIntegral_emb_iota _) (isIntegral_emb_iota _)
  obtain ⟨e, m, e0, he⟩ := exists_norm_pow (p := p) (c := c)
    (norm_pos_iff.1 (hc ▸ Real.rpow_pos_of_pos hp0 _))
  rw [hc, ← Real.rpow_mul_natCast hp0.le, ← Real.rpow_intCast, Real.rpow_right_inj hp0 hp1.ne] at he
  have e5 : (j - i : ℤ) = n * k := by
    by_contra hne
    exact ((hr.mul_intCast (by rwa [sub_ne_zero, mul_comm])).mul_natCast e0).ne_int m he
  refine ⟨n, (pow_left_inj₀ (norm_nonneg _) (by positivity) k0).1 ?_⟩
  rw [hk, e5, zpow_mul, zpow_natCast]

theorem exists_period {B : Subring (BdR p 𝒪)} {ρ : GalK K →* GL (Fin 1) ℚ_[p]}
    (h : Admissible p 𝒪 B ⊤ ρ) :
    ∃ x ∈ B, x ≠ 0 ∧ ∀ g, toB p 𝒪 (qp p 𝒪 (ρ g 0 0)) * act p 𝒪 g x = x := by
  obtain ⟨M, N, hM, -, h1, h⟩ := (admissible_iff 𝐂 _ _ _).1 h
  refine ⟨M 0 0, hM 0 0, fun h0 => ?_, fun g => ?_⟩
  · simpa [Matrix.mul_apply, h0] using congrFun₂ h1 0 0
  · simpa [Matrix.mul_apply, deRhamRepMatrix] using congrFun₂ (h g trivial) 0 0

theorem norm_pow_succ_sub {x y : ℤ_[p]} (hx : x.toZMod = 1) (hy : y.toZMod = 1) :
    ‖x ^ (p + 1) - y ^ (p + 1)‖ = ‖x - y‖ := by
  rw [← geom_sum₂_mul, norm_mul, PadicInt.isUnit_iff.1, one_mul]
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
  simp [hx, hy]

theorem exists_root {a : ℤ_[p]} (ha : a.toZMod = 1) : ∃ x : ℤ_[p], x.toZMod = 1 ∧ x ^ (p + 1) = a := by
  have lt : ∀ x : ℤ_[p], ‖x - 1‖ < 1 ↔ x.toZMod = 1 := fun x => by
    rw [← PadicInt.mem_nonunits, ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
  have h1 : ‖(Polynomial.X ^ (p + 1) - Polynomial.C a).derivative.aeval (1 : ℤ_[p])‖ = 1 := by
    rw [← PadicInt.isUnit_iff, ← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod]
    simp
  obtain ⟨x, h, hx, -⟩ := hensels_lemma (F := Polynomial.X ^ (p + 1) - Polynomial.C a) (a := 1)
    (by rw [h1]; simpa [norm_sub_rev] using (lt a).2 ha)
  exact ⟨x, (lt x).1 (h1 ▸ hx), by simpa [sub_eq_zero] using h⟩

variable (p O K)

theorem exists_not_deRham :
    ∃ ρ : GalK K →* GL (Fin 1) ℚ_[p], Continuous ρ ∧ ¬ Admissible p 𝒪 ⊤ ⊤ ρ := by
  obtain ⟨χ, t, hχ, -, hfil, ht, hn⟩ := exists_chi p O K
  choose r h1 hr using fun g => exists_root (a := (χ g : ℤ_[p]) ^ (p - 1))
    (by rw [map_pow, ZMod.pow_card_sub_one_eq_one ((χ g).isUnit.map _).ne_zero])
  have inj : ∀ {x y : ℤ_[p]}, x.toZMod = 1 → y.toZMod = 1 → x ^ (p + 1) = y ^ (p + 1) → x = y :=
    fun hx hy e => by rw [← sub_eq_zero, ← norm_eq_zero, ← norm_pow_succ_sub hx hy, e]; simp
  let ψ : GalK K →* ℤ_[p] :=
    { toFun := r
      map_one' := inj (h1 1) (map_one _) (by simp [hr])
      map_mul' := fun g g' => inj (h1 _) (by simp [h1]) (by simp [hr, mul_pow]) }
  have hψ : Continuous ψ.toHomUnits := by
    refine Continuous.of_coeHom_comp (continuous_iff_continuousAt.2 fun g => ?_)
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    change Filter.Tendsto (fun x => ‖r x - r g‖) _ _
    simp only [← norm_pow_succ_sub (h1 _) (h1 _), hr]
    exact tendsto_iff_norm_sub_tendsto_zero.1 ((Units.continuous_val.comp hχ).pow _).continuousAt
  have hψ' := continuous_unitsQ.comp hψ
  refine ⟨gl1 (unitsQ.comp ψ.toHomUnits), continuous_glOne hψ', fun h => ?_⟩
  obtain ⟨x, -, hx, h⟩ := exists_period h
  obtain ⟨n, -, U, -, hU, h⟩ := exists_zpow_of_period hχ hfil ht ⊤ isOpen_univ
    (unitsQ.comp ψ.toHomUnits) hψ' hx fun g _ => by simpa using h g
  have := hn U ((p - 1 : ℕ) + n * (p + 1 : ℕ)) hU fun g hg hI => by
    have e : ψ.toHomUnits g * χ g ^ n = 1 := unitsQ_injective (by simpa using h g hg hI)
    have e' : χ g ^ (p - 1) = ψ.toHomUnits g ^ (p + 1) := Units.ext (by simpa [ψ] using (hr g).symm)
    rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast, e', ← mul_pow, e, one_pow]
  have h2 := (Fact.out : p.Prime).two_le
  have hd : (p + 1 : ℕ) ∣ p - 1 := Int.natCast_dvd_natCast.1 ⟨-n, by linear_combination this⟩
  have := Nat.le_of_dvd (by omega) hd
  omega

theorem exists_not_semistable : ∃ ρ : GalK K →* GL (Fin 1) ℚ_[p], Continuous ρ ∧
    Admissible p 𝒪 ⊤ ⊤ ρ ∧ ¬ Admissible p 𝒪 (Bst p 𝒪) ⊤ ρ := by
  obtain ⟨x, h2, hx⟩ := exists_ramified O K
  obtain ⟨ρ, hρ, -, hdR, -, h⟩ := exists_quadratic (p := p) (O := O) h2
    fun ⟨a, ha⟩ => hx a (ha ▸ rfl)
  refine ⟨ρ, hρ, hdR, fun hst => ?_⟩
  obtain ⟨y, hy, y0, hg⟩ := exists_period hst
  have x0 : x ≠ 0 := fun e => hx 0 (by simp [e])
  have x0' : toB p 𝒪 (emb p O K x) ≠ 0 := (map_ne_zero ((toB p 𝒪).comp (emb p O K))).2 x0
  obtain ⟨a, ha⟩ := (fixed_BdR_iff (x := y / toB p 𝒪 (emb p O K x))).1 fun g => by
    have r0 : deRhamRepMatrix p 𝒪 ρ g 0 0 ≠ 0 := left_ne_zero_of_mul ((h g).symm ▸ x0')
    rw [map_div₀, act_toB, deRhamPlusAction_embedding, ← mul_div_mul_left _ _ r0, h g]
    exact congrArg (· / _) (hg g)
  rw [div_eq_iff x0', ← map_mul, ← map_mul] at ha
  have a0 : algebraMap K Ω a * x ≠ 0 := fun e => y0 (by simp [ha, e])
  obtain ⟨n, hn⟩ := norm_of_mem_Bst (ha ▸ hy) a0
  apply hx (p ^ n / a)
  have := left_ne_zero_of_mul a0
  simp only [map_div₀, map_zpow₀, map_natCast, norm_div, norm_zpow, ← hn, map_mul, norm_mul]
  rw [mul_div_cancel_left₀ _ (by simpa using this)]

theorem exists_crystalline : ∃ ρ : GalK K →* GL (Fin 1) ℚ_[p], Continuous ρ ∧
    ¬ CAdmissible p 𝒪 ρ ∧ Admissible p 𝒪 (Bcris p 𝒪) ⊤ ρ := by
  obtain ⟨χ, t, hχ, hT, -, ht, hn⟩ := exists_chi p O K
  have hc := continuous_unitsQ.comp hχ
  refine ⟨gl1 (unitsQ.comp χ), continuous_glOne hc, fun h => ?_, ?_⟩
  · obtain ⟨M, hM, h⟩ := (cAdmissible_iff (C := CompletedAlgebraicClosure O K) _).1 h
    obtain ⟨U, hU, h⟩ := sen_one ⊤ isOpen_univ (unitsQ.comp χ) hc (c := M 0 0) (by simpa using hM)
      fun g _ => by simpa [Matrix.mul_apply] using congrFun₂ (h g) 0 0
    exact one_ne_zero (hn U 1 hU fun g hg hI => unitsQ_injective (by simpa using h g hg hI))
  · have t0 : toB p 𝒪 t ≠ 0 := by simpa using hT.ne_zero 𝐂
    refine (admissible_iff 𝐂 _ _ _).2 ⟨.of fun _ _ => (toB p 𝒪 t)⁻¹, .of fun _ _ => toB p 𝒪 t,
      fun _ _ => Subring.subset_closure (.inr ⟨t, hT, inv_mul_cancel₀ t0⟩),
      fun _ _ => Subring.subset_closure (.inl ⟨t, hT.choose_spec.2.mem_Acris 𝐂, rfl⟩), ?_,
      fun g _ => ?_⟩
    · ext i j
      simp [Matrix.mul_apply, t0, Subsingleton.elim i j, Matrix.one_apply]
    · ext i j
      have := (map_ne_zero ((toB p 𝒪).comp (qp p 𝒪))).2 (unitsQ (χ g)).ne_zero
      simp only [Matrix.mul_apply, deRhamRepMatrix, Matrix.map_apply, glOne_apply, Matrix.of_apply, map_inv₀,
        act_toB, ht, map_mul, Fin.sum_univ_one, mul_inv]
      exact mul_inv_cancel_left₀ this _

end PeriodRingTheory
