import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.AdmissibleFunctions
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.DivisionByPeriod
import Gln.Reciprocity.FontaineMazur.DeRham.Purity.TateTwist

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

open PeriodRingTheory Filter FontaineMazurTheory.Traces.Galois FontaineMazurTheory.DeRham.Purity

namespace FontaineMazurTheory.DeRham.Kummer

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "𝒪" => PadicAlgClosureIntegers₄ ℓ
local notation "𝐂" => CompletedAlgebraicClosure (PadicInt ℓ) (Padic ℓ)

def action : GalK ℚ_[ℓ] →* DeRhamPeriods ℓ ≃ₐ[ℚ_[ℓ]] DeRhamPeriods ℓ :=
  .mk' (fun g => .ofRingEquiv (f := act ℓ 𝒪 g) fun x => (act_toB g _).trans (congrArg _ (deRhamPlusAction_padic g x)))
    fun g h => AlgEquiv.ext fun x => RingEquiv.congr_fun (map_mul (act ℓ 𝒪) g h) x

def positive : Subalgebra ℚ_[ℓ] (DeRhamPeriods ℓ) where
  __ := (toB ℓ 𝒪).range
  algebraMap_mem' x := ⟨qp ℓ 𝒪 x, rfl⟩

variable {ℓ}

theorem action_toB (g : GalK ℚ_[ℓ]) (x : DeRhamPeriodRingPlus₂ ℓ 𝒪) : action ℓ g (toB ℓ 𝒪 x) = toB ℓ 𝒪 (deRhamPlusAction ℓ 𝒪 g x) := act_toB g x

theorem exists_of_fixed_action (b : DeRhamPeriods ℓ) (h : ∀ g, action ℓ g b = b) : ∃ c, algebraMap ℚ_[ℓ] _ c = b := by
  obtain ⟨c, rfl⟩ := (fixed_BdR_iff (p := ℓ) (O := ℤ_[ℓ]) (K := ℚ_[ℓ])).1 h
  have e : qC ℓ 𝒪 𝐂 = (toC ℤ_[ℓ] ℚ_[ℓ]).comp (algebraMap ℚ_[ℓ] _) :=
    IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[ℓ]) (RingHom.ext padicToCompletion_coe)
  suffices qp ℓ 𝒪 c = emb ℓ ℤ_[ℓ] ℚ_[ℓ] (algebraMap ℚ_[ℓ] _ c) from ⟨c, congrArg (toB ℓ 𝒪) this⟩
  refine sub_eq_zero.1 (eq_zero_of_fixed_fil ⊤ isOpen_univ ?_ fun g _ => ?_)
  · simp only [map_sub, thetaP_emb]; exact sub_eq_zero.2 (DFunLike.congr_fun e c)
  · simp only [map_sub, deRhamPlusAction_padic, deRhamPlusAction_embedding, AlgEquiv.commutes]

theorem eventually_pow_mul_mem {R L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
    [Algebra R L] [IsFractionRing R L] {t : R} (irr : Irreducible t) (a : L) :
    ∀ᶠ m : ℕ in atTop, ∃ x, algebraMap R L x = algebraMap R L t ^ m * a := by
  obtain ⟨⟨x, y⟩, e⟩ := IsLocalization.surj (nonZeroDivisors R) a
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible (nonZeroDivisors.coe_ne_zero y) irr
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨z, hz⟩ := hn.dvd.trans (pow_dvd_pow t hm)
  exact ⟨x * z, by rw [← map_pow, hz, map_mul, map_mul, ← e]; ring⟩

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] (e : Ω →+* PadicAlgCl ℓ)

def decomposition : GalK ℚ_[ℓ] →* Gal(Ω/ℚ) :=
  letI := e.toAlgebra
  (AlgEquiv.restrictNormalHom Ω).comp (MulSemiringAction.toAlgAut (GalK ℚ_[ℓ]) ℚ (PadicAlgCl ℓ))

@[simp] theorem decomposition_apply (g : GalK ℚ_[ℓ]) (x : Ω) : e (decomposition e g x) = g (e x) :=
  letI := e.toAlgebra
  AlgEquiv.restrictNormal_commutes (MulSemiringAction.toAlgAut (GalK ℚ_[ℓ]) ℚ (PadicAlgCl ℓ) g) Ω x

theorem continuous_decomposition : Continuous (decomposition e) := by
  refine continuous_of_continuousAt_one _ fun s hs => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨E, finite, sub⟩ := hs
  have : NumberField E := { to_finiteDimensional := finite }
  exact (eventually_fixes ℚ_[ℓ] (e.comp (algebraMap E Ω))).mono fun g hg =>
    sub fun x => e.injective ((decomposition_apply e g x).trans (hg x))

theorem decomposition_comp (b : Gal(Ω/ℚ)) (g : GalK ℚ_[ℓ]) :
    decomposition (e.comp b.toRingHom) g = b⁻¹ * decomposition e g * b := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact AlgEquiv.ext fun x => e.injective
    ((decomposition_apply (e.comp b.toRingHom) g x).trans (decomposition_apply e g (b x)).symm)

theorem exists_eq_comp (e' : Ω →+* PadicAlgCl ℓ) : ∃ b : Gal(Ω/ℚ), e' = e.comp b.toRingHom :=
  letI := e.toAlgebra
  ⟨e'.toRatAlgHom.restrictNormal' Ω, RingHom.ext fun x => (e'.toRatAlgHom.restrictNormal_commutes Ω x).symm⟩

variable (Ω) in
def deRham (A : Subalgebra ℚ_[ℓ] (DeRhamPeriods ℓ)) : Subalgebra ℚ_[ℓ] (Gal(Ω/ℚ) → ℚ_[ℓ]) :=
  ⨅ e : Ω →+* PadicAlgCl ℓ, admissibleAlong (action ℓ) A (decomposition e)

variable {A : Subalgebra ℚ_[ℓ] (DeRhamPeriods ℓ)} {f f' : Gal(Ω/ℚ) → ℚ_[ℓ]} {w w' : ℕ}

theorem mem_deRham : f ∈ deRham Ω A ↔ ∀ e : Ω →+* PadicAlgCl ℓ, f ∈ admissibleAlong (action ℓ) A (decomposition e) :=
  Algebra.mem_iInf

theorem conj_mem_deRham (h : f ∈ deRham Ω A) (b : Gal(Ω/ℚ)) : (fun g => f (b⁻¹ * g * b)) ∈ deRham Ω A :=
  mem_deRham.2 fun e => by
    simpa only [mem_admissibleAlong, decomposition_comp] using mem_deRham.1 h (e.comp b.toRingHom)

variable (Ω ℓ) in
def weights (w : ℕ) : Submodule ℚ_[ℓ] (Gal(Ω/ℚ) → ℚ_[ℓ]) :=
  (deRham Ω (positive ℓ)).toSubmodule ⊓ (deRham Ω (positive ℓ)).toSubmodule.comap
    (LinearMap.mulLeft ℚ_[ℓ] (fun g => (normCharacter Ω ℓ g : ℚ_[ℓ]) ^ w) ∘ₗ LinearMap.funLeft ℚ_[ℓ] ℚ_[ℓ] (·⁻¹))

theorem mem_weights : f ∈ weights ℓ Ω w ↔
    f ∈ deRham Ω (positive ℓ) ∧ (fun g => (normCharacter Ω ℓ g : ℚ_[ℓ]) ^ w * f g⁻¹) ∈ deRham Ω (positive ℓ) := Iff.rfl

theorem mul_mem_weights (h : f ∈ weights ℓ Ω w) (h' : f' ∈ weights ℓ Ω w') : f * f' ∈ weights ℓ Ω (w + w') := by
  rw [mem_weights] at *
  exact ⟨mul_mem h.1 h'.1, by simpa only [Pi.mul_def, pow_add, mul_mul_mul_comm] using mul_mem h.2 h'.2⟩

theorem dual_mem_weights (h : f ∈ weights ℓ Ω w) :
    (fun g => (normCharacter Ω ℓ g : ℚ_[ℓ]) ^ w * f g⁻¹) ∈ weights ℓ Ω w := by
  rw [mem_weights] at *
  refine ⟨h.2, ?_⟩
  simpa only [← mul_assoc, ← mul_pow, ← PadicInt.coe_mul, ← map_mul, mul_inv_cancel, map_one, PadicInt.coe_one, one_pow,
    one_mul, inv_inv] using h.1

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {M : Gal(Ω/ℚ) →* Matrix n n ℤ_[ℓ]}

variable (A M) in
def HasPeriodsIn : Prop := ∀ i j, (fun g => (M g i j : ℚ_[ℓ])) ∈ deRham Ω A

variable (M w) in
def WeightsIn : Prop := ∀ i j, (fun g => (M g i j : ℚ_[ℓ])) ∈ weights ℓ Ω w

@[simps] def dual {Γ R : Type} [Group Γ] [CommRing R] (M : Γ →* Matrix n n R) : Γ →* Matrix n n R where
  toFun g := (M g⁻¹).transpose
  map_one' := by simp
  map_mul' := by simp

theorem WeightsIn.dual (h : WeightsIn w M) : WeightsIn w (scale (normCharacter Ω ℓ ^ w) (dual M)) :=
  fun i j => dual_mem_weights (h j i)

theorem trace_mem {V : Submodule ℚ_[ℓ] (Gal(Ω/ℚ) → ℚ_[ℓ])} (h : ∀ i j, (fun g => (M g i j : ℚ_[ℓ])) ∈ V)
    (C : Matrix n n ℤ_[ℓ]) : (fun g => (((C * M g).trace : ℤ_[ℓ]) : ℚ_[ℓ])) ∈ V := by
  rw [show (fun g => (((C * M g).trace : ℤ_[ℓ]) : ℚ_[ℓ])) = ∑ i, ∑ j, (C i j : ℚ_[ℓ]) • fun g => (M g j i : ℚ_[ℓ]) by
    funext g; simp [Matrix.trace, Matrix.mul_apply, PadicInt.coe_sum]]
  exact sum_mem fun i _ => sum_mem fun j _ => V.smul_mem _ (h j i)

theorem WeightsIn.of_entries (h : WeightsIn w M) {τ : Gal(Ω/ℚ) →* Matrix m m ℤ_[ℓ]}
    (entry : ∀ i j, ∃ (k : ℕ) (C : Matrix n n ℤ_[ℓ]), ∀ g, (ℓ : ℤ_[ℓ]) ^ k * τ g i j = (C * M g).trace) :
    WeightsIn w τ := fun i j => by
  obtain ⟨k, C, e⟩ := entry i j
  have := trace_mem h C
  simp only [← e] at this
  exact (Submodule.smul_mem_iff _ (pow_ne_zero k (NeZero.ne (ℓ : ℚ_[ℓ])))).1 this

theorem hasPeriodsIn_of (h : ∀ i j, (fun g => (M g i j : ℚ_[ℓ])) ∈ admissibleAlong (action ℓ) A (decomposition e)) :
    HasPeriodsIn A M := fun i j => mem_deRham.2 fun e' => by
  obtain ⟨b, rfl⟩ := exists_eq_comp e e'
  have eq (g) : (M b * Matrix.single j i 1 * M b⁻¹ * M g).trace = M (b⁻¹ * g * b) i j := by
    rw [mul_assoc, mul_assoc, Matrix.trace_mul_comm, mul_assoc, Matrix.trace_single_mul, one_smul, map_mul, map_mul]
  have := trace_mem (M := M) (V := (admissibleAlong (action ℓ) A (decomposition e)).toSubmodule) h
    (M b * Matrix.single j i 1 * M b⁻¹)
  rw [Subalgebra.mem_toSubmodule, mem_admissibleAlong] at this
  rw [mem_admissibleAlong, funext (decomposition_comp e b)]
  simpa only [eq] using this

variable [IsAlgClosed Ω]

theorem exists_normPeriod : ∃ t, fil ℓ 𝒪 1 = Ideal.span {t} ∧ toB ℓ 𝒪 t ≠ 0 ∧ ∀ g, action ℓ g⁻¹ (toB ℓ 𝒪 t) =
    algebraMap ℚ_[ℓ] (DeRhamPeriods ℓ) (normCharacter Ω ℓ (decomposition e g)) * toB ℓ 𝒪 t := by
  obtain ⟨ε, t, hε, prim, -, log, hfil⟩ := exists_eps (p := ℓ) (R := 𝒪) 𝐂
  refine ⟨t, hfil, IsFractionRing.to_map_eq_zero_iff.not.2 (irreducible_of_fil hfil).ne_zero, fun g => ?_⟩
  refine (action_toB _ _).trans ((congrArg _ (deRhamPlusAction_cyclotomicPeriod 𝐂 hε log g⁻¹ (normCharacter Ω ℓ (decomposition e g)) fun n => ?_)).trans
    (map_mul _ _ _))
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (ℓ ^ n)
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective ((toC ℤ_[ℓ] ℚ_[ℓ]).comp e).injective).eq_pow_of_pow_eq_one (prim n).pow_eq_one
  have eq : normCharacter Ω ℓ (decomposition e g) = cyclotomicCharacter Ω ℓ (decomposition e g⁻¹).toRingEquiv := by
    rw [map_inv]; exact congrArg Units.val (map_inv (cyclotomicCharacter Ω ℓ) _).symm
  rw [← hi, ← map_pow, ← map_pow, RingHom.comp_apply, smul_toCompletion, ← decomposition_apply, eq]
  exact congrArg ((toC ℤ_[ℓ] ℚ_[ℓ]).comp e) (cyclotomicCharacter.spec ℓ (decomposition e g⁻¹).toRingEquiv _
    (by rw [pow_right_comm, hζ.pow_eq_one, one_pow]))

theorem normCharacter_mem_deRham : (fun g => (normCharacter Ω ℓ g : ℚ_[ℓ])) ∈ deRham Ω (positive ℓ) :=
  mem_deRham.2 fun e => let ⟨t, _, ne, h⟩ := exists_normPeriod e; mem_admissibleAlong_of_period ne ⟨t, rfl⟩ h

theorem const_mem_weights (c : ℚ_[ℓ]) : (fun _ => c) ∈ weights ℓ Ω w := mem_weights.2
  ⟨Subalgebra.algebraMap_mem _ c, Subalgebra.mul_mem _ (pow_mem normCharacter_mem_deRham w) (Subalgebra.algebraMap_mem _ c)⟩

theorem normCharacter_mem_weights : (fun g => (normCharacter Ω ℓ g : ℚ_[ℓ]) ^ w) ∈ weights ℓ Ω w := by
  simpa only [mul_one] using dual_mem_weights (const_mem_weights (Ω := Ω) (w := w) (1 : ℚ_[ℓ]))

theorem weights_mono : Monotone (weights ℓ Ω) := monotone_nat_of_le_succ fun _ f h =>
  mul_one f ▸ mul_mem_weights h (const_mem_weights 1)

theorem WeightsIn.mono (h : WeightsIn w M) (le : w ≤ w') : WeightsIn w' M := fun i j => weights_mono le (h i j)

theorem HasPeriodsIn.eventually_positive (h : HasPeriodsIn (ℓ := ℓ) ⊤ M) :
    ∀ᶠ k : ℕ in atTop, HasPeriodsIn (positive ℓ) (scale (normCharacter Ω ℓ ^ k) M) := by
  let e : Ω →+* PadicAlgCl ℓ := (IsAlgClosed.lift : Ω →ₐ[ℚ] PadicAlgCl ℓ).toRingHom
  obtain ⟨t, hfil, ne, period⟩ := exists_normPeriod e
  filter_upwards [eventually_all.2 fun i : n × n => eventually_mem_admissibleAlong (A := positive ℓ)
    (χ := fun g => (normCharacter Ω ℓ g : ℚ_[ℓ])) (mem_deRham.1 (h i.1 i.2) e) ne
    (eventually_pow_mul_mem (irreducible_of_fil hfil)) period] with k hk
  exact hasPeriodsIn_of e fun i j => hk (i, j)

theorem HasPeriodsIn.eventually_weightsIn (h : HasPeriodsIn (positive ℓ) M) : ∀ᶠ w in atTop, WeightsIn w M := by
  have : HasPeriodsIn (ℓ := ℓ) ⊤ (dual M) := fun i j => mem_deRham.2 fun e => by
    have := inv_mem_admissibleAlong (mem_deRham.1 (h j i) e)
    exact this
  exact this.eventually_positive.mono fun w hw i j => mem_weights.2 ⟨h i j, hw j i⟩

theorem WeightsIn.hasWeightsIn (h : WeightsIn w M) (e : Ω →+* PadicAlgCl ℓ) :
    HasWeightsIn (M.comp (decomposition e)) w := by
  obtain ⟨t, hfil, ne, period⟩ := exists_normPeriod e
  obtain ⟨τ, hτ⟩ : ∃ τ : Gal(Ω/ℚ) →* Matrix n n ℚ_[ℓ], ∀ g i j, τ g i j = M g i j :=
    ⟨PadicInt.Coe.ringHom.mapMatrix.toMonoidHom.comp M, fun _ _ _ => rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : Gal(Ω/ℚ) →* ℚ_[ℓ], ∀ g, χ g = normCharacter Ω ℓ g :=
    ⟨PadicInt.Coe.ringHom.toMonoidHom.comp (normCharacter Ω ℓ), fun _ => rfl⟩
  have h₁ := fun i j => mem_deRham.1 (mem_weights.1 (h i j)).1 e
  have h₂ := fun i j => mem_deRham.1 (mem_weights.1 (h i j)).2 e
  simp only [← hτ, ← hχ] at h₁ h₂ period
  obtain ⟨P, N, hP, hN, inv, act⟩ := exists_periodMatrix_along (α := action ℓ) (A := positive ℓ)
    (exists_of_fixed_action (ℓ := ℓ)) (decomposition e) τ χ w h₁ h₂ ne period
  choose P' hP using hP
  choose N' hN using hN
  obtain rfl : (Matrix.of P').map (toB ℓ 𝒪) = P := Matrix.ext hP
  obtain rfl : (Matrix.of N').map (toB ℓ 𝒪) = N := Matrix.ext hN
  have inj := Matrix.map_injective (m := n) (n := n) (IsFractionRing.injective (DeRhamPeriodRingPlus₂ ℓ 𝒪) (DeRhamPeriods ℓ))
  refine ⟨.of P', .of N', t, hfil, inj ?_, fun g => inj ?_⟩
  · simp only [Matrix.map_mul, map_smul_one, map_pow]; exact inv
  · simp only [Matrix.map_mul]
    refine Eq.trans (congrArg₂ (· * ·) (Matrix.ext fun i j => ?_) (Matrix.ext fun i j => (action_toB g _).symm)) (act g)
    simp only [Matrix.map_apply, MonoidHom.comp_apply, hτ, ← qp_coe_eq_zp]
    rfl

end FontaineMazurTheory.DeRham.Kummer
