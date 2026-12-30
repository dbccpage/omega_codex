import Gln.Reciprocity.FontaineMazur.Local.Periods.Bezout

noncomputable section

open PeriodRingTheory Filter Topology Finset

namespace FontaineMazurTheory.Local.Periods

variable {ℓ : ℕ} [Fact ℓ.Prime] {n : Type} [Fintype n] {ρ : GalK ℚ_[ℓ] → Matrix n n ℤ_[ℓ]} {w : ℕ} {Ψ : n → Bmax ℓ}

theorem qC_eq (c : ℚ_[ℓ]) : qC ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ) c = toC ℤ_[ℓ] ℚ_[ℓ] (algebraMap _ _ c) := by
  refine RingHom.congr_fun (g := (toC ℤ_[ℓ] ℚ_[ℓ]).comp (algebraMap ℚ_[ℓ] _))
    (IsFractionRing.ringHom_ext (A := ℤ_[ℓ]) fun x => ?_) c
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_ell_lt (ℓ := ℓ))) fun k => ?_
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec k x)
  rw [eq_add_of_sub_eq hy]
  simp only [map_add, map_mul, map_pow, map_natCast, add_sub_add_right_eq_sub, ← mul_sub, norm_mul, norm_pow]
  refine mul_le_of_le_one_right (by positivity) ((norm_sub_le_max' _ _).trans (max_le (norm_padicToCompletion_le_one y.2) ?_))
  rw [RingHom.comp_apply, norm_toCompletion_le_one_iff, ← IsScalarTower.algebraMap_apply]
  exact isIntegral_algebraMap

variable (ℓ) in
def toDeRham : Bmax ℓ →+* BdR ℓ (PadicAlgClosureIntegers₄ ℓ) := (toB ℓ (PadicAlgClosureIntegers₄ ℓ)).comp (jB ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ))

theorem toDeRham_injective : Function.Injective (toDeRham ℓ) :=
  (IsFractionRing.injective (DeRhamPeriodRingPlus₂ ℓ (PadicAlgClosureIntegers₄ ℓ)) (BdR ℓ (PadicAlgClosureIntegers₄ ℓ))).comp (toDeRham_injective₂ (C := PadicComplexCompletion ℓ))

theorem toDeRham_smul (g : GalK ℚ_[ℓ]) (x : Bmax ℓ) : toDeRham ℓ (g • x) = act ℓ (PadicAlgClosureIntegers₄ ℓ) g (toDeRham ℓ x) := by
  simp only [toDeRham, RingHom.comp_apply, toDeRham_smul₂, act_toB]

theorem emb_algebraMap (c : ℚ_[ℓ]) : emb ℓ ℤ_[ℓ] ℚ_[ℓ] (algebraMap _ _ c) = qp ℓ (PadicAlgClosureIntegers₄ ℓ) c := by
  refine sub_eq_zero.1 (eq_zero_of_fixed_fil ⊤ isOpen_univ ?_ fun g _ => ?_)
  · rw [map_sub, thetaP_emb, ← qC_eq]; exact sub_self _
  · rw [map_sub, deRhamPlusAction_padic, deRhamPlusAction_embedding, AlgEquiv.commutes]

theorem exists_eq_of_act_eq {x : BdR ℓ (PadicAlgClosureIntegers₄ ℓ)} (h : ∀ g : GalK ℚ_[ℓ], act ℓ (PadicAlgClosureIntegers₄ ℓ) g x = x) :
    ∃ c : ℚ_[ℓ], x = toDeRham ℓ (algebraMap _ _ c) := by
  obtain ⟨c, rfl⟩ := fixed_BdR_iff.1 h
  exact ⟨c, by rw [emb_algebraMap, toDeRham, RingHom.comp_apply, jB_algebraMap_eq_qp]⟩

variable (ρ w) in
def periodSpace : Submodule ℚ_[ℓ] (n → Bmax ℓ) where
  carrier := {Ψ | IsPeriod ρ w Ψ}
  zero_mem' _ _ := by simp
  add_mem' h k g a := by simp only [Pi.add_apply, smul_add, sum_add_distrib, h g a, k g a]
  smul_mem' c Ψ h g a := by
    simp only [Pi.smul_apply, smul_comm g c, smul_comm (_ : ℤ_[ℓ]) c, ← smul_sum, h g a]

@[simp] theorem mem_periodSpace : Ψ ∈ periodSpace ρ w ↔ IsPeriod ρ w Ψ := .rfl

theorem IsPeriod.fr (h : IsPeriod ρ w Ψ) : IsPeriod ρ w fun a => fr (Ψ a) := fun g a => by
  simpa only [map_sum, Algebra.smul_def (R := ℤ_[ℓ]), map_mul, fr_algebraMap_int, fr_smul] using congrArg PeriodRingTheory.fr (h g a)

theorem IsPeriod.fr_iterate (h : IsPeriod ρ w Ψ) (m : ℕ) : IsPeriod ρ w fun a => PeriodRingTheory.fr^[m] (Ψ a) := by
  induction m with
  | zero => exact h
  | succ m ih => simpa only [Function.iterate_succ_apply'] using ih.fr

theorem IsPeriod.ell_pow_mul (h : IsPeriod ρ w Ψ) (m : ℕ) : IsPeriod ρ w fun a => (ℓ : Bmax ℓ) ^ m * Ψ a := by
  have := (periodSpace ρ w).smul_mem ((ℓ : ℚ_[ℓ]) ^ m) h
  simpa only [mem_periodSpace, Pi.smul_def, Algebra.smul_def (A := Bmax ℓ), map_pow, map_natCast] using this

theorem isUnit_cyclo (g : GalK ℚ_[ℓ]) : IsUnit (algebraMap ℤ_[ℓ] (Bmax ℓ) (cyclo ℓ g)) := (Units.isUnit _).map _

theorem isPeriod_twoPiI_mul : (IsPeriod ρ (w + 1) fun a => twoPiI ℓ * Ψ a) ↔ IsPeriod ρ w Ψ := by
  refine forall₂_congr fun g a => ?_
  rw [iff_comm, ← mul_right_inj' (mul_ne_zero (isUnit_cyclo g).ne_zero (twoPiI_ne_zero (ℓ := ℓ))), mul_sum]
  simp only [smul_mul' g, smul_twoPiI, Algebra.smul_def (R := ℤ_[ℓ]), map_pow]
  exact Eq.congr (sum_congr rfl fun _ _ => by ring) (by ring)

theorem IsPeriod.mem_span (h : IsPeriod ρ w Ψ) {κ : Type} [Fintype κ] {v : κ → n → Bmax ℓ} (hv : ∀ i, IsPeriod ρ w (v i))
    (ind : LinearIndependent (BdR ℓ (PadicAlgClosureIntegers₄ ℓ)) fun i a => toDeRham ℓ (v i a))
    (mem : (fun a => toDeRham ℓ (Ψ a)) ∈ Submodule.span (BdR ℓ (PadicAlgClosureIntegers₄ ℓ)) (Set.range fun i a => toDeRham ℓ (v i a))) :
    Ψ ∈ Submodule.span ℚ_[ℓ] (Set.range v) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at mem ⊢
  obtain ⟨c, hc⟩ := mem
  have e (a) : toDeRham ℓ (Ψ a) = ∑ i, c i * toDeRham ℓ (v i a) := by simpa using (congrFun hc a).symm
  have fixed (i) (g : GalK ℚ_[ℓ]) : act ℓ (PadicAlgClosureIntegers₄ ℓ) g (c i) = c i := by
    refine Fintype.linearIndependent_iffₛ.1 ind (fun i => act ℓ (PadicAlgClosureIntegers₄ ℓ) g (c i)) c (funext fun a => ?_) i
    have h := congrArg (toDeRham ℓ) (h g a)
    have k i := congrArg (toDeRham ℓ) (hv i g a)
    simp only [map_sum, Algebra.smul_def (R := ℤ_[ℓ]), map_mul, map_pow, toDeRham_smul, e] at h k
    refine (((isUnit_cyclo g).map (toDeRham ℓ)).pow w).mul_left_cancel ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← h]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← k, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  choose d hd using fun i => exists_eq_of_act_eq (ℓ := ℓ) (fixed i)
  refine ⟨d, funext fun a => toDeRham_injective (ℓ := ℓ) ?_⟩
  simp only [e, hd, Finset.sum_apply, Pi.smul_apply, Algebra.smul_def (A := Bmax ℓ), map_sum, map_mul]

instance : FiniteDimensional ℚ_[ℓ] (periodSpace ρ w) := by
  obtain ⟨κ, v, -, span, ind⟩ := exists_linearIndependent' (BdR ℓ (PadicAlgClosureIntegers₄ ℓ)) fun (Ψ : periodSpace ρ w) a => toDeRham ℓ (Ψ.1 a)
  have := ind.finite
  have := Fintype.ofFinite κ
  have := FiniteDimensional.span_of_finite ℚ_[ℓ] (Set.finite_range fun i => (v i).1)
  exact Submodule.finiteDimensional_of_le fun Ψ h => IsPeriod.mem_span (ℓ := ℓ) (v := fun i => (v i).1) h (fun i => (v i).2) ind
    (span.ge (Submodule.subset_span ⟨⟨Ψ, h⟩, rfl⟩))

theorem IsPeriod.isRecurrent (h : IsPeriod ρ w Ψ) (a : n) : IsRecurrent (Ψ a) := by
  let W := Submodule.span ℚ_[ℓ] (Set.range fun m : ℕ => PeriodRingTheory.fr^[m] (Ψ a))
  have : FiniteDimensional ℚ_[ℓ] W := Submodule.finiteDimensional_of_le (S₂ := (periodSpace ρ w).map (.proj a)) <|
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun m => ⟨_, h.fr_iterate m, rfl⟩
  have e : W.map (frobAlg ℓ).toLinearMap = Submodule.span ℚ_[ℓ] (Set.range fun m : ℕ => PeriodRingTheory.fr^[m + 1] (Ψ a)) := by
    simp only [W, Submodule.map_span, ← Set.range_comp, Function.iterate_succ_apply']; rfl
  have same : W.map (frobAlg ℓ).toLinearMap = W := Submodule.eq_of_le_of_finrank_eq
    (e.trans_le (Submodule.span_mono (Set.range_subset_iff.2 fun m => ⟨m + 1, rfl⟩)))
    (Submodule.equivMapOfInjective (frobAlg ℓ).toLinearMap (fun _ _ h => fr_injective h) W).finrank_eq.symm
  rw [IsRecurrent, ← e, same]
  exact Submodule.subset_span ⟨0, rfl⟩

theorem IsPeriod.pow_dvd (h : IsPeriod ρ w Ψ)
    (top : ∀ N Ψ, IsPeriod ρ (N + 1) Ψ → (∀ a, ‖Ψ a‖ ≤ 1) → ∀ a, ev ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ) 0 (Ψ a) = 0) (a : n) :
    twoPiI ℓ ^ w ∣ Ψ a := by
  induction w generalizing Ψ with
  | zero => simp
  | succ w ih =>
    have dvd (a) : twoPiI ℓ ∣ Ψ a := twoPiI_dvd (ℓ := ℓ) fun i => by
      obtain ⟨m, hm⟩ := (eventually_all.2 fun a => eventually_norm_le (ℓ := ℓ) (PeriodRingTheory.fr^[i] (Ψ a)) one_pos).exists
      have := top _ _ ((h.fr_iterate i).ell_pow_mul m) hm a
      rwa [map_mul, (((isUnit_ell (ℓ := ℓ)).pow m).map _).mul_right_eq_zero, ev_fr_iterate, zero_add] at this
    choose Ψ' e using dvd
    rw [funext e, isPeriod_twoPiI_mul] at h
    rw [e, pow_succ']
    exact mul_dvd_mul_left _ (ih h)

end FontaineMazurTheory.Local.Periods
