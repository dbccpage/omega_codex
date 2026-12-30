import Gln.Reciprocity.FontaineMazur.Comparison.DeRham.Examples
import Gln.Reciprocity.FontaineMazur.Comparison.DeRham.PeriodRing

open FontaineMazurTheory.Checks.DeRhamExamples UniformSpace

noncomputable section

namespace FontaineMazurTheory.Checks.NonnegWeightExamples

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

theorem norm_gal (g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (x : PadicAlgCl ℓ) : ‖g x‖ = ‖x‖ :=
  (spectralNorm_eq_of_equiv g x).symm

scoped instance instUniformContinuousConstSMulAlgEquivPadicPadicAlgCl : UniformContinuousConstSMul Gal(PadicAlgCl ℓ/ℚ_[ℓ]) (PadicAlgCl ℓ) :=
  ⟨fun g => (AddMonoidHomClass.isometry_of_norm g (norm_gal g)).uniformContinuous⟩

theorem smul_coe (g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (x : PadicAlgCl ℓ) :
    g • (x : ℂ_[ℓ]) = ((g x : PadicAlgCl ℓ) : ℂ_[ℓ]) := (Completion.coe_smul g x).symm

scoped instance instMulSemiringActionAlgEquivPadicPadicAlgClPadicComplex : MulSemiringAction Gal(PadicAlgCl ℓ/ℚ_[ℓ]) ℂ_[ℓ] where
  smul_one g := map_one (Completion.mapRingHom g.toRingHom (continuous_const_smul g))
  smul_mul g := map_mul (Completion.mapRingHom g.toRingHom (continuous_const_smul g))

def completedAction (g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) : ℂ_[ℓ] →ₐ[ℚ_[ℓ]] ℂ_[ℓ] where
  toRingHom := MulSemiringAction.toRingHom _ _ g
  commutes' x := (smul_coe g _).trans (congrArg _ (g.commutes x))

theorem norm_integer (x : PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) : ‖algebraMap _ ℂ_[ℓ] x‖ = ‖(x : PadicAlgCl ℓ)‖ :=
  PadicComplex.norm_extends ℓ x.1

scoped instance instIsCAlgClosureIntegersPadicIntPadicPadicComplex_lG : PeriodRingTheory.IsC ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) ℂ_[ℓ] where
  norm_p := by
    rw [← map_natCast (algebraMap ℚ_[ℓ] ℂ_[ℓ]), norm_algebraMap']; exact Padic.norm_p_lt_one
  le_one x := (norm_integer x).trans_le (isIntegral_iff_norm.1 x.2)
  dvd x y h := by
    rw [norm_integer, norm_integer] at h
    exact ⟨⟨x.1 / y.1, isIntegral_iff_norm.2 (by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _))⟩,
      Subtype.ext (mul_div_cancel_of_imp' fun h0 => by rwa [h0, norm_zero, norm_le_zero_iff] at h).symm⟩
  dense y hy ε hε := by
    obtain ⟨x, hx⟩ := (Completion.denseRange_coe (α := PadicAlgCl ℓ)).exists_dist_lt y (lt_min hε one_pos)
    rw [dist_eq_norm, lt_min_iff] at hx
    have h1 : (x : ℂ_[ℓ]) ∈ 𝓞_ℂ_[ℓ] := by
      simpa using sub_mem (mem_padicComplexInt.2 hy) (mem_padicComplexInt.2 hx.2.le)
    exact ⟨⟨x, isIntegral_iff_norm.2 (PadicComplex.norm_extends ℓ x ▸ mem_padicComplexInt.1 h1)⟩, hx.1⟩

scoped instance instIsActAlgEquivPadicPadicAlgClAlgClosureIntegersPadicIntPadicComplex_lG : PeriodRingTheory.IsAct Gal(PadicAlgCl ℓ/ℚ_[ℓ]) (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) ℂ_[ℓ] where
  smul_map g x := smul_coe g x.1
  norm_smul g c := Completion.induction_on c (isClosed_eq (continuous_const_smul g).norm continuous_norm)
    fun x => by rw [smul_coe, PadicComplex.norm_extends, PadicComplex.norm_extends, norm_gal]

variable (ℓ) in
abbrev Plus : Type := PeriodRingTheory.DeRhamPeriodRingPlus₂ ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ])

variable (ℓ) in
abbrev theta : Plus ℓ →+* ℂ_[ℓ] := PeriodRingTheory.thetaP ℓ _ _

theorem theta_padic_eq_algebraMap (x : ℚ_[ℓ]) : theta ℓ (PeriodRingTheory.qp ℓ _ x) = algebraMap ℚ_[ℓ] ℂ_[ℓ] x := by
  obtain ⟨f, hf, hle⟩ : ∃ f : ℚ_[ℓ] →+* ℂ_[ℓ], f x = theta ℓ (PeriodRingTheory.qp ℓ _ x) ∧ ∀ y, ‖y‖ ≤ 1 → ‖f y‖ ≤ 1 :=
    ⟨PeriodRingTheory.qC ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) ℂ_[ℓ], rfl, fun _ => PeriodRingTheory.norm_padicToCompletion_le_one⟩
  have hc : Continuous f := AddMonoidHomClass.continuous_of_bound f 1 fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    obtain ⟨q, hq⟩ := Padic.rat_dense ℓ y (norm_pos_iff.2 hy)
    have h1 : ‖y‖ = ‖(q : ℚ_[ℓ])‖ := Padic.norm_eq_of_norm_sub_lt_left hq
    have h2 := hle (y / q) (by rw [norm_div, h1]; exact div_self_le_one _)
    rwa [map_div₀, map_ratCast, ← map_ratCast (algebraMap ℚ_[ℓ] ℂ_[ℓ]), norm_div, norm_algebraMap', ← h1,
      div_le_iff₀ (norm_pos_iff.2 hy)] at h2
  rw [← hf]
  exact congrFun ((Padic.denseRange_ratCast ℓ).equalizer hc (continuous_algebraMap ℚ_[ℓ] ℂ_[ℓ])
    (funext fun q => (map_ratCast f q).trans (map_ratCast _ q).symm)) x

theorem theta_galoisAction (g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (x : Plus ℓ) :
    theta ℓ (PeriodRingTheory.deRhamPlusAction ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) g x) = completedAction g (theta ℓ x) := PeriodRingTheory.theta_deRhamPlusAction g x

theorem sen (H : Subgroup Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (hH : IsOpen (H : Set Gal(PadicAlgCl ℓ/ℚ_[ℓ])))
    (ψ : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* ℚ_[ℓ]ˣ) (hψ : Continuous ψ) {c : ℂ_[ℓ]} (hc : c ≠ 0)
    (h : ∀ g ∈ H, algebraMap ℚ_[ℓ] ℂ_[ℓ] (ψ g).val * completedAction g c = c) :
    ∃ U : Subgroup Gal(PadicAlgCl ℓ/ℚ_[ℓ]), IsOpen (U : Set Gal(PadicAlgCl ℓ/ℚ_[ℓ])) ∧
      ∀ g ∈ U, g ∈ PeriodRingTheory.inertia ℤ_[ℓ] ℚ_[ℓ] → ψ g = 1 := by
  obtain ⟨x, rfl⟩ : ∃ x, theta ℓ x = c := PeriodRingTheory.thetaP_surjective c
  have key (y : Plus ℓ) : theta ℓ y = 0 ↔ PeriodRingTheory.thetaP ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) (PeriodRingTheory.CompletedAlgebraicClosure ℤ_[ℓ] ℚ_[ℓ]) y = 0 :=
    PeriodRingTheory.mem_fil_one.symm.trans PeriodRingTheory.mem_fil_one
  refine PeriodRingTheory.sen_one (p := ℓ) (O := ℤ_[ℓ]) H hH ψ hψ ((key x).not.1 hc) fun g hg => ?_
  have h1 := h g hg.1
  rw [← theta_padic_eq_algebraMap, ← theta_galoisAction, ← map_mul, ← sub_eq_zero, ← map_sub, key, map_sub, sub_eq_zero, map_mul,
    PeriodRingTheory.theta_deRhamPlusAction] at h1
  exact h1

end FontaineMazurTheory.Checks.NonnegWeightExamples
