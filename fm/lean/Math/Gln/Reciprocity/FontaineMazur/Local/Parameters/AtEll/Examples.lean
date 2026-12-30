import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Trace

noncomputable section

open PeriodRingTheory Filter Topology Matrix FontaineMazurTheory.Local.Periods
open FontaineMazurTheory.Local.Periods.Range (chi chi_ne_zero cocycle)
open FontaineMazurTheory.DeRham.Kummer (deRham action admissible admissibleAlong mem_admissibleAlong mem_deRham)

namespace FontaineMazurTheory.Local.Parameters.AtEll

variable {ℓ j : ℕ} [Fact ℓ.Prime] {Ω n : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [Fintype n] [DecidableEq n] {g : GalK ℚ_[ℓ]}
  (e : Ω →+* PadicAlgCl ℓ)

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => PeriodRing ℓ
local notation "𝒜" => admissibleAlong (action ℓ) ⊤ (MonoidHom.id (GalK ℚ_[ℓ]))

theorem Frame.theta_of_scalar {ρ : GalK ℚ_[ℓ] → Matrix n n 𝕜} (F : Frame ρ) (w : IsWeil j g) (m : ℕ)
    (h : ∀ᶠ g in 𝓝 1, cyc g ^ m • ρ g = 1) : F.theta j g = up ((((ℓ : 𝕜) ^ j * cyc g) ^ m) • 1) := by
  have eq j (g : GalK ℚ_[ℓ]) : (tt ℓ ^ m • (1 : Matrix n n 𝔹)).map (weil j g) = tt ℓ ^ m • up ((((ℓ : 𝕜) ^ j * cyc g) ^ m) • 1) := by
    rw [map_smul_alg, map_pow, weil_tt, smul_pow, ← up_one, map_up, map_smul, smul_assoc, smul_comm]
  have := F.theta_mul w (Z := tt ℓ ^ m • (1 : Matrix n n 𝔹)) (h.mono fun g k => by
    rw [Fixes, ← weil_zero, eq, Matrix.mul_smul, ← up_mul, pow_zero, one_mul, Matrix.mul_smul, mul_one, k, up_one])
  rwa [eq, Matrix.mul_smul, mul_one, (isUnit_tt.pow m).smul_left_cancel] at this

theorem mem_deRham_of_local (R : Gal(Ω/ℚ) →* Matrix n n ℚ_[ℓ]) (h : ∀ a b, (fun g => R (Periods.restrict e g) a b) ∈ 𝒜) (a b) :
    (R · a b) ∈ deRham (ℓ := ℓ) Ω ⊤ := mem_deRham.2 fun e' => by
  obtain ⟨γ, hγ⟩ : ∃ γ : Gal(Ω/ℚ), ∀ x, e (γ x) = e' x :=
    let := e.toAlgebra
    ⟨e'.toRatAlgHom.restrictNormal' Ω, e'.toRatAlgHom.restrictNormal_commutes Ω⟩
  have conj g : Periods.restrict e' g = γ⁻¹ * (Periods.restrict e g * γ) :=
    eq_inv_mul_iff_mul_eq.2 (AlgEquiv.ext fun x => e.injective (by simp [hγ]))
  suffices (fun g => R (Periods.restrict e' g) a b) ∈ 𝒜 by rw [mem_admissibleAlong] at this ⊢; exact this
  convert sum_mem (t := .univ) fun x _ => (𝒜).smul_mem (sum_mem (t := .univ) fun y _ => (𝒜).smul_mem (h x y) (R γ y b)) (R γ⁻¹ a x) with g
  simp [conj, mul_apply, mul_comm]

theorem kummer_mem {c : GalK ℚ_[ℓ] → ℤ_[ℓ]} (hc : IsKummerCocycle c) : (fun g => (c g : ℚ_[ℓ])) ∈ 𝒜 := by
  obtain ⟨s, y, h⟩ := Range.exists_kummer_periods hc
  have ne : s ≠ 0 := fun zero => one_ne_zero <| (Polynomial.derivative_X_add_C y).symm.trans <|
    derivative_eq_zero (ℓ := ℓ) (H := ⊤) isOpen_univ fun g _ => by
      rw [map_add, Range.polynomialGaloisAction_X, Range.polynomialGaloisAction_C, add_assoc, ← map_add, (h g).2, zero, smul_zero, add_zero]
  obtain ⟨z, t, ne, moves⟩ : ∃ z t : DeRhamPeriods ℓ, t ≠ 0 ∧ ∀ g, action ℓ g z = z + algebraMap ℚ_[ℓ] _ (c g) * t := by
    obtain ⟨u, hu⟩ : ∃ u, ∀ g : GalK ℚ_[ℓ], jB ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ) (cocycle g) = deRhamPlusAction ℓ (PadicAlgClosureIntegers₄ ℓ) g u - u := ⟨_, (plus ℓ ℤ_[ℓ] ℚ_[ℓ]).j_τ⟩
    refine ⟨toB ℓ (PadicAlgClosureIntegers₄ ℓ) (u + jB ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ) y), toB ℓ (PadicAlgClosureIntegers₄ ℓ) (jB ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ) s),
      (map_ne_zero_iff _ (Range.toB_injective (ℓ := ℓ))).2 ((map_ne_zero_iff _ toDeRham_injective₂).2 ne), fun g => (act_toB g _).trans ?_⟩
    have ja : jB ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ) (g • y) = deRhamPlusAction ℓ (PadicAlgClosureIntegers₄ ℓ) g (jB ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ) y) := (plus ℓ ℤ_[ℓ] ℚ_[ℓ]).j_a g y
    have := congrArg (jB ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)) (h g).2
    rw [map_add, map_add, Algebra.smul_def (c g : ℚ_[ℓ]), map_mul, jB_algebraMap_eq_qp, hu, ja] at this
    rw [← Range.toDeRhamPeriods_padic_eq_algebraMap, ← map_mul, ← map_add]
    exact congrArg _ (by rw [map_add]; linear_combination this)
  suffices (fun g => (c g⁻¹ : ℚ_[ℓ])) ∈ 𝒜 by simpa only [inv_inv] using DeRham.Kummer.inv_mem_admissibleAlong this
  refine mem_admissibleAlong.2 (DeRham.Kummer.mem_admissible.2 ⟨2, ![z, 1], ![t⁻¹, -(t⁻¹ * z)], fun _ => trivial, fun g => ?_⟩)
  simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, moves, map_one, MonoidHom.id_apply]
  field_simp; ring

variable [IsAlgClosed Ω]

theorem localTrace_of_scalar {ρ : Gal(Ω/ℚ) →* Matrix n n 𝕜} (a : IsAdmissible ρ) (w : IsWeil j g) (m : ℕ)
    (h : ∀ᶠ g in 𝓝 1, cyc g ^ m • ρ (Periods.restrict e g) = 1) :
    localTrace e j g (fun γ => (ρ γ).trace) = ((ℓ : 𝕜) ^ j * cyc g) ^ m * (ρ (Periods.restrict e g)).trace := by
  obtain ⟨F⟩ := a.nonempty_frame e
  rw [a.localTrace_eq F w, Frame.trace, F.theta_of_scalar w m h, ← up_mul]
  simp [trace, up_apply, Finset.mul_sum]

theorem localTrace_fixedCount {H : Subgroup Gal(Ω/ℚ)} (isOpen : IsOpen (H : Set Gal(Ω/ℚ))) :
    (fun γ => (fixedCount H γ : 𝕜)) ∈ characters ℓ Ω ∧
      ∀ j g, IsWeil j g → localTrace e j g (fun γ => fixedCount H γ) = fixedCount H (Periods.restrict e g) := by
  classical
  have := H.quotient_finite_of_isOpen isOpen
  let := Fintype.ofFinite (Gal(Ω/ℚ) ⧸ H)
  obtain ⟨N, fixes⟩ := exists_level isOpen
  simp only [← trace_perm ℓ H]
  refine ⟨(isAdmissible_perm ℓ isOpen).mem, fun j g w => (localTrace_of_scalar e (isAdmissible_perm ℓ isOpen) w 0 ?_).trans (by rw [pow_zero, one_mul])⟩
  filter_upwards [((continuous_restrict e).tendsto' 1 1 (map_one _)).eventually_mem N.mem_nhds_one] with g m
  ext; simp [fixes _ m, one_apply, eq_comm]

theorem localTrace_triangular {ρ : Gal(Ω/ℚ) →* Matrix (Fin 2) (Fin 2) 𝕜} (a : IsAdmissible ρ) {c : GalK ℚ_[ℓ] → 𝕜}
    (form : ∀ g, ρ (Periods.restrict e g) = !![1, c g; 0, (cyc g)⁻¹]) (w : IsWeil j g) :
    localTrace e j g (fun γ => (ρ γ).trace) = 1 + ℓ ^ j ∧ localTrace e j g (fun γ => (ρ γ).det) = ℓ ^ j := by
  obtain ⟨δ, hδ⟩ : ∃ δ : Gal(Ω/ℚ) →* Matrix (Fin 1) (Fin 1) 𝕜, ∀ γ x y, δ γ x y = (ρ γ).det :=
    ⟨(scalar (Fin 1)).toMonoidHom.comp (detMonoidHom.comp ρ), fun _ _ _ => if_pos (Subsingleton.elim ..)⟩
  have b : IsAdmissible δ := fun _ _ => by
    simp only [hδ, det_fin_two]; exact sub_mem (mul_mem (a 0 0) (a 1 1)) (mul_mem (a 0 1) (a 1 0))
  have one : ∀ᶠ g in 𝓝 1, cyc g ^ 1 • δ (Periods.restrict e g) = 1 := .of_forall fun g => Matrix.ext fun x y => by
    obtain rfl := Subsingleton.elim x y
    simp [hδ, form, cyc_ne_zero]
  refine ⟨?_, by simpa [trace, hδ, form, cyc_ne_zero] using localTrace_of_scalar e b w 1 one⟩
  obtain ⟨F⟩ := a.nonempty_frame e
  obtain ⟨D⟩ := b.nonempty_frame e
  have sub := F.theta_mul w (Z := up !![1; 0]) (.of_forall fun g => by rw [Fixes, map_up, ← up_mul]; exact congrArg _ (by simp [form]))
  have quot := F.natural D w (p := !![0, 1]) fun g => Matrix.ext fun x y => by fin_cases y <;> simp [mul_apply, hδ, form]
  rw [D.theta_of_scalar w 1 one] at quot
  rw [a.localTrace_eq F w, Frame.trace]
  generalize F.theta j g = Θ at sub quot
  have h₀ : Θ 0 0 = 1 := by simpa [mul_apply, up_apply] using congrFun₂ sub 0 0
  have h₁ : Θ 1 0 = 0 := by simpa [mul_apply, up_apply] using congrFun₂ sub 1 0
  have h₂ : Θ 1 1 = ((ℓ : 𝕜) ^ j * cyc g) • 1 := by simpa [mul_apply, up_apply] using congrFun₂ quot.symm 0 1
  simp [trace_fin_two, mul_apply, up_apply, form, h₀, h₁, h₂, cyc_ne_zero]

theorem localTrace_kummer {ρ : Gal(Ω/ℚ) →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} (cont : Continuous ρ) {c : GalK ℚ_[ℓ] → ℤ_[ℓ]} (hc : IsKummerCocycle c)
    (form : ∀ g, (cyclo ℓ g : ℤ_[ℓ]) • ρ (Periods.restrict e g) = !![(cyclo ℓ g : ℤ_[ℓ]), c g; 0, 1]) :
    (fun γ => algebraMap _ 𝕜 (ρ γ).trace) ∈ characters ℓ Ω ∧ ∀ j g, IsWeil j g →
      localTrace e j g (fun γ => algebraMap _ _ (ρ γ).trace) = 1 + ℓ ^ j ∧ localTrace e j g (fun γ => algebraMap _ _ (ρ γ).det) = ℓ ^ j := by
  let R := (algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix.toMonoidHom.comp ρ
  have hR g : R (Periods.restrict e g) = !![1, (chi g)⁻¹ * c g; 0, (chi g)⁻¹] := Matrix.ext fun x y => mul_left_cancel₀ (chi_ne_zero g) <| by
    refine ((map_mul (algebraMap ℤ_[ℓ] ℚ_[ℓ]) ..).symm.trans (congrArg _ (congrFun₂ (form g) x y))).trans ?_
    fin_cases x <;> fin_cases y <;> simp [chi_ne_zero]; rfl
  have inv : (fun g => (chi g)⁻¹) ∈ 𝒜 := by
    simp only [← tate_restrict e]
    exact mem_admissibleAlong.2 (mem_admissibleAlong.1 (mem_deRham.1 (tate_mem_deRham (ℓ := ℓ) (Ω := Ω)) e) :)
  let S := (algebraMap ℚ_[ℓ] 𝕜).mapMatrix.toMonoidHom.comp R
  have a : IsAdmissible S := fun x y => mem_functions (u := (R · x y)) (continuous_subtype_val.comp (cont.matrix_elem x y)) <|
    mem_deRham_of_local e R (fun x y => by
      simp only [hR]
      fin_cases x <;> fin_cases y
      exacts [one_mem 𝒜, mul_mem inv (kummer_mem hc), zero_mem 𝒜, inv]) x y
  simp only [AddMonoidHom.map_trace (algebraMap ℤ_[ℓ] 𝕜), RingHom.map_det]
  refine ⟨a.mem, fun j g => localTrace_triangular e a (c := fun g => algebraMap _ 𝕜 ((chi g)⁻¹ * c g)) fun g => Matrix.ext fun x y => ?_⟩
  change algebraMap _ 𝕜 (R _ x y) = _
  rw [hR]; fin_cases x <;> fin_cases y <;> simp [cyc_apply]

end FontaineMazurTheory.Local.Parameters.AtEll
