import Gln.Reciprocity.FontaineMazur.Local.Periods.TateCurve.Defs

noncomputable section

open PeriodRingTheory Filter Topology Polynomial

namespace FontaineMazurTheory.Local.Periods.Range

variable {ℓ : ℕ} [Fact ℓ.Prime]

local notation "♯" => sharp ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)
local notation "㏒" => lg ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)

def chi : GalK ℚ_[ℓ] →* ℚ_[ℓ] :=
  (algebraMap ℤ_[ℓ] ℚ_[ℓ]).toMonoidHom.comp ((Units.coeHom _).comp (cyclo ℓ))

variable (g h : GalK ℚ_[ℓ]) (f : (Bmax ℓ)[X])

theorem chi_apply : chi g = algebraMap ℤ_[ℓ] ℚ_[ℓ] (cyclo ℓ g) := rfl

theorem chi_ne_zero : chi g ≠ 0 := ((Group.isUnit g).map chi).ne_zero

theorem continuous_chi : Continuous (chi (ℓ := ℓ)) := by
  have h : Continuous fun g : GalK ℚ_[ℓ] => (cyclo ℓ g : ℤ_[ℓ]) :=
    Units.continuous_val.comp (cyclotomicCharacter.continuous ℓ ℚ_[ℓ] _)
  exact h.subtype_val

def cocycle : Bmax ℓ := ㏒ (kummerCocycle₄ (pFlat₂ ℓ ℤ_[ℓ] ℚ_[ℓ]) g)

def polynomialGaloisAction : (Bmax ℓ)[X] →ₐ[ℚ_[ℓ]] (Bmax ℓ)[X] where
  toRingHom := (plus ℓ ℤ_[ℓ] ℚ_[ℓ]).act g
  commutes' c := (eval₂_C _ _).trans (congrArg C ((plus ℓ ℤ_[ℓ] ℚ_[ℓ]).a_q g c))

theorem polynomialGaloisAction_eq_comp : polynomialGaloisAction g f = (f.map (MulSemiringAction.toRingHom _ (Bmax ℓ) g)).comp (X + C (cocycle g)) := by
  rw [comp, eval₂_map]; rfl

@[simp] theorem polynomialGaloisAction_C (b : Bmax ℓ) : polynomialGaloisAction g (C b) = C (g • b) := by simp [polynomialGaloisAction_eq_comp]

@[simp] theorem polynomialGaloisAction_X : polynomialGaloisAction g X = X + C (cocycle g) := by simp [polynomialGaloisAction_eq_comp]

theorem polynomialGaloisAction_mul : polynomialGaloisAction (g * h) f = polynomialGaloisAction g (polynomialGaloisAction h f) := (plus ℓ ℤ_[ℓ] ℚ_[ℓ]).act_mul g h f

theorem derivative_polynomialGaloisAction₂ : derivative (polynomialGaloisAction g f) = polynomialGaloisAction g (derivative f) := by simp [polynomialGaloisAction_eq_comp, derivative_comp]

theorem natDegree_polynomialGaloisAction_le : (polynomialGaloisAction g f).natDegree ≤ f.natDegree := by
  rw [polynomialGaloisAction_eq_comp, natDegree_comp, natDegree_X_add_C, mul_one]
  exact natDegree_map_le

variable {η ε : PreTilt (PadicAlgClosureIntegers₄ ℓ) ℓ}

theorem teichmullerLog_pow (one : ♯ η = 1) (n : ℕ) : ㏒ (η ^ n) = n * ㏒ η := by
  apply toDeRham_injective₂
  rw [map_mul, map_natCast]
  refine (isLog_teichmullerLog (η := η ^ n) (C := PadicComplexCompletion ℓ) (by simp [one])).unique ?_
  simpa only [map_pow] using (isLog_teichmullerLog one).pow (PadicComplexCompletion ℓ) n

variable (ℓ) in
theorem exists_norm_teichmullerLog_le_of_sharp_eq_one : ∃ c, ∀ η, ♯ η = 1 → ‖㏒ η‖ ≤ c := by
  obtain ⟨c, hc⟩ := exists_norm_pow_sub_le (A := Bmax ℓ) (p := ℓ) norm_p_tiltCompletion_pos norm_p_tiltCompletion_lt_one (r := ‖root ℓ 0 - ℓ‖)
    ((norm_sub_le_max' _ _).trans_lt (max_lt (norm_root_lt (ℓ := ℓ) 0) norm_p_tiltCompletion_lt_one))
  refine ⟨c, fun η one => le_of_tendsto' (tendsto_teichmullerLog (norm_sharp_sub_one one)).norm fun n => ?_⟩
  rw [norm_inv_p_pow_mul, div_le_iff₀ (pow_pos norm_p_tiltCompletion_pos n)]
  refine hc _ ?_ n
  have : WittVector.teichmuller ℓ η - 1 ∈ kerTheta ℓ (PadicAlgClosureIntegers₄ ℓ) := by
    rw [mem_kerTheta (C := PadicComplexCompletion ℓ), map_sub, ← sharp_def, one, map_one, sub_self]
  rw [kerTheta_eq_span_sub (sharp_pFlat₂ ℓ ℤ_[ℓ] ℚ_[ℓ]), Ideal.mem_span_singleton] at this
  obtain ⟨a, ha⟩ := this
  have := congrArg (ιb ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)) ha
  simp only [map_sub, map_mul, map_one, map_natCast] at this
  rw [this, norm_mul, root_zero]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_ιb_le a)

theorem teichmullerLog_eq_algebraMap_mul (one : ♯ ε = 1) {c : ℤ_[ℓ]}
    (h : ∀ n, ∃ θ, ♯ θ = 1 ∧ η = ε ^ (c.toZModPow n).val * θ ^ ℓ ^ n) : ㏒ η = algebraMap _ _ c * ㏒ ε := by
  obtain ⟨A, hA⟩ := exists_norm_teichmullerLog_le_of_sharp_eq_one ℓ
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (ℓ : Bmax ℓ)) norm_p_tiltCompletion_lt_one).mul_const A
  rw [zero_mul] at lim
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' lim fun n => ?_))
  obtain ⟨θ, hθ, e⟩ := h n
  obtain ⟨d, hd⟩ : (ℓ : ℤ_[ℓ]) ^ n ∣ c - (c.toZModPow n).val := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    simp
  have := congrArg (algebraMap ℤ_[ℓ] (Bmax ℓ)) hd
  simp only [map_sub, map_mul, map_pow, map_natCast] at this
  have e' : ㏒ η - algebraMap _ _ c * ㏒ ε = ℓ ^ n * (㏒ θ - algebraMap _ _ d * ㏒ ε) := by
    rw [e, teichmullerLog_mul (norm_sharp_sub_one (by simp [one])) (norm_sharp_sub_one (by simp [hθ])), teichmullerLog_pow one,
      teichmullerLog_pow hθ, Nat.cast_pow]
    linear_combination -㏒ ε * this
  rw [e', norm_mul, norm_pow]
  gcongr
  refine (norm_sub_le_max' _ _).trans (max_le (hA θ hθ) ?_)
  rw [norm_mul, algebraMap_int]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_ιb_le _)).trans (hA ε one)

theorem sharp_smul (x : PreTilt (PadicAlgClosureIntegers₄ ℓ) ℓ) : ♯ (g • x) = g • ♯ x := sharp_tiltGaloisAction ℓ ℤ_[ℓ] ℚ_[ℓ] g x

theorem exists_lift {x : ℕ → PadicAlgCl ℓ} (root : ∀ n, x (n + 1) ^ ℓ = x n) (int : IsIntegral ℤ_[ℓ] (x 0)) :
    ∃ y : ℕ → PreTilt (PadicAlgClosureIntegers₄ ℓ) ℓ, ∀ n, y n ^ ℓ ^ n = y 0 ∧ ♯ (y n) = toC ℤ_[ℓ] ℚ_[ℓ] (x n) := by
  obtain ⟨y, hy⟩ := exists_sharp_roots (p := ℓ) (R := PadicAlgClosureIntegers₄ ℓ) (fun n => toC ℤ_[ℓ] ℚ_[ℓ] (x n))
    (fun n => by rw [← map_pow, root]) (norm_toCompletion_le_one_iff.2 int)
  refine ⟨y, fun n => ⟨?_, (hy n).2⟩⟩
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_mul, (hy n).1, ih]

theorem exists_pow_eq {a : ℤ_[ℓ]} (ne : a ≠ 0) (lt : ‖a‖ < 1) {q : PreTilt (PadicAlgClosureIntegers₄ ℓ) ℓ}
    (hq : ♯ q = toC ℤ_[ℓ] ℚ_[ℓ] (algebraMap _ _ a)) :
    ∃ (m : ℕ) (η : _), m ≠ 0 ∧ ‖♯ (η - 1)‖ < 1 ∧ q ^ (ℓ - 1) = pFlat₂ ℓ ℤ_[ℓ] ℚ_[ℓ] ^ m * η := by
  let j : ℤ_[ℓ] →+* PadicComplexCompletion ℓ := (toC ℤ_[ℓ] ℚ_[ℓ]).comp (algebraMap _ _)
  have le b : ‖j b‖ ≤ 1 := norm_toCompletion_le_one_iff.2 isIntegral_algebraMap
  obtain ⟨u, m, rfl⟩ : ∃ (u : ℤ_[ℓ]ˣ) (m : ℕ), a = u * ℓ ^ m := ⟨_, _, PadicInt.unitCoeff_spec ne⟩
  replace hq : ♯ q = ℓ ^ m * j u := hq.trans (by simp [j, mul_comm])
  obtain ⟨η, rfl⟩ : pFlat₂ ℓ ℤ_[ℓ] ℚ_[ℓ] ^ m ∣ q := dvd_of_norm_sharp_le (C := PadicComplexCompletion ℓ) <| by
    rw [hq, map_pow, sharp_pFlat₂, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (le _)
  rw [map_mul, map_pow, sharp_pFlat₂] at hq
  replace hq := mul_left_cancel₀ (pow_ne_zero m (NeZero.ne (ℓ : PadicComplexCompletion ℓ))) hq
  refine ⟨m * (ℓ - 1), η ^ (ℓ - 1), mul_ne_zero (by rintro rfl; simp at lt)
    (Nat.sub_ne_zero_of_lt (Fact.out : ℓ.Prime).one_lt), ?_, by rw [mul_pow, pow_mul]⟩
  obtain ⟨b, hb⟩ : (ℓ : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) ^ (ℓ - 1) - 1 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker,
      map_sub, map_pow, ZMod.pow_card_sub_one_eq_one (u.isUnit.map _).ne_zero, map_one, sub_self]
  have near := norm_sharp_add_sub' (C := PadicComplexCompletion ℓ) (η ^ (ℓ - 1) - 1) 1
  rw [sub_add_cancel, map_one, map_pow, hq, add_comm, ← sub_sub, ← map_pow, ← map_one j, ← map_sub j, hb] at near
  rw [← sub_sub_cancel (j (ℓ * b)) (♯ _)]
  refine ((norm_sub_le_max' _ _).trans (max_le ?_ near)).trans_lt norm_ell_lt
  rw [map_mul, map_natCast, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (le _)

theorem exists_kummer_periods {c : GalK ℚ_[ℓ] → ℤ_[ℓ]} (hc : IsKummerCocycle c) :
    ∃ s y : Bmax ℓ, ∀ g, g • s = chi g • s ∧ cocycle g + g • y = y + (c g : ℚ_[ℓ]) • s := by
  obtain ⟨a, ζ, x, ne, lt, x0, h⟩ := hc
  obtain ⟨a, rfl⟩ : ∃ b : ℤ_[ℓ], (b : ℚ_[ℓ]) = a := ⟨⟨a, lt.le⟩, rfl⟩
  replace x0 : x 0 = algebraMap ℤ_[ℓ] _ a := x0
  have ζ0 : ζ 0 = 1 := by simpa using (h 0).1
  obtain ⟨ε, hε⟩ := exists_lift (fun n => (h n).2.1) (ζ0 ▸ isIntegral_one)
  obtain ⟨q, hq⟩ := exists_lift (fun n => (h n).2.2.1) (x0 ▸ isIntegral_algebraMap)
  have one : ♯ (ε 0) = 1 := by rw [(hε 0).2, ζ0, map_one]
  have q0 : ♯ (q 0) ≠ 0 := by
    rwa [(hq 0).2, x0, _root_.map_ne_zero, IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ], _root_.map_ne_zero]
  have := (exists_tiltValuation ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)).choose_spec.1.hom_inj.isDomain
  have split (g : GalK ℚ_[ℓ]) n : ∃ θ, ♯ θ = 1 ∧ kummerCocycle₄ (q 0) g = ε 0 ^ ((c g).toZModPow n).val * θ ^ ℓ ^ n := by
    have e : ♯ (g • q n) = ♯ (ε n ^ ((c g).toZModPow n).val * q n) := by
      simp only [sharp_smul, map_mul, map_pow, (hq n).2, (hε n).2, smul_toCompletion, (h n).2.2.2]
    obtain ⟨θ, hθ, e⟩ := exists_mul_of_sharp_eq (PadicComplexCompletion ℓ) e <| by
      rw [← e, sharp_smul, smul_ne_zero_iff_ne]
      exact ne_zero_pow (NeZero.ne (ℓ ^ n)) (by rwa [← map_pow, (hq n).1])
    refine ⟨θ, hθ, mul_right_cancel₀ (sharp_eq_zero.not.1 q0) ?_⟩
    rw [← smul_eq_kummerCocycle_mul, ← (hq n).1, smul_pow', e, ← (hε n).1]
    ring
  obtain ⟨m, η, m0, near, e⟩ := exists_pow_eq (a := a) (by simpa using ne) lt (x0 ▸ (hq 0).2)
  refine ⟨((m : ℚ_[ℓ])⁻¹ * (ℓ - 1 : ℕ)) • ㏒ (ε 0), (m : ℚ_[ℓ])⁻¹ • ㏒ η, fun g => ⟨?_, ?_⟩⟩
  · rw [smul_comm g, smul_teichmullerLog_eq_cyclotomic_smul g one, smul_comm (chi g), chi_apply, algebraMap_smul]
  have k1 : ♯ (kummerCocycle₄ (q 0) g) = 1 := by
    obtain ⟨θ, hθ, e⟩ := split g 0
    simp [e, hθ, one]
  have k2 : ♯ (kummerCocycle₄ (pFlat₂ ℓ ℤ_[ℓ] ℚ_[ℓ]) g) = 1 := sharp_kummerCocycle_pflat g
  have eq : kummerCocycle₄ (q 0) g ^ (ℓ - 1) * η = kummerCocycle₄ (pFlat₂ ℓ ℤ_[ℓ] ℚ_[ℓ]) g ^ m * g • η := by
    refine mul_left_cancel₀ (pow_ne_zero m (pflat_ne_zero (p := ℓ) (O := ℤ_[ℓ]) (K := ℚ_[ℓ]))) ?_
    have := congrArg (g • ·) e
    simp only [smul_mul', smul_pow'] at this
    rw [smul_eq_kummerCocycle_mul (q 0), smul_eq_kummerCocycle_mul (pFlat₂ ..), mul_pow, e] at this
    linear_combination this
  have near' : ‖♯ (g • η - 1)‖ < 1 := by rwa [← smul_one g, ← smul_sub, sharp_smul, norm_gal]
  have := congrArg (㏒ ·) eq
  rw [teichmullerLog_mul (norm_sharp_sub_one (by simp [k1])) near, teichmullerLog_mul (norm_sharp_sub_one (by simp [k2])) near',
    teichmullerLog_pow k1, teichmullerLog_pow k2, teichmullerLog_eq_algebraMap_mul one (split g), ← smul_teichmullerLog g near] at this
  have inv : algebraMap ℚ_[ℓ] (Bmax ℓ) (m : ℚ_[ℓ])⁻¹ * m = 1 := by
    rw [← map_natCast (algebraMap ℚ_[ℓ] (Bmax ℓ)), ← map_mul, inv_mul_cancel₀ (by simpa), map_one]
  rw [smul_comm g, cocycle]
  rw [show algebraMap ℤ_[ℓ] (Bmax ℓ) (c g) = algebraMap ℚ_[ℓ] _ (c g) from rfl] at this
  simp only [Algebra.smul_def (R := ℚ_[ℓ]), map_mul, map_natCast]
  linear_combination -algebraMap ℚ_[ℓ] (Bmax ℓ) (m : ℚ_[ℓ])⁻¹ * this - ㏒ (kummerCocycle₄ (pFlat₂ ℓ ℤ_[ℓ] ℚ_[ℓ]) g) * inv

end FontaineMazurTheory.Local.Periods.Range
