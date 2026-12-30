import Gln.Reciprocity.FontaineMazur.Local.Periods.TateCurve.Main

noncomputable section

open NumberField Matrix Filter Topology FontaineMazurTheory.Character FontaineMazurTheory.Local.Periods

namespace FontaineMazurTheory.Local.Parameters.Arch

theorem card_points {F : Type} [Field F] [Fintype F] (three : Fintype.card F % 4 = 3) :
    Nat.card (WeierstrassCurve.toAffine (R := F) ⟨0, 0, 0, -1, 0⟩).Point = Fintype.card F + 1 := by
  classical
  have odd : ringChar F ≠ 2 := fun h => by have := FiniteField.even_card_of_char_two h; omega
  let W : WeierstrassCurve F := ⟨0, 0, 0, -1, 0⟩
  have Δ : W.Δ = 2 ^ 6 := by
    norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have iff (x y : F) : W.toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 - x := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero (Δ.trans_ne (pow_ne_zero _ (Ring.two_ne_zero odd))),
      WeierstrassCurve.Affine.equation_iff]
    simp [W, sub_eq_add_neg]
  have e : W.toAffine.Point ≃ Option (Σ x : F, {y // y ^ 2 = x ^ 3 - x}) := W.toAffine.nonsingularPointEquiv.trans <|
    .optionCongr ((Equiv.subtypeEquivRight fun z : F × F => iff z.1 z.2).trans (.subtypeProdEquivSigmaSubtype fun x y : F => y ^ 2 = x ^ 3 - x))
  have neg : quadraticChar F (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.2 (by simp [FiniteField.isSquare_neg_one_iff, three])
  have zero : ∑ x : F, quadraticChar F (x ^ 3 - x) = -∑ x : F, quadraticChar F (x ^ 3 - x) := by
    rw [← neg_one_mul, Finset.mul_sum, ← neg]
    exact Fintype.sum_equiv (.neg F) _ _ fun x => by rw [← map_mul, Equiv.neg_apply]; congr 1; ring
  have each (a : F) : (Fintype.card {y // y ^ 2 = a} : ℤ) = quadraticChar F a + 1 := by
    rw [← quadraticChar_card_sqrts odd a, Set.toFinset_card]; rfl
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]
  zify
  simp only [each, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_one]
  omega

section

variable {G k : Type} [Group G] [Field k] {H : Subgroup G} {Ψ : G → k}

theorem isTrace_of_mul (zero : ∀ g ∉ H, Ψ g = 0) (one : Ψ 1 = 1) (mul : ∀ a ∈ H, ∀ b ∈ H, Ψ (a * b) = Ψ a * Ψ b) : IsTrace H Ψ :=
  ⟨zero, 1, (scalar (Fin 1)).toMonoidHom.comp ⟨⟨fun h : H => Ψ h, one⟩, fun a b => mul a a.2 b b.2⟩, by simp⟩

theorem ind_eq_add (two : H.index = 2) (h : IsTrace H Ψ) {c : G} (out : c ∉ H) (g : G) : ind H Ψ g = Ψ g + Ψ (c⁻¹ * g * c) := by
  have : IsTransversal H ⊤ ![1, c] := ⟨le_top, fun _ => trivial, fun g _ => by
    by_cases m : g ∈ H <;> simp [ExistsUnique, Subgroup.mul_mem_iff_of_index_two two, m, out]⟩
  simp [this.ind_eq h.conj]

theorem exists_character [IsAlgClosed k] (two : H.index = 2) (ρ : G →* Matrix (Fin 2) (Fin 2) k) (zero : ∀ g ∉ H, (ρ g).trace = 0) :
    ∃ Ψ : G → k, IsTrace H Ψ ∧ Ψ 1 = 1 ∧ ∀ c ∉ H, (∀ g, Ψ g + Ψ (c⁻¹ * g * c) = (ρ g).trace) ∧
      ∀ g ∈ H, Ψ g * Ψ (c⁻¹ * g * c) = (ρ g).det := by
  classical
  have iff := @Subgroup.mul_mem_iff_of_index_two _ _ _ two
  have adj {c g} (out : c ∉ H) (m : g ∈ H) : ρ (c⁻¹ * g * c) = (ρ g).adjugate := by
    have a := zero c out
    have b := zero (g * c) (by simp [iff, m, out])
    have : ρ g * ρ c = ρ c * (ρ g).adjugate := by
      simp only [map_mul, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at a b
      ext i j
      fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, Matrix.mul_apply] <;> grind
    rw [mul_assoc, map_mul, map_mul, this, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  obtain ⟨c, out⟩ : ∃ c, c ∉ H := by
    by_contra! h
    simp [(Subgroup.eq_top_iff' H).2 h] at two
  have comm : ∀ A ∈ ρ '' H, ∀ B ∈ ρ '' H, Commute A B := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have : (ρ a * ρ b).adjugate = (ρ b * ρ a).adjugate := by
      rw [← map_mul, ← adj out (mul_mem ha hb), adjugate_mul_distrib, ← adj out ha, ← adj out hb, ← map_mul]
      congr 1; group
    simpa [adjugate_adjugate', commute_iff_eq] using congrArg adjugate this
  let R := Algebra.adjoin k (ρ '' H)
  have point (A : Type) [CommRing A] [Algebra k A] [Nontrivial A] [Module.Finite k A] : Nonempty (A →ₐ[k] k) := by
    obtain ⟨I, _⟩ := Ideal.exists_maximal A
    exact ⟨(IsAlgClosed.lift (S := A ⧸ I)).comp (Ideal.Quotient.mkₐ k I)⟩
  obtain ⟨χ⟩ : Nonempty (R →ₐ[k] k) :=
    let : CommRing R := { mul_comm a b := Subtype.ext <| Algebra.commute_of_mem_adjoin_of_forall_mem_commute b.2 fun B hB =>
      (Algebra.commute_of_mem_adjoin_of_forall_mem_commute a.2 (comm B hB)).symm }
    point R
  let Ψ g := if m : g ∈ H then χ ⟨ρ g, Algebra.subset_adjoin ⟨g, m, rfl⟩⟩ else 0
  have scalar {x : R} {a : k} (e : x.1 = a • 1) : χ x = a := by rw [show x = a • 1 from Subtype.ext e]; simp
  have one : Ψ 1 = 1 := (dif_pos H.one_mem).trans (scalar (by simp))
  refine ⟨Ψ, isTrace_of_mul (fun g m => dif_neg m) one fun a ha b hb => ?_, one, fun c out => ?_⟩
  · simp only [Ψ, dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb), ← map_mul χ]
    exact congrArg χ (Subtype.ext (map_mul ρ a b))
  have mem g : c⁻¹ * g * c ∈ H ↔ g ∈ H := by simp [iff, out]
  refine ⟨fun g => ?_, fun g m => ?_⟩
  · by_cases m : g ∈ H
    swap; · simp [Ψ, mem, m, zero]
    simp only [Ψ, dif_pos m, dif_pos ((mem g).2 m), ← map_add χ]
    refine scalar ((congrArg (ρ g + ·) (adj out m)).trans ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, trace_fin_two, add_comm]
  · simp only [Ψ, dif_pos m, dif_pos ((mem g).2 m), ← map_mul χ]
    exact scalar ((congrArg (ρ g * ·) (adj out m)).trans (mul_adjugate _))

end

variable (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]

def root : Ω := (IsAlgClosed.exists_pow_nat_eq (-1) two_pos).choose

omit [CharZero Ω] in
theorem root_sq : root Ω ^ 2 = -1 := (IsAlgClosed.exists_pow_nat_eq (-1) two_pos).choose_spec

def gaussian : Subgroup Gal(Ω/ℚ) := MulAction.stabilizer _ (root Ω)

variable {Ω} {g : Gal(Ω/ℚ)}

theorem mem_gaussian : g ∈ gaussian Ω ↔ g (root Ω) = root Ω := Iff.rfl

theorem notMem_gaussian : g ∉ gaussian Ω ↔ g (root Ω) = -root Ω := by
  have h := root_sq Ω
  have : g (root Ω) ^ 2 = -1 := by simp [← map_pow, h]
  rw [mem_gaussian]; grind

theorem mod_four {p : ℕ} (h : Primes.IsFrobenius p g) (odd : Odd p) (out : g ∉ gaussian Ω) : p % 4 = 3 := by
  obtain ⟨𝔓, max, mem, h⟩ := h
  by_contra ne
  obtain ⟨n, rfl⟩ : ∃ n, p = 2 * (2 * n) + 1 := ⟨p / 4, by grind⟩
  obtain ⟨i, e⟩ : ∃ i : 𝓞 Ω, i = root Ω := ⟨⟨root Ω, IsIntegral.of_pow two_pos (by rw [root_sq]; exact isIntegral_one.neg)⟩, rfl⟩
  have sq : i ^ 2 = -1 := RingOfIntegers.ext (by simpa [← e] using root_sq Ω)
  have neg : g⁻¹ • i = -i := RingOfIntegers.ext (show g⁻¹ (i : Ω) = -i from e ▸ notMem_gaussian.1 (by simpa using out))
  refine max.ne_top (𝔓.eq_top_iff_one.2 ?_)
  convert 𝔓.sub_mem mem (𝔓.mul_mem_left (2 * n * i) (h i)) using 1
  rw [neg, pow_succ, pow_mul, sq, pow_mul, neg_one_sq, one_pow]
  push_cast
  linear_combination (-4 * n : 𝓞 Ω) * sq

variable (Ω) [IsGalois ℚ Ω]

theorem isOpen_gaussian : IsOpen (gaussian Ω : Set Gal(Ω/ℚ)) := stabilizer_isOpen_of_isIntegral _

theorem exists_notMem_gaussian : ∃ c, c ∉ gaussian Ω := by
  by_contra! h
  obtain ⟨a, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (root Ω)).2 h
  have : a ^ 2 = -1 := (algebraMap ℚ Ω).injective (by rw [map_pow, e, root_sq]; simp)
  nlinarith

theorem index_gaussian : (gaussian Ω).index = 2 := by
  obtain ⟨c, out⟩ := exists_notMem_gaussian Ω
  refine Subgroup.index_eq_two_iff.2 ⟨c, fun g => ?_⟩
  rw [xor_iff_iff_not, notMem_gaussian, mem_gaussian, AlgEquiv.mul_apply, notMem_gaussian.1 out, map_neg, neg_eq_iff_eq_neg]

instance : (gaussian Ω).Normal := Subgroup.normal_of_index_eq_two (index_gaussian Ω)

variable {Ω} in
structure IsGaussian (bad : Finset ℕ) (Ψ : Gal(Ω/ℚ) → PadicAlgCl ℓ) : Prop extends IsArithmetic bad (gaussian Ω) 1 Ψ where
  one : Ψ 1 = 1
  norm : ∀ {p φ c}, IsGoodFrobenius bad p φ → φ ∈ gaussian Ω → c ∉ gaussian Ω → Ψ φ * Ψ (c⁻¹ * φ * c) = p
  curve : ∃ (W : WeierstrassCurve ℤ) (ρ : Gal(Ω/ℚ) →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]), W.Δ ≠ 0 ∧ IsCohomologyOf W ρ ∧
    ind (gaussian Ω) Ψ = fun g => algebraMap _ (PadicAlgCl ℓ) (ρ g).trace

variable (ℓ) in
theorem exists_isGaussian [Inputs.EllipticCurves] : ∃ (bad : Finset ℕ) (Ψ : Gal(Ω/ℚ) → PadicAlgCl ℓ), IsGaussian bad Ψ := by
  have Δ : WeierstrassCurve.Δ (R := ℤ) ⟨0, 0, 0, -1, 0⟩ ≠ 0 := by decide
  obtain ⟨ρ, curve⟩ := exists_isCohomologyOf ℓ Ω Δ
  obtain ⟨bad₀, ar, values⟩ := curve.exists_bad
  obtain ⟨bad, inertia, sub⟩ := ((eventually_inertiaOutside_le (isOpen_gaussian Ω)).and (eventually_ge_atTop (insert 2 bad₀))).exists
  obtain ⟨two, sub⟩ := Finset.insert_subset_iff.1 sub
  replace values {p φ} (h : IsGoodFrobenius bad p φ) := values ⟨h.1, fun m => h.2 (sub m), h.3⟩
  let ρ' := (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)).mapMatrix.toMonoidHom.comp ρ
  have tr g : (ρ' g).trace = algebraMap _ _ (ρ g).trace := (AddMonoidHom.map_trace (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) (ρ g)).symm
  have zero : ∀ g, g ∉ gaussian Ω → algebraMap _ (PadicAlgCl ℓ) (ρ g).trace = 0 := by
    refine (dense_goodFrobenius Ω bad).induction (fun φ ⟨p, h⟩ out => ?_)
      (isClosed_imp (Subgroup.isClosed_of_isOpen _ (isOpen_gaussian Ω)).isOpen_compl (isClosed_eq ar.continuous continuous_const))
    have := Fact.mk h.1
    have e : WeierstrassCurve.map ⟨0, 0, 0, -1, 0⟩ (Int.castRingHom (ZMod p)) = ⟨0, 0, 0, -1, 0⟩ := by ext <;> simp
    rw [(values h).1, e, card_points (by simpa using mod_four h.3 (h.1.odd_of_ne_two fun e => h.2 (e ▸ two)) out)]
    simp
  obtain ⟨Ψ, isTrace, one, h⟩ := exists_character (index_gaussian Ω) ρ' (by simpa only [tr] using zero)
  obtain ⟨c, out⟩ := exists_notMem_gaussian Ω
  refine ⟨bad, Ψ, ((ar.mono sub).restrict le_top (isOpen_gaussian Ω) inertia).of_isSummand ⟨isTrace, ?_⟩, one,
    fun {p φ c} hφ m out => ?_, _, ρ, Δ, curve, funext fun g => by rw [ind_eq_add (index_gaussian Ω) isTrace out, (h c out).1, tr]⟩
  · convert isTrace.comp (MulAut.conj c⁻¹).toMonoidHom using 1
    · ext g; simp [Subgroup.mul_mem_iff_of_index_two (index_gaussian Ω), out]
    · ext g
      rw [Pi.sub_apply, res, Set.indicator_apply_eq_self.2 (zero g), ← tr, ← (h c out).1]; simp
  · rw [(h c out).2 φ m]
    exact (RingHom.map_det _ _).symm.trans (by simp [(values hφ).2])

end FontaineMazurTheory.Local.Parameters.Arch
