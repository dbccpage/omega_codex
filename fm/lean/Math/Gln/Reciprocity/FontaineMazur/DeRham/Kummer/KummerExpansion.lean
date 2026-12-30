import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.DivisionByPeriod

open PeriodRingTheory

namespace FontaineMazurTheory.DeRham.Kummer

variable {ℓ : ℕ} [Fact ℓ.Prime] {n : Type} [Fintype n] [DecidableEq n] {ρ : GalK ℚ_[ℓ] →* Matrix n n ℤ_[ℓ]}
  {w : ℕ}

theorem span_pow_le {k A : Type} [Field k] [CharZero k] [CommRing A] [Algebra k A] (S : AddSubmonoid A) (T : A)
    {V : Submodule k A} (h : ∀ a ∈ S, (T + a) ^ w ∈ V) : Submodule.span k (S : Set A) ^ w ≤ V := by
  induction w generalizing V with
  | zero => rw [pow_zero]; exact Submodule.one_le.2 (by simpa using h 0 S.zero_mem)
  | succ w ih =>
    rw [pow_succ]
    refine Submodule.mul_le.2 fun y hy b hb => ?_
    refine (Submodule.span_le (p := V.comap (LinearMap.mulLeft k y))).2 (fun b hb => ?_) hb
    refine ih (V := V.comap (LinearMap.mulRight k b)) (fun a ha => ?_) hy
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).1 fun φ hφ => ?_
    let P : Polynomial k :=
      ∑ i ∈ Finset.range (w + 2), .monomial i ((w + 1).choose i • φ (b ^ i * (T + a) ^ (w + 1 - i)))
    have zero : P = 0 := P.eq_zero_of_infinite_isRoot <|
      Set.infinite_of_injective_forall_mem Nat.cast_injective fun m => by
        refine Eq.trans ?_ ((Submodule.mem_dualAnnihilator φ).1 hφ _ (h _ (add_mem (nsmul_mem hb m) ha)))
        rw [add_left_comm, add_pow, map_sum, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← nsmul_eq_mul', smul_pow, smul_mul_assoc, map_nsmul φ, map_nsmul φ, Polynomial.eval_monomial]
        simp only [nsmul_eq_mul, Nat.cast_pow]; ring
    simpa [P, Polynomial.coeff_monomial, Nat.cast_add_one_ne_zero, mul_comm b] using congrArg (·.coeff 1) zero

theorem HasWeightsIn.exists_coefficient_mem (h : HasWeightsIn ρ w) (cont : Continuous ρ) (pos : 0 < w) :
    ∃ H₀ : Subgroup (GalK ℚ_[ℓ]), IsOpen (H₀ : Set (GalK ℚ_[ℓ])) ∧
      ∀ H ≤ H₀, IsOpen (H : Set (GalK ℚ_[ℓ])) → ∀ F : Family H, F.ConstantsAreKummer →
      ∀ i j, (fun z : F.Sheet => (ρ z.σ⁻¹ i j : ℚ_[ℓ])) ∈ F.kummerSpan ^ w := by
  obtain ⟨M, N, t, ht, inv, act⟩ := h
  obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton.1 (ht.symm.trans (plus ℓ ℤ_[ℓ] ℚ_[ℓ]).fil_eq)).dvd
  let e := Fintype.equivFin n
  let ρ' := (Matrix.reindexAlgEquiv ℚ_[ℓ] ℚ_[ℓ] e).toMulEquiv.toMonoidHom.comp
    (PadicInt.Coe.ringHom.mapMatrix.toMonoidHom.comp ρ)
  have cont' : Continuous ρ' := continuous_matrix fun i j => continuous_subtype_val.comp (cont.matrix_elem _ _)
  obtain ⟨H₀, hH₀, h, s, A, A', hA⟩ := exists_periods (w := w) (M := M.submatrix e.symm e.symm)
    (N := u ^ w • N.submatrix e.symm e.symm) (plus ℓ ℤ_[ℓ] ℚ_[ℓ]) (plus_split _ _ _ _) plus_ext ρ'.toHomUnits
    (Units.continuous_iff.2 ⟨cont', cont'.comp continuous_inv⟩) (by
      rw [mul_smul_comm, Matrix.submatrix_mul_equiv, inv, hu]
      ext i j : 1
      simp [Matrix.one_apply, mul_pow, mul_comm]) fun g => by
      conv_rhs => rw [← act g, ← Matrix.submatrix_mul_equiv _ _ _ e.symm]
      exact congrArg₂ (· * ·) (Matrix.ext fun i j => qp_coe_eq_zp _) rfl
  refine ⟨H₀, hH₀, fun H le hH F hF i j => ?_⟩
  have : (fun z : F.Sheet => (ρ z.σ⁻¹ (e.symm (e i)) (e.symm (e j)) : ℚ_[ℓ])) ∈ F.kummerSpan ^ w :=
    F.coefficient_mem (ρ := ρ'.toHomUnits) hH hF pos
      ⟨hA.pos, hA.inv, hA.eigen, fun g hg => hA.act g ⟨le hg.1, hg.2⟩⟩ (e i) (e j)
  simpa only [Equiv.symm_apply_apply] using this

theorem Family.eventually_mem_span {H : Subgroup (GalK ℚ_[ℓ])} (F : Family H) {f : F.Sheet → ℤ_[ℓ]}
    (h : (fun z => (f z : ℚ_[ℓ])) ∈ F.kummerSpan ^ w) (T : F.Sheet → ℤ_[ℓ]) (c : ℕ) :
    ∀ᶠ a in Filter.atTop, (ℓ : ℤ_[ℓ]) ^ a • f ∈
      Submodule.span ℤ_[ℓ] ((fun κ => (T + (ℓ : ℤ_[ℓ]) ^ c • κ) ^ w) '' F.kummer) := by
  let q := (Algebra.ofId ℤ_[ℓ] ℚ_[ℓ]).compLeft F.Sheet
  let S := F.kummer.map (q.toLinearMap ∘ₗ ((ℓ : ℤ_[ℓ]) ^ c • LinearMap.id))
  have le : F.kummerSpan ≤ .span ℚ_[ℓ] S := Submodule.span_le.2 <| by
    rintro _ ⟨κ, hκ, rfl⟩
    exact (Submodule.smul_mem_iff _ (pow_ne_zero c (NeZero.ne (ℓ : ℚ_[ℓ])))).1 (Submodule.subset_span ⟨κ, hκ, rfl⟩)
  have mem : q f ∈ Submodule.span ℚ_[ℓ] (q.toLinearMap '' ((fun κ => (T + (ℓ : ℤ_[ℓ]) ^ c • κ) ^ w) '' F.kummer)) := by
    refine span_pow_le S (q T) ?_ (pow_le_pow_left' le w h)
    rintro _ ⟨κ, hκ, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨κ, hκ, rfl⟩, rfl⟩
  obtain ⟨d, hd⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ_[ℓ]) ℚ_[ℓ] _ _ mem
  rw [Submodule.span_image] at hd
  obtain ⟨g, hg, e⟩ := hd
  obtain rfl : g = d.1 • f := funext fun z => PadicInt.ext (congrFun e z)
  filter_upwards [Filter.eventually_ge_atTop d.1.valuation] with a ha
  obtain ⟨r, hr⟩ : d.1 ∣ (ℓ : ℤ_[ℓ]) ^ a := by
    rw [PadicInt.unitCoeff_spec (nonZeroDivisors.coe_ne_zero d), Units.mul_left_dvd]
    exact pow_dvd_pow _ ha
  rw [hr, mul_comm, mul_smul]
  exact Submodule.smul_mem _ r hg

theorem HasWeightsIn.exists_formula (h : HasWeightsIn ρ w) (cont : Continuous ρ) (pos : 0 < w) :
    ∃ H₀ : Subgroup (GalK ℚ_[ℓ]), IsOpen (H₀ : Set (GalK ℚ_[ℓ])) ∧
      ∀ H ≤ H₀, IsOpen (H : Set (GalK ℚ_[ℓ])) → ∀ F : Family H, F.ConstantsAreKummer →
      ∀ (T : F.Sheet → ℤ_[ℓ]) (c : ℕ), ∃ (a k : ℕ) (κ : Fin k → F.Sheet → ℤ_[ℓ])
        (C : Fin k → Matrix n n ℤ_[ℓ]), (∀ i, F.IsKummer (κ i)) ∧
        ∀ z : F.Sheet, (ℓ : ℤ_[ℓ]) ^ a • ρ z.σ⁻¹ = ∑ i, (T z + (ℓ : ℤ_[ℓ]) ^ c * κ i z) ^ w • C i := by
  obtain ⟨H₀, hH₀, mem⟩ := h.exists_coefficient_mem cont pos
  refine ⟨H₀, hH₀, fun H le hH F hF T c => ?_⟩
  obtain ⟨a, ha⟩ := (Filter.eventually_all.2 fun i : n × n =>
    F.eventually_mem_span (mem H le hH F hF i.1 i.2) T c).exists
  choose m r v e using fun i => Submodule.mem_span_set'.1 (ha i)
  choose κ hκ hv using fun i k => (v i k).2
  let σ := (Fintype.equivFin (Σ i, Fin (m i))).symm
  refine ⟨a, _, fun k => κ _ (σ k).2, fun k => Matrix.single (σ k).1.1 (σ k).1.2 (r _ (σ k).2), fun _ => hκ _ _,
    fun z => ?_⟩
  rw [σ.sum_comp fun k => (T z + (ℓ : ℤ_[ℓ]) ^ c * κ _ k.2 z) ^ w • Matrix.single k.1.1 k.1.2 (r _ k.2),
    Fintype.sum_sigma]
  ext i j : 1
  rw [Matrix.sum_apply, Fintype.sum_eq_single (i, j)]
  · simpa [← hv, Matrix.sum_apply, mul_comm] using (congrFun (e (i, j)) z).symm
  · intro k ne
    simp [Matrix.sum_apply, Matrix.single_apply_of_ne _ _ _ _ _ (mt Prod.ext_iff.2 ne)]

end FontaineMazurTheory.DeRham.Kummer
