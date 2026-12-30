import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.Krasner
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.WeilKernel

noncomputable section

open NumberField IsDedekindDomain Module Real MeasureTheory Set

namespace FontaineMazurTheory.Local

namespace Groups

section

variable (F : Type) [Field F] [NumberField F]

def rootExponent (p : ℕ) : ℝ := (discr F).natAbs.factorization p / finrank ℚ F

theorem hasSum_rootExponent : HasSum (fun p => rootExponent F p * log p) (logRootDiscr F) := by
  simp only [rootExponent, div_mul_eq_mul_div]
  rw [logRootDiscr, ← Int.cast_abs, ← Nat.cast_natAbs, log_nat_eq_sum_factorization]
  exact (hasSum_sum_of_ne_finset_zero fun p h => by simp [Finsupp.notMem_support_iff.1 h]).div_const _

end

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {M N : Level Ω} {p : ℕ}

theorem exists_algebra (le : M ≤ N) : ∃ _ : Algebra N.Fixed M.Fixed, IsScalarTower N.Fixed M.Fixed Ω :=
  letI : Algebra N.Fixed M.Fixed := (M.equiv.symm.toRingHom.comp
    ((IntermediateField.inclusion (IntermediateField.fixedField_le (show M.toSubgroup ≤ N.toSubgroup from le))).toRingHom.comp
      N.equiv.toRingHom)).toAlgebra
  ⟨this, .of_algebraMap_eq fun _ => rfl⟩

theorem algebraMap_res (g : Gal(Ω/ℚ)) (x : M.Fixed) : algebraMap _ Ω (M.res g x) = g (algebraMap _ Ω x) :=
  AlgEquiv.restrictNormal_commutes ..

theorem mem_iff_fixes [Algebra N.Fixed M.Fixed] [IsScalarTower N.Fixed M.Fixed Ω] {g : Gal(Ω/ℚ)} :
    g ∈ N ↔ ∀ x : N.Fixed, M.res g (algebraMap _ _ x) = algebraMap _ _ x := by
  rw [← N.res_eq_one, restrict_eq_one_iff]
  refine forall_congr' fun x => ?_
  rw [← (algebraMap M.Fixed Ω).injective.eq_iff, algebraMap_res, ← IsScalarTower.algebraMap_apply]

theorem rootExponent_eq (le : M ≤ N)
    (h : p.Prime → ∀ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal → (p : 𝓞 Ω) ∈ 𝔓 → ∀ σ ∈ 𝔓.inertia Gal(Ω/ℚ), σ ∈ N → σ ∈ M) :
    rootExponent M.Fixed p = rootExponent N.Fixed p := by
  by_cases hp : p.Prime
  swap; · simp [rootExponent, Nat.factorization_eq_zero_of_not_prime _ hp]
  obtain ⟨_, _⟩ := exists_algebra le
  have : IsGalois N.Fixed M.Fixed := .tower_top_of_isGalois ℚ _ _
  have coprime : ¬p ∣ Ideal.absNorm (differentIdeal (𝓞 N.Fixed) (𝓞 M.Fixed)) := fun dvd => by
    obtain ⟨P, max, under, dvd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp _ dvd
    obtain ⟨𝔓, hP, ⟨rfl⟩⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 Ω) P
    let w : HeightOneSpectrum (𝓞 M.Fixed) :=
      ⟨_, max.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField max (RingOfIntegers.not_isField _)⟩
    have pos : 1 ≤ w.differentExponent N.Fixed := by rwa [w.le_differentExponent_iff, pow_one]
    refine Nat.one_le_iff_ne_zero.1 pos ?_
    rw [w.differentExponent_eq_zero_iff, ← w.card_inertia, Subgroup.card_eq_one, Subgroup.eq_bot_iff_forall]
    intro σ inert
    obtain ⟨τ, hτ, (e : M.res τ = σ.restrictScalars ℚ)⟩ :=
      (SetLike.ext_iff.1 (Traces.Galois.map_inertia M.Fixed 𝔓) (σ.restrictScalars ℚ)).2 fun x => inert x
    exact AlgEquiv.restrictScalars_injective ℚ (e.symm.trans (M.res_eq_one.2
      (h hp 𝔓 hP (by simpa using under.ge (Ideal.mem_span_singleton_self _)) τ hτ
        ((mem_iff_fixes (M := M)).2 fun x => e ▸ σ.commutes x))))
  have pos : (0 : ℝ) < finrank N.Fixed M.Fixed := mod_cast finrank_pos
  rw [rootExponent, natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow N.Fixed (𝓞 N.Fixed) M.Fixed (𝓞 M.Fixed),
    Nat.factorization_mul (by intro e; exact coprime (e ▸ dvd_zero p)) (by simp [discr_ne_zero]),
    ← finrank_mul_finrank ℚ N.Fixed M.Fixed, rootExponent]
  simp [Nat.factorization_eq_zero_of_not_dvd coprime]
  field

end Groups

open Groups

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ}
  {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] (T : Tower K Ω G) {q : ℕ}

theorem Tower.total_between_le {M N : Level Ω} (le : M ≤ N) :
    T.total {φ | φ.u = 0 ∧ T.gal φ.sheet ∈ N ∧ T.gal φ.sheet ∉ M} ≤ .ofReal (logRootDiscr M.Fixed - logRootDiscr N.Fixed) := by
  obtain ⟨_, _⟩ := exists_algebra le
  have := IsGaloisGroup.of_isScalarTower Gal(M.Fixed/ℚ) ℚ M.Fixed N.Fixed
  refine le_trans (measure_mono ?_)
    (T.total_inertia_le M (fixingSubgroup Gal(M.Fixed/ℚ) (range (algebraMap N.Fixed M.Fixed))) N.Fixed)
  refine fun φ m => ⟨m.1, ?_, by simpa using m.2.2⟩
  rintro ⟨_, x, rfl⟩
  exact mem_iff_fixes.1 m.2.1 x

theorem Tower.setLIntegral_le_rootExponent [IsAlgClosed Ω] (hq : q.Prime) (N : Level Ω)
    (h : ∀ᵐ v, T.prime v = q → ∃ 𝔔 : Ideal (𝓞 Ω), 𝔔.IsMaximal ∧ (q : 𝓞 Ω) ∈ 𝔔 ∧
      ∀ φ ∈ localSet (T.kernel v), ∀ j : ℕ, φ.u = j * log q → IsFrobeniusPow 𝔔 q j (T.gal φ.sheet)) :
    ∫⁻ v in {v | T.prime v = q}, T.kernel v {φ | φ.u = 0 ∧ T.gal φ.sheet ∉ N} ≤ .ofReal (rootExponent N.Fixed q * log q) := by
  obtain ⟨M, unramified, absorbs⟩ := exists_level_absorbing hq N
  refine le_trans ?_ ((T.total_between_le (inf_le_left : M ⊓ N ≤ M)).trans (ENNReal.ofReal_le_ofReal ?_))
  · refine le_trans ?_ (Measure.bind_apply (measurableSet_rectangle (measurableSet_singleton 0)
      ((M.isClosed.sdiff (M ⊓ N).isOpen).preimage T.continuous_gal).measurableSet) T.measurable_kernel.aemeasurable).ge
    refine le_trans (setLIntegral_mono_ae' (measurableSet_eq_fun T.measurable_prime measurable_const) ?_)
      (setLIntegral_le_lintegral _ _)
    filter_upwards [h] with v hv above
    obtain ⟨𝔔, max, mem, degree⟩ := hv above
    exact measure_mono_ae ((ae_mem_localSet _).mono fun φ hφ m =>
      ⟨m.1, unramified 𝔔 max mem (isFrobeniusPow_zero.1 (degree φ hφ 0 (by simpa using m.1))), fun k => m.2 k.2⟩)
  · refine hasSum_le (fun p => ?_) ((hasSum_rootExponent _).sub (hasSum_rootExponent _)) (hasSum_ite_eq q _)
    split_ifs with e
    · rw [e, rootExponent_eq (inf_le_right : M ⊓ N ≤ N) fun _ 𝔔 max mem σ inert k => ⟨unramified 𝔔 max mem inert, k⟩]
      exact sub_le_self _ (by unfold rootExponent; positivity)
    · rw [rootExponent_eq (inf_le_left : M ⊓ N ≤ M) fun hp 𝔓 max mem σ inert k => ⟨k, absorbs p hp e 𝔓 max mem σ inert k⟩,
        sub_self]

end FontaineMazurTheory.Local
