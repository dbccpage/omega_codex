import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Constants

noncomputable section

open PeriodRingTheory Polynomial Filter FontaineMazurTheory.Local.Periods

namespace FontaineMazurTheory.Local.Parameters.AtEll

variable {ℓ : ℕ} [Fact ℓ.Prime] (l : PadicAlgCl ℓ →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) {z : PeriodRing ℓ}

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => PeriodRing ℓ

variable (ℓ) in
def entire : Submodule 𝕜 𝔹 := .span 𝕜 (Set.range (ofMax ℓ))

theorem mem_entire : z ∈ entire ℓ ↔ ∃ (s : Finset (Bmax ℓ)) (a : Bmax ℓ → 𝕜), ∑ b ∈ s, a b • ofMax ℓ b = z :=
  ⟨fun h => (Finsupp.mem_span_range_iff_exists_finsupp.1 h).elim fun f e => ⟨f.support, f, e⟩,
    fun ⟨_, _, e⟩ => e ▸ sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)⟩

variable (ℓ) in
theorem exists_retraction : ∃ r : Bst ℓ →ₗ[ℚ_[ℓ]] Bmax ℓ, ∀ b, r (incl ℓ (C b)) = b :=
  (((incl ℓ).comp (CAlgHom (R := ℚ_[ℓ]) (A := Bmax ℓ))).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot_of_injective ((incl_injective (ℓ := ℓ)).comp C_injective))).imp fun _ => LinearMap.congr_fun

def readMax : 𝔹 →ₗ[ℚ_[ℓ]] Bmax ℓ := (exists_retraction ℓ).choose ∘ₗ ⟨(coord l).toAddHom, coord_algebraMap_smul l⟩

theorem readMax_apply : readMax l z = (exists_retraction ℓ).choose (coord l z) := rfl

theorem readMax_pure (a : 𝕜) (b) : readMax l (a • ofMax ℓ b) = l a • b := by
  rw [readMax_apply, ofMax_apply, ofPoly_apply, coord_pure, map_smul, (exists_retraction ℓ).choose_spec]

theorem readMax_smul (a : 𝕜) : readMax l (a • z) = readMax (l ∘ₗ .mulLeft _ a) z := by rw [readMax_apply, coord_smul, readMax_apply]

attribute [irreducible] readMax

theorem readMax_map (h : z ∈ entire ℓ) (F : 𝔹 →ₗ[𝕜] 𝔹) (f : Bmax ℓ →ₗ[ℚ_[ℓ]] Bmax ℓ) (e : ∀ b, F (ofMax ℓ b) = ofMax ℓ (f b)) :
    F z ∈ entire ℓ ∧ readMax l (F z) = f (readMax l z) := by
  obtain ⟨s, a, rfl⟩ := mem_entire.1 h
  simp only [map_sum, map_smul, e, readMax_pure, and_true]
  exact sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem readMax_act (h : z ∈ entire ℓ) (g : GalK ℚ_[ℓ]) : act g z ∈ entire ℓ ∧ readMax l (act g z) = g • readMax l z :=
  readMax_map l h (act g).toLinearMap (DistribSMul.toLinearMap ℚ_[ℓ] (Bmax ℓ) g) (act_ofMax g)

theorem readMax_frob (h : z ∈ entire ℓ) : frob ℓ z ∈ entire ℓ ∧ readMax l (frob ℓ z) = fr (readMax l z) :=
  readMax_map l h (frob ℓ).toLinearMap (frobAlg ℓ).toLinearMap frob_ofMax

theorem readMax_mul (h : z ∈ entire ℓ) (b : Bmax ℓ) : ofMax ℓ b * z ∈ entire ℓ ∧ readMax l (ofMax ℓ b * z) = b * readMax l z :=
  readMax_map l h (.mulLeft 𝕜 (ofMax ℓ b)) (.mulLeft ℚ_[ℓ] b) fun c => (map_mul (ofMax ℓ) b c).symm

theorem eq_zero_of_readMax (h : z ∈ entire ℓ) (zero : ∀ l, readMax l z = 0) : z = 0 := eq_zero_of_coord fun l => by
  suffices coord l z = incl ℓ (C (readMax l z)) by rw [this, zero, map_zero, map_zero]
  obtain ⟨s, a, rfl⟩ := mem_entire.1 h
  simp only [map_sum, readMax_pure]
  exact Finset.sum_congr rfl fun b _ => by rw [ofMax_apply, ofPoly_apply, coord_pure, ← smul_C, map_smul]

theorem eventually_mem_entire (h : der ℓ z = 0) : ∀ᶠ N : ℕ in atTop, tt ℓ ^ N * z ∈ entire ℓ := by
  refine Submodule.span_induction (p := fun z _ => ∀ᶠ N : ℕ in atTop, tt ℓ ^ N * z ∈ entire ℓ) ?_ (by simp)
    (fun _ _ _ _ a b => (a.and b).mono fun _ k => by rw [mul_add]; exact add_mem k.1 k.2)
    (fun _ _ _ a => a.mono fun _ k => by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ k) (mem_span_coord z)
  rintro _ ⟨l, rfl⟩
  obtain ⟨m, p, e⟩ := exists_denominator (coord l z)
  have zero : derivative p = 0 := incl_injective (by rw [← derSt_incl, ← e, derSt_const_mul, ← coord_der, h, map_zero, mul_zero, map_zero])
  have eq : tt ℓ ^ m * ofSt (coord l z) = ofMax ℓ (p.coeff 0) := by
    rw [tt_pow, ofMax_apply, ofPoly_apply, ← map_mul, e, ofMax_apply, ← eq_C_of_derivative_eq_zero zero, ofPoly_apply]
  filter_upwards [eventually_ge_atTop m] with N le
  rw [← pow_sub_mul_pow _ le, mul_assoc, eq, tt_pow, ← map_mul]
  exact Submodule.subset_span ⟨_, rfl⟩

end FontaineMazurTheory.Local.Parameters.AtEll
