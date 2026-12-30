import Gln.Reciprocity.FontaineMazur.Local.Periods.HodgeTateRange.Statement
import Gln.Reciprocity.FontaineMazur.Comparison.HodgeTate.LinearAlgebra
import Gln.Reciprocity.FontaineMazur.Comparison.NonnegativeWeights.Examples

open TensorProduct Matrix WithZero IsDedekindDomain FontaineMazurTheory.Checks.DeRhamExamples
open FontaineMazurTheory.Checks.NonnegWeightExamples (Plus localChi localRep_twist powers localRep_powers)

noncomputable section

namespace FontaineMazurTheory.Checks.HodgeTateExamples

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

variable (ℓ) in
def size : Valuation (DeRhamPeriods ℓ) ℤᵐ⁰ :=
  (IsDiscreteValuationRing.maximalIdeal (Plus ℓ)).valuation (DeRhamPeriods ℓ)

theorem size_toB (x : Plus ℓ) :
    size ℓ (PeriodRingTheory.toB ℓ _ x) = (IsDiscreteValuationRing.maximalIdeal (Plus ℓ)).intValuation x :=
  HeightOneSpectrum.valuation_of_algebraMap _ x

theorem size_toB_le (x : Plus ℓ) : size ℓ (PeriodRingTheory.toB ℓ _ x) ≤ 1 :=
  (size_toB x).trans_le (HeightOneSpectrum.intValuation_le_one _ x)

theorem size_uniformiser {t : Plus ℓ} (ht : Irreducible t) (k : ℤ) : size ℓ (PeriodRingTheory.toB ℓ _ t ^ k) = exp (-k) := by
  rw [map_zpow₀, size_toB, HeightOneSpectrum.intValuation_singleton _ ht.ne_zero ht.maximalIdeal_eq, ← WithZero.exp_zsmul]
  simp

variable (ℓ) in
def step (i : ℤ) : Submodule ℚ_[ℓ] (DeRhamPeriods ℓ) :=
  orderAtLeast (B := DeRhamPeriods ℓ) (size ℓ) (fun c => size_toB_le (PeriodRingTheory.qp ℓ _ c)) i

theorem mem_step {i : ℤ} {x : DeRhamPeriods ℓ} : x ∈ step ℓ i ↔ size ℓ x ≤ exp (-i) := Iff.rfl

theorem step_anti {i k : ℤ} (h : i ≤ k) : step ℓ k ≤ step ℓ i :=
  fun _ hx => mem_step.2 ((mem_step.1 hx).trans (exp_le_exp.2 (neg_le_neg h)))

theorem fil_eq (m : ℕ) : PeriodRingTheory.fil ℓ _ m = IsLocalRing.maximalIdeal (Plus ℓ) ^ m := by
  obtain ⟨ε, t, -, -, -, -, hfil⟩ := PeriodRingTheory.exists_eps (p := ℓ) (R := PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) (PeriodRingTheory.CompletedAlgebraicClosure ℤ_[ℓ] ℚ_[ℓ])
  rw [PeriodRingTheory.fil_eq_pow (PeriodRingTheory.CompletedAlgebraicClosure ℤ_[ℓ] ℚ_[ℓ]), hfil, (PeriodRingTheory.irreducible_of_fil hfil).maximalIdeal_eq]

theorem mem_step_natCast {m : ℕ} {x : DeRhamPeriods ℓ} :
    x ∈ step ℓ m ↔ ∃ a : Plus ℓ, a ∈ PeriodRingTheory.fil ℓ _ m ∧ PeriodRingTheory.toB ℓ _ a = x := by
  have key (a : Plus ℓ) : PeriodRingTheory.toB ℓ _ a ∈ step ℓ m ↔ a ∈ PeriodRingTheory.fil ℓ _ m := by
    rw [mem_step, size_toB, HeightOneSpectrum.intValuation_le_pow_iff_mem, fil_eq]; rfl
  refine ⟨fun h => ?_, fun ⟨a, ha, h⟩ => h ▸ (key a).2 ha⟩
  obtain ⟨a, rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := Plus ℓ) (x := x)
    (mem_step.1 (step_anti (Int.natCast_nonneg m) h))
  exact ⟨a, (key a).1 h, rfl⟩

section Vectors

variable {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V] {d : DeRhamPeriods ℓ ⊗[ℚ_[ℓ]] V}

theorem mem_part_step (m : ℕ) : d ∈ part V (step ℓ m) ↔ ∃ (n : ℕ) (a : Fin n → Plus ℓ) (v : Fin n → V),
    (∀ i, a i ∈ PeriodRingTheory.fil ℓ _ m) ∧ d = ∑ i, PeriodRingTheory.toB ℓ _ (a i) ⊗ₜ v i := by
  rw [mem_part_iff_sum]
  refine ⟨fun ⟨n, b, v, hb, h⟩ => ?_, fun ⟨n, a, v, ha, h⟩ => ⟨n, _, v, fun i => mem_step_natCast.2 ⟨_, ha i, rfl⟩, h⟩⟩
  choose a ha hab using fun i => mem_step_natCast.1 (hb i)
  exact ⟨n, a, v, ha, by simpa only [hab] using h⟩

theorem exists_step (hd : d ≠ 0) : ∃ m : ℤ, ∀ i, d ∈ part V (step ℓ i) ↔ i ≤ m :=
  exists_order (B := DeRhamPeriods ℓ) _ _ hd

theorem zpow_smul_mem {t : Plus ℓ} (ht : Irreducible t) (k i : ℤ) :
    PeriodRingTheory.toB ℓ _ t ^ k • d ∈ part V (step ℓ i) ↔ d ∈ part V (step ℓ (i - k)) :=
  smul_mem_part_iff (B := DeRhamPeriods ℓ) _ _ (size_uniformiser ht k) d i

end Vectors

variable {F : Type} [Field F] {r : ℕ} (e : AlgebraicClosure F →+* PadicAlgCl ℓ)

section Model

variable {E : Type} [Field E] [Algebra ℚ_[ℓ] E] (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) E)

def periods : Set (DeRhamPeriods ℓ ⊗[ℚ_[ℓ]] (Fin r → E)) :=
  invariants (fun g : (localField e).fixingSubgroup => action g.1) (localRep e ρ)

def Fil (i : ℤ) : Set (DeRhamPeriods ℓ ⊗[ℚ_[ℓ]] (Fin r → E)) :=
  {d | d ∈ periods e ρ ∧ d ∈ part (Fin r → E) (step ℓ i)}

def jumps : Set ℤ := {i | Fil e ρ i ≠ Fil e ρ (i + 1)}

theorem notMem_jumps {i : ℤ} : i ∉ jumps e ρ ↔
    Within (fun g : (localField e).fixingSubgroup => action g.1) (localRep e ρ) (step ℓ i) (step ℓ (i + 1)) :=
  not_not.trans ⟨fun h _ h1 h2 => (h.subset ⟨h1, h2⟩).2, fun h => Set.ext fun d =>
    and_congr_right fun hd => ⟨h d hd, fun h => part_mono (step_anti (by omega)) h⟩⟩

theorem mem_jumps {i : ℤ} : i ∈ jumps e ρ ↔
    ∃ d ∈ periods e ρ, d ∈ part (Fin r → E) (step ℓ i) ∧ d ∉ part (Fin r → E) (step ℓ (i + 1)) := by
  rw [← not_iff_not, notMem_jumps]
  simp only [Within, periods, not_exists, not_and, not_not]

theorem exists_jump {d} (hd : d ∈ periods e ρ) (h : d ≠ 0) :
    ∃ m ∈ jumps e ρ, ∀ i, d ∈ part (Fin r → E) (step ℓ i) ↔ i ≤ m :=
  (exists_step h).imp fun m hm => ⟨(mem_jumps e ρ).2 ⟨d, hd, (hm _).2 le_rfl, (hm _).not.2 (by omega)⟩, hm⟩

theorem fil_eq_periods_iff (m : ℤ) : Fil e ρ m = periods e ρ ↔ ∀ i ∈ jumps e ρ, m ≤ i := by
  refine ⟨fun h i hi => ?_, fun h => Set.ext fun d => and_iff_left_of_imp fun hd => ?_⟩
  · obtain ⟨d, hd, -, h2⟩ := (mem_jumps e ρ).1 hi
    by_contra hm
    exact h2 (part_mono (step_anti (by omega)) (h.superset hd).2)
  · rcases eq_or_ne d 0 with rfl | h0
    · exact Submodule.zero_mem _
    obtain ⟨i, hi, h1⟩ := exists_jump e ρ hd h0
    exact (h1 m).2 (h i hi)

theorem fil_eq_zero {m : ℤ} : Fil e ρ m = {0} ↔ ∀ d ∈ Fil e ρ m, d = 0 :=
  Set.eq_singleton_iff_unique_mem.trans (and_iff_right ⟨fun _ => LinearMap.map_zero _, Submodule.zero_mem _⟩)

theorem fil_eq_zero_iff (m : ℤ) : Fil e ρ (m + 1) = {0} ↔ ∀ i ∈ jumps e ρ, i ≤ m := by
  refine (fil_eq_zero e ρ).trans ⟨fun h i hi => ?_, fun h d hd => ?_⟩
  · obtain ⟨d, hd, h1, h2⟩ := (mem_jumps e ρ).1 hi
    by_contra hm
    exact h2 (h d ⟨hd, part_mono (step_anti (by omega)) h1⟩ ▸ Submodule.zero_mem _)
  · by_contra h0
    obtain ⟨i, hi, h1⟩ := exists_jump e ρ hd.1 h0
    have := ((h1 _).1 hd.2).trans (h i hi)
    omega

theorem jumps_map (j : E →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) :
    jumps e ((GeneralLinearGroup.map j.toRingHom).comp ρ) = jumps e ρ := by
  ext i
  rw [← not_iff_not, notMem_jumps, notMem_jumps]
  exact within_map_iff j fun g => (ρ (restrict e g)).val

end Model

variable (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))

theorem mem_periods {d} : d ∈ periods e ρ ↔
    ∀ (g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (σ : Gal(AlgebraicClosure F/F))
      (φ : DeRhamPeriods ℓ →ₐ[ℚ_[ℓ]] DeRhamPeriods ℓ), (∀ x, e (σ x) = g (e x)) →
      PeriodRingTheory.IsLift ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) (MulSemiringAction.toRingHom _ _ g) φ.toRingHom →
      TensorProduct.map φ.toLinearMap ((ρ σ).val.mulVecLin.restrictScalars ℚ_[ℓ]) d = d := by
  refine ⟨fun h g σ φ hσ hφ => ?_, fun h g => h g.1 _ _ (restrict_spec e g) ((isLift_iff _ _).2 rfl)⟩
  obtain ⟨hg, rfl⟩ := exists_eq_restrict e hσ
  rw [(isLift_iff _ _).1 hφ]
  exact h ⟨g, hg⟩

theorem atMost_iff (w : ℕ) : HasWeightsAtMost ρ w ↔
    ∀ e : AlgebraicClosure F →+* PadicAlgCl ℓ, Fil e ρ (w + 1) = {0} := by
  refine forall_congr' fun e => ?_
  rw [fil_eq_zero]
  exact ⟨fun h d hd => h d ((mem_part_step (w + 1)).1 hd.2) ((mem_periods e ρ).1 hd.1),
    fun h d h1 h2 => h d ⟨(mem_periods e ρ).2 h2, (mem_part_step (w + 1)).2 h1⟩⟩

variable [NumberField F]

theorem size_fixed_le {x : DeRhamPeriods ℓ} (h : ∀ g : (localField e).fixingSubgroup, action g.1 x = x) :
    size ℓ x ≤ 1 := by
  obtain ⟨y, rfl⟩ := PeriodRingTheory.fixed_BdR (p := ℓ) (O := ℤ_[ℓ]) _ (localField e).fixingSubgroup_isOpen
    (x := x) fun g hg => h ⟨g, hg⟩
  exact size_toB_le _

theorem nonnegative_iff : HasNonnegativeWeights ρ ↔
    IsDeRham ρ ∧ ∀ e : AlgebraicClosure F →+* PadicAlgCl ℓ, Fil e ρ 0 = periods e ρ := by
  rw [isDeRham_iff, ← forall_and]
  refine forall_congr' fun e => ?_
  have key := span_part_iff (B := DeRhamPeriods ℓ) (a := fun g : (localField e).fixingSubgroup => action g.1)
    (τ := localRep e ρ) (N := step ℓ 0) fun c hc b hb => by
      rw [mem_step, map_mul]
      exact (mul_le_of_le_one_left' (size_fixed_le e hc)).trans hb
  refine .trans (Eq.congr_left (congrArg _ (Set.ext fun d => and_congr ?_ (mem_periods e ρ).symm)))
    (key.trans (and_congr_right' Set.inter_eq_left.symm))
  refine .trans ?_ (mem_part_step 0).symm
  simp only [fil_eq, pow_zero, Ideal.one_eq_top, Submodule.mem_top, implies_true, true_and]

theorem conclusion_iff (w : ℕ) : HasNonnegativeWeights ρ ∧ HasWeightsAtMost ρ w ↔
    IsDeRham ρ ∧ ∀ e : AlgebraicClosure F →+* PadicAlgCl ℓ, ∀ i ∈ jumps e ρ, 0 ≤ i ∧ i ≤ w := by
  simp only [nonnegative_iff, atMost_iff, fil_eq_periods_iff, fil_eq_zero_iff, and_assoc, imp_and, forall_and]

theorem size_period {k : ℤ} {x : DeRhamPeriods ℓ} (hx : x ≠ 0)
    (h : ∀ g, algebraMap ℚ_[ℓ] (DeRhamPeriods ℓ) (localChi e g ^ k) * action g.1 x = x) : size ℓ x = exp k := by
  obtain ⟨t, ht, hg⟩ := exists_cyclotomic_period e
  have fixed (g : (localField e).fixingSubgroup) : action g.1 (PeriodRingTheory.toB ℓ _ t ^ k * x) = PeriodRingTheory.toB ℓ _ t ^ k * x := by
    conv_rhs => rw [← h g]
    rw [map_mul, map_zpow₀, map_zpow₀, hg, mul_zpow]
    ring
  have h1 := size_fixed_le e fixed
  have h2 := size_fixed_le e (x := (PeriodRingTheory.toB ℓ _ t ^ k * x)⁻¹) fun g => by rw [map_inv₀, fixed]
  rw [map_inv₀] at h2
  rw [map_mul, size_uniformiser ht] at h1 h2
  rw [inv_le_one₀ (mul_pos exp_pos ((size ℓ).pos_iff.2 hx))] at h2
  rw [eq_inv_of_mul_eq_one_right (h1.antisymm h2), WithZero.exp_neg, inv_inv]

theorem jumps_powers (k : Fin r → ℤ) : jumps e (powers ℓ F k) = Set.range fun n => -k n := by
  let β := Pi.basis fun _ : Fin r => Module.Free.chooseBasis ℚ_[ℓ] (PadicAlgCl ℓ)
  have key {d} (hd : d ∈ periods e (powers ℓ F k)) (n) (h : (β.baseChange (DeRhamPeriods ℓ)).repr d n ≠ 0) :
      size ℓ ((β.baseChange (DeRhamPeriods ℓ)).repr d n) = exp (k n.1) := by
    refine size_period e h fun g => ?_
    conv_rhs => rw [← hd g]
    refine (repr_map_of_diagonal β (action g.1) (fun m => localChi e g ^ k m.1) (fun m => ?_) d n).symm
    rw [Pi.basis_apply, localRep_powers]
  ext i
  constructor
  · intro h
    obtain ⟨d, hd, h1, h2⟩ := (mem_jumps _ _).1 h
    rw [mem_part_iff_repr β] at h1 h2
    obtain ⟨n, h2⟩ := not_forall.1 h2
    have h3 := key hd n fun h => h2 (h ▸ Submodule.zero_mem _)
    replace h1 := h1 n
    rw [mem_step, h3, exp_le_exp] at h1 h2
    exact ⟨n.1, by dsimp only; omega⟩
  · rintro ⟨n, rfl⟩
    obtain ⟨t, ht, hg⟩ := exists_cyclotomic_period e
    obtain ⟨b⟩ := (Module.Free.chooseBasis ℚ_[ℓ] (PadicAlgCl ℓ)).index_nonempty
    refine (mem_jumps _ _).2 ⟨(PeriodRingTheory.toB ℓ _ t ^ (-k n)) ⊗ₜ β ⟨n, b⟩, fun g => ?_,
      tmul_mem_part (mem_step.2 (size_uniformiser ht _).le) _, fun h => ?_⟩
    · refine map_period_tmul (B := DeRhamPeriods ℓ) (action g.1) (NonnegWeightExamples.chi_ne_zero _) (hg g) ?_
      rw [Pi.basis_apply, localRep_powers]
    · have := (mem_part_iff_repr β).1 h ⟨n, b⟩
      rw [Module.Basis.baseChange_repr_tmul, β.repr_self, Finsupp.single_eq_same, one_smul, mem_step,
        size_uniformiser ht, exp_le_exp] at this
      dsimp only at this
      omega

theorem powers_iff (k : Fin r → ℤ) (w : ℕ) :
    HasNonnegativeWeights (powers ℓ F k) ∧ HasWeightsAtMost (powers ℓ F k) w ↔ ∀ n, 0 ≤ -k n ∧ -k n ≤ w := by
  have := nonempty_embedding (F := F) (AlgebraicClosure F) (PadicAlgCl ℓ)
  simp only [NonnegWeightExamples.powers_iff, atMost_iff, fil_eq_zero_iff, jumps_powers, Set.forall_mem_range,
    forall_const, forall_and, neg_nonneg]

end FontaineMazurTheory.Checks.HodgeTateExamples
