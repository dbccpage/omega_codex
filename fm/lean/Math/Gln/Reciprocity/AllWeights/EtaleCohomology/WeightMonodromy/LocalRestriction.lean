import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.ArithmeticOfWeight
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.Degree
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.LocalPurity
import Gln.Reciprocity.FontaineMazur.Local.Monodromy.Purity
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Decomposition
import Gln.Reciprocity.FontaineMazur.Local.Transport.Eigenvalue

noncomputable section

open NumberField

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)} {k Q : Type} [Field k] [NumberField k] [Field Q] [CharZero Q]
  [IsAlgClosed Q] [IsGalois ℚ Q] [Algebra k Q] {ε : Q →+* PadicAlgCl p}

theorem exists_restriction (mem : ∀ x : k, ε (algebraMap k Q x) ∈ F) (g : Gal(PadicAlgCl p/F)) :
    ∃ σ : Gal(Q/k), ∀ x, ε (σ x) = g (ε x) :=
  have key (x : Q) : ε (FontaineMazurTheory.Local.Periods.restrict ε (g.restrictScalars ℚ_[p]) x) = g (ε x) := FontaineMazurTheory.Local.Periods.restrict_apply ..
  ⟨AlgEquiv.ofRingEquiv (f := (FontaineMazurTheory.Local.Periods.restrict ε (g.restrictScalars ℚ_[p])).toRingEquiv)
    fun x => ε.injective ((key _).trans (g.commutes ⟨_, mem x⟩)), key⟩

namespace Arithmetic

open Filter Topology FontaineMazurTheory.Character FontaineMazurTheory.Local FontaineMazurTheory.Local.Monodromy

theorem isPure_of_hasBounds {ℓ : ℕ} [Fact ℓ.Prime] {n : Type} [Fintype n] [DecidableEq n] {Φ N : Matrix n n (PadicAlgCl ℓ)} {q w : ℕ}
    (h : HasBounds Φ N q w) : ReciprocityAllWeights.WeightMonodromy₂.IsPure Φ N q w := by
  have eq (m : ℤ) : ReciprocityAllWeights.WeightMonodromy₂.weightPart Φ q m = weightPart Φ q m :=
    le_antisymm (iSup₂_le fun _ hα => h.le_weightPart hα) (iSup₂_le fun α hα => le_iSup₂_of_le α hα.2 le_rfl)
  simp only [ReciprocityAllWeights.WeightMonodromy₂.IsPure, eq, sub_eq_add_neg]
  exact ⟨h.iSup_eq_top, h.bijOn (nonempty_complexEmbedding ℓ).some⟩

theorem isMonodromy_nsmul {ℓ : ℕ} [Fact ℓ.Prime] {n A : Type} [Fintype n] [DecidableEq n] [Group A] [TopologicalSpace A] {I : Subgroup A}
    {σ : A} {q m : ℕ} {ρ : A →* Matrix n n (PadicAlgCl ℓ)} {N : Matrix n n (PadicAlgCl ℓ)} (h : IsMonodromy I σ q ρ N) (pos : 0 < m) :
    IsMonodromy I σ q ρ (m • N) where
  isNilpotent := h.isNilpotent.smul m
  eventually := h.eventually.mono fun τ hτ mem => by
    obtain ⟨c, hc⟩ := hτ mem
    refine ⟨c * (m : PadicAlgCl ℓ)⁻¹, ?_⟩
    rw [hc, ← Nat.cast_smul_eq_nsmul (PadicAlgCl ℓ), mul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.2 pos.ne')]
  conj := by rw [mul_smul_comm, smul_mul_assoc, h.conj, smul_comm]

omit [NumberField k] [CharZero Q] [IsAlgClosed Q] [IsGalois ℚ Q] in
theorem tendsto_restriction {s : Gal(PadicAlgCl p/F) → Gal(Q/k)} (hs : ∀ g x, ε (s g x) = g (ε x)) : Tendsto s (𝓝 1) (𝓝 1) := by
  intro U hU
  obtain ⟨E, finite, le⟩ := (krullTopology_mem_nhds_one_iff ..).1 hU
  let b := Module.finBasis k E
  have near : ∀ᶠ g in 𝓝 (1 : Gal(PadicAlgCl p/F)), ∀ i, g (ε (b i)) = ε (b i) :=
    eventually_all.2 fun i => (stabilizer_isOpen_of_isIntegral (K := F) (ε (b i))).mem_nhds (one_mem _)
  rw [Filter.mem_map]
  filter_upwards [near] with g hg
  refine le ((IntermediateField.mem_fixingSubgroup_iff E (s g)).2 fun x hx => ?_)
  have eq : (s g).toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap := b.ext fun i => ε.injective ((hs g _).trans (hg i))
  exact LinearMap.congr_fun eq ⟨x, hx⟩

variable {I : Ideal (𝓞 Q)} {φ : Gal(Q/ℚ)} {j : ℕ}

omit [IsGalois ℚ Q] in
theorem hasDegree_iff_isFrobeniusPow (iff : ∀ x, x ∈ I ↔ ‖ε x‖ < 1) {g : Gal(PadicAlgCl p/F)} (h : ∀ x, ε (φ x) = g (ε x)) :
    HasDegree F j g ↔ IsFrobeniusPow I p j φ := by
  refine (hasDegree_iff ε).trans (forall_congr' fun x => ?_)
  have inv : ε (φ⁻¹ x) = g⁻¹ (ε x) := g.injective (by rw [← h]; simp)
  rw [iff, ← inv, ← map_pow, ← map_sub]
  rfl

omit [IsAlgClosed Q] in
theorem exists_pow_eq [FiniteDimensional ℚ_[p] F] (max : I.IsMaximal) (mem : (p : 𝓞 Q) ∈ I) (iff : ∀ x, x ∈ I ↔ ‖ε x‖ < 1)
    (h : IsFrobeniusPow I p j φ) : ∃ n, 0 < n ∧ ∃ g : Gal(PadicAlgCl p/F), ∀ x, ε ((φ ^ n) x) = g (ε x) := by
  let 𝔓 : Parameters.PrimeAbove Q ⟨p, Fact.out⟩ := ⟨I, max, mem⟩
  let E : Parameters.AtEll.Embedding p 𝔓 := ⟨ε, rfl, iff⟩
  obtain ⟨γ, hγ : Periods.restrict ε γ = φ⟩ := E.exists_restrict_eq ⟨φ, 𝔓.mem_group h⟩
  obtain ⟨n, pos, -, hn⟩ := F.fixingSubgroup.exists_pow_mem_of_index_ne_zero
    (by rw [← IntermediateField.finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos.ne') γ
  refine ⟨n, pos, F.fixingSubgroupEquiv ⟨_, hn⟩, fun x => ?_⟩
  rw [← hγ, ← map_pow, Periods.restrict_apply]
  rfl

variable (F ε) in
include ε in
theorem exists_hasDegree [FiniteDimensional ℚ_[p] F] : ∃ (Φ : Gal(PadicAlgCl p/F)) (j : ℕ), 0 < j ∧ HasDegree F j Φ := by
  obtain ⟨I, max, mem, iff⟩ := Parameters.AtEll.exists_ideal ε
  obtain ⟨φ, hφ⟩ := FontaineMazurTheory.Primes.exists_inv_smul_sub_pow_mem (Fact.out : p.Prime) I mem
  have frob : IsFrobeniusPow I p 1 φ := fun x => by rw [pow_one]; exact hφ x
  obtain ⟨n, pos, g, hg⟩ := exists_pow_eq (F := F) max mem iff frob
  exact ⟨g, 1 * n, by omega, (hasDegree_iff_isFrobeniusPow iff hg).2 (frob.pow n)⟩

end Arithmetic

variable [FiniteDimensional ℚ_[p] F]

variable (F) in
theorem exists_hasDegree : ∃ (Φ : Gal(PadicAlgCl p/F)) (j : ℕ), 0 < j ∧ HasDegree F j Φ :=
  have := FontaineMazurTheory.Local.Monodromy.isGalois_rat ℚ (AlgebraicClosure ℚ)
  Arithmetic.exists_hasDegree F (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure ℚ) (M := PadicAlgCl p)).toRingHom

theorem HasWeight.isLocallyPure {ℓ r w : ℕ} [Fact ℓ.Prime] (ne : ℓ ≠ p) (mem : ∀ x : k, ε (algebraMap k Q x) ∈ F)
    {ρ₀ : Gal(Q/k) →* GL (Fin r) (PadicAlgCl ℓ)} (h : HasWeight ρ₀ w) (cont : Continuous ρ₀)
    {ρ : Gal(PadicAlgCl p/F) →* GL (Fin r) (PadicAlgCl ℓ)}
    (same : ∀ (g : Gal(PadicAlgCl p/F)) (σ : Gal(Q/k)), (∀ x, ε (σ x) = g (ε x)) → ρ g = ρ₀ σ) : IsLocallyPure F ρ w := by
  open FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler FontaineMazurTheory.Traces.Galois FontaineMazurTheory.Local FontaineMazurTheory.Local.Monodromy Arithmetic in
  intro Φ j pos hΦ
  have : IsGalois k Q := .tower_top_of_isGalois ℚ k Q
  obtain ⟨bad, arithmetic⟩ := h.isArithmetic cont
  have ar : IsArithmeticRep (inclusion Q k) w ((Units.coeHom _).comp ρ₀) := ⟨_, _, arithmetic, extendedTrace_inclusion ρ₀⟩
  obtain ⟨I, max, above, iff⟩ := Parameters.AtEll.exists_ideal ε
  choose s hs using exists_restriction mem
  have degree {i g} : HasDegree F i g ↔ IsFrobeniusPow I p i (inclusion Q k (s g)) := hasDegree_iff_isFrobeniusPow iff (hs g)
  have st : Setting ℓ p I := ⟨eigenvalueBound Q ℓ, Fact.out, ne.symm, max, above⟩
  have hi := isOpenEmbedding_inclusion (Ω := Q) (K := k)
  have hσ : Raises I (inclusion Q k (s Φ)⁻¹) (p ^ j) := by
    rw [map_inv]
    exact degree.1 hΦ
  obtain ⟨N, hN, τ, hτ, eq⟩ := ((hσ.isInertia (pow_ne_zero _ st.prime.ne_zero) st.prime above).comap hi.isInducing).exists_isMonodromy
    ((Nat.coprime_primes Fact.out st.prime).2 ne) (Nat.one_lt_pow pos.ne' st.prime.one_lt) ((Units.coeHom _).comp ρ₀)
    (Units.continuous_val.comp cont)
  have zero : IsFrobeniusPow I p 0 (inclusion Q k τ) := isFrobeniusPow_zero.2 hτ
  obtain ⟨n, hn, g, hg⟩ := exists_pow_eq (F := F) max above iff zero
  have hN' := isMonodromy_nsmul hN hn
  refine ⟨n • N, hN'.isNilpotent, ⟨g, (hasDegree_iff_isFrobeniusPow iff hg).2 (by simpa only [zero_mul] using zero.pow n), ?_⟩, ?_, ?_, ?_⟩
  · rw [← map_pow] at hg
    rw [same g (τ ^ n) hg, exp_nsmul hN.isNilpotent, ← eq, ← map_pow]
    rfl
  · filter_upwards [(tendsto_restriction hs).eventually hN'.eventually] with a ha inertia
    rw [same a (s a) (hs a)]
    exact ha (isFrobeniusPow_zero.1 (degree.1 inertia))
  · have conj : (ρ₀ (s Φ)⁻¹).val * n • N * (ρ₀ (s Φ)⁻¹⁻¹).val = _ := hN'.conj
    rw [same Φ (s Φ) (hs Φ), ← mul_smul_comm ((p ^ j : ℕ) : PadicAlgCl ℓ), ← conj, inv_inv, map_inv, mul_assoc, Units.mul_inv_cancel_left]
  · have pure := isPure_of_hasBounds (st.hasBounds hi pos.ne' hσ ar hN')
    rw [inv_inv] at pure
    rw [same Φ (s Φ) (hs Φ)]
    exact pure

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
