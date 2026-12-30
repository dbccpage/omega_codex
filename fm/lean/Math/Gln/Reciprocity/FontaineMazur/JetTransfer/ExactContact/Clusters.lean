import Gln.Reciprocity.FontaineMazur.Model.Places
import Gln.ForMathlib.NumberField.Order
import Gln.Reciprocity.FontaineMazur.Traces.Galois.HenselBound

open Finset NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace FontaineMazurTheory.Transfer

variable {F : Type} [Field F] [NumberField F] (𝔩 : HeightOneSpectrum (𝓞 F))

theorem over_iff {ℓ : ℕ} (ne : ℓ ≠ 0) : 𝔩 ∈ primeSupport (ℓ : 𝓞 F) ↔ (ℓ : 𝓞 F) ∈ 𝔩.asIdeal := by
  rw [mem_primeSupport, ← 𝔩.one_le_ord_algebraMap_iff (K := F) (Nat.cast_ne_zero.2 ne)]
  have : 0 ≤ 𝔩.ord (ℓ : F) := by rw [𝔩.ord_natCast]; positivity
  simp only [map_natCast]
  omega

variable {𝔩} in
theorem of_over {ℓ : ℕ} (prime : ℓ.Prime) (mem : 𝔩 ∈ primeSupport (ℓ : 𝓞 F)) :
    𝔩.residueChar = ℓ ∧ 𝔩.ord (ℓ : F) = 𝔩.asIdeal.ramificationIdx ℤ := by
  obtain rfl : 𝔩.residueChar = ℓ := by
    by_contra ne
    simp [mem_primeSupport, 𝔩.ord_natCast, prime.factorization, ne] at mem
  exact ⟨rfl, 𝔩.ord_residueChar⟩

def residues (γ : Gal(F/ℚ)) : 𝓞 F →+* 𝓞 F ⧸ 𝔩.asIdeal := (Ideal.Quotient.mk _).comp (MulSemiringAction.toRingHom _ _ γ)

theorem residues_eq_iff {γ γ' : Gal(F/ℚ)} {z : 𝓞 F} : residues 𝔩 γ z = residues 𝔩 γ' z ↔ γ • z - γ' • z ∈ 𝔩.asIdeal :=
  Ideal.Quotient.eq

open Classical in
def cluster (γ : Gal(F/ℚ)) : Finset Gal(F/ℚ) := {γ' | residues 𝔩 γ = residues 𝔩 γ'}

theorem mem_cluster {γ γ' : Gal(F/ℚ)} : γ' ∈ cluster 𝔩 γ ↔ residues 𝔩 γ = residues 𝔩 γ' := by simp [cluster]

theorem mem_cluster_iff_inertia {γ γ' : Gal(F/ℚ)} : γ' ∈ cluster 𝔩 γ ↔ γ' * γ⁻¹ ∈ 𝔩.asIdeal.inertia Gal(F/ℚ) := by
  rw [mem_cluster, eq_comm, RingHom.ext_iff, (MulAction.surjective γ⁻¹).forall]
  simp [residues_eq_iff, mul_smul]

theorem card_cluster [IsGalois ℚ F] (γ : Gal(F/ℚ)) : #(cluster 𝔩 γ) = 𝔩.asIdeal.ramificationIdx ℤ := by
  rw [← Traces.Galois.card_inertia, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr ((Equiv.mulRight γ⁻¹).subtypeEquiv fun _ => mem_cluster_iff_inertia 𝔩)

theorem exists_clusters [IsGalois ℚ F] [DecidableEq Gal(F/ℚ)] : ∃ C : Finpartition (univ : Finset Gal(F/ℚ)),
    (∀ s ∈ C.parts, ∃ γ, cluster 𝔩 γ = s) ∧
    ∀ f : Finset Gal(F/ℚ) → ℝ, ∑ γ, f (cluster 𝔩 γ) = 𝔩.asIdeal.ramificationIdx ℤ * ∑ s ∈ C.parts, f s := by
  classical
  let C := Finpartition.ofSetoid (Setoid.ker (residues 𝔩))
  have part (γ) : C.part γ = cluster 𝔩 γ := Finset.ext fun _ => Finpartition.mem_part_ofSetoid_iff_rel.trans (mem_cluster 𝔩).symm
  have onto (s) (hs : s ∈ C.parts) : ∃ γ, cluster 𝔩 γ = s :=
    (C.nonempty_of_mem_parts hs).imp fun γ h => part γ ▸ C.part_eq_of_mem hs h
  refine ⟨C, onto, fun f => ?_⟩
  conv_lhs => rw [← C.biUnion_parts, sum_biUnion C.disjoint]
  rw [mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_eq_card_nsmul (b := f s) fun γ h => by rw [← part, C.part_eq_of_mem hs h]]
  obtain ⟨γ, rfl⟩ := onto s hs
  simp [card_cluster]

theorem exists_injective_conjugates (z : 𝓞 F) {N : ℕ} (ne : N ≠ 0) :
    ∃ w : 𝓞 F, Function.Injective fun γ : Gal(F/ℚ) => γ • (z + N * w) := by
  let b := Field.powerBasisOfFiniteOfSeparable ℚ F
  obtain ⟨m, m0, integral⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 b.isIntegral_gen.isAlgebraic).exists_integral_multiple
  obtain ⟨θ, inj⟩ : ∃ θ : 𝓞 F, Function.Injective fun γ : Gal(F/ℚ) => γ • θ := ⟨⟨_, integral⟩, fun γ γ' eq =>
    AlgEquiv.coe_algHom_injective (b.algHom_ext (by
      simpa [m0] using show γ (m • b.gen) = γ' (m • b.gen) from congrArg RingOfIntegers.val eq))⟩
  suffices ∀ᶠ k : ℕ in Filter.cofinite, ∀ γ γ' : Gal(F/ℚ), γ ≠ γ' → γ • (z + N * (k * θ)) ≠ γ' • (z + N * (k * θ)) from
    this.exists.elim fun k h => ⟨k * θ, fun γ γ' => not_imp_not.1 (h γ γ')⟩
  simp only [Filter.eventually_all]
  refine fun γ γ' other => Filter.eventually_cofinite.2 (Set.Subsingleton.finite fun k h k' h' => ?_)
  simp only [Set.mem_setOf_eq, not_not, ← MulSemiringAction.toRingHom_apply, map_add, map_mul, map_natCast] at h h'
  simp only [MulSemiringAction.toRingHom_apply] at h h'
  have : (N : 𝓞 F) * (γ • θ - γ' • θ) * (k - k') = 0 := by linear_combination h - h'
  simpa [ne, sub_eq_zero, inj.ne other] using this

theorem exists_separating (γ₀ : Gal(F/ℚ)) : ∃ z : 𝓞 F, (Function.Injective fun γ : Gal(F/ℚ) => γ • z) ∧
    ∀ γ ∈ cluster 𝔩 γ₀, ∀ γ' ∉ cluster 𝔩 γ₀, γ • z - γ' • z ∉ 𝔩.asIdeal := by
  let := Ideal.Quotient.field 𝔩.asIdeal
  obtain ⟨g, generates⟩ := IsCyclic.exists_monoid_generator (α := (𝓞 F ⧸ 𝔩.asIdeal)ˣ)
  have witness (γ) : ∃ x, residues 𝔩 γ₀ x ≠ 0 ∧ (residues 𝔩 γ x ≠ 0 → ∀ a, residues 𝔩 γ a = 0 → residues 𝔩 γ₀ a = 0) := by
    by_cases! h : ∀ a, residues 𝔩 γ a = 0 → residues 𝔩 γ₀ a = 0
    exacts [⟨1, by simp, fun _ => h⟩, h.imp fun _ h => ⟨h.2, absurd h.1⟩]
  choose x unit kernel using witness
  have onto : Function.Surjective (residues 𝔩 γ₀) := Ideal.Quotient.mk_surjective.comp (MulAction.surjective γ₀)
  obtain ⟨y, hy⟩ := onto (g / ∏ γ, residues 𝔩 γ₀ (x γ))
  have value : residues 𝔩 γ₀ (y * ∏ γ, x γ) = g := by
    rw [map_mul, map_prod, hy, div_mul_cancel₀ _ (prod_ne_zero_iff.2 fun γ _ => unit γ)]
  obtain ⟨w, inj⟩ := exists_injective_conjugates (y * ∏ γ, x γ) (CharP.ringChar_ne_zero_of_finite (𝓞 F ⧸ 𝔩.asIdeal))
  refine ⟨_, inj, fun γ mem γ' => mt fun eq => (mem_cluster 𝔩).2 (RingHom.ext fun a => ?_)⟩
  rw [← residues_eq_iff, ← (mem_cluster 𝔩).1 mem] at eq
  simp only [map_add, map_mul _ _ w, map_natCast, ringChar.Nat.cast_ringChar, zero_mul, add_zero, value] at eq
  have kernel := kernel γ' (ne_zero_of_dvd_ne_zero (eq ▸ g.ne_zero) (map_dvd _ ((dvd_prod_of_mem x (mem_univ γ')).mul_left y)))
  by_cases zero : residues 𝔩 γ' a = 0
  · rw [zero, kernel a zero]
  obtain ⟨k, hk⟩ := generates (.mk0 _ zero)
  have hk : (g : 𝓞 F ⧸ 𝔩.asIdeal) ^ k = residues 𝔩 γ' a := by simpa using congrArg Units.val hk
  simpa only [map_sub, map_pow, ← eq, value, hk, sub_eq_zero, true_imp_iff] using kernel (a - (y * ∏ γ, x γ) ^ k)

variable (F) in
theorem exists_coordinate {ℓ : ℕ} (ne : ℓ ≠ 0) : ∃ z : 𝓞 F, (Function.Injective fun γ : Gal(F/ℚ) => γ • z) ∧
    ∀ 𝔩 ∈ primeSupport (ℓ : 𝓞 F), ∀ γ : Gal(F/ℚ), 𝔩.ord ((γ • z : 𝓞 F) : F) = 1 := by
  have ne' : (ℓ : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 ne
  choose x once twice using fun 𝔭 : HeightOneSpectrum (𝓞 F) => 𝔭.asIdeal.exists_mem_pow_notMem_pow_succ 𝔭.ne_bot 𝔭.isPrime.ne_top 1
  obtain ⟨z, hz⟩ := exists_forall_sub_mem_ideal (s := primeSupport (ℓ : 𝓞 F)) HeightOneSpectrum.asIdeal (fun _ => 2)
    (fun 𝔭 _ => 𝔭.prime) (fun _ _ _ _ => mt HeightOneSpectrum.ext) (x ·)
  obtain ⟨w, inj⟩ := exists_injective_conjugates z (pow_ne_zero 2 ne)
  refine ⟨_, inj, fun 𝔩 mem γ => ?_⟩
  have mem : (ℓ : 𝓞 F) ∈ γ⁻¹ • 𝔩.asIdeal := by
    rwa [Ideal.mem_inv_pointwise_smul_iff, ← MulSemiringAction.toRingHom_apply, map_natCast, ← over_iff 𝔩 ne]
  let 𝔭 : HeightOneSpectrum (𝓞 F) := ⟨γ⁻¹ • 𝔩.asIdeal, inferInstance, (Submodule.ne_bot_iff _).2 ⟨_, mem, ne'⟩⟩
  have near : z + (ℓ ^ 2 : ℕ) * w - x 𝔭 ∈ 𝔭.asIdeal ^ 2 := by
    rw [add_sub_right_comm, Nat.cast_pow]
    exact add_mem (hz 𝔭 ((over_iff 𝔭 ne).2 mem)) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow mem 2))
  generalize z + (ℓ ^ 2 : ℕ) * w = z at near
  have h1 := (Submodule.sub_mem_iff_left _ (once 𝔭)).1 (Ideal.pow_le_pow_right one_le_two near)
  have h2 : z ∉ 𝔭.asIdeal ^ 2 := fun h => twice 𝔭 ((Submodule.sub_mem_iff_right _ h).1 near)
  simp only [𝔭, ← smul_pow', Ideal.mem_inv_pointwise_smul_iff] at h1 h2
  have nonzero : γ • z ≠ 0 := fun h => h2 (h ▸ zero_mem _)
  rw [← 𝔩.natCast_le_ord_algebraMap_iff (K := F) nonzero] at h1 h2
  exact le_antisymm (Int.le_of_lt_add_one (not_le.1 h2)) h1

end FontaineMazurTheory.Transfer
