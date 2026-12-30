import Gln.Reciprocity.FontaineMazur.Model.Places
import Gln.Reciprocity.FontaineMazur.Primes.Frobenius
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Depth

noncomputable section

open NumberField IsDedekindDomain Finset FontaineMazurTheory.Primes

namespace FontaineMazurTheory

variable {Λ Λ' : DepthSpace} {P : PrimeDepths Λ} {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {p : ℕ}

theorem Primes.notMem_ramified_iff_ramificationIdx :
    p ∉ ramified F ↔ ∀ 𝔭 : HeightOneSpectrum (𝓞 F), 𝔭.residueChar = p → 𝔭.asIdeal.ramificationIdx ℤ = 1 := by
  by_cases hp : p.Prime
  · simp [mem_ramified, hp, dvd_discr_iff_exists_ramificationIdx_ne_one F hp]
  · exact iff_of_true (by simp [mem_ramified, hp]) fun 𝔭 h => (hp (h ▸ 𝔭.residueChar_prime)).elim

namespace FieldDepths

variable (V : FieldDepths P F)

theorem apart (s : Finset (HeightOneSpectrum (𝓞 F))) : Depth.Apart s V :=
  ⟨fun _ _ => V.nonneg _, fun _ _ _ _ => V.disjoint⟩

theorem sum_primesAbove (good : p ∉ ramified F) : ∑ 𝔭 ∈ primesAbove F {p}, V 𝔭 = P p := by
  by_cases hp : p.Prime
  · have ord (𝔭 : HeightOneSpectrum (𝓞 F)) : 𝔭.ord (p : F) = if 𝔭.residueChar = p then 1 else 0 := by
      split_ifs with h
      · rw [← h, 𝔭.ord_residueChar, notMem_ramified_iff_ramificationIdx.1 good 𝔭 h, Nat.cast_one]
      · exact 𝔭.ord_natCast_of_not_dvd (by rwa [Nat.prime_dvd_prime_iff_eq 𝔭.residueChar_prime hp])
    have same : primeSupport (p : 𝓞 F) = primesAbove F {p} := by ext; simp [mem_primeSupport, ord]
    rw [← V.sum_eq hp, same]
    exact sum_congr rfl fun 𝔭 mem => by simp [ord, show 𝔭.residueChar = p by simpa using mem]
  · rw [P.eq_zero hp]
    exact sum_eq_zero fun 𝔭 mem => (hp ((show 𝔭.residueChar = p by simpa using mem) ▸ 𝔭.residueChar_prime)).elim

variable [IsGalois ℚ F]

def galois : PlaceDepths P (ramified F) (law F) where
  toFun p g := if p ∈ ramified F then 0 else ∑ 𝔭 ∈ places F p g, V 𝔭
  nonneg p g := ite_nonneg le_rfl (V.apart _).sum_nonneg
  size_eq _ good g := by simp [good, V.size_eq, sum_places]
  sum_eq good := by simp [good, sum_sum_places good, V.sum_primesAbove good]
  eq_zero bad g := if_pos bad
  disjoint p g g' ne := by
    classical
    split_ifs with good
    · simp
    · exact (V.apart _).sum_inf_sum_eq_zero subset_union_left subset_union_right
        (disjoint_places good (by simpa using ne))

theorem galois_apply (good : p ∉ ramified F) (g : Gal(F/ℚ)) : V.galois p g = ∑ 𝔭 ∈ places F p g, V 𝔭 := if_neg good

theorem galois_map (φ : DepthHom Λ Λ') : (V.map φ).galois = V.galois.map φ := by
  simp [galois, PlaceDepths.map, apply_ite φ]

end FieldDepths

open Classical in
theorem Places.galois_comp [IsGalois ℚ F] [IsGalois ℚ L] [Algebra F L] (V : Places Λ)
    (σ : L →+* AlgebraicClosure ℚ) (good : p ∉ ramified L) (g : Gal(F/ℚ)) :
    (V.field (σ.comp (algebraMap F L))).galois p g =
      ∑ k with AlgEquiv.restrictNormalHom F k = g, (V.field σ).galois p k := by
  have good' : p ∉ ramified F := fun h => good (ramified_subset (algebraMap F L) h)
  simp only [FieldDepths.galois_apply _ good, FieldDepths.galois_apply _ good', V.field_comp]
  rw [← sum_biUnion fun _ _ _ _ ne => disjoint_left.2 (by simp +contextual [ne]),
    ← sum_biUnion fun _ _ _ _ ne => disjoint_places good (by simpa using ne)]
  refine sum_congr (ext fun 𝔓 => ?_) fun 𝔓 mem => ?_
  · by_cases h : 𝔓.residueChar = p
    · simp [mem_places_iff good, mem_places_iff good', HeightOneSpectrum.residueChar_under, h,
        frobenius_under (h ▸ good' : 𝔓.residueChar ∉ _)]
    · simp [mem_places, HeightOneSpectrum.residueChar_under, h]
  · obtain ⟨k, -, mem⟩ := mem_biUnion.1 mem
    have := notMem_ramified_iff_ramificationIdx.1 good 𝔓 (mem_places.1 mem).1
    rw [𝔓.ramificationIdx_int_eq_mul (K := F), mul_eq_one] at this
    simp [this.1]

theorem exists_comp_algebraMap_eq (L : Type) [Field L] [NumberField L] [Algebra F L] (σ : F →+* AlgebraicClosure ℚ) :
    ∃ τ : L →+* AlgebraicClosure ℚ, τ.comp (algebraMap F L) = σ :=
  letI := σ.toAlgebra
  ⟨_, (IsAlgClosed.lift (R := F) (S := L) (M := AlgebraicClosure ℚ)).comp_algebraMap⟩

end FontaineMazurTheory
