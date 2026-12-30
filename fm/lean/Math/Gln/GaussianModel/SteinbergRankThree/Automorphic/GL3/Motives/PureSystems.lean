import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Calculus
import Gln.GaussianModel.Foundations.SlidingFunctions.EllipticCurves.SymmetricPowerSystems
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.BaireDescent
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.FieldEmbedding

noncomputable section
namespace SteinbergRankThree.Full
open NumberField Filter Polynomial Matrix GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Systems
open Weights.Statement (Place ResidueFieldSize Reps rootsIn)

variable {ℓ : ℕ} [Fact ℓ.Prime]

open Cardinal in
variable (ℓ) in
theorem nonempty_ringEquiv : Nonempty (PadicAlgCl ℓ ≃+* ℂ) := by
  have a : #ℚ_[ℓ] ≤ 𝔠 := mk_quotient_le.trans ((mk_subtype_le _).trans (by simp))
  have b : #(PadicAlgCl ℓ) = 𝔠 := le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[ℓ] _).trans (max_le a aleph0_le_continuum))
    ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[ℓ]).trans (mk_le_of_injective (algebraMap ℚ_[ℓ] _).injective))
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero (b ▸ aleph0_lt_continuum) (Cardinal.eq.1 (by simp [b]))

theorem exists_restriction {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup GalQ} [CompactSpace H] (B : H →* Matrix I I (PadicAlgCl ℓ))
    (c : Continuous B) (j : PadicAlgCl ℓ →+* ℂ) : ∃ (r n : ℕ) (R : H →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]), (∀ g, B g = 1 → R g = 1) ∧
      (∀ g (a : ℤ), (B g).trace = a → (R g).trace = n * a) ∧
        pieces H (char (j.mapMatrix.toMonoidHom.comp B)) ⊆ pieces H fun σ => j (algebraMap ℚ_[ℓ] _ (char R σ)) := by
  obtain ⟨E, _, mem⟩ := Weights.Field.exists_entries B fun _ _ => c.matrix_elem _ _
  have inj : Function.Injective (E.val.toRingHom.mapMatrix (m := I)) := Matrix.map_injective Subtype.val_injective
  let A₀ g : Matrix I I E := .of fun i j => ⟨_, mem g i j⟩
  have val g : E.val.toRingHom.mapMatrix (A₀ g) = B g := rfl
  let A : H →* Matrix I I E := ⟨⟨A₀, inj (by simp only [val, map_one])⟩, fun g h => inj (by simp only [val, map_mul])⟩
  let b := Module.finBasis ℚ_[ℓ] E
  let Φ := ((compAlgEquiv I _ ℚ_[ℓ] ℚ_[ℓ]).trans (reindexAlgEquiv ℚ_[ℓ] ℚ_[ℓ] (Fintype.equivFin _))).toAlgHom.comp (Algebra.leftMulMatrix b).mapMatrix
  have tr M : (Φ M).trace = Algebra.trace ℚ_[ℓ] E M.trace := by
    rw [trace, trace, ← (Fintype.equivFin _).sum_comp, Fintype.sum_prod_type, map_sum]
    simp [Φ, Algebra.trace_eq_matrix_trace b, trace]
  refine ⟨_, Module.finrank ℚ_[ℓ] E, ⟨Φ.toMonoidHom.comp A, Φ.toLinearMap.continuous_of_finiteDimensional.comp
    (continuous_matrix fun i j => (c.matrix_elem i j).subtype_mk _)⟩, fun g e => ?_, fun g a e => (tr _).trans ?_, fun u m => ?_⟩
  · exact (congrArg Φ (inj ((val g).trans (e.trans (map_one _).symm)))).trans (map_one Φ)
  · rw [show (A g).trace = algebraMap ℚ_[ℓ] E a from E.val.injective (by rw [map_intCast, map_intCast, ← e, trace, map_sum]; rfl),
      Algebra.trace_algebraMap, nsmul_eq_mul]
  let := (j.comp (algebraMap ℚ_[ℓ] _)).toAlgebra
  convert show u ∈ pieces H (∑ s : E →ₐ[ℚ_[ℓ]] ℂ, char (s.toRingHom.mapMatrix.toMonoidHom.comp A)) from ?_ with σ
  · by_cases h : σ ∈ H <;> simp only [char, h, Finset.sum_apply, dite_true, dite_false, map_zero, Finset.sum_const_zero]
    exact (congrArg (algebraMap ℚ_[ℓ] ℂ) (tr _)).trans ((trace_eq_sum_embeddings ℂ).trans (Finset.sum_congr rfl fun s _ => map_sum s _ _))
  rw [pieces_sum fun _ _ => isChar_char _]
  exact Multiset.mem_sum.2 ⟨⟨j.comp E.val.toRingHom, fun _ => rfl⟩, Finset.mem_univ _, m⟩

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] {d : ℕ} {Q : Place K → M[X]} {ρ : Reps ℓ K M d}

theorem exists_trace {x : M} {B : ℝ} (int : IsIntegral ℤ x) (le : ∀ e : M →+* ℂ, ‖e x‖ ≤ B) :
    ∃ a : ℤ, ∑ e : M →+* PadicAlgCl ℓ, e x = a ∧ |(a : ℝ)| ≤ Fintype.card (M →+* ℂ) * B := by
  obtain ⟨a, h⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) int)
  have sum (C : Type) [Field C] [CharZero C] [IsAlgClosed C] : ∑ e : M →+* C, e x = a := by
    rw [← (RingHom.equivRatAlgHom M C).symm.sum_comp]
    exact (trace_eq_sum_embeddings C).symm.trans (by simp [← h])
  refine ⟨a, sum _, ?_⟩
  rw [← Complex.norm_intCast, ← sum]
  exact (norm_sum_le_of_le _ fun e _ => le e).trans (by simp)

theorem exists_motives (c : Copy K) (h : Weights.Statement.IsSystem Q ρ) (e : M →+* ℂ) : ∃ (ι : ℚ_[ℓ] →+* ℂ) (x : GalQ → ℂ),
    IsChar c.k.fixingSubgroup x ∧ dim x = d ∧ (∀ u ∈ pieces c.k.fixingSubgroup x, IsMotive ι c.k.fixingSubgroup u) ∧
      ∀ᶠ v in cofinite, ∀ σ, IsFrobAt (c.place v) σ → eigen x σ.1 = rootsIn e (Q v) := by
  classical
  obtain ⟨j⟩ := nonempty_ringEquiv ℓ
  have b := Pi.basisFun (PadicAlgCl ℓ) (Fin d)
  obtain ⟨A, val⟩ : ∃ A : _ → c.k.fixingSubgroup →* Matrix (Fin d) (Fin d) (PadicAlgCl ℓ), ∀ i σ, A i σ = LinearMap.toMatrix b b (ρ i (c.galois σ)) :=
    ⟨fun i => ⟨⟨fun σ => LinearMap.toMatrix b b (ρ i (c.galois σ)), by simp⟩, by simp [LinearMap.toMatrix_mul]⟩, fun _ _ => rfl⟩
  have cont i : Continuous (A i) := continuous_matrix fun m n =>
    (((h.galois i).continuous (b n) (b.coord m)).comp c.galois.continuous).congr fun σ => by rw [val, LinearMap.toMatrix_apply]; rfl
  have poly : ∀ᶠ v in cofinite, ∀ σ, IsFrobAt (c.place v) σ → ∀ i, (A i σ).charpoly = (Q v).map i :=
    (eventually_all.2 h.charpoly).mono fun v k σ f i => by rw [val, LinearMap.charpoly_toMatrix, k i _ (c.frobenius f)]
  let B := (blockDiagonalRingHom ..).toMonoidHom.comp (MonoidHom.pi A)
  have tr σ : (B σ).trace = ∑ i, (A i σ).trace := trace_blockDiagonal _
  have : CompactSpace c.k.fixingSubgroup := isCompact_iff_compactSpace.1 c.k.fixingSubgroup_isClosed.isCompact
  obtain ⟨r, n, R, one, int, sub⟩ := exists_restriction B (continuous_pi cont).matrix_blockDiagonal j.toRingHom
  have down {P : Place c.k → Prop} (h : ∀ᶠ v in cofinite, P (c.place v)) : ∀ᶠ 𝔭 in cofinite, P 𝔭 := by
    simpa using c.place.symm.injective.tendsto_cofinite.eventually h
  obtain ⟨C, small⟩ := h.small
  obtain ⟨S, -, same⟩ := Calculus.semisimplify R (down <| (eventually_all.2 fun i => (h.galois i).unramified).mono fun v k σ m => one _ <|
    (congrArg (blockDiagonalRingHom ..) (funext fun i => show A i σ = 1 by rw [val, k i _ (c.inertia m), LinearMap.toMatrix_one])).trans (map_one _)) <| by
      refine ⟨C, n * Fintype.card (M →+* ℂ), Elliptic.densityOne (down ?_)⟩
      filter_upwards [poly, small] with v poly small σ f
      obtain ⟨a, eq, le⟩ := exists_trace (ℓ := ℓ) (x := (Q v).nextCoeff) (B := ResidueFieldSize v ^ C)
        (by unfold nextCoeff; split; exacts [isIntegral_zero, (small _).1]) (by unfold nextCoeff; split; exacts [by simp, (small _).2])
      refine ⟨n * -a, mod_cast int σ (-a) (by simp [tr, trace_eq_neg_charpoly_nextCoeff (A _ σ), poly σ f, ← eq, nextCoeff_map_eq]), ?_⟩
      simpa [c.normOf_eq, mul_assoc] using mul_le_mul_of_nonneg_left le n.cast_nonneg
  let x i := j.toRingHom.mapMatrix.toMonoidHom.comp (A i)
  refine ⟨j.toRingHom.comp (algebraMap ..), _, isChar_char (x (j.symm.toRingHom.comp e)), by rw [dim_char, Fintype.card_fin],
    fun u m => ⟨_, S.isSystem _, ?_⟩, poly.mono fun v k σ f => ?_⟩
  · rw [show S.char _ = fun σ => j.toRingHom (algebraMap ℚ_[ℓ] _ (char R σ)) from funext fun σ => by simp only [System.char, System.f, char, same]; rfl]
    refine sub ?_
    convert show u ∈ pieces c.k.fixingSubgroup (∑ i, char (x i)) by
      rw [pieces_sum fun i _ => isChar_char (x i)]; exact Multiset.mem_sum.2 ⟨_, Finset.mem_univ _, m⟩
    ext σ
    by_cases h : σ ∈ c.k.fixingSubgroup <;> simp only [char, h, Finset.sum_apply, dite_true, dite_false, Finset.sum_const_zero]
    exact (congrArg trace (blockDiagonal_map _ j (map_zero j))).trans (trace_blockDiagonal _)
  rw [eigen_char]
  exact congrArg roots ((charpoly_map _ j.toRingHom).trans (by rw [k σ f, Polynomial.map_map]; congr; ext; simp))

end SteinbergRankThree.Full
