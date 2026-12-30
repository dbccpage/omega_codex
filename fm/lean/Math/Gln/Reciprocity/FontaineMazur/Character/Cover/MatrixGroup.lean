import Gln.Reciprocity.FontaineMazur.Character.Compact.CauchyEquality
import Gln.Reciprocity.FontaineMazur.Cover.SheetGroup
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.Defs

open MeasureTheory Function
open scoped Matrix

namespace FontaineMazurTheory.Character

open Compact

theorem exists_realMatrices (n : ℕ) : ∃ (m : ℕ) (Φ : Matrix (Fin n) (Fin n) ℂ →ₐ[ℝ] Matrix (Fin m) (Fin m) ℝ),
    Injective Φ ∧ ∀ A, Φ Aᴴ = (Φ A)ᵀ := by
  let e := (Matrix.compAlgEquiv (Fin n) (Fin 2) ℝ ℝ).trans (Matrix.reindexAlgEquiv ℝ ℝ finProdFinEquiv)
  let L := Algebra.leftMulMatrix Complex.basisOneI
  have star (z : ℂ) (a b) : L (star z) a b = L z b a := by
    simp only [L, Algebra.leftMulMatrix_complex]
    fin_cases a <;> fin_cases b <;> simp
  refine ⟨_, e.toAlgHom.comp L.mapMatrix, fun A B h => ?_, fun A => Matrix.ext fun _ _ => star ..⟩
  exact Matrix.map_injective (Algebra.leftMulMatrix_injective Complex.basisOneI) (e.injective h)

variable {K Q ι : Type} [Group K] [Monodromy.CompactGroup K] [Group Q]

theorem exists_translationMatrices (V : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ V] (continuous : ∀ h ∈ V, Continuous h)
    (stable : ∀ h ∈ V, ∀ g, (fun x => h (g * x)) ∈ V) : ∃ (n : ℕ) (U : K →* Matrix (Fin n) (Fin n) ℂ),
      Continuous U ∧ (∀ g, U g⁻¹ = (U g)ᴴ) ∧ ∀ h ∈ V, h.FactorsThrough U := by
  obtain ⟨n, e, -, mem, orthonormal, expand⟩ := exists_orthonormal volume V continuous
  have cont (j) := continuous _ (mem j)
  let U (g : K) : Matrix (Fin n) (Fin n) ℂ := .of fun j l => dot volume (fun x => e j (g * x)) (e l)
  have move (j g x) : e j (g * x) = ∑ l, U g j l * e l x := expand _ (stable _ (mem j) g) x
  refine ⟨n, ⟨⟨U, ?_⟩, fun g g' => ?_⟩, continuous_matrix fun j l => ?_, fun g => ?_, fun h hh a b (eq : U a = U b) => ?_⟩
  · ext j l
    simp [U, orthonormal, Matrix.one_apply]
  · ext j l
    have : (fun x => e j (g * g' * x)) = ∑ i, U g j i • fun x => e i (g' * x) := by
      ext x
      simpa [mul_assoc] using move j g (g' * x)
    refine (congrArg (dot volume · (e l)) this).trans ?_
    rw [dot_sum_left (fun i => Continuous.const_smul (by fun_prop) _) (cont l)]
    exact Finset.sum_congr rfl fun i _ => dot_smul_left _
  · have := continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun g x : K => e j (g * x) * starRingEnd ℂ (e l x)) (by fun_prop) isCompact_univ
    rwa [Measure.restrict_univ] at this
  · ext j l
    exact (dot_translate g).trans conj_dot.symm
  · rw [expand h hh a, expand h hh b, ← mul_one a, ← mul_one b]
    simp only [move, eq]

theorem exists_sheetGroup_factorsThrough [Finite ι] {f : ι → K → ℂ} (continuous : ∀ i, Continuous (f i))
    (few : ∀ i, FiniteDimensional ℂ (translates (f i))) :
    ∃ (H : Type) (_ : Group H) (_ : SheetGroup H) (r : K →* H), Continuous r ∧ Surjective r ∧ ∀ i, (f i).FactorsThrough r := by
  obtain ⟨n, U, cont, unitary, factors⟩ := exists_translationMatrices (⨆ i, translates (f i))
    (fun h mem => Submodule.iSup_induction _ (motive := Continuous) mem (fun i _ => continuous_of_mem (continuous i))
      continuous_const fun _ _ => .add)
    fun h mem g => (iSup_le fun i h mem => Submodule.mem_iSup_of_mem i (translate_mem_of_mem mem g) :
      ⨆ i, translates (f i) ≤ (⨆ i, translates (f i)).comap (LinearMap.funLeft ℂ ℂ (g * ·))) mem
  obtain ⟨m, Φ, injective, transpose⟩ := exists_realMatrices n
  let ρ := Φ.toMonoidHom.comp (QuotientGroup.lift U.ker U le_rfl)
  let _ := borel (K ⧸ U.ker)
  have : BorelSpace (K ⧸ U.ker) := ⟨rfl⟩
  refine ⟨K ⧸ U.ker, _, .ofRep ρ ?_ ?_ ?_, QuotientGroup.mk' _, continuous_quot_mk, QuotientGroup.mk'_surjective _,
    fun i a b eq => factors _ (Submodule.mem_iSup_of_mem i (self_mem_translates _))
      (congrArg (QuotientGroup.lift U.ker U le_rfl) eq)⟩
  · exact QuotientGroup.forall_mk.2 fun g => (congrArg Φ (unitary g)).trans (transpose _)
  · exact (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (Φ.toLinearMap.continuous_of_finiteDimensional.comp cont)
  · refine (injective_iff_map_eq_one ρ).2 (QuotientGroup.forall_mk.2 fun g h => ?_)
    exact (QuotientGroup.eq_one_iff g).2 (injective (h.trans (map_one Φ).symm))

theorem exists_sheetGroup {π : K →* Q} (isOpen : IsOpen (π.ker : Set K)) {s : Set ι} (finite : s.Finite) {f : ι → K → ℂ}
    (continuous : ∀ i ∈ s, Continuous (f i)) (few : ∀ i ∈ s, FiniteDimensional ℂ (translates (f i))) :
    ∃ (H : Type) (_ : Group H) (_ : SheetGroup H) (r : K →* H) (π' : H →* Q) (f' : ι → H → ℂ),
      Continuous r ∧ Function.Surjective r ∧ IsOpen (π'.ker : Set H) ∧ (∀ k, π' (r k) = π k) ∧
      ∀ i ∈ s, Continuous (f' i) ∧ (∀ k, f' i (r k) = f i k) ∧
        Module.rank ℂ (translates (f' i)) ≤ Module.rank ℂ (translates (f i)) := by
  classical
  have := finite.to_subtype
  have := π.ker.quotient_finite_of_isOpen isOpen
  have := QuotientGroup.discreteTopology isOpen
  let δ (x : K ⧸ π.ker) : ℂ := if x = 1 then 1 else 0
  have : FiniteDimensional ℂ (translates fun k : K => δ k) :=
    Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (LinearMap.funLeft ℂ ℂ ((↑) : K → K ⧸ π.ker)))
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun g => ⟨fun x => δ (g * x), rfl⟩))
  obtain ⟨H, _, _, r, cont, onto, factors⟩ := exists_sheetGroup_factorsThrough
    (f := fun i : Option s => i.elim (fun k : K => δ k) (f ·))
    (Option.rec ((continuous_of_discreteTopology (f := δ)).comp continuous_quot_mk) fun i => continuous i i.2)
    (Option.rec this fun i => few i i.2)
  have quotient := cont.isClosedMap.isQuotientMap cont onto
  have le : r.ker ≤ π.ker := fun k hk => by simpa [δ] using factors none (Eq.trans hk r.map_one.symm)
  obtain ⟨π', eq⟩ : ∃ π' : H →* Q, ∀ k, π' (r k) = π k := ⟨r.liftOfSurjective onto ⟨π, le⟩, by simp⟩
  refine ⟨H, ‹_›, ‹_›, r, π', fun i => extend r (f i) 0, cont, onto, quotient.isOpen_preimage.1 ?_, eq, fun i hi => ?_⟩
  · convert isOpen using 1
    ext k
    simp [eq]
  have apply (k) : extend r (f i) 0 (r k) = f i k := (factors (some ⟨i, hi⟩)).extend_apply 0 k
  refine ⟨quotient.continuous_iff.2 ((continuous i hi).congr fun k => (apply k).symm), apply, ?_⟩
  rw [← rank_map_eq (LinearMap.funLeft_injective_of_surjective ℂ ℂ r onto)]
  refine Submodule.rank_mono ((Submodule.map_span_le ..).2 (Set.forall_mem_range.2 (onto.forall.2 fun g => ?_)))
  convert translate_mem (f i) g using 1
  ext x
  rw [LinearMap.funLeft_apply, ← map_mul]
  exact apply _

end FontaineMazurTheory.Character
