import Gln.Reciprocity.FontaineMazur.Local.Periods.HodgeTateRange.SemistableNoPoles
import Gln.Reciprocity.FontaineMazur.Local.Periods.HodgeTateRange.Semistable
import Gln.Reciprocity.FontaineMazur.Local.Periods.HodgeTateRange.Tensor
import Gln.Reciprocity.FontaineMazur.Local.Periods.HodgeTateRange.Statement
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.DeRhamLattice

noncomputable section

open PeriodRingTheory Filter Topology Polynomial Matrix TensorProduct FontaineMazurTheory.Character Science.ChevalleyTensorSemisimple
open FontaineMazurTheory.DeRham.Kummer (action positive CoefficientsIn)
open FontaineMazurTheory.Traces.Galois (inclusion isOpenEmbedding_inclusion)

namespace FontaineMazurTheory.Local.Periods.Range

set_option synthInstance.maxHeartbeats 200000

variable {ℓ r w : ℕ} [Fact ℓ.Prime]

local notation "𝕜" => PadicAlgCl ℓ

theorem semisimple_dual {A : Type} [Group A] {ρ : A →* Matrix (Fin r) (Fin r) 𝕜}
    (ss : (ofMatrix ρ).IsSemisimpleRepresentation) (χ : A →* 𝕜) :
    (ofMatrix (Monodromy.dual ρ χ)).IsSemisimpleRepresentation :=
  semisimple_of_equiv (Semisimple.dual ss) (dotProductEquiv 𝕜 (Fin r)).symm Function.surjective_id χ fun a v => by
    obtain ⟨y, rfl⟩ := (dotProductEquiv 𝕜 (Fin r)).surjective v
    have : (ofMatrix ρ).dual (id a) (dotProductEquiv 𝕜 _ y) = dotProductEquiv 𝕜 _ (y ᵥ* ρ a⁻¹) :=
      LinearMap.ext fun x => dotProduct_mulVec y (ρ a⁻¹) x
    rw [this]
    simp [smul_mulVec, mulVec_transpose]

theorem exists_map_of_column {k R V : Type} [CommRing k] [CommRing R] [Algebra k R] [AddCommGroup V] [Module k V]
    {m : ℕ} (p : V →ₗ[k] Fin m → k) (s : R[X]) (A : Fin m → R[X]) : ∃ (d : ℕ) (D : V →ₗ[k] R[X]),
    (∀ x, (D x).natDegree ≤ d) ∧ (∀ x, D x = ∑ a, p x a • (s * A a)) ∧
    ∀ (α : R[X] →ₐ[k] R[X]) (M : Matrix (Fin m) (Fin m) k) (c₁ c₂ c₃ : k) x y,
      (∀ a, ∑ b, M a b • α (A b) = c₁ • A a) → (c₂ • p y) ᵥ* M = p x → α s = c₃ • s →
      α (D x) = (c₁ * (c₂ * c₃)) • D y := by
  obtain ⟨d, hd⟩ := Finite.exists_le fun a => (s * A a).natDegree
  refine ⟨d, Fintype.linearCombination k (s * A ·) ∘ₗ p, fun x =>
    natDegree_sum_le_of_forall_le .univ (fun a => p x a • (s * A a)) fun a _ => (natDegree_smul_le ..).trans (hd a),
    fun _ => rfl, fun α M c₁ c₂ c₃ x y hA hp hs => ?_⟩
  simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, ← hp, vecMul, dotProduct, map_sum, map_smul,
    map_mul, Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mul_smul, ← mul_smul_comm (M a _), ← Finset.smul_sum, ← Finset.mul_sum, hA, hs]
  simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def (A := R[X]), map_mul]
  ring

theorem mem_of_columns {k R B : Type} [CommRing k] [CommRing R] [Field B] [Algebra k R] [Algebra k B]
    {S : Subalgebra k B} (f : R →ₐ[k] B) (mem : ∀ x, f x ∈ S) {m : ℕ} {t s : R} (ne : f t ≠ 0) {A : Fin m → Fin m → R}
    {u c : Fin m → B} {p : Fin m → k} (hc : ∀ j, c j ∈ S) (eq : ∀ a, f t * u a = ∑ j, f (A a j) * c j)
    (dvd : ∀ j, t ∣ ∑ a, p a • (s * A a j)) : f s * ∑ a, p a • u a ∈ S := by
  choose y hy using dvd
  convert S.sum_mem (t := .univ) fun j _ => S.mul_mem (mem (y j)) (hc j)
  refine mul_left_cancel₀ ne ?_
  conv_rhs => simp only [Finset.mul_sum, ← mul_assoc, ← map_mul, ← hy, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm, mul_left_comm]
  simp only [Finset.mul_sum, mul_smul_comm, eq, Finset.smul_sum, map_smul, map_mul, smul_mul_assoc, mul_assoc]

section

variable {Ω K : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] [Field K] [NumberField K] [Algebra K Ω]
  [IsGalois K Ω] (e : Ω →+* PadicAlgCl ℓ)

def IsLocalCoefficient (f : Gal(Ω/K) → ℚ_[ℓ]) : Prop := ∃ F ∈ deRhamFunctions ℓ,
  (∀ g σ, inclusion Ω K σ = restrict e g → F g = f σ) ∧ ∀ g, restrict e g ∉ (inclusion Ω K).range → F g = 0

variable {e} in
theorem IsLocalCoefficient.inv {f : Gal(Ω/K) → ℚ_[ℓ]} (h : IsLocalCoefficient e f) :
    IsLocalCoefficient e fun σ => f σ⁻¹ := by
  obtain ⟨F, mem, inside, outside⟩ := h
  exact ⟨_, inv_mem_deRhamFunctions F mem, fun g σ h => inside _ _ (by rw [map_inv, map_inv, h]),
    fun g h => outside _ (by rwa [map_inv, inv_mem_iff])⟩

theorem isLocalCoefficient {ρ : Gal(Ω/K) →* GL (Fin r) 𝕜} (hρ : Continuous ρ) (co : CoefficientsIn (ℓ := ℓ) ⊤ ρ)
    (φ : Module.Dual ℚ_[ℓ] (Fin r → 𝕜)) (v) : IsLocalCoefficient e fun σ => φ ((ρ σ).val *ᵥ v) := by
  have hi := isOpenEmbedding_inclusion (Ω := Ω) (K := K)
  obtain ⟨f, cont, inside, outside⟩ : ∃ f : Gal(Ω/ℚ) → ℚ_[ℓ], Continuous f ∧
      (∀ σ, f (inclusion Ω K σ) = φ ((ρ σ).val *ᵥ v)) ∧ ∀ x ∉ (inclusion Ω K).range, f x = 0 :=
    ⟨_, continuous_extend_zero hi (continuous_coefficient hρ φ v), hi.injective.extend_apply _ _,
      fun x => Function.extend_apply' _ _ _⟩
  have := DeRham.Kummer.mem_deRham.1 (co.extend_mem le_top φ v inside outside 1) e
  simp only [DeRham.Kummer.mem_admissibleAlong, mul_one, show DeRham.Kummer.decomposition e = restrict e from rfl] at this
  exact ⟨fun g => f (restrict e g), mem_deRhamFunctions.2 ⟨cont.comp (isInducing_restrict e).continuous, this⟩,
    fun g σ h => by simp only [← h, inside], fun g => outside _⟩

variable [Inputs.EllipticCurves]

set_option maxHeartbeats 800000 in
theorem pow_mul_mem_positive (a b : ℕ) {ρ : Gal(Ω/K) →* Matrix (Fin r) (Fin r) 𝕜}
    (ss : (ofMatrix ρ).IsSemisimpleRepresentation) (ar : Monodromy.IsArithmeticRep (inclusion Ω K) (a + b) ρ)
    (D₀ : (Fin r → 𝕜) →ₗ[ℚ_[ℓ]] DeRhamPeriods ℓ) (finite : FiniteDimensional ℚ_[ℓ] (LinearMap.range D₀))
    (hD : ∀ g σ, inclusion Ω K σ = restrict e g → ∀ x, action ℓ g (D₀ x) = D₀ (chi g ^ a • ρ σ *ᵥ x))
    (coeff : ∀ x (φ : DeRhamPeriods ℓ →ₗ[ℚ_[ℓ]] ℚ_[ℓ]), ∃ f, IsLocalCoefficient e f ∧
      ∀ g σ, inclusion Ω K σ = restrict e g → φ (action ℓ g⁻¹ (D₀ x)) = f σ) (x) :
    deRhamFontainePeriod ℓ ^ b * D₀ x ∈ positive ℓ := by
  have hi := isOpenEmbedding_inclusion (Ω := Ω) (K := K)
  let H := (inclusion Ω K).range.comap (restrict e)
  have isOpen : IsOpen (H : Set (GalK ℚ_[ℓ])) := hi.isOpen_range.preimage (isInducing_restrict e).continuous
  have := H.quotient_finite_of_isOpen isOpen
  have := H.finiteIndex_of_finite_quotient
  obtain ⟨m, R, u, p, hR, hu, hp⟩ := exists_matrix_of_stable (action ℓ) (right_mem_deRhamFunctions (ℓ := ℓ))
    inv_mem_deRhamFunctions H (LinearMap.range D₀) (by rintro g ⟨σ, h⟩ _ ⟨x, rfl⟩; exact ⟨_, (hD g σ h x).symm⟩) <| by
    rintro _ ⟨x, rfl⟩ φ
    obtain ⟨f, ⟨F, mem, inside, outside⟩, hf⟩ := coeff x φ
    suffices F = (H : Set _).indicator fun g => φ (action ℓ g⁻¹ (D₀ x)) from this ▸ mem
    ext g
    by_cases h : g ∈ (H : Set _)
    · rw [Set.indicator_of_mem h]
      obtain ⟨σ, h⟩ := h
      rw [hf g σ h, inside g σ h]
    · rw [Set.indicator_of_notMem h, outside g h]
  replace hp x := hp (D₀ x) ⟨x, rfl⟩
  obtain ⟨N, A, c, hc, eq, inv⟩ := exists_semistable R hR hu
  rw [← (hp x).1, ← toDeRham_twoPiI]
  rw [← toDeRham_twoPiI] at eq
  refine mem_of_columns (toDeRham ℓ) (fun f => by rw [toDeRham_apply]; exact toB_mem _)
    (by rw [toDeRham_twoPiI]; exact pow_ne_zero N (deRhamFontainePeriod_ne_zero (ℓ := ℓ))) hc eq fun j => ?_
  obtain ⟨d, D, deg, apply, equivariant⟩ := exists_map_of_column (p ∘ₗ D₀) (C (twoPiI ℓ ^ b)) (A · j)
  simp only [LinearMap.comp_apply] at apply equivariant
  rw [← apply]
  refine dvd_of_isArithmeticRep e hi.injective ss ar N D deg ?_ x
  filter_upwards [inv, isOpen.mem_nhds H.one_mem] with g hg ⟨σ, h⟩
  refine ⟨σ, h, fun x => ?_⟩
  rw [pow_add, pow_add]
  refine equivariant (polynomialGaloisAction g) (R g) _ _ _ x _ (hg · j) ?_ ?_
  · rw [← (hp x).2 g, hD g σ h, D₀.map_smul, p.map_smul]
  · rw [polynomialGaloisAction_C, smul_pow', smul_twoPiI_chi, _root_.smul_pow, smul_C]

variable {ρ : Gal(Ω/K) →* GL (Fin r) (PadicAlgCl ℓ)}

variable (ρ) in
def IsInvariant (d : DeRhamPeriods ℓ ⊗[ℚ_[ℓ]] (Fin r → 𝕜)) : Prop := ∀ g σ, inclusion Ω K σ = restrict e g →
  TensorProduct.map (action ℓ g).toAlgHom.toLinearMap ((ρ σ).val.mulVecLin.restrictScalars ℚ_[ℓ]) d = d

variable (hρ : Continuous ρ) (co : CoefficientsIn (ℓ := ℓ) ⊤ ρ)
  (ss : (ofMatrix ((Units.coeHom _).comp ρ)).IsSemisimpleRepresentation)
  (ar : Monodromy.IsArithmeticRep (inclusion Ω K) w ((Units.coeHom _).comp ρ))

include hρ co ss ar

set_option maxHeartbeats 800000 in
theorem exists_eq_sum_toB {d} (inv : IsInvariant e ρ d) :
    ∃ (n : ℕ) (a : Fin n → DeRhamPeriodRingPlus₂ ℓ (PadicAlgClosureIntegers₄ ℓ)) (v : Fin n → Fin r → 𝕜), d = ∑ i, toB ℓ _ (a i) ⊗ₜ v i := by
  obtain ⟨κ, _, vector, ⟨n, φ, v, sum⟩, equivariant⟩ := exists_contraction d
  have hκ g σ h φ : action ℓ g (κ (φ ∘ₗ (ρ σ).val.mulVecLin.restrictScalars ℚ_[ℓ])) = κ φ :=
    equivariant (action ℓ g).toAlgHom _ (inv g σ h) φ
  let Φ (ψ : 𝕜 →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) := (dotProductBilin ℚ_[ℓ] ℚ_[ℓ] (m := Fin r) (A := 𝕜)).compr₂ ψ
  have hΦ ψ x y : Φ ψ x y = ψ (x ⬝ᵥ y) := rfl
  clear_value Φ
  have key ψ x : κ (Φ ψ x) ∈ positive ℓ := by
    have := pow_mul_mem_positive e w 0 (semisimple_dual ss _) (ar.dual (isTate_inverseCyclotomic Ω ℓ)) (κ ∘ₗ Φ ψ)
      (Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range (Φ ψ) κ)) (fun g σ h x => ?_) (fun x χ => ?_) x
    · rwa [pow_zero, one_mul] at this
    · rw [LinearMap.comp_apply, LinearMap.comp_apply]
      refine .trans (congrArg (fun φ => action ℓ g (κ φ)) (LinearMap.ext fun y => ?_)) (hκ g σ h _)
      rw [Monodromy.dual_apply, MonoidHom.pow_apply, MonoidHom.comp_apply, h, inverseCyclotomic_restrict, ← RingHom.map_pow,
        algebraMap_smul, smul_mulVec, inv_pow, smul_inv_smul₀ (pow_ne_zero _ (chi_ne_zero g)), mulVec_transpose]
      simp [hΦ, ← dotProduct_mulVec]
    · obtain ⟨y, hy⟩ := vector χ
      refine ⟨_, isLocalCoefficient e hρ co (Φ ψ x) y, fun g σ h => ?_⟩
      rw [LinearMap.comp_apply, ← hκ g σ h, ← AlgEquiv.mul_apply, ← MonoidHom.map_mul, inv_mul_cancel,
        MonoidHom.map_one, AlgEquiv.one_apply, hy]
      rfl
  have all φ : κ φ ∈ positive ℓ := by
    have : φ = ∑ i, Φ (φ ∘ₗ LinearMap.single ℚ_[ℓ] (fun _ => 𝕜) i) (Pi.single i 1) := LinearMap.ext fun y => by
      simp [hΦ, ← map_sum φ, Finset.univ_sum_single]
    rw [this, map_sum]
    exact (positive ℓ).sum_mem fun i _ => key ..
  have mem i : ∃ a, toB ℓ (PadicAlgClosureIntegers₄ ℓ) a = κ (φ i) := all (φ i)
  choose a ha using mem
  exact ⟨n, a, v, by simpa only [ha] using sum⟩

set_option maxHeartbeats 800000 in
theorem sum_toB_eq_zero {S} (span : Submodule.span (DeRhamPeriods ℓ) S = ⊤) (inv : ∀ d ∈ S, IsInvariant e ρ d) {n : ℕ}
    {a : Fin n → DeRhamPeriodRingPlus₂ ℓ (PadicAlgClosureIntegers₄ ℓ)} {v : Fin n → Fin r → 𝕜} (ha : ∀ i, a i ∈ fil ℓ _ (w + 1))
    (mem : ∑ i, toB ℓ _ (a i) ⊗ₜ v i ∈ S) : ∑ i, toB ℓ _ (a i) ⊗ₜ[ℚ_[ℓ]] v i = 0 := by
  by_contra ne
  obtain ⟨D, one, equivariant⟩ := exists_coordinate span mem ne
  obtain ⟨P, _, fix, comm⟩ := exists_projection hρ v
  have hD g σ (h : inclusion Ω K σ = restrict e g) x : action ℓ g ((D ∘ₗ P) x) = (D ∘ₗ P) ((ρ σ).val *ᵥ x) := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, comm]
    exact equivariant (action ℓ g).toAlgHom _ (fun d hd => inv d hd g σ h) (P x)
  have key := pow_mul_mem_positive e 0 w ss (by rwa [zero_add]) (D ∘ₗ P) (by rw [LinearMap.range_comp]; infer_instance)
    (fun g σ h x => by rw [pow_zero, one_smul, hD g σ h]; rfl) fun x φ =>
    ⟨_, (isLocalCoefficient e hρ co (φ ∘ₗ D ∘ₗ P) x).inv, fun g σ h => by
      rw [hD g⁻¹ σ⁻¹ (by rw [map_inv, map_inv, h])]; rfl⟩
  refine (irreducible_twoPiI (ℓ := ℓ)).not_isUnit <| isUnit_of_sum_eq_one (toB_injective (ℓ := ℓ)) (w := w)
    (fun i => ?_) (fun i => ?_) one
  · have := ha i
    rwa [fil_eq_pow (PadicComplexCompletion ℓ), Periods.fil_eq_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
  · have := key (v i)
    rwa [LinearMap.comp_apply, fix, deRhamFontainePeriod] at this

end

variable [Inputs.EllipticCurves]

attribute [local instance high] DivisionRing.toRatAlgebra in
set_option maxHeartbeats 800000 in
theorem weights_of_isArithmeticRep {F : Type} [Field F] [NumberField F] {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) 𝕜}
    (hρ : Continuous ρ) (ss : (ofMatrix ((Units.coeHom _).comp ρ)).IsSemisimpleRepresentation)
    (ar : Monodromy.IsArithmeticRep (inclusion (AlgebraicClosure F) F) w ((Units.coeHom _).comp ρ)) (h : IsDeRham ρ) :
    HasNonnegativeWeights ρ ∧ HasWeightsAtMost ρ w := by
  have := Monodromy.isGalois_rat F (AlgebraicClosure F)
  have comm {e : AlgebraicClosure F →+* 𝕜} {g σ} (h : inclusion (AlgebraicClosure F) F σ = restrict e g) x :
      e (σ x) = g (e x) := by rw [← restrict_apply, ← h]; rfl
  refine ⟨fun e => top_unique ((h e).ge.trans (Submodule.span_mono fun d hd => ⟨?_, hd⟩)), ?_⟩
  · exact exists_eq_sum_toB e hρ h.coefficientsIn ss ar fun g σ h =>
      hd g σ (action ℓ g).toAlgHom (comm h) (DeRham.Kummer.isLift_action g)
  · rintro e _ ⟨n, a, v, ha, rfl⟩ inv
    exact sum_toB_eq_zero e hρ h.coefficientsIn ss ar (h e) (fun d hd g σ h =>
      hd g σ (action ℓ g).toAlgHom (comm h) (DeRham.Kummer.isLift_action g)) ha inv

open Euler Traces.Galois in
theorem _root_.FontaineMazurTheory.hodgeTateRange : HodgeTateRangeForPureRepresentations := by
  intro F E _ _ _ _ ℓ hℓ j w r ρ S P hρ polynomials integral pure ss
  let _ : Algebra ℚ (AlgebraicClosure F) := DivisionRing.toRatAlgebra
  have := Monodromy.isGalois_rat F (AlgebraicClosure F)
  exact weights_of_isArithmeticRep hρ (semisimple_iff.2 ss)
    ⟨_, _, HasPolynomials.isArithmetic polynomials hρ integral fun 𝔭 out e α root => by
      rw [pure 𝔭 out e α root, ← pow_residueDegree, Real.sqrt_eq_rpow, Nat.cast_pow,
        ← Real.rpow_natCast_mul (by positivity), ← Real.rpow_mul_natCast (by positivity)]
      congr 1; push_cast; ring, extendedTrace_inclusion ρ⟩

end FontaineMazurTheory.Local.Periods.Range
