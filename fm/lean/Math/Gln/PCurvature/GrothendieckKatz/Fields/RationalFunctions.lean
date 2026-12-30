import Gln.PCurvature.GrothendieckKatz.Line.Cauchy
import Gln.PCurvature.GrothendieckKatz.Line.Laurent

noncomputable section

open Polynomial
open scoped PowerSeries RatFunc
open scoped Matrix

namespace GrothendieckKatz

namespace RationalFunctions

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section Rings

variable {S T : Type} [CommRing S] [CommRing T]

def IsFundamentalMatrix (D : S → S) (A Z : Matrix ι ι S) : Prop :=
  IsUnit Z.det ∧ Z.map D = Z * A

variable (σ : S →+* T) {D : S → S} {D' : T → T} (hσ : ∀ f, D' (σ f) = σ (D f)) {A Z : Matrix ι ι S}
include hσ

omit [Fintype ι] [DecidableEq ι] in
theorem map_map_comm : (Z.map σ).map D' = (Z.map D).map σ :=
  Matrix.ext fun i j => hσ (Z i j)

theorem iterMatrix_map (m : ℕ) : iterMatrix D' (A.map σ) m = (iterMatrix D A m).map σ := by
  induction m with
  | zero => exact σ.mapMatrix.map_one.symm
  | succ m ih =>
    rw [iterMatrix, iterMatrix, ih, map_map_comm σ hσ, Matrix.map_add σ σ.map_add, Matrix.map_mul]

theorem IsFundamentalMatrix.map (h : IsFundamentalMatrix D A Z) :
    IsFundamentalMatrix D' (A.map σ) (Z.map σ) := by
  constructor
  · rw [← RingHom.mapMatrix_apply, ← σ.map_det]
    exact h.1.map σ
  · rw [map_map_comm σ hσ, h.2, Matrix.map_mul]

theorem IsFundamentalMatrix.of_map [IsLocalHom σ] (hinj : Function.Injective σ)
    (h : IsFundamentalMatrix D' (A.map σ) (Z.map σ)) : IsFundamentalMatrix D A Z := by
  obtain ⟨hdet, hZ⟩ := h
  rw [← RingHom.mapMatrix_apply, ← σ.map_det] at hdet
  rw [map_map_comm σ hσ, ← Matrix.map_mul] at hZ
  exact ⟨isUnit_of_map_unit σ _ hdet, Matrix.map_injective hinj hZ⟩

end Rings

variable {k K L Ω : Type} [Field k] [Field K] [Field L] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]

section Lift

variable [CharZero K] [Algebra k K] [Algebra K L] (σ : K →+* Ω) {D : Derivation k K K}
  {D' : Derivation k Ω Ω} (hσ : ∀ f, D' (σ f) = σ (D f)) (δ : L →+ L)
  (hmul : ∀ f g, δ (f * g) = f * δ g + g * δ f)
  (hδ : ∀ f, δ (algebraMap K L f) = algebraMap K L (D f))
include hσ hmul hδ

theorem exists_differential_lift [Algebra.IsAlgebraic K L] :
    ∃ τ : L →+* Ω, τ.comp (algebraMap K L) = σ ∧ ∀ f, D' (τ f) = τ (δ f) := by
  let _ : Differential K := ⟨D.restrictScalars ℤ⟩
  let _ : Differential L := ⟨Derivation.mk' δ.toIntLinearMap hmul⟩
  let _ : Differential Ω := ⟨D'.restrictScalars ℤ⟩
  let _ : Algebra K Ω := σ.toAlgebra
  have : DifferentialAlgebra K L := ⟨hδ⟩
  have : DifferentialAlgebra K Ω := ⟨hσ⟩
  let τ : L →ₐ[K] Ω := IsAlgClosed.lift
  exact ⟨τ, τ.comp_algebraMap,
    fun f => (Differential.algHom_deriv' τ τ.toRingHom.injective f).symm⟩

theorem exists_fundamental_of_mem (F : IntermediateField K L) [FiniteDimensional K F]
    (hF : ∀ f ∈ F, δ f ∈ F) {A : Matrix ι ι K} {Z : Matrix ι ι L} (hmem : ∀ i j, Z i j ∈ F)
    (hZ : IsFundamentalMatrix δ (A.map (algebraMap K L)) Z) :
    ∃ Y, IsFundamentalMatrix D' (A.map σ) Y := by
  let δ' : F →+ F :=
    .mk' (fun f => ⟨δ f, hF f f.2⟩) fun f g => Subtype.ext (δ.map_add f.1 g.1)
  obtain ⟨τ, rfl, hτ⟩ := exists_differential_lift σ hσ δ' (fun f g => Subtype.ext (hmul f.1 g.1))
    fun f => Subtype.ext (hδ f)
  let Y : Matrix ι ι F := .of fun i j => ⟨Z i j, hmem i j⟩
  have hY : IsFundamentalMatrix δ' (A.map (algebraMap K F)) Y :=
    .of_map (algebraMap F L) (D' := δ) (fun _ => rfl) (algebraMap F L).injective hZ
  exact ⟨Y.map τ, hY.map τ hτ⟩

end Lift

theorem zeroModP_map (σ : K →+* L) {c : ℕ → K} (h : ZeroModP c) : ZeroModP fun p => σ (c p) := by
  obtain ⟨R, p₀, hR, h⟩ := h
  refine ⟨R.map σ.toIntAlgHom, p₀, hR.map _, fun p hle hp => ?_⟩
  obtain ⟨r, hr, e⟩ := h p hle hp
  exact ⟨σ r, ⟨r, hr, rfl⟩, by simp [e]⟩

theorem exists_fg_of_zeroModP [alg : Algebra ℤ K] {κ : Type} [Fintype κ] {c : κ → ℕ → K}
    (h : ∀ i, ZeroModP (c i)) : ∃ (B : Subalgebra ℤ K) (p₀ : ℕ), B.FG ∧
      ∀ p ≥ p₀, p.Prime → ∀ i, ∃ b ∈ B, c i p = p * b := by
  obtain rfl : alg = Ring.toIntAlgebra K := Subsingleton.elim _ _
  choose R p₀ hR h using h
  refine ⟨Finset.univ.sup R, Finset.univ.sup p₀, ?_, fun p hle hp i => ?_⟩
  · exact Finset.sup_induction Subalgebra.fg_bot (fun _ h _ h' => h.sup h') fun i _ => hR i
  · obtain ⟨b, hb, e⟩ := h i p ((Finset.le_sup (Finset.mem_univ i)).trans hle) hp
    exact ⟨b, Finset.le_sup (f := R) (Finset.mem_univ i) hb, e⟩

theorem algebraMap_polynomial (P : k[X]) :
    algebraMap _ (LaurentSeries k) (algebraMap _ (RatFunc k) P) = ((P : k⟦X⟧) : LaurentSeries k) :=
  (RatFunc.coe_coe P).symm

theorem isIntegral_coe {z : k⟦X⟧} (hz : IsAlgebraic k[X] z) :
    IsIntegral (RatFunc k) (z : LaurentSeries k) := by
  refine (hz.ringHom_of_comp_eq (algebraMap k[X] (RatFunc k)) (HahnSeries.ofPowerSeries ℤ k)
    (RatFunc.algebraMap_injective k) (RingHom.ext fun P => ?_)).isIntegral
  refine (algebraMap_polynomial P).trans ?_
  simp [PowerSeries.algebraMap_apply']

theorem exists_rationalSeries {f : RatFunc k} {c : k} (hc : f.denom.eval c ≠ 0) : ∃ g : k⟦X⟧,
    IsRationalSeries g ∧ (g : LaurentSeries k) = algebraMap _ _ (RatFunc.laurent c f) := by
  rw [← taylor_coeff_zero] at hc
  have hunit : IsUnit ((taylor c f.denom : k[X]) : k⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_coe]
    exact hc.isUnit
  obtain ⟨g, hg⟩ := hunit.dvd (a := ((taylor c f.num : k[X]) : k⟦X⟧))
  refine ⟨g, ⟨_, _, hc.isUnit, hg.symm⟩, ?_⟩
  rw [← f.num_div_denom, RatFunc.laurent_div, map_div₀, algebraMap_polynomial,
    algebraMap_polynomial, hg, map_mul,
    mul_div_cancel_left₀ _ (hunit.map (HahnSeries.ofPowerSeries ℤ k)).ne_zero]

theorem exists_regular_point [Infinite k] {κ : Type} [Finite κ] (f : κ → RatFunc k) :
    ∃ c, ∀ i, (f i).denom.eval c ≠ 0 := by
  obtain ⟨c, hc⟩ :=
    (Set.finite_iUnion fun i => finite_setOfPred_isRoot (f i).denom_ne_zero).exists_notMem
  exact ⟨c, fun i hi => hc (Set.mem_iUnion.2 ⟨i, hi⟩)⟩

variable {D : Derivation k (RatFunc k) (RatFunc k)}
  (hD : ∀ f : k[X], D (algebraMap _ _ f) = algebraMap _ _ (derivative f))
include hD

theorem derivation_laurent (c : k) (f : RatFunc k) :
    D (RatFunc.laurent c f) = RatFunc.laurent c (D f) := by
  have hpoly (P : k[X]) :
      D (RatFunc.laurent c (algebraMap _ _ P)) = RatFunc.laurent c (D (algebraMap _ _ P)) := by
    simp only [RatFunc.laurent_algebraMap, hD, taylor_apply, derivative_comp, derivative_X_add_C,
      one_mul]
  rw [← f.num_div_denom]
  simp only [map_div₀, Derivation.leibniz_div, hpoly, smul_eq_mul, map_mul, map_sub, map_pow,
    map_inv₀]

variable {A : Matrix ι ι (RatFunc k)} {a : Matrix ι ι k⟦X⟧}
  (ha : a.map (HahnSeries.ofPowerSeries ℤ k) = A.map (algebraMap _ (LaurentSeries k)))
include ha

theorem isZeroCurvatureSystem_of_zeroModP (hrat : ∀ i j, IsRationalSeries (a i j))
    (h : ∀ i j, ZeroModP fun p => iterMatrix D A p i j) : IsZeroCurvatureSystem a := by
  obtain ⟨B, p₀, hB, hzero⟩ := exists_fg_of_zeroModP fun i : ι × ι => h i.1 i.2
  obtain ⟨R, hR, hcoeff⟩ := exists_fg_coeff hB
  refine ⟨hrat, R, p₀, hR, fun p hle hp i j m => ?_⟩
  obtain ⟨b, hb, e⟩ := hzero p hle hp (i, j)
  refine ⟨_, hcoeff b hb m, ?_⟩
  rw [← LaurentSeries.coeff_coe_powerSeries,
    ← Matrix.map_apply (f := HahnSeries.ofPowerSeries ℤ k) (M := iterMatrix _ a p),
    ← iterMatrix_map (HahnSeries.ofPowerSeries ℤ k) laurent_derivative_coe, ha,
    iterMatrix_map _ (laurent_derivative_ratFunc hD), Matrix.map_apply, e, ← nsmul_eq_mul,
    map_nsmul, HahnSeries.coeff_smul, nsmul_eq_mul]

theorem exists_fundamental_of_regular [CharZero k] (hk : SeriesForm k)
    (hzero : IsZeroCurvatureSystem a) (σ : RatFunc k →+* Ω) {D' : Derivation k Ω Ω}
    (hσ : ∀ f, D' (σ f) = σ (D f)) : ∃ Y, IsFundamentalMatrix D' (A.map σ) Y := by
  obtain ⟨Z, hZ⟩ := exists_fundamental_series a
  let F := IntermediateField.adjoin (RatFunc k)
    (Set.range fun i : ι × ι => HahnSeries.ofPowerSeries ℤ k (Z i.1 i.2))
  have : FiniteDimensional (RatFunc k) F := IntermediateField.finiteDimensional_adjoin <| by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact isIntegral_coe (hk ι a hzero (Z i) (congrFun hZ.2 i) j)
  refine exists_fundamental_of_mem σ hσ (LaurentSeries.derivative k).toAddMonoidHom
    laurent_derivative_mul (laurent_derivative_ratFunc hD) F (fun _ => laurent_derivative_mem F)
    (Z := Z.map (HahnSeries.ofPowerSeries ℤ k))
    (fun i j => IntermediateField.subset_adjoin _ _ ⟨(i, j), rfl⟩) ?_
  rw [← ha]
  exact IsFundamentalMatrix.map _ laurent_derivative_coe hZ

end RationalFunctions

open RationalFunctions in
theorem SeriesForm.exists_fundamental_ratFunc {k Ω : Type} [Field k] [CharZero k] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] {ι : Type} [Fintype ι] [DecidableEq ι] (hk : SeriesForm k)
    (σ : RatFunc k →+* Ω) {D : Derivation k (RatFunc k) (RatFunc k)}
    (hD : ∀ f : k[X], D (algebraMap _ _ f) = algebraMap _ _ (derivative f))
    {D' : Derivation k Ω Ω} (hD' : ∀ f, D' (σ f) = σ (D f)) (A : Matrix ι ι (RatFunc k))
    (h : ∀ a b, ZeroModP fun p => iterMatrix D A p a b) :
    ∃ Z : Matrix ι ι Ω, IsUnit Z.det ∧ Z.map D' = Z * A.map σ := by
  let τ (c : k) : RatFunc k →+* RatFunc k := (RatFunc.laurent c).toRingHom
  have hτ : ∀ c f, D (τ c f) = τ c (D f) := derivation_laurent hD
  obtain ⟨c, hc⟩ := exists_regular_point fun i : ι × ι => A i.1 i.2
  choose a hrat ha using fun i j => exists_rationalSeries (hc (i, j))
  replace ha : (Matrix.of a).map (HahnSeries.ofPowerSeries ℤ k) =
      (A.map (τ c)).map (algebraMap _ (LaurentSeries k)) := Matrix.ext ha
  have hzero := isZeroCurvatureSystem_of_zeroModP hD ha hrat fun i j => by
    simp only [iterMatrix_map (τ c) (hτ c)]
    exact RationalFunctions.zeroModP_map (τ c) (h i j)
  have hA : A.map σ = (A.map (τ c)).map (σ.comp (τ (-c))) := by
    ext i j
    simp [τ, RatFunc.laurent_laurent]
  rw [hA]
  exact exists_fundamental_of_regular hD ha hk hzero _ fun f =>
    (hD' _).trans (congrArg σ (hτ (-c) f))

end GrothendieckKatz
