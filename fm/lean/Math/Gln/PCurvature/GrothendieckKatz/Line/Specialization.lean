import Gln.PCurvature.GrothendieckKatz.Line.Artinian
import Gln.PCurvature.GrothendieckKatz.Line.Rigidity
import Gln.PCurvature.GrothendieckKatz.Line.Algebraization
import Gln.PCurvature.GrothendieckKatz.Line.Regularity
import Gln.PCurvature.GrothendieckKatz.Line.Cauchy

noncomputable section

open Polynomial
open scoped PowerSeries RatFunc
open scoped Matrix

namespace GrothendieckKatz

namespace Specialization

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section Map

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

theorem map_derivative (y : R⟦X⟧) : PowerSeries.map f (PowerSeries.derivative (R := R) y) =
    PowerSeries.derivative (R := S) (PowerSeries.map f y) := by
  ext n
  simp [PowerSeries.coeff_derivative]

theorem map_iterate_derivative (n : ℕ) (y : R⟦X⟧) :
    PowerSeries.map f ((PowerSeries.derivative (R := R))^[n] y) =
      (PowerSeries.derivative (R := S))^[n] (PowerSeries.map f y) :=
  Function.Semiconj.iterate_right (map_derivative f) n y

theorem iterMatrix_map (a : Matrix ι ι R⟦X⟧) (n : ℕ) :
    iterMatrix (PowerSeries.derivative (R := S)) (a.map (PowerSeries.map f)) n =
      (iterMatrix (PowerSeries.derivative (R := R)) a n).map (PowerSeries.map f) := by
  induction n with
  | zero => simp [iterMatrix]
  | succ n ih =>
    refine Matrix.ext fun i j => ?_
    simp [iterMatrix, ih, map_derivative, Matrix.mul_apply]

omit [DecidableEq ι] in
theorem map_solution {a Z : Matrix ι ι R⟦X⟧}
    (hZ : Z.map (PowerSeries.derivative (R := R)) = Z * a) :
    (Z.map (PowerSeries.map f)).map (PowerSeries.derivative (R := S)) =
      Z.map (PowerSeries.map f) * a.map (PowerSeries.map f) := by
  rw [← Matrix.map_mul, ← hZ]
  exact Matrix.ext fun i j => (map_derivative f (Z i j)).symm

variable {f}

theorem isAlgebraic_map (hf : Function.Injective f) {y : R⟦X⟧} (hy : IsAlgebraic R[X] y) :
    IsAlgebraic S[X] (PowerSeries.map f y) := by
  refine hy.ringHom_of_comp_eq (mapRingHom f) (PowerSeries.map f) (map_injective f hf) ?_
  refine RingHom.ext fun P => PowerSeries.ext fun n => ?_
  simp [PowerSeries.algebraMap_apply']

theorem isFuchsianEquation_of_map (hf : Function.Injective f) {ν : ℕ} {Q : R[X]}
    {b : Fin (ν + 1) → R[X]} {y : R⟦X⟧} (hQ : Q.Separable)
    (h : IsFuchsianEquation (Q.map f) (fun j => (b j).map f) (PowerSeries.map f y)) :
    IsFuchsianEquation Q b y where
  monic := monic_of_injective hf h.monic
  separable := hQ
  pos := by simpa only [natDegree_map_eq_of_injective hf] using h.pos
  degree := by simpa only [natDegree_map_eq_of_injective hf] using h.degree
  eq := PowerSeries.map_injective f hf <| by
    simpa only [map_mul, map_pow, map_sum, map_iterate_derivative, polynomial_map_coe] using h.eq

theorem fg_comap (hf : Function.Injective f) {B : Subalgebra ℤ S} (hB : B.FG)
    (h : B ≤ f.toIntAlgHom.range) : (B.comap f.toIntAlgHom).FG :=
  Subalgebra.fg_of_fg_map _ f.toIntAlgHom hf (by rwa [Subalgebra.map_comap_eq_self h])

theorem isZeroCurvatureSystem_of_map (hf : Function.Injective f) {a : Matrix ι ι R⟦X⟧}
    (ha : ∀ i j, IsRationalSeries (a i j)) {B : Subalgebra ℤ S} (hB : B.FG)
    (hBf : B ≤ f.toIntAlgHom.range) {p₀ : ℕ}
    (h : ∀ p ≥ p₀, p.Prime → ∀ i j m, ∃ b ∈ B, PowerSeries.coeff m
      (iterMatrix (PowerSeries.derivative (R := S)) (a.map (PowerSeries.map f)) p i j) = p * b) :
    IsZeroCurvatureSystem a := by
  refine ⟨ha, _, p₀, fg_comap hf hB hBf, fun p hp₀ hp i j m => ?_⟩
  obtain ⟨b, hb, e⟩ := h p hp₀ hp i j m
  obtain ⟨c, rfl⟩ : ∃ c, f c = b := hBf hb
  exact ⟨c, hb, hf (by simpa [iterMatrix_map] using e)⟩

end Map

section SpreadingOut

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

variable (K) in
def largeSubalgebras : Filter (Subalgebra k K) :=
  Filter.atTop.map fun s : Finset K => Algebra.adjoin k (s : Set K)

variable {k} in
theorem exists_finiteType {P : Subalgebra k K → Prop} (h : ∀ᶠ R in largeSubalgebras k K, P R) :
    ∃ R : Subalgebra k K, Algebra.FiniteType k R ∧ P R := by
  obtain ⟨s, hs⟩ := (Filter.eventually_map.1 h).exists
  exact ⟨_, (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset s), hs⟩

theorem eventually_subset (s : Finset K) :
    ∀ᶠ R : Subalgebra k K in largeSubalgebras k K, (s : Set K) ⊆ Set.range (algebraMap R K) :=
  Filter.eventually_map.2 <| (Filter.eventually_ge_atTop s).mono fun _ h x hx =>
    ⟨⟨x, Algebra.subset_adjoin (h hx)⟩, rfl⟩

theorem eventually_polynomial (P : K[X]) :
    ∀ᶠ R : Subalgebra k K in largeSubalgebras k K, ∃ P' : R[X], P'.map (algebraMap R K) = P :=
  (eventually_subset k P.coeffs).mono fun _ h =>
    (mem_lifts P).1 ((lifts_iff_coeffs_subset_range P).2 h)

theorem eventually_separable {Q : K[X]} (hQ : Q.Separable) :
    ∀ᶠ R : Subalgebra k K in largeSubalgebras k K,
      ∃ Q' : R[X], Q'.Separable ∧ Q'.map (algebraMap R K) = Q := by
  obtain ⟨u, v, h⟩ := hQ
  filter_upwards [eventually_polynomial k Q, eventually_polynomial k u, eventually_polynomial k v]
  rintro R ⟨Q, rfl⟩ ⟨u, rfl⟩ ⟨v, rfl⟩
  exact ⟨Q, ⟨u, v, map_injective (algebraMap R K) Subtype.val_injective (by simpa using h)⟩, rfl⟩

theorem eventually_isRationalSeries {y : K⟦X⟧} (hy : IsRationalSeries y) :
    ∀ᶠ R : Subalgebra k K in largeSubalgebras k K,
      ∃ y' : R⟦X⟧, IsRationalSeries y' ∧ PowerSeries.map (algebraMap R K) y' = y := by
  obtain ⟨q, P, hq, h⟩ := hy
  obtain ⟨c, hc⟩ := hq.exists_right_inv
  filter_upwards [eventually_polynomial k q, eventually_polynomial k P, eventually_subset k {c}]
  rintro R ⟨q, rfl⟩ ⟨P, rfl⟩ hR
  obtain ⟨c, rfl⟩ := hR (Finset.mem_coe.2 (Finset.mem_singleton_self c))
  have hq₀ : IsUnit (q.coeff 0) := isUnit_iff_exists_inv.2 ⟨c, Subtype.ext (by simpa using hc)⟩
  have hunit : IsUnit (q : R⟦X⟧) := PowerSeries.isUnit_iff_constantCoeff.2 hq₀
  obtain ⟨y', hy'⟩ : (q : R⟦X⟧) ∣ (P : R⟦X⟧) := hunit.dvd
  refine ⟨y', ⟨q, P, hq₀, hy'.symm⟩, ?_⟩
  rw [polynomial_map_coe, polynomial_map_coe, hy', map_mul] at h
  exact (hunit.map (PowerSeries.map (algebraMap R K))).mul_left_cancel h.symm

theorem eventually_isZeroCurvatureSystem {a : Matrix ι ι K⟦X⟧} (ha : IsZeroCurvatureSystem a) :
    ∀ᶠ R : Subalgebra k K in largeSubalgebras k K, ∃ a' : Matrix ι ι R⟦X⟧,
      IsZeroCurvatureSystem a' ∧ a'.map (PowerSeries.map (algebraMap R K)) = a := by
  obtain ⟨hrat, B, p₀, ⟨s, rfl⟩, hzero⟩ := ha
  filter_upwards [eventually_subset k s, Filter.eventually_all.2 fun i =>
    Filter.eventually_all.2 fun j => eventually_isRationalSeries k (hrat i j)] with R hs h
  choose a' ha' e using h
  obtain rfl : (Matrix.of a').map (PowerSeries.map (algebraMap R K)) = a := Matrix.ext e
  exact ⟨Matrix.of a', isZeroCurvatureSystem_of_map (f := algebraMap R K) Subtype.val_injective ha'
    (Subalgebra.fg_adjoin_finset s) (Algebra.adjoin_le fun _ hx => hs hx) hzero, rfl⟩

end SpreadingOut

section FiniteType

variable {k R : Type} [Field k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]

variable (k) in
theorem finite_quotient_pow (𝔪 : Ideal R) [𝔪.IsMaximal] (N : ℕ) : Module.Finite k (R ⧸ 𝔪 ^ N) := by
  refine (Module.finite_iff_krullDimLE_zero k _).2 (.mk₀ fun P hP => ?_)
  have hle : 𝔪 ≤ P.comap (Ideal.Quotient.mk (𝔪 ^ N)) :=
    Ideal.IsPrime.le_of_pow_le (n := N) (Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _))
  refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _
    (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective) P ?_
  rwa [← Ideal.IsMaximal.eq_of_le ‹_› (Ideal.comap_ne_top _ hP.ne_top) hle]

theorem isAlgebraic_entry [CharZero k] [IsDomain R] (hk : SeriesForm k) {a Z : Matrix ι ι R⟦X⟧}
    (ha : IsZeroCurvatureSystem a) (hdet : IsUnit Z.det)
    (hZ : Z.map (PowerSeries.derivative (R := R)) = Z * a) {ν : ℕ} {Q : R[X]}
    {b : Fin (ν + 1) → R[X]} {i j : ι} (h : IsFuchsianEquation Q b (Z i j)) :
    IsAlgebraic R[X] (Z i j) := by
  have := Algebra.FiniteType.isNoetherianRing k R
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal R
  have hfin := finite_quotient_pow k 𝔪
  obtain ⟨F, _, hF⟩ := exists_field_of_components 𝔪 hfin ha.rational hdet hZ fun N ℓ hℓ l =>
    hk.isAlgebraic_component ha (z := Z l) (congrFun hZ l) (𝔪 ^ N) ℓ hℓ
  exact h.isAlgebraic 𝔪 hfin F fun N ℓ hℓ => hF N ℓ hℓ i j

end FiniteType

theorem exists_algebraic_column {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K]
    [IsAlgClosed K] [Algebra k K] (hk : SeriesForm k) {a : Matrix ι ι K⟦X⟧}
    (ha : IsZeroCurvatureSystem a) (i : ι) : ∃ Z : Matrix ι ι K⟦X⟧, IsUnit Z.det ∧
      Z.map (PowerSeries.derivative (R := K)) = Z * a ∧ ∀ l, IsAlgebraic K[X] (Z l i) := by
  obtain ⟨ν, Q, b, hQb⟩ := ha.exists_fuchsianEquation i
  have hsep : Q.Separable := (hQb 0 (funext fun _ => by simp)).separable
  obtain ⟨R, _, ⟨a, ha', rfl⟩, ⟨Q, hQ, rfl⟩, hb⟩ := exists_finiteType <|
    (eventually_isZeroCurvatureSystem k ha).and <| (eventually_separable k hsep).and <|
      Filter.eventually_all.2 fun j => eventually_polynomial k (b j)
  choose b' hb' using hb
  obtain rfl : (fun j => (b' j).map (algebraMap R K)) = b := funext hb'
  let _ : Algebra ℚ R := ((algebraMap k R).comp (algebraMap ℚ k)).toAlgebra
  obtain ⟨Z, hdet, hZ⟩ := exists_fundamental_series a
  have hf : Function.Injective (algebraMap R K) := Subtype.val_injective
  have hZK := map_solution (algebraMap R K) hZ
  refine ⟨_, ?_, hZK, fun l => isAlgebraic_map hf ?_⟩
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hdet.map _
  · exact isAlgebraic_entry hk ha' hdet hZ <| isFuchsianEquation_of_map hf hQ <|
      hQb (Z.map (PowerSeries.map (algebraMap R K)) l) (congrFun hZK l)

end Specialization

theorem SeriesForm.of_rat (h : SeriesForm ℚ) (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    SeriesForm k := by
  intro ι _ _ a ha z hz i
  obtain ⟨Z, hdet, hZ, halg⟩ := Specialization.exists_algebraic_column h ha i
  obtain ⟨c, rfl⟩ := exists_constants hdet hZ hz
  refine (Subalgebra.algebraicClosure k[X] k⟦X⟧).sum_mem fun l _ => IsAlgebraic.mul ?_ (halg l)
  simpa [PowerSeries.algebraMap_apply'] using isAlgebraic_algebraMap (A := k⟦X⟧) (C (c l))

end GrothendieckKatz
