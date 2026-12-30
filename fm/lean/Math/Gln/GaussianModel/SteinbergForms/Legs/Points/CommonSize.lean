import Gln.GaussianModel.SteinbergForms.Legs.Points.Defs
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Volume

noncomputable section
namespace SteinbergForms.CM
open NumberField Abelian Theta Matrix MeasureTheory
open scoped ComplexOrder Classical

section
variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι}

@[simp] theorem size_of_scale (y : Polarised A) (t) : (y.scale t).size = y.size := by
  simp only [Polarised.size, Polarised.scale_pol, Polarised.scale_Λ, Polarised.scale_weight, Torus.vol_smul, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ]
  field_simp

variable (A) in
theorem exists_cell (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] :
    ∃ S, MeasurableSet S ∧ volume.real S = A.covol Λ ∧ ∀ z, ∃! a : A.lattice Λ, a.1 + z ∈ S := by
  let b := Module.Free.chooseBasis ℤ (A.lattice Λ)
  refine ⟨_, ZSpan.fundamentalDomain_measurableSet (b.ofZLatticeBasis ℝ),
    (ZLattice.covolume_eq_measure_fundamentalDomain _ _ (ZLattice.isAddFundamentalDomain b _)).symm, fun z => ?_⟩
  have := ZSpan.exist_unique_vadd_mem_fundamentalDomain (b.ofZLatticeBasis ℝ) z
  rwa [b.ofZLatticeBasis_span ℝ] at this

end

variable [Datum] {s : Set Col} {g : (Full D)ˣ}

theorem holo_of_fits (f : g ∈ fits s) : Holo s (realMat g.1) := f.elim (· ▸ holo_far _) (holo_of_isDiag s)
theorem pol_of_fits (f : g ∈ fits s) (B) : (polarised s g B).pol = polar s (realMat g.1) := by simp [f]

variable (s g) in
def adelesOverRealSet (S : Set (Ix → ℂ)) : Set (Full D) := {x | coords s (realMat x) ∈ S ∧ x * g.1 ∈ integers}

theorem continuous_coords_realMat : Continuous fun x : Full D => coords s (realMat x) := (coords s).toContinuousLinearEquiv.continuous.comp continuous_realMat

variable (s g) in
theorem exists_volume_slab_eq_mul : ∃ c ≠ 0, ∀ S, MeasurableSet S → volume.real (adelesOverRealSet s g S) = c * volume.real S := by
  obtain ⟨ν, h⟩ : ∃ ν : Measure (Ix → ℂ), ∀ S, MeasurableSet S → ν S = volume (adelesOverRealSet s g S) :=
    have c := (continuous_coords_realMat (s := s)).measurable
    ⟨(volume.restrict {x | x * g.1 ∈ integers}).map _, fun S m => (Measure.map_apply c m).trans (Measure.restrict_apply (c m))⟩
  have real (a) : Adelic.real D ∅ a * g.1 ∈ integers := real_mem_integers (by simp)
  have : ν.IsAddLeftInvariant := (forall_measure_preimage_add_iff ν).1 <| (coords s).surjective.forall.2 fun a S m => by
    rw [h _ m, h _ (measurable_const_add _ m), ← measure_preimage_add _ (Adelic.real D ∅ a) (adelesOverRealSet s g S)]
    congr 1; ext x; simp [adelesOverRealSet, add_mul, add_mem_cancel_left (real a)]
  have : IsFiniteMeasureOnCompacts ν := ⟨fun S k => by
    obtain ⟨N, o, b⟩ := exists_integers_le
    refine (h S k.measurableSet).trans_lt <| (measure_mono fun x (m : x ∈ adelesOverRealSet s g S) => ?_).trans_lt
      ((k.prod (Addr.isCompact_lattice (B := D) (S := ∅) (N := 1))).image
        (f := fun p => Adelic.real D ∅ ((coords s).toContinuousLinearEquiv.symm p.1) + Alg.of FullAdeleRing (N : D)⁻¹ * p.2 * g⁻¹.1) (by fun_prop)).measure_lt_top
    refine ⟨(_, N • (x * g.1 - Adelic.real D ∅ (realMat x) * g.1)), ⟨m.1, realMat_eq_zero.1 (by simp), b _ (sub_mem m.2 (real _))⟩, ?_⟩
    simp only [mul_smul_comm N, ← smul_mul_assoc N, ← map_nsmul (Alg.of FullAdeleRing)]
    simp [o, ← sub_mul]⟩
  have e := Measure.isAddLeftInvariant_eq_smul ν volume
  generalize ν.addHaarScalarFactor volume = c at e
  subst e
  refine ⟨c, fun z => ?_, fun S m => by simp [Measure.real, ← h S m]⟩
  exact (isOpen_integers.preimage (continuous_mul_const g.1)).measure_ne_zero volume ⟨0, by simp⟩
    (by simpa [adelesOverRealSet, NNReal.coe_eq_zero.1 z, Set.preimage] using (h _ .univ).symm)

theorem isAddFundamentalDomain_slab_of_existsUnique {S} (m : MeasurableSet S) (h : ∀ z, ∃! a : (point s).lattice (lattice g), a.1 + z ∈ S) :
    IsAddFundamentalDomain (Alg.of (B := D) FullAdeleRing).toAddMonoidHom.range (adelesOverRealSet s g S) := by
  refine .mk' ((continuous_coords_realMat.measurable m).inter (isOpen_integers.preimage (continuous_mul_const g.1)).measurableSet).nullMeasurableSet fun x => ?_
  have e (a : D) (x : Full D) : coords s (realMat (Alg.of FullAdeleRing a + x)) = (point s).emb a + coords s (realMat x) := by simp [emb_point]
  obtain ⟨a, i⟩ := exists_torsion g (-(x * g.1))
  rw [sub_neg_eq_add, ← add_mul] at i
  obtain ⟨⟨_, b, l, rfl⟩, p, u⟩ := h (coords s (realMat (Alg.of FullAdeleRing a + x)))
  have k (c) : Alg.of FullAdeleRing (c + a) + x ∈ adelesOverRealSet s g S ↔ (point s).emb c + coords s (realMat (Alg.of FullAdeleRing a + x)) ∈ S ∧ c ∈ lattice g := by
    rw [map_add, add_assoc, adelesOverRealSet, Set.mem_ofPred_eq, e, add_mul, add_mem_cancel_right i, mem_lattice]
  refine ⟨⟨_, b + a, rfl⟩, (k b).2 ⟨p, l⟩, ?_⟩
  rintro ⟨_, c, rfl⟩ q
  obtain ⟨c, rfl⟩ := add_right_surjective a c
  obtain rfl : c = b := (point s).emb_injective congr($(u ⟨_, c, ((k c).1 q).2, rfl⟩ ((k c).1 q).1).1)
  rfl

variable (s) in
theorem exists_vol_eq : ∃ C, ∀ g ∈ fits s, (point s).vol (lattice g) (polar s (realMat g.1)) = C * modulus g ^ n := by
  refine ⟨(point s).vol (lattice 1) (diagonalClassOfWeights (period s) 1), fun g f => ?_⟩
  choose c o vol using exists_volume_slab_eq_mul s
  choose S m co u using fun g => exists_cell (point s) (lattice g)
  have : Countable (Alg.of (B := D) FullAdeleRing).toAddMonoidHom.range := (Set.countable_range _).to_subtype
  have cell : c g * (point s).covol (lattice g) = c 1 * (point s).covol (lattice 1) := by
    simp only [← co, ← vol _ _ (m _)]
    exact congrArg ENNReal.toReal ((isAddFundamentalDomain_slab_of_existsUnique (m g) (u g)).measure_eq (isAddFundamentalDomain_slab_of_existsUnique (m 1) (u 1)))
  let P := (toLin' (mulMat s 1 (realMat g.1))).restrictScalars ℝ
  have d : (polar s (realMat g.1)).det.re = |LinearMap.det P| * (diagonalClassOfWeights (period s) 1).det.re := by
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply, abs_of_nonneg (Complex.normSq_nonneg _), ← Complex.re_ofReal_mul,
      Complex.normSq_eq_conj_mul_self, polar, det_mul, det_mul, det_conjTranspose, mul_right_comm]; rfl
  have z : LinearMap.det P ≠ 0 := fun z => (Complex.pos_iff.1 (posDef_polar (holo_of_fits f) (g.isUnit.map realMat)).det_pos).1.ne' (by simp [d, z])
  obtain ⟨Q, q, pos⟩ : ∃ Q : Set (Ix → ℂ), MeasurableSet Q ∧ 0 < volume.real Q := ⟨_, m 1, (co 1).symm ▸ ZLattice.covolume_pos ((point s).lattice (lattice 1)) volume⟩
  have e : (· * g.1) '' adelesOverRealSet s g (P ⁻¹' Q) = adelesOverRealSet s 1 Q := .trans (congrArg _ (Set.ext fun x => by
    simp [adelesOverRealSet, P, mulMat_mulVec (holo_of_fits f)])) (g.mulRight.image_preimage _)
  have ball := congrArg ENNReal.toReal (Addr.volume_mul_right g (adelesOverRealSet s g (P ⁻¹' Q)))
  rw [e, ENNReal.toReal_mul, ← Measure.real, ← Measure.real, vol _ _ q, vol _ _ (P.continuous_of_finiteDimensional.measurable q), measureReal_def _ (_ ⁻¹' _),
    Measure.addHaar_preimage_linearMap _ z, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (pow_pos (modulus_pos g) _).le,
    ← Measure.real, abs_inv] at ball
  field_simp at ball
  apply mul_left_cancel₀ (o 1)
  have (Λ : Submodule ℤ D) (H) : (point s).vol Λ H = (point s).covol Λ * H.det.re := by rw [Torus.vol]; congr!
  rw [this, this, d]
  linear_combination (diagonalClassOfWeights (period s) 1).det.re * ((point s).covol (lattice g) * ball + modulus g ^ n * cell)

theorem prod_weight (s g B) : ∏ k, (polarised s g B).weight k = (modulus g ^ n)⁻¹ := by
  rw [Fintype.prod_prod_type, Fintype.prod_eq_single column fun c h => by simp [h]]; simp

theorem size_polarised (f : g ∈ fits s) (B) : (polarised s g B).size = (polarised s 1 1).size := by
  obtain ⟨C, h⟩ := exists_vol_eq s
  simp only [Polarised.size, prod_weight, pol_of_fits f, pol_of_fits (one_mem _), polarised_Λ, h g f, h 1 (one_mem _),
    mul_inv_cancel_right₀ (pow_pos (modulus_pos _) _).ne']

theorem size_eq (f : g ∈ fits s) (B t) : ((polarised s g B).scale t).size = (polarised s 1 1).size := by rw [size_of_scale, size_polarised f]

end SteinbergForms.CM
