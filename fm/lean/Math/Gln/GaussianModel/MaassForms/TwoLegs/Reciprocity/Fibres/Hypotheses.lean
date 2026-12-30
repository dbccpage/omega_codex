import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.Fibres.Constancy
import Gln.GaussianModel.MaassForms.RichFields.AmbientField
import Gln.GaussianModel.Foundations.Motives.Conductors.Main
import Gln.GaussianModel.Foundations.Motives.Arithmetic.FrobeniusInertia
import Gln.GaussianModel.Foundations.Moduli.ProperCover.Main

noncomputable section
namespace Maass.Legs.ReciprocityClassField.Fibres
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Set Rules Frozen Motives.Conductors
open GaussianFoundations.Crossings (intervalSlab)

variable {L : Lin} [World L] {Z Z' : GaussianFoundations.Flow}

theorem exists_swaps [Integers.Large L] {Θ : Integers.Theta L} (N : Integers.Cover Θ Z) : ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L')
    (R : Integers.Realisation N L'), (Moduli.fieldOfConstants R.curve.C).Swaps (field R.curve) := by
  obtain ⟨L', _, _, _, R, swaps⟩ := Integers.Proper.exists_symmetric N
  obtain ⟨A, -, code⟩ := R.code
  have le : field R.curve ≤ old (Moduli.fieldOfConstants R.curve.C) := R.curve.alg_le (old _).closed (le_baseConstantPart (k := Moduli.fieldOfConstants R.curve.C))
    fun g z => (old _).perm_mem g (code z ▸ (Integers.rich (le_refl (Integers.constants L))).compatible_with_map (k' := Moduli.fieldOfConstants R.curve.C)
      (R.ext.toFieldEmbedding.toPartialFieldEmb ⊤) le_top (fun _ _ _ => R.const) trivial (exchangeable_of_constants_le le_rfl (N.act z A)))
  exact ⟨L', _, _, _, R, fun g T n f _ _ _ a => swaps_baseConstants swaps g T n f (le a)⟩

variable [Sheaves L] [Places L] {c : GaussianFoundations.Curve L Z} {c' : GaussianFoundations.Curve L Z'} {q : Motives.Onto Z Z'}

theorem k9_of_matches {γ : Z →ₜ* Motives.GalQ} (m : Matches γ c) (h : Subcurve c c' q) (a : c'.Arithmetic) (F : IntermediateField ℚ Motives.Qbar)
    [NumberField F] [IsGalois ℚ F] (ker : ∀ z, Z.pos z = 0 → γ z ∈ F.fixingSubgroup → q z = 1) (p : Nat.Primes) (unramified : ¬(p.1 : ℤ) ∣ NumberField.discr F) :
    K9 c' p := by
  have := Crossings.arith a
  have : ∃ᵐ v, c'.ord p v ≠ 0 := MeasureTheory.frequently_ae_ne_zero_of_integral_ne_zero (by simp [c'.integral_ord])
  obtain ⟨v, n, l, kills, frob⟩ := (this.and_eventually ((c'.ord_pos_iff p).and ((Crossings.ae_kills c' p).and (AllPrimes.out m)))).exists
  replace n := (c'.ord_nonneg p v).lt_of_ne' n
  refine ⟨v, l.1 n, fun u per zero => ?_, fun r pos k wide => ?_⟩
  · obtain ⟨z, stab, rfl⟩ := (h.mem_periods (c.place v)).1 per
    have len := (h.hasLength (c.place v)).1 (l.1 n)
    rw [q.pos_hom] at zero
    exact ker z zero ((Motives.inertia_le_iff_not_dvd F p.2).2 unramified ((frob p p.2 len).inertia len stab zero))
  suffices H : (c'.place v).const.range (c'.place v (c'.K k (intervalSlab Z' r 0 (Real.log p)))) from H.imp fun C e => ⟨c'.C.neutral e.1, e.2⟩
  refine ((c'.place v).const.closed_range c'.closed_const _).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
  refine ⟨c'.place v (c'.σ.van k ((r * Real.log p + ε / 2) • c'.ord p)), ⟨_, c'.σ.vanLaws.const .., rfl⟩, ?_⟩
  have log := Integers.log_prime_pos p
  have := (Graphs.excess_val_le_excessAt ..).trans (Crossings.excTo_eq_zero.1 (kills n (r * Real.log p + ε / 2) r 0 _ pos.le (by simpa) (zero_add _).ge k wide) 0
    (by simp [e, n])).le
  rw [dist_comm, dist_eq_two_mul_excess, c'.place_apply, c'.place_apply, Spec.rk_eq, Spec.rk_eq, c'.rk_K (Crossings.isProfile_band pos.le), ← mass,
    max_eq_left (sub_nonneg.2 wide.le), Crossings.mass_intervalSlab log.le, c'.σ.vanLaws.rk_eq (c'.regular_ord p (by positivity))]
  grw [this, ← le_max_left]
  simp [MeasureTheory.integral_const_mul, c'.integral_ord]; linarith

end Maass.Legs.ReciprocityClassField.Fibres
