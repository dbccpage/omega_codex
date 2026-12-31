import Gln.GaussianModel.Ramanujan.Variety.Smooth.Frobenius.Defs

noncomputable section
namespace RamanujanBound
variable (R S : Type*) [CommRing R] [CommRing S] (p : ℕ)

namespace FFinite

instance (priority := low) [h : PerfectRing R p] : FFinite R p :=
  ⟨1, 1, fun a => let ⟨c, e⟩ := h.bijective_frobenius.2 a; ⟨fun _ => c, by simpa using e⟩⟩

variable {R S} in
theorem of_surjective [h : FFinite R p] (f : R →+* S) (s : Function.Surjective f) : FFinite S p := by
  obtain ⟨n, e, h⟩ := h.out
  refine ⟨n, f ∘ e, s.forall.2 fun a => ?_⟩
  obtain ⟨c, rfl⟩ := h a
  exact ⟨f ∘ c, by simp⟩

instance [FFinite R p] (I : Ideal R) : FFinite (R ⧸ I) p := of_surjective p _ Ideal.Quotient.mk_surjective

variable [hp : Fact p.Prime]

variable {R} in
theorem of_isLocalization [h : FFinite R p] (T : Submonoid R) [Algebra R S] [IsLocalization T S] : FFinite S p := by
  obtain ⟨n, e, h⟩ := h.out
  refine ⟨n, algebraMap R S ∘ e, fun z => ?_⟩
  obtain ⟨⟨a, t⟩, ht⟩ := IsLocalization.surj T z
  obtain ⟨u, hu⟩ := (IsLocalization.map_units S t).exists_left_inv
  obtain ⟨c, hc⟩ := h (a * t ^ (p - 1))
  refine ⟨fun i => u * algebraMap R S (c i), ?_⟩
  have := congrArg (u ^ p * algebraMap R S ·) hc
  simp only [map_sum, map_mul, map_pow, Finset.mul_sum, ← ht, mul_assoc, mul_pow_sub_one hp.out.ne_zero] at this
  simp only [mul_pow, mul_assoc, Function.comp, this]
  rw [mul_left_comm, ← mul_pow, hu, one_pow, mul_one]

instance [FFinite R p] (T : Submonoid R) : FFinite (Localization T) p := of_isLocalization _ p T

variable [CharDvd R p]

private theorem finite_iff (f : R →+* S) : f.Finite ↔ ∃ (n : ℕ) (e : Fin n → S), ∀ a, ∃ c : Fin n → R, ∑ i, f (c i) * e i = a := by
  let := f.toAlgebra
  simp only [RingHom.Finite, Module.finite_def, Submodule.fg_iff_exists_fin_generating_family, Submodule.eq_top_iff',
    Submodule.mem_span_range_iff_exists_fun]
  rfl

theorem iff_finite : FFinite R p ↔ (frob R p 1).Finite := by
  simp only [finite_iff, frob_apply, pow_one]
  exact ⟨(·.out), (⟨·⟩)⟩

theorem finite [h : FFinite R p] (n : ℕ) : (frob R p n).Finite := by
  induction n with
  | zero => exact .of_surjective _ fun a => ⟨a, by simp⟩
  | succ n ih =>
    convert ((iff_finite R p).1 h).comp ih
    ext; simp [pow_succ, pow_mul]

theorem of_finiteType [FFinite R p] [Algebra R S] [h : Algebra.FiniteType R S] : FFinite S p := by
  have := CharDvd.map p (algebraMap R S)
  refine (iff_finite S p).2 (RingHom.IsIntegral.to_finite (fun a => ?_) (.of_comp_finiteType (f := algebraMap R S) ?_))
  · exact ⟨_, Polynomial.monic_X_pow_sub_C a hp.out.ne_zero, by simp [Polynomial.eval₂_sub]⟩
  · convert (RingHom.finiteType_algebraMap.2 h).comp (finite R p 1).finiteType using 1
    ext; simp

theorem of_essFiniteType [FFinite R p] [Algebra R S] [Algebra.EssFiniteType R S] : FFinite S p :=
  have := of_finiteType R (Algebra.EssFiniteType.subalgebra R S) p
  of_isLocalization S p (Algebra.EssFiniteType.submonoid R S)

end RamanujanBound.FFinite
