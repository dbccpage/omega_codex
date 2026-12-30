import Gln.Reciprocity.AllWeights.RigidGeometry.Normalisation.Defs
import Gln.Reciprocity.AllWeights.RigidGeometry.EtaleCharts.AdmissibleBlowupLemmas

set_option maxHeartbeats 200000

noncomputable section

open MvPolynomial

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def LocallyFramed (d : ℕ) (S : Type) [CommRing S] [Algebra ℤ_[p] S] : Prop :=
  Algebra.FiniteType ℤ_[p] S ∧ ∃ (m b : ℕ) (f : Fin m → S), (p : S) ^ b ∈ Ideal.span (Set.range f) ∧
    ∀ l, ∃ x : Fin d → Localization.Away ((p : S) * f l), (aeval (R := ℤ_[p]) x).toRingHom.Etale

theorem Valuative.quotient {A : Type} [CommRing A] (h : Valuative p A) {e : A} (he : IsIdempotentElem e) :
    Valuative p (A ⧸ Ideal.span {1 - e}) := by
  have hee : e * e = e := he
  refine ⟨fun x hx => ?_, fun f g k hg => ?_, fun a => ?_⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {1 - e})), ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at hx
    obtain ⟨r, hr⟩ := hx
    have h0 : e * x = 0 := h.tf _ (by linear_combination e * hr - r * hee)
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨x, by linear_combination h0⟩
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g
    obtain ⟨c, hc⟩ := hg
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {1 - e})), ← map_mul, ← map_pow, Ideal.Quotient.eq,
      Ideal.mem_span_singleton] at hc
    obtain ⟨r, hr⟩ := hc
    obtain ⟨u, hu, h1, h2⟩ := h.td f (e * g + (1 - e)) k ⟨e * c + (1 - e) * p ^ k, by
      linear_combination e * hr + (-r - g * c + g * p ^ k + c - p ^ k) * hee⟩
    have hg : Ideal.Quotient.mk (Ideal.span {1 - e}) (e * g + (1 - e)) = Ideal.Quotient.mk _ g := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨1 - g, by ring⟩
    refine ⟨Ideal.Quotient.mk _ u, hu.map _, ?_, ?_⟩
    · have := map_dvd (Ideal.Quotient.mk (Ideal.span {1 - e})) h1
      rwa [hg, map_mul] at this
    · have := map_dvd (Ideal.Quotient.mk (Ideal.span {1 - e})) h2
      rwa [map_mul, hg, map_sub, map_one] at this
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    simpa using (h.jac a).map (Ideal.Quotient.mk (Ideal.span {1 - e}))

theorem Valuative.exists_pieces {A : Type} [CommRing A] (h : Valuative p A) {m b : ℕ} (f : Fin m → A)
    (mem : (p : A) ^ b ∈ Ideal.span (Set.range f)) : ∃ e : Fin m → A, CompleteOrthogonalIdempotents e ∧ ∀ l i, f l ∣ e l * f i := by
  obtain ⟨e, G, he, -, hf, h1, h2⟩ := Blowup.exists_gcd h (b + 1) m f
  obtain ⟨c, hc⟩ := Blowup.dvd_of_mem_span hf mem
  refine ⟨e, ⟨he, ?_⟩, fun l i => ?_⟩
  · have h3 : (1 + p * -c) * (1 - ∑ i, e i) = 0 :=
      Blowup.eq_zero_of_prime_pow_mul_eq_zero h.tf b _ (by linear_combination (1 - ∑ i, e i) * hc + c * h2)
    exact (sub_eq_zero.1 ((h.jac (-c)).mul_right_eq_zero.1 h3)).symm
  · obtain ⟨a, ha⟩ := hf i
    exact ⟨e l * a, by linear_combination e l * ha + a * h1 l⟩

theorem LocallyFramed.exists_charts {d : ℕ} {S : Type} [CommRing S] [Algebra ℤ_[p] S] (h : LocallyFramed p d S) :
    ∃ (m : ℕ) (R : Fin m → Type) (_ : ∀ l, CommRing (R l)) (_ : ∀ l, Algebra ℤ_[p] (R l)) (φ : ∀ l, S →ₐ[ℤ_[p]] R l),
      (∀ l, Framed p d (R l) ∧ ((algebraMap (R l) (Localization.Away (p : R l))).comp (φ l).toRingHom).Etale) ∧
      ∀ (A : Type) [CommRing A], Valuative p A → ∀ y : S →+* A, ∃ e : Fin m → A, CompleteOrthogonalIdempotents e ∧
        ∀ l, ∃ y' : R l →+* A ⧸ Ideal.span {1 - e l}, y'.comp (φ l).toRingHom = (Ideal.Quotient.mk _).comp y := by
  obtain ⟨ft, m, b, f, mem, hx⟩ := h
  refine ⟨m, fun l => Blowup.chart p f l, inferInstance, inferInstance,
    fun l => IsScalarTower.toAlgHom ℤ_[p] S _, fun l => ?_, fun A _ hA y => ?_⟩
  · haveI := Blowup.isLocalization f l mem
    let ε := IsLocalization.algEquiv (Submonoid.powers (p : Blowup.chart p f l))
      (Localization.Away ((p : S) * f l)) (Localization.Away (p : Blowup.chart p f l))
    have hε : ε.toRingEquiv.toRingHom.Etale := .of_bijective ε.bijective
    obtain ⟨x, hx⟩ := hx l
    refine ⟨⟨ft.trans (Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)), fun i => ε (x i), ?_⟩, ?_⟩
    · convert RingHom.Etale.stableUnderComposition _ _ hx hε using 1
      exact congrArg AlgHom.toRingHom (comp_aeval (ε.restrictScalars ℤ_[p]).toAlgHom (f := x)).symm
    · have h0 : (algebraMap S (Localization.Away ((p : S) * f l))).Etale :=
        RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway ((p : S) * f l))
      convert RingHom.Etale.stableUnderComposition _ _ h0 hε using 1
      exact RingHom.ext fun s => (ε.commutes (algebraMap S _ s)).symm
  · obtain ⟨e, he, hd⟩ := hA.exists_pieces (b := b) (fun i => y (f i)) (by
      have := Ideal.mem_map_of_mem y mem
      rwa [Ideal.map_span, ← Set.range_comp, map_pow, map_natCast] at this)
    refine ⟨e, he, fun l => Blowup.exists_lift f l mem (hA.quotient (he.idem l)).tf _ fun i => ?_⟩
    have h1 : Ideal.Quotient.mk (Ideal.span {1 - e l}) (e l) = 1 :=
      (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self _) : Ideal.Quotient.mk _ (1 : A) = _).symm
    have := map_dvd (Ideal.Quotient.mk (Ideal.span {1 - e l})) (hd l i)
    rwa [map_mul, h1, one_mul] at this

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
