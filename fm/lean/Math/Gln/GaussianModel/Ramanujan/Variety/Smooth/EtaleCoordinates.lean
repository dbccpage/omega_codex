import Gln.GaussianModel.Ramanujan.Variety.Smooth.SmoothAlong
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints
import Gln.GaussianModel.Ramanujan.Variety.Dimension.IntegralVarieties

noncomputable section
namespace RamanujanBound.Smoothness

theorem height_eq_under {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [IsNoetherianRing R] [IsNoetherianRing S] [Module.Flat R S]
    [Algebra.QuasiFinite R S] (P : Ideal S) [P.IsPrime] : P.height = (P.under R).height := by
  refine le_antisymm ?_ (le_self_add.trans (Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (P.under R) P).ge)
  have := Order.height_le_height_apply_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) (fun p q h =>
    lt_of_le_of_ne (Ideal.comap_mono h.le) fun e => h.ne (PrimeSpectrum.ext
      (Algebra.QuasiFinite.eq_of_le_of_under_eq (R := R) _ _ h.le (congrArg PrimeSpectrum.asIdeal e)))) ⟨P, ‹_›⟩
  rwa [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at this

theorem height_polynomial {k : Type} [Field k] {d : ℕ} (P : Ideal (MvPolynomial (Fin d) k)) [P.IsMaximal] : P.height = d := by
  induction d with
  | zero => simpa using WithBot.coe_le_coe.1 (P.height_le_ringKrullDim_of_isPrime.trans_eq (by simp) : (P.height : WithBot ℕ∞) ≤ (0 : ℕ∞))
  | succ d ih =>
    let Q := P.map (MvPolynomial.finSuccEquiv k d).toRingEquiv
    have : (Q.under (MvPolynomial (Fin d) k)).IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing Q
    rw [← (MvPolynomial.finSuccEquiv k d).toRingEquiv.height_map, @Polynomial.height_eq_height_add_one _ _ _ (Q.under _) Q _ ⟨rfl⟩, ih, Nat.cast_succ]

theorem height_of_etale {k S : Type} [Field k] [CommRing S] {d : ℕ} {f : MvPolynomial (Fin d) k →+* S} (h : f.Etale) (P : Ideal S) [P.IsMaximal] :
    P.height = d := by
  algebraize [f]
  have := Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin d) k) S
  have : (P.under (MvPolynomial (Fin d) k)).IsMaximal := by
    let := Ideal.Quotient.field P
    have := finite_of_finite_type_of_isJacobsonRing (MvPolynomial (Fin d) k) (S ⧸ P)
    have := Ideal.bot_isMaximal (K := S ⧸ P)
    convert Ideal.IsMaximal.under (MvPolynomial (Fin d) k) (⊥ : Ideal (S ⧸ P))
    exact Ideal.ext fun _ => (Ideal.Quotient.eq_zero_iff_mem (I := P)).symm
  rw [height_eq_under (R := MvPolynomial (Fin d) k), height_polynomial]

theorem exists_etale {k A : Type} [CommRing k] [CommRing A] [Algebra k A] [Algebra.FinitePresentation k A] {p : Ideal A} [p.IsPrime] (h : Algebra.IsSmoothAt k p) :
    ∃ z ∉ p, ∀ (S : Type) [CommRing S] [Algebra k S] [Algebra A S] [IsScalarTower k A S], IsLocalization.Away z S →
      ∃ (d : ℕ) (f : MvPolynomial (Fin d) k →ₐ[k] S), f.toRingHom.Etale := by
  obtain ⟨z, hz, d, _, _, _⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := p)
  refine ⟨z, hz, fun S _ _ _ _ _ => ?_⟩
  let e := IsLocalization.algEquiv (.powers z) (Localization.Away z) S
  have : (algebraMap (MvPolynomial (Fin d) k) (Localization.Away z)).Etale := RingHom.etale_algebraMap.2 inferInstance
  have := RingHom.Etale.respectsIso.1 _ e.toRingEquiv this
  exact ⟨d, (e.toAlgHom.restrictScalars k).comp (IsScalarTower.toAlgHom ..), this⟩

end RamanujanBound.Smoothness

namespace RamanujanBound.Variety

section
variable {k : Type} [CommRing k] {X : Variety k} {s : X.Form} {d : ℕ}

structure Form.Coordinates (s : X.Form) (u : Fin d → X.A) : Prop where
  isChart : s.IsChart
  mem (i : Fin d) : u i ∈ X.deg s.deg
  etale : (MvPolynomial.aeval (R := k) fun i => s.frac 1 (u i)).toRingHom.Etale

variable [X.Projective]

theorem Point.exists_coordinates (x : X.Point) (h : Algebra.IsSmoothAt k x.ideal) :
    ∃ (s : X.Form) (d : ℕ) (u : Fin d → X.A), s.val ∉ x.ideal ∧ s.Coordinates u := by
  obtain ⟨s, hx, c, d, f, e⟩ : ∃ s : X.Form, s.val ∉ x.ideal ∧ s.IsChart ∧ ∃ (d : ℕ) (f : MvPolynomial (Fin d) k →ₐ[k] s.Chart), f.toRingHom.Etale := by
    obtain ⟨s, hx, c, _⟩ := x.exists_smooth_chart h
    obtain ⟨z, hz, H⟩ := Smoothness.exists_etale (k := k) (p := (Form.prime hx).asIdeal) inferInstance
    obtain ⟨t, l, ht⟩ := Form.exists_isLocalization z
    exact ⟨s * t, x.isPrime.mul_notMem hx (mt (ht x hx).1 hz), c.mul t, H (s * t).Chart l⟩
  obtain ⟨n, hn, H⟩ := ((Filter.eventually_ne_atTop 0).and (Filter.eventually_all.2 fun i => s.eventually_frac (f (.X i)))).exists
  choose u hu H using H
  have dvd : ∃ m, s.val ∣ (s ^ n).val ^ m := ⟨1, by simp [hn]⟩
  have : (MvPolynomial.aeval fun i => (s ^ n).frac 1 (u i)) = (s.chartRes dvd).comp f := MvPolynomial.algHom_ext fun i => by
    rw [MvPolynomial.aeval_X, AlgHom.comp_apply, H, s.chartTo_frac _ (hu i), Form.frac, pow_one]
  exact ⟨s ^ n, d, u, Form.pow_notMem_point hx n, c.pow hn, hu,
    this ▸ RingHom.Etale.respectsIso.1 _ (.ofBijective (s.chartRes dvd) (Form.chartRes_bijective dvd ⟨n, dvd_rfl⟩)) e⟩

theorem Point.ringKrullDim_local (x : X.Point) : ringKrullDim x.Local = x.ideal.height := by
  have := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (IsLocalRing.maximalIdeal x.Local) (IsLocalRing.maximalIdeal x.Ring)
  rw [x.map_maximalIdeal_local, Ideal.map_quotient_self, Ideal.height_bot, add_zero] at this
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← this, IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    IsLocalization.AtPrime.ringKrullDim_eq_height x.ideal]

theorem Form.IsAffine.height_prime (h : s.IsAffine) {x : X.Point} (hx : s.val ∉ x.ideal) : (Form.prime hx).asIdeal.height = x.ideal.height := by
  let := (x.germ hx).toAlgebra
  have := h.isLocalization hx
  exact WithBot.coe_injective ((IsLocalization.AtPrime.ringKrullDim_eq_height (Form.prime hx).asIdeal x.Local).symm.trans x.ringKrullDim_local)

end

namespace Form.Coordinates
variable {k : Type} [Field k] {X : Variety k} [X.Projective] {s : X.Form} {d : ℕ} {u : Fin d → X.A} {x : X.Point}

theorem height_eq (h : s.Coordinates u) (hx : s.val ∉ x.ideal) (m : IsMax x) : x.ideal.height = d := by
  have : IsMax (h.isChart.isAffine.primes ⟨x, hx⟩) := (OrderIso.isMax_apply _).2 fun y l => m l
  have : (prime hx).asIdeal.IsMaximal := PrimeSpectrum.isMax_iff.1 this
  rw [← h.isChart.isAffine.height_prime hx, Smoothness.height_of_etale h.etale]

theorem eq_dim [X.Integral] (h : s.Coordinates u) (hx : s.val ∉ x.ideal) : d = X.dim := by
  obtain ⟨y, -, m, hy⟩ := Point.exists_isMax_notMem hx
  simpa [h.height_eq hy m, Point.dim_eq_zero.2 m] using y.height_eq

end Form.Coordinates
end RamanujanBound.Variety
