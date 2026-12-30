import Gln.Reciprocity.RegularWeight.Algebra.Patching.CompleteLocalDomain
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.Main
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.VandermondeInterpolationDigits
section

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

noncomputable section
namespace Classicality
namespace IntegerRingFiniteFlat
variable {l : ℕ} [Fact l.Prime]

@[reducible] def integersInclusionAlgebra {E E' : Cf l} (h : E ≤ E') : Algebra (OE E) (OE E') :=
  (Subring.inclusion (S := OE E) (T := OE E') fun _ ho => ⟨h ho.1, ho.2⟩).toAlgebra

theorem integersAlgebraMap_apply {E E' : Cf l} (h : E ≤ E') (c : OE E) :
    (((letI := integersInclusionAlgebra h; algebraMap (OE E) (OE E') c) : OE E') : Ql l) = c := rfl

theorem finite_integers_extension {E E' : Cf l} (h : E ≤ E') (fd : FiniteDimensional ℚ_[l] E) (fd' : FiniteDimensional ℚ_[l] E') :
    letI := integersInclusionAlgebra h; Module.Finite (OE E) (OE E') := by
  let := integersInclusionAlgebra h
  have := complO fd (a := l) (by simpa using l_ne) norm_natCast_coefficientRing_lt_one
  have := complO fd' (a := algebraMap (OE E) (OE E') l) (by simpa using l_ne) (by simpa using norm_l)
  obtain ⟨s, hs⟩ := net fd' (norm_pos_iff.2 (l_ne (l := l)))
  exact fin_of (l : OE E) (Submodule.span _ s) ⟨s, rfl⟩ fun b =>
    (hs b).imp fun t h => ⟨Submodule.subset_span h.1, Ideal.mem_span_singleton.2
      (dvd_of_norm (by simpa using l_ne) (by simpa using h.2.le))⟩

theorem valuationRing_integers₃ (E : Cf l) : ValuationRing (OE E) := by
  refine ValuationRing.iff_dvd_total.2 ⟨fun a b => ?_⟩
  rcases le_total ‖(b : Ql l)‖ ‖(a : Ql l)‖ with hab | hab
  · by_cases ha : (a : Ql l) = 0
    · left
      have hb : (b : Ql l) = 0 := norm_le_zero_iff.1 (by simpa [ha] using hab)
      have e1 : b = 0 := Subtype.ext hb
      have e2 : a = 0 := Subtype.ext ha
      rw [e1, e2]
    · left
      exact dvd_of_norm ha hab
  · by_cases hb : (b : Ql l) = 0
    · left
      have ha : (a : Ql l) = 0 := norm_le_zero_iff.1 (by simpa [hb] using hab)
      have e1 : b = 0 := Subtype.ext hb
      have e2 : a = 0 := Subtype.ext ha
      rw [e1, e2]
    · right
      exact dvd_of_norm hb hab

theorem flat_integers_extension {E E' : Cf l} (h : E ≤ E') : letI := integersInclusionAlgebra h; Module.Flat (OE E) (OE E') := by
  let := integersInclusionAlgebra h
  have := valuationRing_integers₃ E
  refine Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 (eq_bot_iff.2 fun m hm => ?_)
  obtain ⟨⟨r, hr⟩, hrm⟩ := hm
  have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
  have e : algebraMap (OE E) (OE E') r * m = 0 := by
    rw [← Algebra.smul_def]
    exact hrm
  have hr' : algebraMap (OE E) (OE E') r ≠ 0 := fun h0 => hr0 (Subtype.ext (by
    have := congrArg (fun x : OE E' => (x : Ql l)) h0
    exact this))
  exact (Submodule.mem_bot _).2 ((mul_eq_zero.1 e).resolve_left hr')

end IntegerRingFiniteFlat
end Classicality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation

noncomputable section
namespace Classicality
namespace MinimalPrimeBaseChange
variable {l : ℕ} [Fact l.Prime]

theorem assemble (E E' : Cf l) (h : ℕ) (T : Type) [CommRing T] (α : PS E h →+* T) (𝔮 : Ideal T) (z : T →+* Ql l)
    (fd : FiniteDimensional ℚ_[l] E) (fd' : FiniteDimensional ℚ_[l] E')
    (Tn : Type) [CommRing Tn] (ψ : T →+* Tn) (jT : OE E' →+* Tn) (zt : Tn →+* OE E') (p : Ideal Tn) [p.IsPrime]
    (hpz : p ≤ RingHom.ker zt) (hψp : ∀ t, ψ t ∈ p ↔ t ∈ 𝔮)
    (hfin0 : (ψ.comp α).Finite) (hzψ : ∀ t, (zt (ψ t) : Ql l) = z t)
    (hzj : ∀ o, zt (jT o) = o) (hcon : ∀ c : OE E, ∃ c' : OE E', (c' : Ql l) = c ∧ ψ (α (MvPowerSeries.C c)) = jT c') :
    ∃ (E' : Cf l) (A : CompleteNoetherianLocalAlgebra E') (π : T →+* A.R) (z' : FramedDeformation.OPt A), FiniteDimensional ℚ_[l] E' ∧ IsDomain A.R ∧
      RingHom.ker π = 𝔮 ∧
      (∀ c : OE E, ∃ c' : OE E', (c' : Ql l) = c ∧ π (α (MvPowerSeries.C c)) = algebraMap (OE E') A.R c') ∧
      ∀ t, (z' (π t) : Ql l) = z t := by
  have hfin := (RingHom.Finite.of_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective).comp hfin0
  have hnS : IsNoetherianRing (PS E h) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin h)).noeth
  have hcS : IsAdicComplete (maximalIdeal (PS E h)) (PS E h) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin h)).complete
  have := NormFunctor.CompleteLocalFiniteDomain.fin_res E h fd
  let zQ : Tn ⧸ p →+* OE E' := Ideal.Quotient.lift p zt fun a ha => hpz ha
  have hzQ : ∀ x, zQ (Ideal.Quotient.mk p x) = zt x := fun x => Ideal.Quotient.lift_mk _ _ _
  let M : Ideal (Tn ⧸ p) := (maximalIdeal (OE E')).comap zQ
  let g : PS E h →+* kl l := (rs E').comp (zt.comp (ψ.comp α))
  have hgf : Finite g.range := by
    have : Finite ((rs E').range : Set (kl l)) := (LocalLiftingRing.oEx l _ fd').1
    exact Finite.Set.subset ((rs E').range : Set (kl l)) fun x ⟨a, ha⟩ => ⟨zt (ψ (α a)), ha⟩
  have hg := TensorMaximalIdeal.max_le_ker g hgf
  have hM : (maximalIdeal (PS E h)).map ((Ideal.Quotient.mk p).comp (ψ.comp α)) ≤ M :=
    Ideal.map_le_iff_le_comap.2 fun a ha => by
      change zQ (Ideal.Quotient.mk p (ψ (α a))) ∈ maximalIdeal (OE E')
      rw [hzQ]
      exact LocalLiftingRing.mem_lam.2 (LocalLiftingRing.residue_eq_zero_iff_norm_lt_one₃.1 (RingHom.mem_ker.1 (hg ha)))
  obtain ⟨hno, hl, hmax, hcomp⟩ := NormFunctor.FiniteDomainLocality.fin_loc _ hfin M hM
  let alg : Algebra (OE E') (Tn ⧸ p) := ((Ideal.Quotient.mk p).comp jT).toAlgebra
  have hal : ∀ o : OE E', zQ (algebraMap (OE E') (Tn ⧸ p) o) = o := fun o => (hzQ _).trans (hzj o)
  let A : CompleteNoetherianLocalAlgebra E' :=
    { R := Tn ⧸ p
      complete := hcomp
      lam := fun o ho => by
        rw [hmax]
        change zQ (algebraMap (OE E') (Tn ⧸ p) o) ∈ maximalIdeal (OE E')
        rw [hal]
        exact LocalLiftingRing.mem_lam.2 ho
      res := fun r => ⟨zQ r, by
        rw [hmax]
        change zQ (r - algebraMap (OE E') (Tn ⧸ p) (zQ r)) ∈ maximalIdeal (OE E')
        rw [map_sub, hal, sub_self]
        exact zero_mem _⟩ }
  let za : A.R →ₐ[OE E'] OE E' := { zQ with commutes' := hal }
  refine ⟨E', A, (Ideal.Quotient.mk p).comp ψ, za, fd', Ideal.Quotient.isDomain p, ?_, fun c => ?_, fun t => ?_⟩
  · ext t
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, hψp]
  · obtain ⟨c', hc', e⟩ := hcon c
    refine ⟨c', hc', ?_⟩
    change Ideal.Quotient.mk p (ψ (α (MvPowerSeries.C c))) = Ideal.Quotient.mk p (jT c')
    rw [e]
  · change (zQ (Ideal.Quotient.mk p (ψ t)) : Ql l) = z t
    rw [hzQ, hzψ]

end MinimalPrimeBaseChange
end Classicality
end
end
section

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation

noncomputable section
namespace Classicality
namespace CoefficientFieldCompositum
variable {l : ℕ} [Fact l.Prime]

theorem mem_sup {E E'' : Cf l} {x : Ql l} (hx : x ∈ OE E'') : x ∈ OE (E ⊔ E'') :=
  ⟨(le_sup_right : E'' ≤ E ⊔ E'') hx.1, hx.2⟩

end CoefficientFieldCompositum

theorem baseCh_holds : CurveDefsAssembly.BaseCh := by
  intro l _ E h T _ α 𝔮 z fd hq hfin hz hqz
  obtain ⟨E'', fd'', hE''⟩ := hz.fin
  have fd' : FiniteDimensional ℚ_[l] ↥(E ⊔ E'') := IntermediateField.finiteDimensional_sup E E''
  have hEE : E ≤ E ⊔ E'' := le_sup_left
  let iOO := IntegerRingFiniteFlat.integersInclusionAlgebra hEE
  have := IntegerRingFiniteFlat.flat_integers_extension hEE
  have := IntegerRingFiniteFlat.finite_integers_extension hEE fd fd'
  let algD : Algebra (OE E) (T ⧸ 𝔮) := ((Ideal.Quotient.mk 𝔮).comp (α.comp MvPowerSeries.C)).toAlgebra
  let zT : T →+* OE (E ⊔ E'') := z.codRestrict (OE (E ⊔ E'')) fun t => CoefficientFieldCompositum.mem_sup (hE'' t)
  let zD : T ⧸ 𝔮 →+* OE (E ⊔ E'') := Ideal.Quotient.lift 𝔮 zT fun a ha => Subtype.ext (RingHom.mem_ker.1 (hqz ha))
  let zA : (T ⧸ 𝔮) →ₐ[OE E] OE (E ⊔ E'') := { zD with commutes' := fun c => Subtype.ext (hz.con c) }
  let zt := Algebra.TensorProduct.productMap zA (AlgHom.id (OE E) (OE (E ⊔ E'')))
  have hkp : (RingHom.ker zt).IsPrime := RingHom.ker_isPrime _
  obtain ⟨p, hpmin, hpz⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := RingHom.ker zt) bot_le
  have hpp : p.IsPrime := hpmin.1.1
  have h1 : (algebraMap (T ⧸ 𝔮) ((T ⧸ 𝔮) ⊗[OE E] OE (E ⊔ E''))).Finite := RingHom.finite_algebraMap.2 inferInstance
  have h3 : ((algebraMap (T ⧸ 𝔮) ((T ⧸ 𝔮) ⊗[OE E] OE (E ⊔ E''))).comp ((Ideal.Quotient.mk 𝔮).comp α)).Finite := h1.comp hfin
  refine MinimalPrimeBaseChange.assemble E (E ⊔ E'') h T α 𝔮 z fd fd' ((T ⧸ 𝔮) ⊗[OE E] OE (E ⊔ E''))
    ((algebraMap (T ⧸ 𝔮) ((T ⧸ 𝔮) ⊗[OE E] OE (E ⊔ E''))).comp (Ideal.Quotient.mk 𝔮))
    Algebra.TensorProduct.includeRight.toRingHom zt.toRingHom p hpz (fun t => ?_) h3 (fun t => ?_) (fun o => ?_)
    (fun c => ⟨algebraMap (OE E) (OE (E ⊔ E'')) c, rfl, ?_⟩)
  · constructor
    · intro ht
      have e : Ideal.Quotient.mk 𝔮 t = 0 := TensorMaximalIdeal.tmul_not_mem p hpmin _ (by
        simpa [Algebra.TensorProduct.algebraMap_apply] using ht)
      exact Ideal.Quotient.eq_zero_iff_mem.1 e
    · intro ht
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 ht, map_zero]
      exact zero_mem p
  · simp [zt, zA, zD, zT, Algebra.TensorProduct.algebraMap_apply]
  · simp [zt, zA]
  · change (algebraMap (OE E) (T ⧸ 𝔮) c) ⊗ₜ[OE E] (1 : OE (E ⊔ E'')) = (1 : T ⧸ 𝔮) ⊗ₜ[OE E] (algebraMap (OE E) (OE (E ⊔ E'')) c)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

end Classicality

end
end
