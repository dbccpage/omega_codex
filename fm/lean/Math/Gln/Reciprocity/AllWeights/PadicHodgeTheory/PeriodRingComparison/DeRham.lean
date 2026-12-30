import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.DeRhamStatement
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.InvariantBasis
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Comparison
import Gln.Reciprocity.FontaineMazur.Comparison.DeRham.Fontaine
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02

open NumberField PeriodRingTheory FontaineMazurTheory.Automorphy.CMFields.Comparison FontaineMazurTheory.Checks.DeRhamExamples

namespace ReciprocityAllWeights.LocalGlobalCompatibility.DeRham

theorem exists_ringEquiv {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Fact (¬IsUnit (p : R))] [MulSemiringAction (PadicHodge.Γ p) R] {i : R →+* PadicHodge.PadicComplexIntegers₃ p}
    (h : IsDense p i) (C : Type) [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
    [Algebra R C] [IsC p R C] (comm : ∀ (g : PadicHodge.Γ p) x, i (g • x) = PadicHodge.σO g (i x)) : ∃ f : PadicHodge.BdR p ≃+* BdR p R,
      (∀ c : ℤ_[p], f (algebraMap _ _ c) = toB p R (qp p R c)) ∧ (∀ g x, f (PadicHodge.σD g x) = act p R g (f x)) ∧
      f '' Set.range (algebraMap (PadicHodge.BdRPlus p) (PadicHodge.BdR p)) = Set.range (toB p R) := by
  obtain ⟨u, onto, ker, linear, natural⟩ := h.exists_ainf
  obtain ⟨f, value, moves⟩ := exists_positive (u := u) (fun a => (ker a).2) fun g => natural _ (PadicHodge.σO g) (comm g)
  replace value : ∀ a, f (PadicHodge.aD p a) = iota p R (u a) := value
  have : IsDomain (DeRhamPeriodRingPlus₂ p R) := isDomain_deRhamPlus C
  have B := PadicHodge.bdRPlusProperties_holds p
  obtain ⟨_, _, irr⟩ := B.dom
  have := B.complete
  have := B.loc
  have span : kerTheta p R = Ideal.span {u (PadicHodge.xi p)} := Ideal.ext fun a => by
    obtain ⟨a, rfl⟩ := onto a
    rw [ker, ← RingHom.mem_ker, PadicHodge.ai.ker, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    refine ⟨map_dvd u, fun d => ?_⟩
    rw [← Ideal.mem_span_singleton, ← PadicHodge.ai.ker, RingHom.mem_ker, ← ker]
    exact Ideal.mem_of_dvd _ d ((ker _).2 (PadicHodge.ai.ker.ge (Ideal.mem_span_singleton_self _)))
  have one : fil p R 1 = Ideal.span {f (PadicHodge.aD p (PadicHodge.xi p))} := by rw [fil_eq_span C span, pow_one, value]
  have ne : f (PadicHodge.aD p (PadicHodge.xi p)) ≠ 0 := by
    obtain ⟨ξ, ne, e⟩ := exists_xi p R C
    rw [value, map_ne_zero_iff _ (iota_injective C)]
    exact ne_zero_of_dvd_ne_zero ne (Ideal.mem_span_singleton.1 (span.le (e.ge (Ideal.mem_span_singleton_self _))))
  have : IsHausdorff (Ideal.span {f (PadicHodge.aD p (PadicHodge.xi p))}) (DeRhamPeriodRingPlus₂ p R) := one ▸ (isAdicComplete_fil C).toIsHausdorff
  have bijective := bijective_of_complete f irr ne fun y => by
    obtain ⟨k, a, near⟩ := exists_iota_approx y 1
    obtain ⟨a, rfl⟩ := onto a
    have unit : IsUnit (PadicHodge.aD p p) := (IsLocalization.Away.algebraMap_isUnit (S := PadicHodge.AinfP p) (p : PadicHodge.Ainf p)).map (algebraMap _ (PadicHodge.BdRPlus p))
    rw [map_natCast] at unit
    obtain ⟨q, hq⟩ := (unit.pow k).exists_right_inv
    refine ⟨q * PadicHodge.aD p a, one ▸ mem_fil_of_pow_mul (k := k) ?_⟩
    have hq' : (p : DeRhamPeriodRingPlus₂ p R) ^ k * f q = 1 := by simpa only [map_mul, map_pow, map_natCast, map_one] using congrArg f hq
    rwa [mul_sub, map_mul, ← mul_assoc, hq', one_mul, value]
  have : IsFractionRing (PadicHodge.BdRPlus p) (PadicHodge.BdR p) := IsLocalization.of_le (.powers (PadicHodge.aD p (PadicHodge.xi p))) _
    (powers_le_nonZeroDivisors_of_noZeroDivisors irr.ne_zero) fun x mem => by
      obtain ⟨n, w, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero mem) irr
      rw [map_mul, map_pow]
      exact (w.isUnit.map _).mul ((IsLocalization.Away.algebraMap_isUnit _).pow n)
  obtain ⟨F, eq⟩ : ∃ F : PadicHodge.BdR p ≃+* BdR p R, ∀ x, F (algebraMap _ _ x) = toB p R (f x) :=
    ⟨IsFractionRing.ringEquivOfRingEquiv (.ofBijective f bijective), IsFractionRing.ringEquivOfRingEquiv_algebraMap _⟩
  refine ⟨F, fun c => (eq _).trans (congrArg _ ((value (PadicHodge.zpW p _ c)).trans ?_)), fun g => RingHom.congr_fun
    (IsLocalization.ringHom_ext (PadicHodge.deRhamSubmonoid p) (j := F.toRingHom.comp (PadicHodge.σD g).toRingHom) (k := (act p R g).toRingHom.comp F.toRingHom)
      (RingHom.ext fun x => ?_)), ?_⟩
  · rw [linear, qp_coe_eq_zp]; rfl
  · have first : PadicHodge.σD g (algebraMap _ _ x) = algebraMap _ _ (PadicHodge.σDp g x) := by
      simp only [PadicHodge.σD, AlgHom.coe_mk]
      exact IsLocalization.map_eq (M := PadicHodge.deRhamSubmonoid p) (T := PadicHodge.deRhamSubmonoid p) (S := PadicHodge.BdR p) (Q := PadicHodge.BdR p) (g := PadicHodge.σDp g) _ x
    change F (PadicHodge.σD g (algebraMap _ _ x)) = act p R g (F (algebraMap _ _ x))
    rw [first, eq, eq, moves, act_toB]
  · rw [← Set.range_comp, show F ∘ _ = toB p R ∘ f from funext eq, bijective.2.range_comp]

theorem exists_equiv (ℓ : ℕ) [Fact ℓ.Prime] : ∃ f : PadicHodge.BdR ℓ ≃+* FontaineMazurTheory.DeRhamPeriods ℓ,
    (∀ c : ℤ_[ℓ], f (algebraMap _ _ c) = algebraMap ℚ_[ℓ] _ c) ∧ (∀ g x, f (PadicHodge.σD g x) = action g (f x)) ∧
      f '' Set.range (algebraMap (PadicHodge.BdRPlus ℓ) (PadicHodge.BdR ℓ)) = Set.range (toB ℓ (AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ])) :=
  let ⟨_, dense, comm⟩ := exists_isDense ℓ
  exists_ringEquiv dense (CompletedAlgebraicClosure ℤ_[ℓ] ℚ_[ℓ]) comm

theorem _root_.ReciprocityAllWeights.LocalGlobalCompatibility.ringsAgree : RingsAgree := fun ℓ _ => by
  obtain ⟨f, linear, moves, plus⟩ := exists_equiv ℓ
  refine ⟨f, linear, fun g φ => ?_, plus⟩
  rw [PeriodRingTheory.isLift_iff (CompletedAlgebraicClosure ℤ_[ℓ] ℚ_[ℓ]), RingHom.ext_iff, f.surjective.forall]
  exact forall_congr' fun x => Eq.congr_right (moves g x).symm

variable {F : Type} [Field F] [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}
  {e : AlgebraicClosure F →+* PadicAlgCl ℓ}

theorem deRhamAt_iff (cont : Continuous ρ) {L : PadicHodge.LRep ℓ r} (hL : ∀ g : (localField e).fixingSubgroup, L g = ρ (restrict e g)) :
    DeRhamAt e ρ ↔ PadicHodge.DeR (localField e).fixingSubgroup L := by
  obtain ⟨f, linear, moves, -⟩ := exists_equiv ℓ
  let φ : (localField e).fixingSubgroup →* Gal(AlgebraicClosure F/F) := .mk' (restrict e) fun a b =>
    AlgEquiv.ext fun x => e.injective (by rw [AlgEquiv.mul_apply, restrict_spec, restrict_spec, restrict_spec]; rfl)
  have rep : PadicHodge.IsRepL (localField e).fixingSubgroup L := by
    refine ⟨(localField e).fixingSubgroup_isOpen, fun a ha b hb => ?_, continuousOn_iff_continuous_restrict.2 ?_⟩
    · exact (hL (⟨a, ha⟩ * ⟨b, hb⟩)).trans (((ρ.comp φ).map_mul ..).trans (congrArg₂ _ (hL ⟨a, ha⟩).symm (hL ⟨b, hb⟩).symm))
    · exact (Units.continuous_val.comp (cont.comp (continuous_restriction e φ (restrict_spec e)))).congr fun g => congrArg Units.val (hL g).symm
  have : IsDomain (DeRhamPeriodRingPlus₂ ℓ (AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ])) := isDomain_deRhamPlus (CompletedAlgebraicClosure ℤ_[ℓ] ℚ_[ℓ])
  have : CharZero (FontaineMazurTheory.DeRhamPeriods ℓ) := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] (FontaineMazurTheory.DeRhamPeriods ℓ)).injective
  refine (span_eq_top_iff' (B := FontaineMazurTheory.DeRhamPeriods ℓ) (fun g : (localField e).fixingSubgroup => action g.1) (fun g => (ρ (restrict e g)).val) f linear
    (fun g => PadicHodge.σD g.1) fun g => moves g.1).trans (.trans (exists_congr fun W => ?_) (and_iff_right rep).symm)
  simp only [← hL]
  exact Subtype.forall

theorem _root_.ReciprocityAllWeights.LocalGlobalCompatibility.deRhamAgrees : DeRhamDefinitionsAgree := fun F _ _ ℓ _ r ρ cont => by
  classical
  have mem (e : AlgebraicClosure F →+* PadicAlgCl ℓ) (g : PadicHodge.Γ ℓ) :
      g ∈ (localField e).fixingSubgroup ↔ ∀ x : F, g (e (algebraMap F _ x)) = e (algebraMap F _ x) :=
    (exists_restriction_iff e g).symm.trans ⟨fun ⟨s, h⟩ x => by rw [← h, s.commutes], exists_restriction e g.toRingEquiv⟩
  intro IsLocal
  have ex (e) : ∃ H L, IsLocal e H L := ⟨_, fun g => if h : g ∈ (localField e).fixingSubgroup then ρ (restrict e ⟨g, h⟩) else 1, mem e, fun g s h => by
    obtain ⟨k, rfl⟩ := exists_eq_restrict e h
    exact dif_pos k⟩
  have key (e H L) (h : IsLocal e H L) : DeRhamAt e ρ ↔ PadicHodge.DeR H L := by
    obtain rfl : (localField e).fixingSubgroup = H := Subgroup.ext fun g => (mem e g).trans (h.1 g).symm
    exact deRhamAt_iff cont fun g => h.2 _ _ (restrict_spec e g)
  exact ⟨ex, (isDeRham_iff ρ).trans (forall_congr' fun e => ⟨fun d H L h => (key e H L h).1 d, fun d => let ⟨H, L, h⟩ := ex e; (key e H L h).2 (d H L h)⟩)⟩

end ReciprocityAllWeights.LocalGlobalCompatibility.DeRham
