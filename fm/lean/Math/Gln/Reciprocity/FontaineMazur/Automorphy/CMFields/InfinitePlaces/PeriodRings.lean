import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.CrystallineDeRhamRings
import Gln.PadicHodgeTheory.PeriodRings.DeRhamPeriodRing

open WittVector PeriodRingTheory

namespace FontaineMazurTheory.Automorphy.CMFields.Comparison

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Fact (¬IsUnit (p : R))]

variable (p) in
structure IsDense {S : Type} [CommRing S] (i : R →+* S) : Prop where
  dvd : ∀ (n : ℕ) x, (p : S) ^ n ∣ i x → (p : R) ^ n ∣ x
  dense : ∀ y, ∃ x, (p : S) ∣ i x - y

theorem IsDense.exists_tilt {S : Type} [CommRing S] [Fact (¬IsUnit (p : S))] {i : R →+* S} (h : IsDense p i) :
    ∃ v : PreTilt S p →+* PreTilt R p, Function.Surjective v ∧
      ∀ x n r, Ideal.Quotient.mk _ r = PreTilt.coeff n (v x) ↔ Ideal.Quotient.mk _ (i r) = PreTilt.coeff n x := by
  obtain ⟨ε, eq⟩ : ∃ ε : ModP R p ≃+* ModP S p, ∀ r, ε (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (i r) := by
    refine ⟨.ofBijective (Ideal.quotientMap _ i (by simp [Ideal.span_le])) ⟨Ideal.quotientMap_injective' fun x mem => ?_, fun y => ?_⟩, fun _ => rfl⟩
    · simpa [Ideal.mem_span_singleton] using h.dvd 1 x (by simpa [Ideal.mem_span_singleton] using mem)
    · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨x, dvd⟩ := h.dense y
      exact ⟨Ideal.Quotient.mk _ x, Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 dvd)⟩
  exact ⟨Perfection.map p ε.symm.toRingHom, fun x => ⟨Perfection.map p ε.toRingHom x, Perfection.ext fun _ => ε.symm_apply_apply _⟩,
    fun x n r => eq r ▸ ε.eq_symm_apply⟩

theorem IsDense.exists_ainf {S : Type} [CommRing S] [Fact (¬IsUnit (p : S))] [IsAdicComplete (Ideal.span {(p : S)}) S] {i : R →+* S}
    (h : IsDense p i) : ∃ u : Ainf p S →+* Ainf p R, Function.Surjective u ∧ (∀ a, u a ∈ kerTheta p R ↔ fontaineTheta S p a = 0) ∧
      (∀ c, u (PadicHodge.zpW p _ c) = PadicHodge.zpW p _ c) ∧ ∀ (s : R →+* R) (t : S →+* S), (∀ x, i (s x) = t (i x)) → ∀ a, u (ainfMap p S t a) = ainfMap p R s (u a) := by
  obtain ⟨v, onto, coeff⟩ := h.exists_tilt
  refine ⟨WittVector.map v, map_surjective v onto, fun a => ?_, PadicHodge.wittVector_map_padicInt v, fun s t comm a => WittVector.ext fun m => Perfection.ext fun n => ?_⟩
  · have le (n : ℕ) : Ideal.span {(p : R)} ^ n ≤ (Ideal.span {(p : S)} ^ n).comap i := by simp [Ideal.span_singleton_pow, Ideal.span_le]
    have natural (n : ℕ) : (Ideal.quotientMap _ i (le (n + 1))).comp ((fontaineThetaModPPow R p n).comp (WittVector.map v)) = fontaineThetaModPPow S p n := by
      refine eq_of_apply_teichmuller_eq _ _ ⟨n + 1, ?_⟩ fun x => ?_
      · rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _
      obtain ⟨r, eq⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n (v x))
      rw [RingHom.comp_apply, RingHom.comp_apply, map_teichmuller, thetaMod_teichmuller eq, thetaMod_teichmuller ((coeff ..).1 eq), Ideal.quotientMap_mk, i.map_pow]
    have iff (n : ℕ) : fontaineThetaModPPow R p n (WittVector.map v a) = 0 ↔ fontaineTheta S p a ∈ Ideal.span {(p : S)} ^ (n + 1) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, mk_pow_fontaineTheta, ← natural]
      exact (map_eq_zero_iff _ (Ideal.quotientMap_injective' (H := le _) fun x => by simpa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] using h.dvd _ x)).symm
    simp only [kerTheta, Ideal.mem_iInf, RingHom.mem_ker, iff]
    exact ⟨fun mem => IsHausdorff.haus' (I := Ideal.span {(p : S)}) _ fun n => by simpa [SModEq.zero] using Ideal.pow_le_pow_right n.le_succ (mem n), fun e => by simp [e]⟩
  · obtain ⟨r, eq⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n (v (a.coeff m)))
    exact ((coeff (tiltMap p S t (a.coeff m)) n (s r)).2 (comm r ▸ (coeff_tiltMap t ((coeff ..).1 eq)).symm)).symm.trans (coeff_tiltMap s eq).symm

theorem algebraMap_mem_kerP (a : PadicHodge.Ainf p) : algebraMap _ (PadicHodge.AinfP p) a ∈ PadicHodge.kerP p ↔ PadicHodge.θ p a = 0 := by
  have eq : fontaineThetaInvertP (PadicHodge.PadicComplexIntegers₃ p) p (algebraMap _ _ a) = algebraMap _ _ (PadicHodge.θ p a) :=
    IsLocalization.Away.lift_eq _ (by simpa using IsLocalization.Away.algebraMap_isUnit (p : PadicHodge.PadicComplexIntegers₃ p)) a
  refine (Eq.congr_left eq).trans (map_eq_zero_iff _ (IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors (x := (p : PadicHodge.PadicComplexIntegers₃ p)) ?_)))
  exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem evalₐ_compMap {A B : Type} [CommRing A] [CommRing B] {I : Ideal A} {J : Ideal B} {f : A →+* B} (le : I ≤ J.comap f) {m : ℕ} {x y}
    (h : AdicCompletion.evalₐ I m x = Ideal.Quotient.mk _ y) : AdicCompletion.evalₐ J m (PadicHodge.compMap I J f le x) = Ideal.Quotient.mk _ (f y) := by
  simp [PadicHodge.evalₐ_compMap, PadicHodge.compLev, h]

variable [MulSemiringAction (PadicHodge.Γ p) R] {i : R →+* PadicHodge.PadicComplexIntegers₃ p}

theorem exists_positive {u : PadicHodge.Ainf p →+* Ainf p R} (ker : ∀ a, PadicHodge.θ p a = 0 → u a ∈ kerTheta p R)
    (comm : ∀ g a, u (PadicHodge.σA g a) = ainfMap p R (MulSemiringAction.toRingHom _ _ g) (u a)) : ∃ f : PadicHodge.BdRPlus p →+* DeRhamPeriodRingPlus₂ p R,
      (∀ a, f (algebraMap (PadicHodge.AinfP p) _ (algebraMap _ _ a)) = iota p R (u a)) ∧ ∀ g x, f (PadicHodge.σDp g x) = deRhamPlusAction p R g (f x) := by
  obtain ⟨f, eq⟩ : ∃ f : PadicHodge.AinfP p →+* AinfP p R, ∀ a, f (algebraMap _ _ a) = algebraMap _ _ (u a) :=
    ⟨_, IsLocalization.Away.lift_eq (g := (algebraMap _ (AinfP p R)).comp u) (p : PadicHodge.Ainf p) (by rw [map_natCast]; exact isUnit_p_Ainf_inv_p)⟩
  have le : PadicHodge.kerP p ≤ (kerThetaP p R).comap f := by
    rw [← IsLocalization.map_comap (.powers (p : PadicHodge.Ainf p)) (PadicHodge.AinfP p) (PadicHodge.kerP p), Ideal.map_le_iff_le_comap]
    intro a mem
    rw [Ideal.mem_comap, Ideal.mem_comap, eq]
    exact Ideal.mem_map_of_mem _ (ker a ((algebraMap_mem_kerP a).1 mem))
  have value (a) : algebraMap _ (DeRhamPeriodRingPlus₂ p R) (f (algebraMap _ _ a)) = iota p R (u a) := congrArg _ (eq a)
  refine ⟨PadicHodge.compMap _ _ f le, fun a => (PadicHodge.compMap_of _ _ f le _).trans (value a), fun g x => AdicCompletion.ext_evalₐ fun m => ?_⟩
  obtain ⟨y, near⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (PadicHodge.kerP p) m x)
  have moves : deRhamPlusAction p R g (algebraMap _ _ (f y)) = algebraMap _ _ (f (PadicHodge.extP (PadicHodge.σA g) y)) :=
    RingHom.congr_fun (IsLocalization.ringHom_ext (.powers (p : PadicHodge.Ainf p)) (j := (deRhamPlusAction p R g).toRingHom.comp ((algebraMap _ _).comp f))
      (k := (algebraMap _ _).comp (f.comp (PadicHodge.extP (PadicHodge.σA g)))) (RingHom.ext fun a => by
        simp only [RingHom.comp_apply, PadicHodge.ainfExtension_algebraMap, value, comm]; exact deRhamPlusAction_iota g _)) y
  have small : PadicHodge.compMap _ _ f le x - algebraMap _ _ (f y) ∈ fil p R m := by
    rw [mem_fil, map_sub, evalₐ_compMap le near.symm, evalₐ_algebraMap, sub_self]
  have := deRhamPlusAction_mem_fil g small
  rw [mem_fil, map_sub, map_sub, sub_eq_zero, moves, evalₐ_algebraMap] at this
  exact (evalₐ_compMap le (evalₐ_compMap (PadicHodge.ker_σ g) near.symm)).trans this.symm

theorem IsDense.exists_ringHom (h : IsDense p i) (C : Type) [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
    [Algebra R C] [IsC p R C] (comm : ∀ (g : PadicHodge.Γ p) x, i (g • x) = PadicHodge.σO g (i x)) : ∃ f : PadicHodge.BdR p →+* BdR p R,
      (∀ c : ℤ_[p], f (algebraMap _ _ c) = toB p R (qp p R c)) ∧ ∀ g x, f (PadicHodge.σD g x) = act p R g (f x) := by
  obtain ⟨u, onto, ker, linear, natural⟩ := h.exists_ainf
  obtain ⟨f, value, moves⟩ := exists_positive (u := u) (fun a => (ker a).2) fun g => natural _ (PadicHodge.σO g) (comm g)
  have : IsDomain (DeRhamPeriodRingPlus₂ p R) := isDomain_deRhamPlus C
  have regular : PadicHodge.deRhamSubmonoid p ≤ (nonZeroDivisors (DeRhamPeriodRingPlus₂ p R)).comap f := Submonoid.closure_le.2 <| by
    rintro _ ⟨a, generates : _ = _, rfl⟩
    obtain ⟨ξ, ne, span⟩ := exists_xi (p := p) (R := R) C
    obtain ⟨ξ, rfl⟩ := onto ξ
    have dvd := (algebraMap_mem_kerP ξ).2 ((ker ξ).1 (span ▸ Ideal.mem_span_singleton_self _))
    rw [generates, Ideal.mem_span_singleton] at dvd
    exact mem_nonZeroDivisors_of_ne_zero (ne_zero_of_dvd_ne_zero ((value ξ).trans_ne ((map_ne_zero_iff _ (iota_injective C)).2 ne))
      (map_dvd f (map_dvd (algebraMap (PadicHodge.AinfP p) (PadicHodge.BdRPlus p)) dvd)))
  obtain ⟨F, eq⟩ : ∃ F : PadicHodge.BdR p →+* BdR p R, ∀ x, F (algebraMap _ _ x) = toB p R (f x) := ⟨_, IsLocalization.map_eq regular⟩
  refine ⟨F, fun c => (eq _).trans (congrArg _ ((value (PadicHodge.zpW p _ c)).trans ?_)), fun g => RingHom.congr_fun
    (IsLocalization.ringHom_ext (PadicHodge.deRhamSubmonoid p) (j := F.comp (PadicHodge.σD g).toRingHom) (k := (act p R g).toRingHom.comp F) (RingHom.ext fun x => ?_))⟩
  · rw [linear, qp_coe_eq_zp]; rfl
  · have first : PadicHodge.σD g (algebraMap _ _ x) = algebraMap _ _ (PadicHodge.σDp g x) := by
      simp only [PadicHodge.σD, AlgHom.coe_mk]
      exact IsLocalization.map_eq (M := PadicHodge.deRhamSubmonoid p) (T := PadicHodge.deRhamSubmonoid p) (S := PadicHodge.BdR p) (Q := PadicHodge.BdR p) (g := PadicHodge.σDp g) _ x
    change F (PadicHodge.σD g (algebraMap _ _ x)) = act p R g (F (algebraMap _ _ x))
    rw [first, eq, eq, moves, act_toB]

end FontaineMazurTheory.Automorphy.CMFields.Comparison
