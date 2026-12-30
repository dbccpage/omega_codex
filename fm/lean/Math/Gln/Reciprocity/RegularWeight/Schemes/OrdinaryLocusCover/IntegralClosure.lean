import Gln.Reciprocity.RegularWeight.Schemes.OrdinaryLocusCover.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ProjectiveLine
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ClopenPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.VanishingRanges
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.EtaleBaseChange
section
open CategoryTheory Limits
open TensorProduct
noncomputable section
namespace UnitaryCusps
namespace IntegralClosureLift
open UniformisedCompactification (IsRingBaseChange)
section tens
variable {A T D E : Type} [CommRing A] [CommRing T] [CommRing D] [CommRing E] [Algebra A T] [Algebra A D]
def tm (e : T →+* E) (d : D →+* E) (h : e.comp (algebraMap A T) = d.comp (algebraMap A D)) : T ⊗[A] D →+* E :=
  letI : Algebra A E := (e.comp (algebraMap A T)).toAlgebra
  (Algebra.TensorProduct.lift
    ({ e with commutes' := fun _ => rfl } : T →ₐ[A] E)
    ({ d with commutes' := fun a => (RingHom.congr_fun h a).symm } : D →ₐ[A] E)
    (fun _ _ => Commute.all _ _)).toRingHom
theorem tensorLift_tmul₂ (e : T →+* E) (d : D →+* E) (h : e.comp (algebraMap A T) = d.comp (algebraMap A D))
    (t : T) (x : D) : tm e d h (t ⊗ₜ x) = e t * d x := by
  simp [tm]
theorem tensorLift_algebraMap (e : T →+* E) (d : D →+* E) (h : e.comp (algebraMap A T) = d.comp (algebraMap A D))
    (t : T) : tm e d h (algebraMap T (T ⊗[A] D) t) = e t := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, tensorLift_tmul₂, map_one,
    mul_one]
theorem bij_of_push {e : T →+* E} {d : D →+* E} (h : e.comp (algebraMap A T) = d.comp (algebraMap A D))
    (H : IsRingBaseChange (algebraMap A T) (algebraMap A D) e d) : Function.Bijective (tm e d h) := by
  let e0 := (CommRingCat.isPushout_tensorProduct A T D).isoIsPushout _ _ H
  have hL : ∀ l : T, e0.hom.hom (l ⊗ₜ (1 : D)) = e l := fun l => by
    have := congrArg (fun f => CommRingCat.Hom.hom f l) (IsPushout.inl_isoIsPushout_hom _ _
      (CommRingCat.isPushout_tensorProduct A T D) H)
    simp at this
    exact this
  have hR : ∀ r : D, e0.hom.hom ((1 : T) ⊗ₜ r) = d r := fun r => by
    have := congrArg (fun f => CommRingCat.Hom.hom f r) (IsPushout.inr_isoIsPushout_hom _ _
      (CommRingCat.isPushout_tensorProduct A T D) H)
    simp at this
    exact this
  have key : ⇑(tm e d h) = ⇑e0.commRingCatIsoToRingEquiv := by
    funext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul t y =>
      have : (t ⊗ₜ[A] y : T ⊗[A] D) = (t ⊗ₜ (1 : D)) * ((1 : T) ⊗ₜ y) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [tensorLift_tmul₂, this, map_mul]
      exact (congrArg₂ _ (hL t) (hR y)).symm
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [key]
  exact e0.commRingCatIsoToRingEquiv.bijective
theorem push_of_bij {e : T →+* E} {d : D →+* E} (h : e.comp (algebraMap A T) = d.comp (algebraMap A D))
    (hb : Function.Bijective (tm e d h)) : IsRingBaseChange (algebraMap A T) (algebraMap A D) e d := by
  let eΦ := (RingEquiv.ofBijective _ hb).toCommRingCatIso
  refine (CommRingCat.isPushout_tensorProduct A T D).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) eΦ
    (by simp) (by simp) ?_ ?_
  · ext l
    simp [eΦ]
    exact (tensorLift_tmul₂ e d h l 1).trans (by simp)
  · ext b
    simp [eΦ]
    exact (tensorLift_tmul₂ e d h 1 b).trans (by simp)
end tens
section clos
variable {A T D E : Type} [CommRing A] [CommRing T] [CommRing D] [CommRing E] [Algebra A T] [Algebra A D]
  [Algebra T E]
theorem int_of (d : D →+* E) (hc : (algebraMap T E).comp (algebraMap A T) = d.comp (algebraMap A D)) {x : D}
    (hx : IsIntegral A x) : IsIntegral T (d x) := by
  obtain ⟨p, hm, hp⟩ := hx
  refine ⟨p.map (algebraMap A T), hm.map _, ?_⟩
  rw [Polynomial.eval₂_map, hc, ← Polynomial.hom_eval₂, hp, map_zero]
def integralClosureMap (d : D →+* E) (hc : (algebraMap T E).comp (algebraMap A T) = d.comp (algebraMap A D)) :
    integralClosure A D →+* integralClosure T E :=
  (d.comp (integralClosure A D).val.toRingHom).codRestrict (integralClosure T E).toSubring
    fun x => int_of d hc x.2
theorem coe_dres_apply (d : D →+* E) (hc : (algebraMap T E).comp (algebraMap A T) = d.comp (algebraMap A D))
    (x : integralClosure A D) : ((integralClosureMap d hc x : integralClosure T E) : E) = d x := rfl
theorem algebraMap_comp_eq_dres_comp (d : D →+* E) (hc : (algebraMap T E).comp (algebraMap A T) = d.comp (algebraMap A D)) :
    (algebraMap T (integralClosure T E)).comp (algebraMap A T) =
      (integralClosureMap d hc).comp (algebraMap A (integralClosure A D)) := by
  ext a
  exact RingHom.congr_fun hc a
theorem coe_tensorLift_integralClosure (d : D →+* E) (hc : (algebraMap T E).comp (algebraMap A T) = d.comp (algebraMap A D))
    (w : T ⊗[A] integralClosure A D) :
    ((tm (algebraMap T (integralClosure T E)) (integralClosureMap d hc) (algebraMap_comp_eq_dres_comp d hc) w : integralClosure T E) : E) =
      tm (algebraMap T E) d hc (Algebra.TensorProduct.map (AlgHom.id A T) (integralClosure A D).val w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul t y => simp [tensorLift_tmul₂]; rfl
  | add x y hx hy => simp only [map_add, hx, hy, AddMemClass.coe_add]
theorem isRingBaseChange_integralClosure [Algebra.Smooth A T] (d : D →+* E)
    (hc : (algebraMap T E).comp (algebraMap A T) = d.comp (algebraMap A D))
    (H : IsRingBaseChange (algebraMap A T) (algebraMap A D) (algebraMap T E) d) :
    IsRingBaseChange (algebraMap A T) (algebraMap A (integralClosure A D)) (algebraMap T (integralClosure T E))
      (integralClosureMap d hc) := by
  have hb := bij_of_push hc H
  have hT := TensorProduct.toIntegralClosure_bijective_of_smooth (R := A) (S := T) (B := D)
  refine push_of_bij (algebraMap_comp_eq_dres_comp d hc) ⟨?_, ?_⟩
  · intro x y hxy
    apply hT.1
    apply Subtype.ext
    apply hb.1
    have := congrArg Subtype.val hxy
    rw [coe_tensorLift_integralClosure, coe_tensorLift_integralClosure] at this
    exact this
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := hb.2 y
    let Φ : T ⊗[A] D →ₐ[T] E :=
      { tm (algebraMap T E) d hc with commutes' := tensorLift_algebraMap (algebraMap T E) d hc }
    have hz : IsIntegral T z := by
      refine (isIntegral_algHom_iff Φ hb.1).mp hy
    obtain ⟨w, hw⟩ := hT.2 ⟨z, hz⟩
    refine ⟨w, Subtype.ext ?_⟩
    rw [coe_tensorLift_integralClosure]
    exact congrArg _ (congrArg Subtype.val hw)
end clos
end IntegralClosureLift
end UnitaryCusps
end
end
section
open CategoryTheory Limits
open TensorProduct
noncomputable section
namespace UnitaryCusps
namespace IntegralClosureLift
section loc
variable {A T Tg : Type} [CommRing A] [CommRing T] [CommRing Tg] [Algebra A T] [Algebra T Tg] [Algebra A Tg]
  [IsScalarTower A T Tg] (s : T) [IsLocalization.Away s Tg]
def lc (C : Type) [CommRing C] [Algebra A C] : T ⊗[A] C →ₐ[T] Tg ⊗[A] C :=
  Algebra.TensorProduct.map (Algebra.ofId T Tg) (AlgHom.id A C)
theorem lc_loc (C : Type) [CommRing C] [Algebra A C] :
    letI := (lc (A := A) (T := T) (Tg := Tg) C).toRingHom.toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid (T ⊗[A] C) (Submonoid.powers s)) (Tg ⊗[A] C) := by
  letI := (lc (A := A) (T := T) (Tg := Tg) C).toRingHom.toAlgebra
  refine IsLocalization.tensorProduct_tensorProduct _ _ (.powers s) _ ?_
  ext <;> simp [RingHom.algebraMap_toAlgebra, lc]
theorem lc_zero {C : Type} [CommRing C] [Algebra A C] (x : T ⊗[A] C) :
    lc (A := A) (T := T) (Tg := Tg) C x = 0 ↔ ∃ N : ℕ, s ^ N • x = 0 := by
  letI := (lc (A := A) (T := T) (Tg := Tg) C).toRingHom.toAlgebra
  have := lc_loc (A := A) (Tg := Tg) s C
  have h := IsLocalization.map_eq_zero_iff (Algebra.algebraMapSubmonoid (T ⊗[A] C) (Submonoid.powers s))
    (Tg ⊗[A] C) x
  change lc (A := A) (T := T) (Tg := Tg) C x = 0 ↔ _ at h
  rw [h]
  constructor
  · rintro ⟨⟨_, ⟨_, ⟨N, rfl⟩, rfl⟩⟩, hm⟩
    exact ⟨N, by rw [Algebra.smul_def]; exact hm⟩
  · rintro ⟨N, hN⟩
    exact ⟨⟨_, ⟨_, ⟨N, rfl⟩, rfl⟩⟩, by rw [Algebra.smul_def] at hN; exact hN⟩
theorem lc_surj {C : Type} [CommRing C] [Algebra A C] (z : Tg ⊗[A] C) :
    ∃ (N : ℕ) (x : T ⊗[A] C), lc (A := A) (T := T) (Tg := Tg) C x = s ^ N • z := by
  letI := (lc (A := A) (T := T) (Tg := Tg) C).toRingHom.toAlgebra
  have := lc_loc (A := A) (Tg := Tg) s C
  obtain ⟨⟨x, ⟨_, ⟨_, ⟨N, rfl⟩, rfl⟩⟩⟩, hx⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid (T ⊗[A] C) (Submonoid.powers s)) z
  refine ⟨N, x, ?_⟩
  change z * lc (A := A) (T := T) (Tg := Tg) C (algebraMap T _ (s ^ N)) = lc (A := A) (T := T) (Tg := Tg) C x at hx
  rw [← hx, AlgHom.commutes, Algebra.smul_def, mul_comm]
end loc
section loc2
variable {A T Tg D E : Type} [CommRing A] [CommRing T] [CommRing Tg] [CommRing D] [CommRing E] [Algebra A T]
  [Algebra T Tg] [Algebra A Tg] [IsScalarTower A T Tg] (s : T) [IsLocalization.Away s Tg] [Algebra A D]
def jj (A D T : Type) [CommRing A] [CommRing D] [CommRing T] [Algebra A D] [Algebra A T] :
    T ⊗[A] integralClosure A D →ₐ[T] T ⊗[A] D :=
  Algebra.TensorProduct.map (AlgHom.id T T) (integralClosure A D).val
theorem lc_apply_tensor_integralClosure (x : T ⊗[A] integralClosure A D) :
    lc (A := A) (T := T) (Tg := Tg) D (jj A D T x) = jj A D Tg (lc (A := A) (T := T) (Tg := Tg) _ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul t y => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
theorem comparison_injective_of_smooth [Algebra.Smooth A Tg] : Function.Injective (jj A D Tg) := by
  have hT := TensorProduct.toIntegralClosure_bijective_of_smooth (R := A) (S := Tg) (B := D)
  exact fun x y h => hT.1 (Subtype.ext h)
include s in
theorem tors [Algebra.Smooth A Tg] (x : T ⊗[A] integralClosure A D) (N : ℕ) (hx : s ^ N • jj A D T x = 0) :
    ∃ M : ℕ, s ^ M • x = 0 := by
  have h1 : jj A D T (s ^ N • x) = 0 := by rw [map_smul]; exact hx
  have h2 : jj A D Tg (lc (A := A) (T := T) (Tg := Tg) _ (s ^ N • x)) = 0 := by rw [← lc_apply_tensor_integralClosure, h1, map_zero]
  have h3 : lc (A := A) (T := T) (Tg := Tg) _ (s ^ N • x) = 0 := comparison_injective_of_smooth (h2.trans (map_zero _).symm)
  obtain ⟨M, hM⟩ := (lc_zero s _).mp h3
  exact ⟨M + N, by rw [pow_add, mul_smul]; exact hM⟩
include s in
theorem lift [Algebra.Smooth A Tg] (w : T ⊗[A] D) (p : Polynomial T) (hm : p.Monic) (M : ℕ)
    (hp : s ^ M • Polynomial.aeval w p = 0) : ∃ (N : ℕ) (x : T ⊗[A] integralClosure A D), jj A D T x = s ^ N • w := by
  have hT := TensorProduct.toIntegralClosure_bijective_of_smooth (R := A) (S := Tg) (B := D)
  have h0 : lc (A := A) (T := T) (Tg := Tg) D (Polynomial.aeval w p) = 0 := (lc_zero s _).mpr ⟨M, hp⟩
  have hint : IsIntegral Tg (lc (A := A) (T := T) (Tg := Tg) D w) := ⟨p.map (algebraMap T Tg), hm.map _, by
    rw [Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply,
      h0]⟩
  obtain ⟨z, hz⟩ := hT.2 ⟨_, hint⟩
  have hz' : jj A D Tg z = lc (A := A) (T := T) (Tg := Tg) D w := congrArg Subtype.val hz
  obtain ⟨N, x, hx⟩ := lc_surj (A := A) s z
  have h4 : lc (A := A) (T := T) (Tg := Tg) D (jj A D T x - s ^ N • w) = 0 := by
    rw [map_sub, lc_apply_tensor_integralClosure, hx, ← algebraMap_smul Tg (s ^ N) z, map_smul, hz', algebraMap_smul, map_smul, sub_self]
  obtain ⟨M', hM'⟩ := (lc_zero s _).mp h4
  refine ⟨M' + N, s ^ M' • x, ?_⟩
  rw [smul_sub, sub_eq_zero] at hM'
  rw [map_smul, pow_add, mul_smul]
  exact hM'
end loc2
end IntegralClosureLift
end UnitaryCusps
end
end
section
open CategoryTheory Limits
open TensorProduct
noncomputable section
namespace UnitaryCusps
namespace IntegralClosureLift
open UniformisedCompactification (IsRingBaseChange)
theorem localPushout_integralClosure {A T D E : Type} [CommRing A] [CommRing T] [CommRing D] [CommRing E] [Algebra A T]
    [Algebra A D] [Algebra T E] (Tg : Type) [CommRing Tg] [Algebra T Tg] [Algebra A Tg] [IsScalarTower A T Tg]
    (g : A) [IsLocalization.Away (algebraMap A T g) Tg] [Algebra.Smooth A Tg] (d : D →+* E)
    (hc : (algebraMap T E).comp (algebraMap A T) = d.comp (algebraMap A D))
    (hL : IsPushoutAwayFrom (algebraMap A D) (algebraMap A T) (algebraMap T E) d g) :
    IsPushoutAwayFrom (algebraMap A (integralClosure A D)) (algebraMap A T) (algebraMap T (integralClosure T E))
      (integralClosureMap d hc) g := by
  set s := algebraMap A T g with hsdef
  refine ⟨(algebraMap_comp_eq_dres_comp d hc).symm, ?_⟩
  intro E₂ _ e₂ d₂ H θ h1 h2
  have hF : IsRingBaseChange (algebraMap A T) (algebraMap A D) Algebra.TensorProduct.includeLeftRingHom
      (Algebra.TensorProduct.includeRight (R := A) (A := T) (B := D)).toRingHom :=
    CommRingCat.isPushout_tensorProduct A T D
  obtain ⟨ha, hb⟩ := hL.2 (T ⊗[A] D) _ _ hF (tm (algebraMap T E) d hc) (by ext t; simp [tensorLift_tmul₂])
    (by ext x; simp [tensorLift_tmul₂])
  have hc₂ : e₂.comp (algebraMap A T) = d₂.comp (algebraMap A (integralClosure A D)) := by
    have := congrArg CommRingCat.Hom.hom H.w
    simpa using this
  have hcb := bij_of_push hc₂ H
  have rel : ∀ x, ((θ (tm e₂ d₂ hc₂ x) : integralClosure T E) : E) =
      tm (algebraMap T E) d hc (jj A D T x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul t y =>
      rw [tensorLift_tmul₂, map_mul, ← RingHom.comp_apply θ e₂ t, h1, ← RingHom.comp_apply θ d₂ y, h2]
      simp [jj, tensorLift_tmul₂, coe_dres_apply]
    | add x y hx hy => rw [map_add, map_add, AddMemClass.coe_add, hx, hy, map_add, map_add]
  have tmsmul : ∀ (t : T) w, tm (algebraMap T E) d hc (t • w) = algebraMap T E t * tm (algebraMap T E) d hc w := by
    intro t w
    rw [Algebra.smul_def, map_mul, tensorLift_algebraMap]
  have hs : ∀ (N : ℕ) (w : T ⊗[A] D), Algebra.TensorProduct.includeLeftRingHom s ^ N * w = s ^ N • w := by
    intro N w
    rw [Algebra.smul_def, map_pow]
    rfl
  constructor
  · intro y
    obtain ⟨N, w, hw⟩ := ha y.1
    have hint : IsIntegral T (tm (algebraMap T E) d hc w) := by
      rw [hw]
      exact ((isIntegral_algebraMap (x := s)).pow N).mul y.2
    obtain ⟨p, hm, hp⟩ := hint
    let Φ : T ⊗[A] D →ₐ[T] E := { tm (algebraMap T E) d hc with commutes' := tensorLift_algebraMap (algebraMap T E) d hc }
    have h0 : tm (algebraMap T E) d hc (Polynomial.aeval w p) = 0 :=
      (Polynomial.aeval_algHom_apply Φ w p).symm.trans hp
    obtain ⟨M, hM⟩ := hb _ h0
    obtain ⟨N', x, hx⟩ := lift (Tg := Tg) s w p hm M (by rw [← hs]; exact hM)
    refine ⟨N + N', tm e₂ d₂ hc₂ x, Subtype.ext ?_⟩
    rw [rel, hx, tmsmul, hw]
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    rw [pow_add]
    change _ = (algebraMap T E s) ^ N * (algebraMap T E s) ^ N' * (y : E)
    simp only [map_pow, hsdef]
    ring
  · intro x hx
    obtain ⟨x₀, rfl⟩ := hcb.2 x
    have h0 : tm (algebraMap T E) d hc (jj A D T x₀) = 0 := by
      rw [← rel, hx]
      rfl
    obtain ⟨N, hN⟩ := hb _ h0
    obtain ⟨M, hM⟩ := tors (Tg := Tg) s x₀ N (by rw [← hs]; exact hN)
    refine ⟨M, ?_⟩
    have : tm e₂ d₂ hc₂ (s ^ M • x₀) = e₂ s ^ M * tm e₂ d₂ hc₂ x₀ := by
      rw [Algebra.smul_def, map_mul, tensorLift_algebraMap, map_pow]
    rw [← this, hM, map_zero]
end IntegralClosureLift
open IntegralClosureLift in
theorem rNorm : LiftPassesToIntegralClosure := by
  intro A D T _ _ _ π G u₁ u₂ h₁ h₂ hL
  obtain ⟨E, _, e, d₁, d₂, H₁, hc₂, hP⟩ := hL
  letI : Algebra A D := π.toAlgebra
  letI : Algebra T E := e.toAlgebra
  have hc₁ : e.comp u₁ = d₁.comp π := by
    have := congrArg CommRingCat.Hom.hom H₁.w
    simpa using this
  refine ⟨icl e, inferInstance, toIntegralClosure₂ e, (letI := u₁.toAlgebra; integralClosureMap d₁ hc₁),
    (letI := u₂.toAlgebra; integralClosureMap d₂ hc₂.symm), ?_, ?_, ?_⟩
  · letI : Algebra A T := u₁.toAlgebra
    haveI : Algebra.Etale A T := h₁
    exact isRingBaseChange_integralClosure d₁ hc₁ H₁
  · exact RingHom.ext fun a => Subtype.ext (RingHom.congr_fun hc₂ a)
  · intro g hg
    letI : Algebra A T := u₂.toAlgebra
    let Tg := Localization.Away (u₂ g)
    haveI : IsLocalization.Away (algebraMap A T g) Tg := Localization.isLocalization
    have e1 : (algebraMap A (Localization.Away g)).Etale :=
      RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway g)
    have e2 := RingHom.Etale.stableUnderComposition _ _ e1 (h₂ g hg)
    have e3 : algebraMap A Tg = (Localization.awayMap u₂ g).comp (algebraMap A (Localization.Away g)) := by
      ext a
      rw [RingHom.comp_apply, Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq,
        IsScalarTower.algebraMap_apply A T Tg]
      rfl
    haveI : Algebra.Etale A Tg := RingHom.etale_algebraMap.mp (e3 ▸ e2)
    exact localPushout_integralClosure Tg g d₂ hc₂.symm (hP g hg)
end UnitaryCusps
end
end
section
open CategoryTheory Limits
namespace UnitaryCusps
namespace LocalisedPushout
variable {A D T E Ag Dg Tg Eg E₂ L : Type} [CommRing A] [CommRing D] [CommRing T] [CommRing E]
  [CommRing Ag] [CommRing Dg] [CommRing Tg] [CommRing Eg] [CommRing E₂] [CommRing L]
  [Algebra A Ag] [Algebra D Dg] [Algebra T Tg] [Algebra E Eg] [Algebra E₂ L]

theorem localPushout_aux (π : A →+* D) (u : A →+* T) (e : T →+* E) (d : D →+* E) (g : A)
    [IsLocalization.Away g Ag] [IsLocalization.Away (π g) Dg] [IsLocalization.Away (u g) Tg]
    [IsLocalization.Away (e (u g)) Eg]
    (πg : Ag →+* Dg) (ug : Ag →+* Tg) (eg : Tg →+* Eg) (dg : Dg →+* Eg)
    (hπ : πg.comp (algebraMap A Ag) = (algebraMap D Dg).comp π)
    (hu : ug.comp (algebraMap A Ag) = (algebraMap T Tg).comp u)
    (he : eg.comp (algebraMap T Tg) = (algebraMap E Eg).comp e)
    (hd : dg.comp (algebraMap D Dg) = (algebraMap E Eg).comp d)
    (H : IsPushout (CommRingCat.ofHom πg) (CommRingCat.ofHom ug) (CommRingCat.ofHom dg)
      (CommRingCat.ofHom eg))
    (e₂ : T →+* E₂) (d₂ : D →+* E₂) (hB : UniformisedCompactification.IsRingBaseChange u π e₂ d₂) [IsLocalization.Away (e₂ (u g)) L]
    (θ : E₂ →+* E) (h1 : θ.comp e₂ = e) (h2 : θ.comp d₂ = d) :
    (∀ y, ∃ (N : ℕ) (x : E₂), θ x = e (u g) ^ N * y) ∧ ∀ x, θ x = 0 → ∃ N : ℕ, e₂ (u g) ^ N * x = 0 := by
  have w₂ : e₂.comp u = d₂.comp π := congrArg CommRingCat.Hom.hom hB.w
  have wg : ∀ a, e₂ (u a) = d₂ (π a) := fun a => congrArg (fun f : A →+* E₂ => f a) w₂
  have θg1 : θ (e₂ (u g)) = e (u g) := congrArg (fun f : T →+* E => f (u g)) h1
  have cu' : IsUnit (((algebraMap E₂ L).comp e₂) (u g)) := IsLocalization.Away.algebraMap_isUnit (e₂ (u g))
  have cd' : IsUnit (((algebraMap E₂ L).comp d₂) (π g)) := by
    change IsUnit (algebraMap E₂ L (d₂ (π g))); rw [← wg]; exact cu'
  have hτ : (IsLocalization.Away.lift (S := Tg) (u g) cu').comp (algebraMap T Tg) = (algebraMap E₂ L).comp e₂ := by
    ext x; exact IsLocalization.Away.lift_eq (u g) cu' x
  have hδ : (IsLocalization.Away.lift (S := Dg) (π g) cd').comp (algebraMap D Dg) = (algebraMap E₂ L).comp d₂ := by
    ext x; exact IsLocalization.Away.lift_eq (π g) cd' x
  have hτδ : (IsLocalization.Away.lift (S := Tg) (u g) cu').comp ug =
      (IsLocalization.Away.lift (S := Dg) (π g) cd').comp πg := by
    refine IsLocalization.ringHom_ext (Submonoid.powers g) ?_
    rw [RingHom.comp_assoc, RingHom.comp_assoc, hu, hπ, ← RingHom.comp_assoc, ← RingHom.comp_assoc, hτ, hδ,
      RingHom.comp_assoc, RingHom.comp_assoc, w₂]
  obtain ⟨ξc, hξd, hξe⟩ := H.exists_desc (CommRingCat.ofHom (IsLocalization.Away.lift (S := Dg) (π g) cd'))
    (CommRingCat.ofHom (IsLocalization.Away.lift (S := Tg) (u g) cu')) (by
      ext x; exact congrArg (fun f : Ag →+* L => f x) hτδ.symm)
  have hξd' : ξc.hom.comp dg = IsLocalization.Away.lift (S := Dg) (π g) cd' := congrArg CommRingCat.Hom.hom hξd
  have hξe' : ξc.hom.comp eg = IsLocalization.Away.lift (S := Tg) (u g) cu' := congrArg CommRingCat.Hom.hom hξe
  have bu' : IsUnit (((algebraMap E Eg).comp θ) (e₂ (u g))) := by
    change IsUnit (algebraMap E Eg (θ (e₂ (u g)))); rw [θg1]
    exact IsLocalization.Away.algebraMap_isUnit (e (u g))
  have hθ : (IsLocalization.Away.lift (S := L) (e₂ (u g)) bu').comp (algebraMap E₂ L) =
      (algebraMap E Eg).comp θ := by
    ext x; exact IsLocalization.Away.lift_eq (e₂ (u g)) bu' x
  have ext2 : ∀ φ ψ : E₂ →+* L, φ.comp e₂ = ψ.comp e₂ → φ.comp d₂ = ψ.comp d₂ → φ = ψ := by
    intro φ ψ h₀ h₁
    exact congrArg CommRingCat.Hom.hom (hB.hom_ext (k := CommRingCat.ofHom φ) (l := CommRingCat.ofHom ψ)
      (by ext1; exact h₀) (by ext1; exact h₁))
  set θg := IsLocalization.Away.lift (S := L) (e₂ (u g)) bu'
  set ξ := ξc.hom
  have k1 : ξ.comp θg = RingHom.id L := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (e₂ (u g))) ?_
    rw [RingHom.comp_assoc, hθ, RingHom.id_comp, ← RingHom.comp_assoc]
    refine ext2 _ _ ?_ ?_
    · ext x
      change ξ (algebraMap E Eg (θ (e₂ x))) = algebraMap E₂ L (e₂ x)
      rw [show θ (e₂ x) = e x from congrArg (fun f : T →+* E => f x) h1,
        show algebraMap E Eg (e x) = eg (algebraMap T Tg x) from (congrArg (fun f : T →+* Eg => f x) he).symm]
      exact (congrArg (fun f : Tg →+* L => f (algebraMap T Tg x)) hξe').trans
        (congrArg (fun f : T →+* L => f x) hτ)
    · ext x
      change ξ (algebraMap E Eg (θ (d₂ x))) = algebraMap E₂ L (d₂ x)
      rw [show θ (d₂ x) = d x from congrArg (fun f : D →+* E => f x) h2,
        show algebraMap E Eg (d x) = dg (algebraMap D Dg x) from (congrArg (fun f : D →+* Eg => f x) hd).symm]
      exact (congrArg (fun f : Dg →+* L => f (algebraMap D Dg x)) hξd').trans
        (congrArg (fun f : D →+* L => f x) hδ)
  have k2 : θg.comp ξ = RingHom.id Eg := by
    have := H.hom_ext (k := CommRingCat.ofHom (θg.comp ξ)) (l := CommRingCat.ofHom (RingHom.id Eg)) ?_ ?_
    · exact congrArg CommRingCat.Hom.hom this
    · ext1; change (θg.comp ξ).comp dg = dg
      rw [RingHom.comp_assoc, hξd']
      refine IsLocalization.ringHom_ext (Submonoid.powers (π g)) ?_
      rw [RingHom.comp_assoc, hδ, ← RingHom.comp_assoc, hθ, RingHom.comp_assoc, h2, hd]
    · ext1; change (θg.comp ξ).comp eg = eg
      rw [RingHom.comp_assoc, hξe']
      refine IsLocalization.ringHom_ext (Submonoid.powers (u g)) ?_
      rw [RingHom.comp_assoc, hτ, ← RingHom.comp_assoc, hθ, RingHom.comp_assoc, h1, he]
  have hθξ : ∀ y : Eg, θg (ξ y) = y := fun y => congrArg (fun f : Eg →+* Eg => f y) k2
  have hξθ : ∀ z : L, ξ (θg z) = z := fun z => congrArg (fun f : L →+* L => f z) k1
  have hθc : ∀ x : E₂, θg (algebraMap E₂ L x) = algebraMap E Eg (θ x) :=
    fun x => congrArg (fun f : E₂ →+* Eg => f x) hθ
  refine ⟨fun y => ?_, fun x hx => ?_⟩
  · obtain ⟨⟨x₁, s, hs⟩, hx₁⟩ := IsLocalization.surj (Submonoid.powers (e₂ (u g))) (ξ (algebraMap E Eg y))
    obtain ⟨n, rfl⟩ := hs
    have h3 := congrArg θg hx₁
    simp only [map_mul, hθξ, hθc, map_pow, θg1] at h3
    rw [← map_pow, ← map_mul] at h3
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (e (u g))) Eg).mp h3
    refine ⟨m + n, e₂ (u g) ^ m * x₁, ?_⟩
    simp only [map_mul, map_pow, θg1] at hm ⊢
    rw [← hm]; ring
  · have h3 : algebraMap E₂ L x = 0 := by rw [← hξθ (algebraMap E₂ L x), hθc, hx, map_zero, map_zero]
    obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (e₂ (u g))) L x).mp h3
    exact ⟨N, hN⟩

theorem localPushout_of_isPushout_away (π : A →+* D) (u : A →+* T) (e : T →+* E) (d : D →+* E) (g : A)
    [IsLocalization.Away g Ag] [IsLocalization.Away (π g) Dg] [IsLocalization.Away (u g) Tg]
    [IsLocalization.Away (e (u g)) Eg]
    (πg : Ag →+* Dg) (ug : Ag →+* Tg) (eg : Tg →+* Eg) (dg : Dg →+* Eg)
    (hπ : πg.comp (algebraMap A Ag) = (algebraMap D Dg).comp π)
    (hu : ug.comp (algebraMap A Ag) = (algebraMap T Tg).comp u)
    (he : eg.comp (algebraMap T Tg) = (algebraMap E Eg).comp e)
    (hd : dg.comp (algebraMap D Dg) = (algebraMap E Eg).comp d) (hw : d.comp π = e.comp u)
    (H : IsPushout (CommRingCat.ofHom πg) (CommRingCat.ofHom ug) (CommRingCat.ofHom dg)
      (CommRingCat.ofHom eg)) : IsPushoutAwayFrom π u e d g :=
  ⟨hw, fun _ _ e₂ d₂ hB θ h1 h2 => localPushout_aux (L := Localization.Away (e₂ (u g))) π u e d g πg ug eg dg
    hπ hu he hd H e₂ d₂ hB θ h1 h2⟩

theorem flat_away (π : A →+* D) (g : A) [IsLocalization.Away g Ag] [IsLocalization.Away (π g) Dg]
    (m : Ag →+* Dg) (hm : m.comp (algebraMap A Ag) = (algebraMap D Dg).comp π) (hf : m.Flat) :
    (Localization.awayMap π g).Flat := by
  let i₁ := IsLocalization.algEquiv (Submonoid.powers g) (Localization.Away g) Ag
  let i₂ := IsLocalization.algEquiv (Submonoid.powers (π g)) (Localization.Away (π g)) Dg
  have key : Localization.awayMap π g = (i₂.symm.toRingEquiv.toRingHom.comp m).comp i₁.toRingEquiv.toRingHom := by
    refine IsLocalization.ringHom_ext (Submonoid.powers g) ?_
    ext x
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
    rw [show m (algebraMap A Ag x) = algebraMap D Dg (π x) from congrArg (fun f : A →+* Dg => f x) hm,
      AlgEquiv.commutes]
    exact IsLocalization.map_eq _ _
  rw [key]
  exact RingHom.Flat.comp (RingHom.Flat.of_bijective i₁.bijective)
    (RingHom.Flat.comp hf (RingHom.Flat.of_bijective i₂.symm.bijective))
end LocalisedPushout
end UnitaryCusps
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
namespace UnitaryCusps
namespace SectionSeparationGluing

theorem eq_of_mul_pow_eq_of_isUnit {S : Type} [CommRing S] (s t P Q Yi Yj : S) (M N : ℕ) (hP : IsUnit P) (hQ : IsUnit Q)
    (hs : s * P ^ N = Yi) (ht : t * Q ^ N = Yj) (h : (P * Q) ^ M * (Q ^ N * Yi - P ^ N * Yj) = 0) : s = t := by
  have h' := ((hP.mul hQ).pow M).mul_right_eq_zero.mp h
  have : (s - t) * (P ^ N * Q ^ N) = 0 := by linear_combination Q ^ N * hs - P ^ N * ht + h'
  exact sub_eq_zero.mp (((hP.pow N).mul (hQ.pow N)).mul_left_eq_zero.mp this)

theorem res_res {X : Scheme} {W V R : X.Opens} (a : W ⟶ V) (b : V ⟶ R) (c : W ⟶ R) (z : Γ(X, R)) :
    X.presheaf.map a.op (X.presheaf.map b.op z) = X.presheaf.map c.op z := by
  rw [Subsingleton.elim c (a ≫ b), op_comp, Functor.map_comp]; rfl

variable {A : Type} [CommRing A]

theorem sep_of {X : Scheme} {R : X.Opens} (p : A →+* Γ(X, R)) (G : Finset A)
    (hc : ∀ x ∈ R, ∃ g ∈ G, x ∈ X.basicOpen (p g)) : IsSeparatedForCover p G := by
  intro y hy
  refine TopCat.Presheaf.section_ext X.sheaf R y 0 fun x hx => ?_
  obtain ⟨g, hg, hxg⟩ := hc x hx
  obtain ⟨N, hN⟩ := hy g hg
  have hu := (X.mem_basicOpen (f := p g) x hx).mp hxg
  have h2 := congrArg (X.presheaf.germ R x hx) hN
  rw [map_mul, map_pow, map_zero] at h2
  rw [map_zero]
  exact (hu.pow N).mul_right_eq_zero.mp h2

theorem glue_of {X : Scheme} {R : X.Opens} (p : A →+* Γ(X, R)) (G : Finset A)
    (hc : ∀ x ∈ R, ∃ g ∈ G, x ∈ X.basicOpen (p g)) (hK : IsCompact (R : Set X)) : HasFractionGluing p G := by
  intro N y hy
  let V : G → X.Opens := fun g => X.basicOpen (p g.1)
  let iUV : ∀ g, V g ⟶ R := fun g => homOfLE (X.basicOpen_le _)
  have hu : ∀ g : G, IsUnit (X.presheaf.map (iUV g).op (p g.1)) := fun g =>
    RingedSpace.isUnit_res_basicOpen X.toRingedSpace (p g.1)
  let sf : ∀ g : G, Γ(X, V g) := fun g => X.presheaf.map (iUV g).op (y g.1) * (((hu g).unit⁻¹ : (Γ(X, V g))ˣ) : Γ(X, V g)) ^ N
  have hsf : ∀ g, sf g * (X.presheaf.map (iUV g).op (p g.1)) ^ N = X.presheaf.map (iUV g).op (y g.1) := by
    intro g
    simp only [sf, mul_assoc, ← mul_pow]
    rw [show (((hu g).unit⁻¹ : (Γ(X, V g))ˣ) : Γ(X, V g)) * X.presheaf.map (iUV g).op (p g.1) = 1 from
      (hu g).val_inv_mul, one_pow, mul_one]
  have compat : TopCat.Presheaf.IsCompatible X.sheaf.1 V sf := by
    intro i j
    let c : V i ⊓ V j ⟶ R := homOfLE (inf_le_left.trans (X.basicOpen_le _))
    refine eq_of_mul_pow_eq_of_isUnit _ _ (X.presheaf.map c.op (p i.1)) (X.presheaf.map c.op (p j.1))
      (X.presheaf.map c.op (y i.1)) (X.presheaf.map c.op (y j.1)) (hy i.1 i.2 j.1 j.2).choose N ?_ ?_ ?_ ?_ ?_
    · rw [← res_res (Opens.infLELeft (V i) (V j)) (iUV i) c]; exact (hu i).map _
    · rw [← res_res (Opens.infLERight (V i) (V j)) (iUV j) c]; exact (hu j).map _
    · have := congrArg (X.presheaf.map (Opens.infLELeft (V i) (V j)).op) (hsf i)
      rw [map_mul, map_pow, res_res _ _ c, res_res _ _ c] at this; exact this
    · have := congrArg (X.presheaf.map (Opens.infLERight (V i) (V j)).op) (hsf j)
      rw [map_mul, map_pow, res_res _ _ c, res_res _ _ c] at this; exact this
    · have := congrArg (X.presheaf.map c.op) (hy i.1 i.2 j.1 j.2).choose_spec
      simp only [map_mul, map_pow, map_sub, map_zero] at this; exact this
  have hcover : R ≤ iSup V := by
    intro x hx
    obtain ⟨g, hg, hxg⟩ := hc x hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨g, hg⟩, hxg⟩
  obtain ⟨x, hx, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf V R iUV hcover sf compat
  refine ⟨show Γ(X, R) from x, fun g hg => ?_⟩
  apply exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact X hK
  change X.presheaf.map (iUV ⟨g, hg⟩).op _ = 0
  have h1 : X.presheaf.map (iUV ⟨g, hg⟩).op (show Γ(X, R) from x) = sf ⟨g, hg⟩ := hx ⟨g, hg⟩
  rw [map_sub, map_mul, map_pow, h1, mul_comm, hsf, sub_self]

end SectionSeparationGluing
end UnitaryCusps
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
namespace UnitaryCusps
namespace QuasiCompactAffinePreimage

theorem cpt_of {X : Scheme} {R : X.Opens} {A : Type} [CommRing A] (p : A →+* Γ(X, R)) (G : Finset A)
    (hc : ∀ x ∈ R, ∃ g ∈ G, x ∈ X.basicOpen (p g)) (ha : ∀ g ∈ G, IsAffineOpen (X.basicOpen (p g))) :
    IsCompact (R : Set X) := by
  have : (R : Set X) = ⋃ g ∈ G, (X.basicOpen (p g) : Set X) := by
    refine Set.Subset.antisymm (fun x hx => ?_) (Set.iUnion₂_subset fun g _ => X.basicOpen_le _)
    obtain ⟨g, hg, hxg⟩ := hc x hx
    exact Set.mem_biUnion hg hxg
  rw [this]
  exact G.isCompact_biUnion fun g hg => (ha g hg).isCompact

theorem qsY {Y Z : Scheme} [QuasiSeparatedSpace Z] (π : Y ⟶ Z) (U₀ : Z.Opens) (rng : π ⁻¹ᵁ U₀ = ⊤)
    [QuasiSeparated (π ∣_ U₀)] : QuasiSeparatedSpace Y := by
  have : QuasiSeparatedSpace U₀.toScheme := quasiSeparatedSpace_of_quasiSeparated U₀.ι
  have : QuasiSeparatedSpace (π ⁻¹ᵁ U₀).toScheme := quasiSeparatedSpace_of_quasiSeparated (π ∣_ U₀)
  rw [← isQuasiSeparated_univ_iff] at this ⊢
  have h := this.image_of_isEmbedding (π ⁻¹ᵁ U₀).ι.isOpenEmbedding.isEmbedding
  rwa [Set.image_univ, Scheme.Opens.range_ι, rng, Opens.coe_top] at h

theorem pre_aff {Y Z : Scheme} (π : Y ⟶ Z) (U₀ : Z.Opens) [IsAffineHom (π ∣_ U₀)] {O : Z.Opens}
    (hO : IsAffineOpen O) (hle : O ≤ U₀) : IsAffineOpen (π ⁻¹ᵁ O) := by
  have h1 := hO.preimage_of_isOpenImmersion U₀.ι (by rw [Scheme.Opens.opensRange_ι]; exact hle)
  have h2 := (h1.preimage (π ∣_ U₀)).image_of_isOpenImmersion (π ⁻¹ᵁ U₀).ι
  rwa [image_morphismRestrict_preimage, U₀.ι.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    inf_eq_right.mpr hle] at h2

end QuasiCompactAffinePreimage

open QuasiCompactAffinePreimage in
theorem sCov : CoverFunctionRing := by
  intro Z Y _ π U₀ U G η hC hQ hη
  have := hC.et
  have : IsFinite (π ∣_ U₀) := hC.fin
  have hZq : QuasiSeparatedSpace Z := (quasiSeparatedSpace_iff_quasiSeparated Z).2 inferInstance
  have hYq : QuasiSeparatedSpace Y := qsY π U₀ hC.rng
  have hcU : ∀ x ∈ U, ∃ g ∈ G, x ∈ Z.basicOpen g := by
    intro x hx
    rw [← hQ.2] at hx
    simp only [Opens.mem_iSup, exists_prop] at hx
    exact hx
  have haffZ : ∀ g ∈ G, IsAffineOpen (Z.basicOpen g) := hQ.1
  have hKU : IsCompact (U : Set Z) := cpt_of (RingHom.id _) G hcU haffZ
  have hpre : ∀ g : Γ(Z, U), π ⁻¹ᵁ Z.basicOpen g = π ⁻¹ᵁ (Z.basicOpen g ⊓ U₀) := by
    intro g
    refine le_antisymm (fun x hx => ⟨hx, ?_⟩) (fun x hx => hx.1)
    have : x ∈ π ⁻¹ᵁ U₀ := by rw [hC.rng]; trivial
    exact this
  have hinf : ∀ g : Γ(Z, U), Z.basicOpen g ⊓ U₀ = Z.basicOpen (Z.presheaf.map (homOfLE (Z.basicOpen_le g)).op η) := by
    intro g
    rw [Scheme.basicOpen_res, hη, ← inf_assoc, inf_eq_left.mpr (Z.basicOpen_le g)]
  have haffD : ∀ g ∈ G, IsAffineOpen (Y.basicOpen ((π.app U).hom g)) := by
    intro g hg
    rw [← Scheme.preimage_basicOpen, hpre g]
    exact pre_aff π U₀ (by rw [hinf g]; exact (haffZ g hg).basicOpen _) inf_le_right
  have hcD : ∀ x ∈ π ⁻¹ᵁ U, ∃ g ∈ G, x ∈ Y.basicOpen ((π.app U).hom g) := by
    intro x hx
    obtain ⟨g, hg, h⟩ := hcU _ hx
    exact ⟨g, hg, by rw [← Scheme.preimage_basicOpen]; exact h⟩
  have hKD := cpt_of (π.app U).hom G hcD haffD
  have hQU : IsQuasiSeparated (U : Set Z) := .of_quasiSeparatedSpace _
  have hQD : IsQuasiSeparated ((π ⁻¹ᵁ U : Y.Opens) : Set Y) := .of_quasiSeparatedSpace _
  have locZ : ∀ g, IsLocalization.Away g Γ(Z, Z.basicOpen g) := fun g => isLocalization_basicOpen_of_qcqs hKU hQU g
  have locD : ∀ g, IsLocalization.Away ((π.app U).hom g) Γ(Y, Y.basicOpen ((π.app U).hom g)) := fun g =>
    isLocalization_basicOpen_of_qcqs hKD hQD _
  have le1 : ∀ g : Γ(Z, U), Y.basicOpen ((π.app U).hom g) ≤ π ⁻¹ᵁ Z.basicOpen g := fun g =>
    (Scheme.preimage_basicOpen π g).ge
  have sqD : ∀ g : Γ(Z, U), (π.appLE _ _ (le1 g)).hom.comp (algebraMap Γ(Z, U) Γ(Z, Z.basicOpen g)) =
      (algebraMap Γ(Y, π ⁻¹ᵁ U) Γ(Y, Y.basicOpen ((π.app U).hom g))).comp (π.app U).hom := by
    intro g
    change (Z.presheaf.map (homOfLE (Z.basicOpen_le g)).op ≫ π.appLE _ _ (le1 g)).hom =
      (π.app U ≫ Y.presheaf.map (homOfLE (Y.basicOpen_le _)).op).hom
    rw [Scheme.Hom.map_appLE]; rfl
  refine ⟨fun g hg => ?_, SectionSeparationGluing.sep_of _ G hcD, SectionSeparationGluing.glue_of _ G hcD hKD, ?_⟩
  · have := locZ g; have := locD g
    exact LocalisedPushout.flat_away (π.app U).hom g (π.appLE _ _ (le1 g)).hom (sqD g)
      (HasRingHomProperty.appLE (P := @Flat) π inferInstance ⟨_, haffZ g hg⟩ ⟨_, haffD g hg⟩ (le1 g))
  intro W P q _ e ψ hpb V β le le' hV
  have : IsFinite ψ := MorphismProperty.of_isPullback (P := @IsFinite) hpb.flip inferInstance
  have hWq : QuasiSeparatedSpace W := quasiSeparatedSpace_of_quasiSeparated q
  have hPq : QuasiSeparatedSpace P := quasiSeparatedSpace_of_quasiSeparated ψ
  have hWg : ∀ g : Γ(Z, U), W.basicOpen ((q.appLE U V le).hom g) = V ⊓ q ⁻¹ᵁ Z.basicOpen g := by
    intro g
    rw [Scheme.preimage_basicOpen]
    exact Scheme.basicOpen_res W ((q.app U).hom g) (homOfLE le).op
  have hWg' : ∀ g : Γ(Z, U), V ⊓ q ⁻¹ᵁ Z.basicOpen g =
      W.basicOpen (W.presheaf.map (homOfLE (fun x hx => Z.basicOpen_le g hx : q ⁻¹ᵁ Z.basicOpen g ≤ q ⁻¹ᵁ U)).op β) := by
    intro g; rw [Scheme.basicOpen_res, hV, inf_comm]
  have haffW : ∀ g ∈ G, IsAffineOpen (W.basicOpen ((q.appLE U V le).hom g)) := by
    intro g hg; rw [hWg, hWg']; exact ((haffZ g hg).preimage q).basicOpen _
  have hcW : ∀ x ∈ V, ∃ g ∈ G, x ∈ W.basicOpen ((q.appLE U V le).hom g) := by
    intro x hx
    obtain ⟨g, hg, h⟩ := hcU _ (le hx)
    exact ⟨g, hg, by rw [hWg]; exact ⟨hx, h⟩⟩
  have hKW := cpt_of _ G hcW haffW
  have hPg : ∀ g : Γ(Z, U), P.basicOpen ((e.app V).hom ((q.appLE U V le).hom g)) =
      e ⁻¹ᵁ W.basicOpen ((q.appLE U V le).hom g) := fun g => (Scheme.preimage_basicOpen e _).symm
  have hψ : ∀ g : Γ(Z, U), ψ ⁻¹ᵁ Y.basicOpen ((π.app U).hom g) = e ⁻¹ᵁ q ⁻¹ᵁ Z.basicOpen g := by
    intro g
    rw [← Scheme.preimage_basicOpen, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hpb.w]
  have hcP : ∀ x ∈ e ⁻¹ᵁ V, ∃ g ∈ G, x ∈ P.basicOpen (((e.app V).hom.comp (q.appLE U V le).hom) g) := by
    intro x hx
    obtain ⟨g, hg, h⟩ := hcW _ hx
    exact ⟨g, hg, by rw [RingHom.comp_apply, hPg]; exact h⟩
  have haffP : ∀ g ∈ G, IsAffineOpen (P.basicOpen (((e.app V).hom.comp (q.appLE U V le).hom) g)) := by
    intro g hg
    rw [RingHom.comp_apply, hPg, hWg, hWg', Scheme.preimage_basicOpen]
    have hA : IsAffineOpen (e ⁻¹ᵁ q ⁻¹ᵁ Z.basicOpen g) := by
      rw [← hψ]; exact (haffD g hg).preimage ψ
    exact hA.basicOpen _
  have hKP := cpt_of _ G hcP haffP
  refine ⟨SectionSeparationGluing.sep_of _ G hcP, fun g hg => ?_⟩
  have := locZ g; have := locD g
  have : IsLocalization.Away ((q.appLE U V le).hom g) Γ(W, W.basicOpen ((q.appLE U V le).hom g)) :=
    isLocalization_basicOpen_of_qcqs hKW (.of_quasiSeparatedSpace _) _
  have : IsLocalization.Away ((e.app V).hom ((q.appLE U V le).hom g))
      Γ(P, P.basicOpen ((e.app V).hom ((q.appLE U V le).hom g))) :=
    isLocalization_basicOpen_of_qcqs hKP (.of_quasiSeparatedSpace _) _
  have hUST : W.basicOpen ((q.appLE U V le).hom g) ≤ q ⁻¹ᵁ Z.basicOpen g := by rw [hWg]; exact inf_le_right
  have hUY : P.basicOpen ((e.app V).hom ((q.appLE U V le).hom g)) =
      ψ ⁻¹ᵁ Y.basicOpen ((π.app U).hom g) ⊓ e ⁻¹ᵁ W.basicOpen ((q.appLE U V le).hom g) := by
    rw [hPg, hψ, eq_comm, inf_eq_right, hWg]
    exact fun x hx => hx.2
  have H := (isIso_pushoutSection_iff hpb hUST (le1 g) hUY).mp
    (isIso_pushoutSection_of_isAffineOpen hpb hUST (le1 g) hUY (haffZ g hg) (haffW g hg) (haffD g hg))
  have h1 : P.basicOpen ((e.app V).hom ((q.appLE U V le).hom g)) ≤ e ⁻¹ᵁ W.basicOpen ((q.appLE U V le).hom g) :=
    (hPg g).le
  have h2 : P.basicOpen ((e.app V).hom ((q.appLE U V le).hom g)) ≤ ψ ⁻¹ᵁ Y.basicOpen ((π.app U).hom g) := by
    rw [hUY]; exact inf_le_left
  refine LocalisedPushout.localPushout_of_isPushout_away (π.app U).hom (q.appLE U V le).hom (e.app V).hom (ψ.appLE _ _ le').hom g
    (π.appLE _ _ (le1 g)).hom (q.appLE _ _ hUST).hom (e.appLE _ _ h1).hom (ψ.appLE _ _ h2).hom (sqD g) ?_ ?_ ?_ ?_
    (by simpa only [CommRingCat.ofHom_hom] using H)
  · change (Z.presheaf.map (homOfLE (Z.basicOpen_le g)).op ≫ q.appLE _ _ hUST).hom =
      (q.appLE U V le ≫ W.presheaf.map (homOfLE (W.basicOpen_le _)).op).hom
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  · change (W.presheaf.map (homOfLE (W.basicOpen_le _)).op ≫ e.appLE _ _ h1).hom =
      (e.app V ≫ P.presheaf.map (homOfLE (P.basicOpen_le _)).op).hom
    rw [Scheme.Hom.map_appLE]; rfl
  · change (Y.presheaf.map (homOfLE (Y.basicOpen_le _)).op ≫ ψ.appLE _ _ h2).hom =
      (ψ.appLE _ _ le' ≫ P.presheaf.map (homOfLE (P.basicOpen_le _)).op).hom
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  · change (π.app U ≫ ψ.appLE _ _ le').hom = (q.appLE U V le ≫ e.app V).hom
    have key : ∀ (f f' : P ⟶ Z) (_ : f = f') h h', f.appLE U (e ⁻¹ᵁ V) h = f'.appLE U _ h' := by
      rintro f _ rfl _ _; rfl
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_comp_appLE, key _ _ hpb.w]
end UnitaryCusps
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace UnitaryCusps
namespace AcyclicPushforwardVanishing
open EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ]

theorem sub_of_acyc {X W : SmallScheme₂} {f : X ⟶ W} {K : D Λ X} {L : D Λ W} {φ : DerivedArrowOver f 0 K L} (h : φ.Acyc) (b : ℤ)
    (hb : Subsingleton (EtaleHypercohomology K b)) : Subsingleton (EtaleHypercohomology L b) :=
  (h b b (zero_add b)).1.subsingleton

theorem van_push {W Z : SmallScheme₂} {ν : W ⟶ Z} [IsIntegralHom ν] {K : D Λ W} {L : D Λ Z} {χ : DerivedArrowOver ν 0 K L}
    (hχ : χ.IsPush) (hK : Bdd K) {T : Set Z} (hv : VanOn K (ν ⁻¹' T)) : VanOn L T := fun x hx => by
  have sq := IsPullback.of_hasPullback ν x.x
  obtain ⟨φ', h'⟩ := (baseChangeAlong_integral (Λ := Λ) ν x.x).push sq hχ hK (DerivedArrowOver.cart_isCartesianOfDegree _ K)
  refine DerivedArrowOver.isZero_of_isPush h' (hv.res_isZero _ fun w => ?_)
  have e : ν (pullback.fst ν x.x w) = x.x (pullback.snd ν x.x w) := by
    have := congr(($(sq.w)) w)
    simpa using this
  show ν (pullback.fst ν x.x w) ∈ T
  rw [e, Subsingleton.elim (pullback.snd ν x.x w) (IsLocalRing.closedPoint x.Ω)]
  exact hx

theorem exists_isCartesianOfDegree_of_isExt0 {U Z : SmallScheme₂} {j : U ⟶ Z} [IsOpenImmersion j] {P : D Λ U} {J L : D Λ Z} {e : DerivedArrowOver j 0 P J}
    {e' : DerivedArrowOver j 0 P L} (he : e.IsExt0) (he' : e'.IsExt0) : ∃ a : DerivedArrowOver (𝟙 Z) 0 L J, a.IsCartesianOfDegree := by
  obtain ⟨a, w⟩ := (bijective_comp_of_isExt0 he he'.1 0).2 e
  have h1 : IsSub (Set.range j)ᶜ a := gam_isSub he he'.1 w
  have h2 : IsSub ((𝟙 Z : Z ⟶ Z) ⁻¹' (Set.range j)ᶜ) (DerivedArrowOver.id L) := gam_isSub he' he'.1 (by simp)
  exact ⟨a, IsSub.lift_isCartesianOfDegree (DerivedArrowOver.id L) h2 h1 (DerivedArrowOver.id_isCartesianOfDegree L) (by simp)⟩

end AcyclicPushforwardVanishing
open EtaleCohomologyTheory AcyclicPushforwardVanishing

theorem yConv : YConv := by
  intro l n Y Z _ _ U₀ π₀ _ _ hV Λ _ _ P φ hφ J e he b hb
  obtain ⟨Z', ν, i, hν, hi, hc, hr, H⟩ := hV
  obtain ⟨J', ψ, hψ, -, -⟩ := exists_isExt0 i (done Λ Y)
  have hJ' : Bdd J' := gam_bdd hψ ⟨0, inferInstance⟩
  obtain ⟨ι, w⟩ := (bijective_comp_of_isExt0 hψ ((DerivedArrowOver.cst_isCartesianOfDegree (f := i) _)) 0).2 ψ
  have hs : Subsingleton (EtaleHypercohomology J' b) := H Λ ι (gam_isSub hψ ((DerivedArrowOver.cst_isCartesianOfDegree (f := i) _)) w) b hb
  obtain ⟨L, χ, hχ, -, -⟩ := exists_push_integral ν J'
  have hL : Subsingleton (EtaleHypercohomology L b) := sub_of_acyc hχ.acyc b hs
  have sq : IsPullback i π₀ ν U₀.ι := by
    refine (IsOpenImmersion.isPullback π₀ i U₀.ι ν hc ?_).flip
    ext1
    rw [Scheme.Hom.coe_opensRange, hr]
    simp
  obtain ⟨φ', h'⟩ := (baseChangeAlong_etale (Λ := Λ) ν U₀.ι).push sq hχ hJ' hψ.1
  obtain ⟨c, hcc, -⟩ := push_unique hφ h'
  have hvan : VanOn L (Set.range U₀.ι)ᶜ := van_push hχ hJ' (by
    rw [Scheme.Opens.range_ι, Set.preimage_compl, ← hr]
    exact hψ.2)
  have he' : (c.comp (DerivedArrowOver.cartesianArrow U₀.ι L) U₀.ι 0).IsExt0 := ⟨DerivedArrowOver.IsCartesianOfDegree.comp hcc (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _, hvan⟩
  obtain ⟨a, ha⟩ := exists_isCartesianOfDegree_of_isExt0 he he'
  exact sub_of_acyc ha.isPush.acyc b hL

end UnitaryCusps
end
end
