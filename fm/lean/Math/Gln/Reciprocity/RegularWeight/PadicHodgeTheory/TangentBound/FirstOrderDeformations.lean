import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Derivations
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeRhamRestriction
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.ClosedAndOpen
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.ContinuousFamilies
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.DeRhamEigenbasis
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
namespace DerivationFirstOrderDeformation
open TorsionFreeQuotientRing LocalSubgroupPeriodRank DerivationFiniteGenerators DerivationCoordinates DerivationCoordinateBound IntegralDualNumberPoint DualNumberPointProjection BasePointWedgeDual
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {E : PadicCoeffField p} {m : ℕ} {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {k : Fld} {P : Ideal Zb}
  {j : Qb →+* Qp p} {ρ : G → Matrix (Fin m) (Fin m) A.R} {η : ℕ → G → A.Rˣ}
  {x₀ : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} {ρ₀ : Γ p → GL (Fin m) (OE E)} {η₀ : ℕ → Γ p → (OE E)ˣ}
  {κ : Type} [Fintype κ] {I : Ideal A.R} (Ds : κ → PolarisedDeformation.Tan A I (pt0 A x₀)) {r : ℕ} (v : Fin r → A.R)
  (hv : ∀ t, x₀ (v t) = 0) (hc : ∀ a, ∃ c : Fin r → A.R, a = algebraMap (LocalLiftingRing.OE E) A.R (x₀ a) + ∑ t, c t * v t)
  (N : ℕ) (hN : ‖(p : Qp p)‖ ^ N * CoordinateBound Ds v hv hc ≤ 1)

def ρD (j : Qb →+* Qp p) (ρ : G → Matrix (Fin m) (Fin m) A.R) (q : κ) (s : Fin (Module.finrank E (W Ds v))) :
    Γ p → Matrix (Fin m) (Fin m) (IntegralDualNumber E) :=
  fun γ => (ρ (res j γ)).map (yD Ds v hv hc N hN q s)
def ηD (j : Qb →+* Qp p) (η : ℕ → G → A.Rˣ) (q : κ) (s : Fin (Module.finrank E (W Ds v))) :
    ℕ → Γ p → (IntegralDualNumber E)ˣ :=
  fun i γ => Units.map (yD Ds v hv hc N hN q s).toMonoidHom (η i (res j γ))

theorem isFirstOrderDeformation_dual (hρ₀ : ∀ γ ∈ localGaloisComap j k P, ∀ a b, (((ρ₀ γ).val a b : OE E) : Qp p) = x₀ (ρ (res j γ) a b))
    (hRp : Rp (localGaloisComap j k P) (fun γ => ρ (res j γ))) (q : κ) (s) :
    IsFirstOrderDeformation (localGaloisComap j k P) ρ₀ (ρD Ds v hv hc N hN j ρ q s) := by
  refine ⟨isContinuousRep_map₂ _ _ _ hRp, fun h hh => Matrix.ext fun a b => ?_⟩
  show (yD Ds v hv hc N hN q s (ρ (res j h) a b)).fst = _
  rw [fst_yD_eq]
  exact Subtype.ext (by rw [eqv_val]; exact (hρ₀ h hh a b).symm)

theorem isUnramifiedDeformation_etaD (hη₀ : ∀ i, ∀ γ ∈ localGaloisComap j k P, ((η₀ i γ : (OE E)ˣ) : Qp p) = x₀ ((η i (res j γ) : A.Rˣ) : A.R))
    (hI : PadicHodge.Ind j P) (hηm : ∀ i, ∀ a ∈ loc k P, ∀ b ∈ loc k P, η i (a * b) = η i a * η i b)
    (hRe : ∀ i, Rp (localGaloisComap j k P) (fun γ => Matrix.diagonal fun _ : Fin 1 => ((η i (res j γ) : A.Rˣ) : A.R)))
    (q : κ) (hZ : ∀ i, ∀ h ∈ loc k P ⊓ Ine P, (Ds q : A.R →ₗ[LocalLiftingRing.OE E] Qp p) ((η i h : A.Rˣ) : A.R) = 0)
    (s) (i : ℕ) : IsUnramifiedDeformation (localGaloisComap j k P) (η₀ i) (ηD Ds v hv hc N hN j η q s i) := by
  refine ⟨fun h hh => ?_, fun h hh hd => ?_, fun a ha b hb => ?_, ?_⟩
  · show (yD Ds v hv hc N hN q s ((η i (res j h) : A.Rˣ) : A.R)).fst = _
    rw [fst_yD_eq]
    exact Subtype.ext (by rw [eqv_val]; exact (hη₀ i h hh).symm)
  · refine TrivSqZeroExt.ext ?_ ?_
    · show (yD Ds v hv hc N hN q s ((η i (res j h) : A.Rˣ) : A.R)).fst = _
      rw [fst_yD_eq]
      exact Subtype.ext (by rw [eqv_val]; exact (hη₀ i h hh).symm)
    · show (yD Ds v hv hc N hN q s ((η i (res j h) : A.Rˣ) : A.R)).snd = _
      rw [snd_yD_eq_dI, dI_eq_zero_of_derivation_eq_zero Ds v hv hc N hN q s _ (hZ i _ ⟨hh, ((PadicHodge.trans p).ine P j h hI).2 hd⟩)]
      rfl
  · simp only [ηD, map_mul, hηm i _ ha _ hb]
  · have h0 : Rp (localGaloisComap j k P) (fun γ => (Matrix.diagonal fun _ : Fin 1 => ((η i (res j γ) : A.Rˣ) : A.R)).map
        (yD Ds v hv hc N hN q s)) := isContinuousRep_map₂ _ _ _ (hRe i)
    refine isContinuousRep_congr₂ _ h0 fun h _ => ?_
    rw [Matrix.diagonal_map (map_zero _)]
    rfl

end
end DerivationFirstOrderDeformation
end PeriodModule
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
namespace DerivationSpan
open DerivationFiniteGenerators DerivationCoordinates DerivationCoordinateBound IntegralDualNumberPoint DerivationFirstOrderDeformation
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sel {K V : Type} [Field K] [AddCommGroup V] [Module K V] {κ Q : Type} [Fintype κ] [Finite Q]
    (u : κ → V) (w : Q → V) (hu : LinearIndependent K u) (hs : ∀ j, u j ∈ Submodule.span K (Set.range w)) :
    ∃ (κ' : Type) (_ : Fintype κ') (a : κ' → Q), Fintype.card κ ≤ Fintype.card κ' ∧ LinearIndependent K (w ∘ a) := by
  obtain ⟨b, hb, hsp, hli⟩ := exists_linearIndependent K (Set.range w)
  have hfin : b.Finite := (Set.finite_range w).subset hb
  let _ : Fintype b := hfin.fintype
  choose a ha using fun x : b => hb x.2
  refine ⟨b, inferInstance, a, ?_, ?_⟩
  · have e1 := finrank_span_eq_card hu
    have le : Submodule.span K (Set.range u) ≤ Submodule.span K b := by
      rw [hsp]; exact Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hs j)
    have : Module.Finite K (Submodule.span K b) := FiniteDimensional.span_of_finite K hfin
    have e2 := finrank_span_set_eq_card (R := K) (s := b) hli
    rw [← e1, ← Set.toFinset_card, ← e2]
    exact Submodule.finrank_mono le
  · have : w ∘ a = ((↑) : b → V) := funext fun x => ha x
    rw [this]; exact hli

def LdQ {E : PadicCoeffField p} {m : ℕ} {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (k : Fld) (P : Ideal Zb) (ρ : G → Matrix (Fin m) (Fin m) A.R)
    (η : ℕ → G → A.Rˣ) (δ : A.R → Qp p) : (loc k P → Matrix (Fin m) (Fin m) (Qp p)) × (Fin m → loc k P → Qp p) :=
  (fun h => (ρ h).map δ, fun i h => δ ((η (i.val + 1) h : A.Rˣ) : A.R))

variable {E : PadicCoeffField p} {m : ℕ} {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (k : Fld) (P : Ideal Zb) (j : Qb →+* Qp p)
  (ρ : G → Matrix (Fin m) (Fin m) A.R) (η : ℕ → G → A.Rˣ) {x₀ : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E}
  {κ : Type} [Fintype κ] {I : Ideal A.R} (Ds : κ → PolarisedDeformation.Tan A I (pt0 A x₀)) {r : ℕ} (v : Fin r → A.R)
  (hv : ∀ t, x₀ (v t) = 0) (hc : ∀ a, ∃ c : Fin r → A.R, a = algebraMap (LocalLiftingRing.OE E) A.R (x₀ a) + ∑ t, c t * v t)

theorem mem_span_derivation_coordinates (q : κ) : LdQ k P ρ η (Ds q : A.R →ₗ[LocalLiftingRing.OE E] Qp p) ∈ Submodule.span (Qp p)
    (Set.range fun z : κ × Fin (Module.finrank E (W Ds v)) =>
      LdQ k P ρ η fun a => ((derivationCoordinate Ds v hv hc z.1 z.2 a : E) : Qp p)) := by
  have e : LdQ k P ρ η (Ds q : A.R →ₗ[LocalLiftingRing.OE E] Qp p) = ∑ s, ((Module.finBasis E (W Ds v) s : W Ds v) : Qp p) •
      LdQ k P ρ η (fun a => ((derivationCoordinate Ds v hv hc q s a : E) : Qp p)) := by
    refine Prod.ext ?_ ?_
    · funext h; ext a b
      simp only [LdQ, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      rw [derivation_eq_sum_coord Ds v hv hc q]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · funext i h
      simp only [LdQ, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [derivation_eq_sum_coord Ds v hv hc q]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e]
  exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(q, s), rfl⟩)

end
end DerivationSpan
end PeriodModule
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
namespace DeformationPeriodTransfer
open DerivationFiniteGenerators DerivationCoordinates DerivationCoordinateBound IntegralDualNumberPoint DerivationFirstOrderDeformation DerivationSpan
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {E : PadicCoeffField p} {m : ℕ} {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (k : Fld) (P : Ideal Zb) (j : Qb →+* Qp p)
  (ρ : G → Matrix (Fin m) (Fin m) A.R) (η : ℕ → G → A.Rˣ) {x₀ : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E}
  {κ : Type} [Fintype κ] {I : Ideal A.R} (Ds : κ → PolarisedDeformation.Tan A I (pt0 A x₀)) {r : ℕ} (v : Fin r → A.R)
  (hv : ∀ t, x₀ (v t) = 0) (hc : ∀ a, ∃ c : Fin r → A.R, a = algebraMap (LocalLiftingRing.OE E) A.R (x₀ a) + ∑ t, c t * v t)
  (N : ℕ) (hN : ‖(p : Qp p)‖ ^ N * CoordinateBound Ds v hv hc ≤ 1)

theorem eps_val (q : κ) (s) (z : A.R) :
    ((epsP (yD Ds v hv hc N hN q s z) : OE E) : Qp p) = (p : Qp p) ^ N * ((derivationCoordinate Ds v hv hc q s z : E) : Qp p) := by
  rw [epsP, snd_yD_eq_dI, coe_dI_eq_prime_pow_mul_crd]

theorem transfer (hI : PadicHodge.Ind j P) {κ' : Type} (ix : κ' → κ × Fin (Module.finrank E (W Ds v)))
    (hw : LinearIndependent (Qp p) (fun x => LdQ k P ρ η fun a => ((derivationCoordinate Ds v hv hc (ix x).1 (ix x).2 a : E) : Qp p))) :
    LinearIndependent (OE E) (fun x => ((fun h : localGaloisComap j k P => (ρD Ds v hv hc N hN j ρ (ix x).1 (ix x).2 h).map epsP),
      (fun (i : Fin m) (h : localGaloisComap j k P) =>
        epsP ((ηD Ds v hv hc N hN j η (ix x).1 (ix x).2 (i.val + 1) h : (IntegralDualNumber E)ˣ) : IntegralDualNumber E)))) := by
  rw [linearIndependent_iff'] at hw ⊢
  intro s cf hsum x hx
  have hp : ((p : Qp p)) ^ N ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have key : ∑ y ∈ s, ((cf y : Qp p) * (p : Qp p) ^ N) •
      LdQ k P ρ η (fun a => ((derivationCoordinate Ds v hv hc (ix y).1 (ix y).2 a : E) : Qp p)) = 0 := by
    refine Prod.ext ?_ ?_
    · funext h'; ext a b
      obtain ⟨γ, hγ, e⟩ : h'.1 ∈ res j '' localGaloisComap j k P := by rw [← PadicHodge.loc_image hI k]; exact h'.2
      have := congrArg (fun F => ((F.1 ⟨γ, hγ⟩ a b : OE E) : Qp p)) hsum
      simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.map_apply, Prod.fst_zero, Pi.zero_apply, Matrix.zero_apply,
        ZeroMemClass.coe_zero] at this
      rw [AddSubmonoidClass.coe_finsetSum] at this
      simp only [LdQ, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Prod.fst_zero, Pi.zero_apply, Matrix.zero_apply]
      rw [← this]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [smul_eq_mul, Subalgebra.coe_mul, ρD, Matrix.map_apply, eps_val, ← e]
      ring
    · funext i h'
      obtain ⟨γ, hγ, e⟩ : h'.1 ∈ res j '' localGaloisComap j k P := by rw [← PadicHodge.loc_image hI k]; exact h'.2
      have := congrArg (fun F => ((F.2 i ⟨γ, hγ⟩ : OE E) : Qp p)) hsum
      simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, Prod.snd_zero, Pi.zero_apply,
        ZeroMemClass.coe_zero] at this
      rw [AddSubmonoidClass.coe_finsetSum] at this
      simp only [LdQ, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.snd_zero,
        Pi.zero_apply]
      rw [← this]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [smul_eq_mul, Subalgebra.coe_mul, ηD]
      simp only [Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe]
      rw [eps_val, ← e]
      ring
  have := hw s _ key x hx
  exact Subtype.ext (by simpa [hp] using this)

end
end DeformationPeriodTransfer
end PeriodModule
end
section

open scoped Matrix PeriodModule.TorsionFreeQuotientRing
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
namespace BlockDeRhamDeformation
open TorsionFreeQuotientRing LocalSubgroupPeriodRank PeriodFamilyCongruence TorsionFreeQuotientLift PeriodLocusIdeal DerivationFiniteGenerators DerivationCoordinates DerivationCoordinateBound IntegralDualNumberPoint DualNumberPointProjection BasePointWedgeDual DualNumberPointPeriod DerivationFirstOrderDeformation DeRhamBoxCongruence
  BlockMatrixUnitFamily
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def torsionFreeQuotientRep {E : PadicCoeffField p} {m : ℕ} (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (j : Qb →+* Qp p) (ρ : G → Matrix (Fin m) (Fin m) A.R) :
    Γ p → Matrix (Fin m) (Fin m) (Q A) := fun γ => (ρ (res j γ)).map (Ideal.Quotient.mk (tI A))

variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {k : Fld} {P : Ideal Zb}
  {j : Qb →+* Qp p} {ρ : G → Matrix (Fin m) (Fin m) A.R} {η : ℕ → G → A.Rˣ} {g : ℕ} {kB : ℕ → Sg E → ℕ}
  {IsA : Γ p → Prop} {lo hi : Γ p → ℤ}
  {x₀ : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} {ρ₀ : Γ p → GL (Fin m) (OE E)} {η₀ : ℕ → Γ p → (OE E)ˣ}
  {κ : Type} [Fintype κ] (Ds : κ → PolarisedDeformation.Tan A (PeriodPointIdeal A k P j ρ η g kB IsA lo hi) (pt0 A x₀)) {r : ℕ} (v : Fin r → A.R)
  (hv : ∀ t, x₀ (v t) = 0) (hc : ∀ a, ∃ c : Fin r → A.R, a = algebraMap (LocalLiftingRing.OE E) A.R (x₀ a) + ∑ t, c t * v t)
  (N : ℕ) (hN : ‖(p : Qp p)‖ ^ N * CoordinateBound Ds v hv hc ≤ 1)
  (hρ₀ : ∀ γ ∈ localGaloisComap j k P, ∀ a b, (((ρ₀ γ).val a b : OE E) : Qp p) = x₀ (ρ (res j γ) a b))

include hρ₀ in
theorem m0 (q : κ) (s) (h : Γ p) (hh : h ∈ localGaloisComap j k P) :
    (torsionFreeQuotientRep A j ρ h).map (⇑(prE E) ∘ ⇑(yQ Ds v hv hc N hN q s)) = (ρ₀ h).val := by
  refine Matrix.ext fun a b => ?_
  have e := RingHom.congr_fun (prE_comp_yQ_comp_quotient_mk Ds v hv hc N hN q s) (ρ (res j h) a b)
  refine e.trans (Subtype.ext ?_)
  show (((x₀ (ρ (res j h) a b) : LocalLiftingRing.OE E) : Qp p)) = _
  exact (hρ₀ h hh a b).symm

theorem m1 (q : κ) (s) (h : Γ p) :
    (torsionFreeQuotientRep A j ρ h).map (epsP ∘ ⇑(yQ Ds v hv hc N hN q s)) = (ρD Ds v hv hc N hN j ρ q s h).map epsP := by
  refine Matrix.ext fun a b => ?_
  have e := RingHom.congr_fun (yQ_comp_quotient_mk Ds v hv hc N hN q s) (ρ (res j h) a b)
  show epsP (yQ Ds v hv hc N hN q s (Ideal.Quotient.mk (tI A) (ρ (res j h) a b))) = epsP (yD Ds v hv hc N hN q s _)
  rw [← e]
  rfl

variable (h4 : ClAe p) (hBig : Big (localGaloisComap j k P) E)
  (hη₀ : ∀ i, ∀ γ ∈ localGaloisComap j k P, ((η₀ i γ : (OE E)ˣ) : Qp p) = x₀ ((η i (res j γ) : A.Rˣ) : A.R))
  (hB : ∀ i, 1 ≤ i → i ≤ m → HasPer (localGaloisComap j k P) (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) (η₀ i)) (AlgHom.id ℤ_[p] (OE E)) g (kB i))
  (hDR : ∀ δ, IsA δ → PhiModuleTheory.T.IsTauDeRham (localGaloisComap j k P) (toL ρ₀) δ (lo δ) (hi δ))
  (hRl : Rp (localGaloisComap j k P) (fun γ => ρ (res j γ)))
include h4 hBig hρ₀ hη₀ hB hDR hRl

theorem isTauDeRham_blk (δ : Γ p) (hδ : IsA δ) (q : κ) (s) :
    PhiModuleTheory.T.IsTauDeRham (localGaloisComap j k P) (bkM ρ₀ fun h => (ρD Ds v hv hc N hN j ρ q s h).map epsP) δ (lo δ) (hi δ) := by
  have hRQ : Rp (localGaloisComap j k P) (torsionFreeQuotientRep A j ρ) := isContinuousRep_map₂ _ _ _ hRl
  obtain ⟨S, hS1, hS2⟩ := h4 m (localGaloisComap j k P) E δ (Q A) (integersToQuotient A) (glF (torsionFreeQuotientRep A j ρ)) hRl.op inferInstance
    (fun a ha => hBig a ha δ) (TorsionFreeQuotientComplete.coef A) (hom _ _ hRQ) (cts _ _ hRQ) (lo δ) (hi δ)
  refine hS2 E (le_refl E) (yQ Ds v hv hc N hN q s) _ inferInstance ?_ ?_ ?_
  · rw [yQ_comp_oQ, inc_refl, AlgHom.comp_id]
  · intro t ht
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective t
    show (yQ Ds v hv hc N hN q s) (Ideal.Quotient.mk (tI A) b) = 0
    rw [yQ, liftQ_mk]
    refine yD_eq_zero_of_mem_XI Ds v hv hc N hN hρ₀ hη₀ hB hDR q s b (mem_periodPointIdeal_of_vanishing A k P j ρ η g kB IsA lo hi b fun x hx => ?_)
    obtain ⟨E', hE, x', ⟨fd, hx'⟩, hO, -, hdr⟩ := hx
    have key := (hS1 E' hE (liftQ A x' (ringOfIntegers_prime_torsionFree E') (hc_pt A x' hO)) fd (comp_pt A hE x' hO)).1
      (isTauDeRham_congr _ (eq_specialization_of_map _ _ _ hRQ _ fun γ hγ => Matrix.ext fun a b => ?_) _ _ _ (hdr δ hδ)) _ ht
    · rw [liftQ_mk] at key
      rw [← hx' b, key]; rfl
    · show x' (ρ (res j γ) a b) = (liftQ A x' (ringOfIntegers_prime_torsionFree E') (hc_pt A x' hO)) (Ideal.Quotient.mk (tI A) (ρ (res j γ) a b))
      rw [liftQ_mk]
  · intro h hh
    rw [blockMatrix_val, toGL_val_of_mem _ _ hRQ h hh, m0 Ds v hv hc N hN hρ₀ q s h hh, m1]

end
end BlockDeRhamDeformation
end PeriodModule
end
section

open scoped Matrix PeriodModule.TorsionFreeQuotientRing
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
open TorsionFreeQuotientRing LocalSubgroupPeriodRank PeriodFamilyCongruence DerivationFiniteGenerators DerivationCoordinates DerivationCoordinateBound DualNumberPointProjection BasePointWedgeDual BasePointContinuity DualNumberPointPeriod DerivationFirstOrderDeformation DerivationSpan DeformationPeriodTransfer BlockMatrixUnitFamily BlockDeRhamDeformation

theorem xK2 (p : ℕ) [Fact p.Prime] (h1 : PerCl p) (h2 : LocalTangentBound p) (h3 : AdicFamilyPadicContinuity p) (h4 : ClAe p) : DiagonalTangentBound p := by
  intro E _ m g c A k P j ρ η nX X ϖ IsB kB IsA lo hi x₀ ρ₀ η₀ wt ew κ _ Ds hI hk hBig hϖ hc hρm hρ1 hρc hρv hηm hηc hηv
    hUnr hρ₀ hη₀ hDeR hp1 hp2 hDB hDBe hwt hAB hkk hkB hDR hB hnB hJord hlB hh0 hDX hLI
  obtain ⟨rr, v, hv, hcg⟩ := gens A x₀
  obtain ⟨N, hN⟩ := exists_N Ds v hv hcg
  obtain ⟨κ', _, ix, hcard, hli⟩ := sel (K := Qp p) (fun q => LdQ k P ρ η (Ds q : A.R →ₗ[LocalLiftingRing.OE E] Qp p))
    (fun z : κ × Fin (Module.finrank E (W Ds v)) => LdQ k P ρ η fun a => ((derivationCoordinate Ds v hv hcg z.1 z.2 a : E) : Qp p))
    hLI (fun q => mem_span_derivation_coordinates k P ρ η Ds v hv hcg q)
  have hRl := isContinuousRep_restrict_local h3 E A k P j ρ η ϖ hI hk hϖ hc hρm hρ1 hρc hρv hηm hηc hηv
  have hRe := isContinuousRep_character_restrict_local h3 E A k P j ρ η ϖ hI hk hϖ hc hρm hρ1 hρc hρv hηm hηc hηv
  have hR0 : Rp (localGaloisComap j k P) (fun h => (ρ₀ h).val) :=
    isContinuousRep_congr₂ _ (isContinuousRep_map₂ (x0R x₀) _ _ hRl) fun h hh => Matrix.ext fun a b => Subtype.ext (hρ₀ h hh a b).symm
  have hRB : ∀ i, Rp (localGaloisComap j k P) (fB j ρ η (Ideal.Quotient.mk (tI A)) i) := fun i => by
    have h0 := isContinuousRep_map₂ (Ideal.Quotient.mk (tI A)) _ _
      (periodRank_both h3 E A k P j ρ η ϖ hI hk hϖ hc hρm hρ1 hρc hρv hηm hηc hηv i).1
    rw [← fB_ringHom_id_eq_wdg] at h0
    have e : bcR (Ideal.Quotient.mk (tI A)) (fB j ρ η (RingHom.id A.R) i) = fB j ρ η (Ideal.Quotient.mk (tI A)) i :=
      (baseChange_wedgeFamily j ρ η (RingHom.id A.R) (Ideal.Quotient.mk (tI A)) i).trans (by rw [RingHom.comp_id])
    change Rp _ (bcR _ _) at h0
    rwa [e] at h0
  have hZ : ∀ q i, ∀ h ∈ loc k P ⊓ Ine P, (Ds q : A.R →ₗ[LocalLiftingRing.OE E] Qp p) ((η i h : A.Rˣ) : A.R) = 0 :=
    fun q => hUnr _ (Ds q).2 (hDX q)
  have := h2 E (localGaloisComap j k P) m g IsB ρ₀ η₀ kB wt ew lo hi κ'
    (fun x => ρD Ds v hv hcg N hN j ρ (ix x).1 (ix x).2) (fun x => ηD Ds v hv hcg N hN j η (ix x).1 (ix x).2)
    (fun x => bkM ρ₀ fun h => (ρD Ds v hv hcg N hN j ρ (ix x).1 (ix x).2 h).map epsP)
    hBig hR0 hDeR hp1 hp2 hDB hDBe hwt hkk hkB hnB hJord hlB hh0
    (fun x => isFirstOrderDeformation_dual Ds v hv hcg N hN hρ₀ hRl (ix x).1 (ix x).2)
    (fun x i => isUnramifiedDeformation_etaD Ds v hv hcg N hN hη₀ hI hηm hRe (ix x).1 (hZ _) (ix x).2 i)
    (fun x i hi1 hi2 => exists_period_derivation_ne_zero h1 Ds v hv hcg N hN hBig hρ₀ hη₀ hB hDR hRB hlB (ix x).1 (ix x).2 i hi1 hi2)
    (fun x h _ => blockMatrix_val _ _ h)
    (fun x δ σ hδσ hσ => isTauDeRham_blk Ds v hv hcg N hN hρ₀ h4 hBig hη₀ hB hDR hRl δ ((hAB δ σ hδσ).2 hσ) (ix x).1 (ix x).2)
    (transfer k P j ρ η Ds v hv hcg N hN hI ix hli)
  exact hcard.trans this

end PeriodModule
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
noncomputable section

theorem limX_of (p : ℕ) [Fact p.Prime] (h1 : PerFin2 p) (h2 : SenLim p) : RefinedLimitFirstBlock p := by
  intro E _ k P j₀ f T π hInd hk hBig hEmb hπ
  obtain ⟨M₀, hM₀, hPF⟩ := h1 E (localGaloisComap j₀ k P) f T π hBig hEmb hπ
  refine ⟨M₀, hM₀, ?_⟩
  intro m m' g A ρ η kB IsA lo hi y E' x ρ₁ ρ' wt w₁ wt' a ew hEE' hFin hval hr₁ hr' hDB hC hew hkB hbox
  have : FiniteDimensional ℚ_[p] E' := hFin.1
  have hBig' : Big (localGaloisComap j₀ k P) E' := fun b hb γ => hEE' (hBig b hb γ)
  have hRD : RDx (localGaloisComap j₀ k P) f := hEmb.rd
  have hZ : ∀ i, ∃ Zi : Finset ℤ, 1 ≤ i → i ≤ m → ∀ j ∉ Zi, ∀ (n : ℤ) (M : ℕ) (w s : Γ p → Fin (m + m') → ℤ)
      (A' : ℕ → Qp p) (kk : Sg E' → ℕ), M₀ ∣ M → (∀ δ δ', Classicality.SameFixedFieldEmbedding (localGaloisComap j₀ k P) δ δ' → s δ = s δ') →
      Classicality.LimPts (localGaloisComap j₀ k P) f T π m M (twistedBlockSum n j (fun h => (ρ₁ h).val) fun h => (ρ' h).val) w s A' →
      A' i = (((p : Qp p) ^ f) ^ n) ^ i * a i → (∀ δ, ew i δ + n * i ≤ g + partialWeightSum (w δ) i) →
      (∀ δ σ, Cmp δ σ → (kk σ : ℤ) ≤ g + partialWeightSum (w δ) i - n * i - ew i δ) →
      HasPer (localGaloisComap j₀ k P) (twistedExteriorPower₂ i (fun h => (ρ₁ h).val) (fun γ => Units.map x.toMonoidHom (η i (res j₀ γ))))
        (AlgHom.id ℤ_[p] (PadicHodge.OE E')) g kk := by
    intro i
    by_cases hic : 1 ≤ i ∧ i ≤ m
    · obtain ⟨Zi, hZi⟩ := hPF m m' (localGaloisComap j₀ k P) E' (fun h => (ρ₁ h).val) (fun h => (ρ' h).val)
        (fun γ => Units.map x.toMonoidHom (η i (res j₀ γ))) (a i) (ew i) g i le_rfl hRD hEE' hBig' hr₁ hr'
        hic.1 hic.2 (hC i hic.1 hic.2)
      exact ⟨Zi, fun _ _ => hZi⟩
    · exact ⟨∅, fun h1' h2' => absurd ⟨h1', h2'⟩ hic⟩
  choose Zf hZf using hZ
  refine ⟨(Finset.range (m + 1)).biUnion Zf, ?_⟩
  intro j hj n M w s A' hM hs hw hgap hLim hA'
  refine ⟨E', hEE', x, hFin, fun o => by rw [hFin.2]; exact y.commutes o, fun i hi1 him => ?_, fun δ hA => ?_⟩
  · have hjZ : j ∉ Zf i := fun h => hj (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by omega), h⟩)
    have hsw : ∀ δ, partialWeightSum (w δ) i = partialWeightSum (w₁ δ) i + n * i := fun δ => ContinuousFamilyRepresentation.partialSum_first_block_shift (w δ) (w₁ δ) n (hw δ) i him
    obtain ⟨z, hz, hz0⟩ := hZf i hi1 him j hjZ n M w s A' (fun σ => kB i (BaseCoefficientField.rs hEE' σ)) hM hs hLim
      (hA' i hi1 him) (fun δ => by rw [hsw]; have := hew i δ hi1 him; omega)
      (fun δ σ hc => by rw [hsw]; have := hkB i δ _ hi1 him (ContinuousFamilyRepresentation.compatible_restrict_embedding hEE' hc); omega)
    have hz' := (PeriodFamilyCongruence.per_congr (localGaloisComap j₀ k P)
      (BasePointWedgeDual.wdg_congr_on_subgroup (localGaloisComap j₀ k P) i (fun γ hγ => hval γ hγ) (fun _ _ => rfl)) _ _ _ z).1 hz
    exact ⟨z, BaseCoefficientField.per_coarse hEE' (kB i) _ (fun _ => rfl) hz', hz0⟩
  · obtain ⟨hDB1, hDB2⟩ := hDB δ
    obtain ⟨-, hS⟩ := h2 E' (localGaloisComap j₀ k P) f m m' m M T π ρ₁ ρ' n j w s A' δ (wt δ) (wt' δ) hr₁ hr' hDB1 hDB2 hLim
    have hS' := hS (hgap δ)
    have hD : PhiModuleTheory.T.IsTauDeRham (localGaloisComap j₀ k P) (toL ρ₁) δ (lo δ) (hi δ) := ⟨ContinuousFamilyRepresentation.isRep_extendScalars hr₁, wt δ, fun l => by
      obtain ⟨l', e⟩ := ContinuousFamilyRepresentation.wt_mem (w δ) (w₁ δ) (wt δ) n (hw δ) hS' l
      rw [e]; exact hbox δ hA l', hDB1⟩
    exact DeRhamBoxCongruence.isTauDeRham_congr (localGaloisComap j₀ k P)
      (fun γ hγ => (DeRhamBoxCongruence.mL_eq_toL_of_eqOn (localGaloisComap j₀ k P) _ ρ₁ (fun g' hg' => (hval g' hg').symm) γ hγ).symm) δ _ _ hD

end
end PeriodModule
end
section

open scoped Matrix TensorProduct
open PadicHodge Matrix PeriodModule.SemistableToCrystallineMap

namespace PeriodModule
namespace EigenvalueExtraction
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fact p.Prime] [DecidableEq ι] in
theorem mulVec_map {R F : Type} [CommRing R] [FunLike F R R] [RingHomClass F R R] (Φ : F) (M : Matrix ι ι R) (v : ι → R) (s : ι) :
    Φ ((M *ᵥ v) s) = (M.map Φ *ᵥ fun t => Φ (v t)) s := by
  simp [Matrix.mulVec, dotProduct, map_sum]

theorem ext_eig (Φ : BstTensorQpBar p →ₐ[Qp p] BstTensorQpBar p) (P Q : Matrix ι ι (BstTensorQpBar p)) (hPQ : Q * P = 1) (D : ι → Qp p)
    (hPφ : P.map Φ = P * diagonal fun s => algebraMap (Qp p) (BstTensorQpBar p) (D s)) (u : ι → BstTensorQpBar p) (lam mu : Qp p)
    (hyφ : ∀ s, Φ ((P *ᵥ u) s) = algebraMap (Qp p) (BstTensorQpBar p) lam * (P *ᵥ u) s)
    (huφ : ∀ s, Φ (u s) = algebraMap (Qp p) (BstTensorQpBar p) mu * u s) (s : ι) (hs : u s ≠ 0) : mu * D s = lam := by
  by_contra hne
  have e1 : P *ᵥ (fun t => algebraMap (Qp p) (BstTensorQpBar p) (mu * D t - lam) * u t) = 0 := by
    funext t
    have h1 := hyφ t
    rw [mulVec_map] at h1
    simp only [huφ, hPφ] at h1
    rw [Pi.zero_apply, ← sub_eq_zero.2 h1]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, map_sub, map_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have e2 := congrArg (fun v => Q *ᵥ v) e1
  simp only [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec, Matrix.mulVec_zero] at e2
  have e3 := congrFun e2 s
  simp only [Pi.zero_apply] at e3
  have hu : IsUnit (algebraMap (Qp p) (BstTensorQpBar p) (mu * D s - lam)) :=
    (Ne.isUnit (sub_ne_zero.2 hne)).map _
  exact hs (hu.mul_right_eq_zero.1 e3)

theorem sig_inv {R F : Type} [CommRing R] [FunLike F R R] [RingHomClass F R R] (σ : F) (P Q A : Matrix ι ι R)
    (hPQ : Q * P = 1) (hσ : A * P.map σ = P) : Q.map σ = Q * A := by
  have h1 : Q.map σ * P.map σ = 1 := by
    have := Matrix.map_mul (L := Q) (M := P) (f := (σ : R →+* R))
    simp only [RingHom.coe_coe] at this
    rw [← this, hPQ, Matrix.map_one _ (map_zero σ) (map_one σ)]
  have h2 : (Q * A) * P.map σ = 1 := by rw [Matrix.mul_assoc, hσ, hPQ]
  have h3 : P.map σ * (Q * A) = 1 := mul_eq_one_comm.1 h2
  calc Q.map σ = Q.map σ * (P.map σ * (Q * A)) := by rw [h3, Matrix.mul_one]
    _ = Q * A := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

end
end EigenvalueExtraction
end PeriodModule
end
