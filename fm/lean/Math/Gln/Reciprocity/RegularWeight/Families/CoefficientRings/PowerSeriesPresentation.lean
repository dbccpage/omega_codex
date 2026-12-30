import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.GeneralLinearDatum
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.CompletedTensorFlatness
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace T
def LinkB : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  [IsDiscreteValuationRing (OE E)] (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) ix (J : LvJ L Rank.r) (S : Finset (AdelicSymplecticBasics.Pl L))
  (hA hB : ℕ) [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O'] (LB : LocalDataAtP O') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U)
  (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (ϖ : OE E) (s : ℕ) (B : Type) [CommRing B] [Algebra (PS E hA) B]
  [Algebra O' B] (eB : B ≃+* PS E hB) (lam i : LB.Emb → Fin LB.m → ℤ) (M : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) (u : PS E hA) (𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid))
  (z : 𝔇.Tr l →+* Ql l) (f : PS E hA →ₐ[OE E] OE E) (w₀ : AdelicSymplecticBasics.Pl L) [(RingHom.ker z).IsPrime],
  FiniteDimensional ℚ_[l] E → CoefficientRingConditions l (OE E) E ϖ → (∀ (σ : L →+* Ql l) x, σ x ∈ E) → 0 < Rank.r → IsHyperspecialOutsideLevel l J S → GeneralLinearGlobalData 𝒬 J ix →
  (∀ (A : Type) [CommRing A] [Algebra (OE E) A] (I : Ideal A) (η : Fin q → A), (∀ a, η a ∈ I) → algebraMap _ A ϖ ∈ I → HasPackages Λ (OE E) I η) →
  PhiModuleTheory.D.Hyp LB s → (∀ e, W.D.oe ϖ ∣ LB.τ e LB.ϖp) → (∀ a, W.η a ∈ maximalIdeal _) →
  Function.Surjective (algebraMap (PS E hA) B) → (∀ x, eB (algebraMap O' B (W.D.oe x)) = MvPowerSeries.C x ∧
    eB (algebraMap (PS E hA) B (MvPowerSeries.C x)) = MvPowerSeries.C x) →
  (∀ e, Antitone (lam e) ∧ PhiModuleTheory.O.DomLe (i e) (lam e)) →
  PhiModuleTheory.O.IsBad LB s (PS E hA) (MvPowerSeries.C ϖ) (maximalIdeal _) B lam i M →
  (∀ j, Nonempty (𝒦.K j M ≃ₗ[𝔇.Tr l] LocalizedModule (Submonoid.powers ((l : ℕ) : ∀ n, 𝔇.H n)) (Pk.FiniteSlopeCohomologyLimit 𝔇 LB.t0c u M j))) →
  (∃ (h : ℕ) (v : (PS E hA)ˣ), u = (MvPowerSeries.C ϖ : PS E hA) ^ h * (v : PS E hA)) →
  (∀ a, z (𝔇.alg l a) = (f a : Ql l)) → f u ≠ 0 → w₀ ∈ UnitaryTraceFormula.ovP L l → ¬ 𝒦.Van (RingHom.ker z) M →
  ∃ (X : GLmLevelInput l E L Λ 𝒬) (I : LocalDataIso W.LA X.Lc.dbl), X.Ok J ∧ X.ϖ = ϖ ∧ X.pv X.v₀ = w₀ ∧ (∀ a, X.η a = f (W.η a)) ∧
    (∀ v, W.pa (I.pv (v, false)) = X.pv v ∧ W.pa (I.pv (v, true)) = cP (X.pv v)) ∧
    (∀ v (x : L), X.κ v (I.fk (v, false) ((W.κa _).symm (algebraMap L _ x))) = algebraMap L _ x ∧
      X.κ v (I.fk (v, true) ((W.κa _).symm (algebraMap L _ x))) = algebraMap L _ (star x)) ∧
    (∀ e (k : Fin Rank.r), X.β (e, false) k = i (W.D.em.symm (I.em (e, false))) (k.cast W.rk.symm).rev ∧
      X.β (e, true) k = -i (W.D.em.symm (I.em (e, true))) (k.cast W.rk.symm)) ∧
    (∃ ρ, 𝒬.IsCoeffBaseChange (maximalIdeal (PS E hA)) (Ideal.span {X.ϖ}) (f : PS E hA →+* OE E) ρ ∧
      ∀ r : ∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n, X.ζ (cR _ fun n => ρ n (r n)) = z (algebraMap _ (𝔇.Tr l) fun n => W.φ n (MvPolynomial.C (r n)))) ∧
    ∀ (v : X.Lc.V) (k : Fin (Rank.r + 1)) (δ : LB.IwahoriTorusMonoid),
      (W.D.φ δ : W.LA.G LB.m) = W.LA.tor (fun v' a => if v' = I.pv (v, false) ∧ a.val < k.val then 1 else 0) →
      z (𝔇.utT l (LB.cls δ)) = X.ζ (fun _ => MvPolynomial.X (.inr (.inl ((v, false), k)))) *
        ∏ e ∈ Finset.univ.filter (fun e => W.LA.pl (W.D.em e) = I.pv (v, false)), (((LB.τ e LB.ϖp : O') : E) : Ql l) ^
          (∑ a ∈ Finset.univ.filter (fun a : Fin LB.m => a.val < k.val), (i e a.rev - lam e a.rev)) ∧
    ((∀ t, z (𝔇.utT l t) ≠ 0) → ∀ a, X.ζ (fun _ => MvPolynomial.X a) ≠ 0)
def LinkBOf : Prop := InputDatumOfNonvanishing → LinkB
def PowerSeriesQuotientByLinear : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (h r : ℕ) (ι : Fin r → Fin h) (a : Fin r → OE E), FiniteDimensional ℚ_[l] E →
  Function.Injective ι → (∀ k, ‖(a k : Ql l)‖ < 1) →
  ∃ e : (PS E h ⧸ Ideal.span (Set.range fun k => (MvPowerSeries.X (ι k) - MvPowerSeries.C (a k) : PS E h))) ≃+* PS E (h - r),
    ∀ x, e (Ideal.Quotient.mk _ (MvPowerSeries.C x)) = MvPowerSeries.C x
end T
end Classicality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation
open scoped Classical

noncomputable section
namespace Classicality
namespace PowerSeriesPresentationQuotient
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem c_eq {σ : Type} (x : OE E) : (MvPowerSeries.C x : MvPowerSeries σ (OE E)) = algebraMap (OE E) _ x := by
  simp [MvPowerSeries.algebraMap_apply]

abbrev ComplementVariables {h r : ℕ} (ι : Fin r → Fin h) : Type := {j : Fin h // j ∉ Set.range ι}

theorem card_cm {h r : ℕ} {ι : Fin r → Fin h} (hι : Function.Injective ι) : Fintype.card (ComplementVariables ι) = h - r := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin]
  congr 1
  convert Set.card_range_of_injective hι using 1
  simp

def eqv {h r : ℕ} {ι : Fin r → Fin h} (hι : Function.Injective ι) : ComplementVariables ι ≃ Fin (h - r) :=
  Fintype.equivFinOfCardEq (card_cm hι)

def val {h r : ℕ} (ι : Fin r → Fin h) (hι : Function.Injective ι) (a : Fin r → OE E) (j : Fin h) :
    MvPowerSeries (Fin (h - r)) (OE E) :=
  if hj : j ∈ Set.range ι then MvPowerSeries.C (a (Set.mem_range.1 hj).choose)
  else MvPowerSeries.X (eqv hι ⟨j, hj⟩)

theorem val_ι {h r : ℕ} (ι : Fin r → Fin h) (hι : Function.Injective ι) (a : Fin r → OE E) (k : Fin r) :
    val ι hι a (ι k) = MvPowerSeries.C (a k) := by
  have hj : ι k ∈ Set.range ι := ⟨k, rfl⟩
  rw [val, dif_pos hj, hι (Set.mem_range.1 hj).choose_spec]

theorem val_cm {h r : ℕ} (ι : Fin r → Fin h) (hι : Function.Injective ι) (a : Fin r → OE E) (j : ComplementVariables ι) :
    val (E := E) ι hι a j.1 = MvPowerSeries.X (eqv hι j) := by
  rw [val, dif_neg j.2]

theorem quotient_powerSeries : T.PowerSeriesQuotientByLinear := by
  intro l _ E h r ι a fd hι ha
  have hC : ∀ (n : ℕ) (k : Fin r), (MvPowerSeries.C (a k) : MvPowerSeries (Fin n) (OE E)) ∈
      maximalIdeal (mvPowerSeriesCompleteLocal fd (Fin n)).R := fun n k => by
    rw [c_eq]; exact (mvPowerSeriesCompleteLocal fd (Fin n)).lam _ (ha k)
  have hval : ∀ j, val ι hι a j ∈ maximalIdeal (mvPowerSeriesCompleteLocal fd (Fin (h - r))).R := fun j => by
    by_cases hj : j ∈ Set.range ι
    · obtain ⟨k, rfl⟩ := hj
      rw [val_ι]; exact hC _ k
    · rw [val, dif_neg hj]; exact PolarisedDeformation.ca2.X_mem fd _
  obtain ⟨Φ, hΦ⟩ := PolarisedDeformation.ca2.ps_ex (A := mvPowerSeriesCompleteLocal fd (Fin (h - r))) (val ι hι a) hval
  set I : Ideal (PS E h) := Ideal.span (Set.range fun k => (MvPowerSeries.X (ι k) - MvPowerSeries.C (a k) : PS E h))
    with hI
  have hIm : I ≤ maximalIdeal (mvPowerSeriesCompleteLocal fd (Fin h)).R := Ideal.span_le.2 (Set.range_subset_iff.2 fun k =>
    sub_mem (PolarisedDeformation.ca2.X_mem fd _) (hC _ k))
  let Q := quotientCompleteLocal (mvPowerSeriesCompleteLocal fd (Fin h)) I hIm
  let mkQ : MvPowerSeries (Fin h) (OE E) →ₐ[OE E] Q.R := Ideal.Quotient.mkₐ (OE E) I
  have hmkQ : ∀ x, mkQ x = Ideal.Quotient.mk I x := fun x => rfl
  obtain ⟨Ψ, hΨ⟩ := PolarisedDeformation.ca2.ps_ex (A := Q) (fun i : Fin (h - r) => mkQ (MvPowerSeries.X ((eqv hι).symm i).1))
    fun i => map_max (R := mvPowerSeriesCompleteLocal fd (Fin h)) (A := Q) mkQ (PolarisedDeformation.ca2.X_mem fd _)
  have hker : ∀ x ∈ I, Φ x = 0 := fun x hx => by
    have : I ≤ RingHom.ker Φ.toRingHom := Ideal.span_le.2 (Set.range_subset_iff.2 fun k => by
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub, hΦ, val_ι,
        c_eq, c_eq, AlgHom.commutes]
      exact sub_eq_zero.2 rfl)
    exact this hx
  let Φb : Q.R →ₐ[OE E] (mvPowerSeriesCompleteLocal fd (Fin (h - r))).R := Ideal.Quotient.liftₐ I Φ hker
  have hΦb : ∀ x, Φb (mkQ x) = Φ x := fun x => rfl
  have h1 : Φb.comp Ψ = AlgHom.id (OE E) (mvPowerSeriesCompleteLocal fd (Fin (h - r))).R :=
    PolarisedDeformation.ca2.ps_ext fd (A := mvPowerSeriesCompleteLocal fd (Fin (h - r))) fun i => by
      change Φb (Ψ (MvPowerSeries.X i)) = MvPowerSeries.X i
      rw [hΨ, hΦb, hΦ, val_cm, Equiv.apply_symm_apply]
  have h2' : (Ψ.comp Φb).comp mkQ = mkQ := PolarisedDeformation.ca2.ps_ext fd (A := Q) fun j => by
    change Ψ (Φb (mkQ (MvPowerSeries.X j))) = mkQ (MvPowerSeries.X j)
    rw [hΦb, hΦ]
    by_cases hj : j ∈ Set.range ι
    · obtain ⟨k, rfl⟩ := hj
      rw [val_ι, c_eq, AlgHom.commutes, ← mkQ.commutes, ← c_eq, hmkQ, hmkQ]
      exact (Ideal.Quotient.eq.2 (Ideal.subset_span (Set.mem_range_self
        (f := fun k => (MvPowerSeries.X (ι k) - MvPowerSeries.C (a k) : PS E h)) k))).symm
    · have := val_cm ι hι a ⟨j, hj⟩
      simp only at this
      rw [this, hΨ, Equiv.symm_apply_apply]
  have h2 : Ψ.comp Φb = AlgHom.id (OE E) Q.R := AlgHom.ext fun x => by
    obtain ⟨y, rfl⟩ : ∃ y, mkQ y = x := Ideal.Quotient.mk_surjective (I := I) x
    exact AlgHom.congr_fun h2' y
  refine ⟨(AlgEquiv.ofAlgHom Φb Ψ h1 h2).toRingEquiv, fun x => ?_⟩
  change Φb (mkQ (MvPowerSeries.C x)) = _
  rw [hΦb, c_eq, AlgHom.commutes]
  rfl

end PowerSeriesPresentationQuotient
end Classicality
end
end
