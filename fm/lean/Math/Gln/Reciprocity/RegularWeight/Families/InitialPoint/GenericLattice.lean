import Gln.Reciprocity.RegularWeight.Families.InitialPoint.LatticeIwahoriAction
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.LatticeFiniteness
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.StandardReduction
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.FamilyFibre
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.StandardLattice
section

open ChangeOfWeight Classicality NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Matrix Classical

noncomputable section
namespace ChangeOfWeight.IwahoriLatticeRestriction

theorem gam_le [Rank] {L : Fld} [NumberField L] (l : ℕ) (J₀ : LvJ L Rank.r)
    (hJ : ∀ w ∈ UnitaryTraceFormula.ovP L l, J₀ w = AutomorphicRepresentationsGL.Iw w Rank.r) :
    NormFunctor.levelArithmeticSubgroup l J₀ ≤ NormFunctor.levelArithmeticSubgroup l (fun w => if w ∈ UnitaryTraceFormula.ovP L l then SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r) else J₀ w) :=
  iInf₂_mono fun w hw => Subgroup.comap_mono (by
    rw [hJ w hw]; show _ ≤ ite _ _ _; rw [if_pos hw]; exact (Subgroup.closure_le _).2 fun _ hg => hg.1)

theorem wt_eq {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] {Em : Type} {m : ℕ} (ι : Ql l ≃+* ℂ)
    (eb : Em ≃ (L →+* Ql l)) (g : Em → Fin m → ℤ) (wt wt' : (L →+* ℂ) → Fin m → ℤ)
    (h : ∀ e i, wt ((ι : Ql l →+* ℂ).comp (eb e)) i = g e i) (h' : ∀ e i, wt' ((ι : Ql l →+* ℂ).comp (eb e)) i = g e i) :
    wt' = wt := by
  funext τ i
  have hτ : τ = (ι : Ql l →+* ℂ).comp (eb (eb.symm ((ι.symm : ℂ →+* Ql l).comp τ))) := by
    rw [Equiv.apply_symm_apply]; ext y; simp
  rw [hτ, h, h']

theorem lat_res {L : Fld} [NumberField L] {m : ℕ} {l : ℕ} [Fact l.Prime] {E : Cf l} {J J' : LvJ L m}
    (hle : NormFunctor.levelArithmeticSubgroup l J ≤ NormFunctor.levelArithmeticSubgroup l J') (ι : Ql l ≃+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GLq L m) V} {d : ℕ} {W : NormFunctor.levelArithmeticSubgroup l J' →* Matrix (Fin d) (Fin d) (OE E)}
    (h : NormFunctor.LatOf ι ρ W) : NormFunctor.LatOf ι ρ (W.comp (Subgroup.inclusion hle)) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun γ v => ?_⟩
  have h1 := he (Subgroup.inclusion hle γ) v
  rw [Subgroup.coe_inclusion] at h1
  rw [MonoidHom.comp_apply]
  exact h1

end ChangeOfWeight.IwahoriLatticeRestriction
end
end
section

open ChangeOfWeight Classicality NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Matrix Classical

noncomputable section
namespace ChangeOfWeight.IwahoriLatticeRestriction

set_option maxHeartbeats 1000000 in
theorem latGen [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
    {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J₀ : LvJ L Rank.r} {hA : ℕ}
    [IsLocalRing (PS E hA)] {O' : Subring E} [IsLocalRing O'] {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
    (W : ConcretePatchedFunctor l E L Λ 𝒬 J₀ hA LB 𝔇) (hJ : ∀ w ∈ UnitaryTraceFormula.ovP L l, J₀ w = AutomorphicRepresentationsGL.Iw w Rank.r)
    (J' : LvJ L Rank.r) (hJ' : ∀ w ∈ UnitaryTraceFormula.ovP L l, J' w = SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) (hle : NormFunctor.levelArithmeticSubgroup l J₀ ≤ NormFunctor.levelArithmeticSubgroup l J')
    {A : Type} [CommRing A] [IsLocalRing A] [Algebra O' A] [Algebra (OE E) A] [IsNoetherianRing A]
    [Finite (A ⧸ maximalIdeal A)]
    (s : ℕ) (ϖ : O') (hL : LocalHypotheses₂ LB s ϖ) (eb : LB.Emb ≃ (L →+* Ql l)) (ι : Ql l ≃+* ℂ)
    (lam : LB.Emb → Fin LB.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (wt' : (L →+* ℂ) → Fin Rank.r → ℤ)
    (V : ProfiniteCoefficientModule A LB.IwahoriTorusMonoid) (I0 𝔞 : Ideal A) (f : A →ₐ[OE E] OE E) (hker : RingHom.ker f = I0 ⊔ 𝔞)
    (hV : hL.IsStd lam hlam I0 V) (hram : ∃ (e : ℕ) (w : O'ˣ), 0 < e ∧ ((l : ℕ) : O') = ϖ ^ e * w)
    (heb : ∀ e (x : L), eb e x = ((W.LA.τ (W.D.em e) ((W.κa _).symm (algebraMap L _ x)) : E) : Ql l))
    (hwt : ∀ e i, wt' ((ι : Ql l →+* ℂ).comp (eb e)) i = lam e (i.cast W.rk.symm))
    (halg : ∀ o, algebraMap O' A (W.D.oe o) = algebraMap (OE E) A o) :
    ∃ (d : ℕ) (Wm : NormFunctor.levelArithmeticSubgroup l J₀ →* Matrix (Fin d) (Fin d) (OE E))
      (ρC : Representation ℂ (GLq L Rank.r) (Fin d → ℂ)) (M₀ : ProfiniteCoefficientModule A LB.IwahoriTorusMonoid) (eV : M₀.X ≃+ (Fin d → OE E)),
      AutomorphicCohomology.IsWt wt' ρC ∧ NormFunctor.LatOf ι ρC Wm ∧ RedBy 𝔞 V M₀ ∧ (∀ i, M₀.F i = maximalIdeal A ^ i • ⊤) ∧
      (∀ y v, eV (y • v) = f y • eV v) ∧
      ∀ (γ : NormFunctor.levelArithmeticSubgroup l J₀) (h : W.j (rationalToAdelicGL₅ L Rank.r γ) ∈ W.P.Δ) v,
        eV (M₀.act (W.e ⟨_, h⟩) v) = (Wm γ).mulVec (eV v) := by
  haveI : CharZero E := inferInstance
  have hSE := stdExHolds E O' LB s ϖ hL lam hlam
  obtain ⟨hbas, hex⟩ := hSE
  have hb1 := hbas Finset.univ
  obtain ⟨n, hB0⟩ := hb1
  have hM := hex A (I0 ⊔ 𝔞) inferInstance inferInstance
  obtain ⟨M₀, hM₀⟩ := hM
  have hRed := KillingAfterLocalization.stdRedHolds E O' LB s ϖ hL lam hlam A I0 𝔞 V M₀ n hB0 hV hM₀
  obtain ⟨e, w, he, hw⟩ := hram
  have hX := stdExtHolds E O' LB s ϖ hL lam hlam A (I0 ⊔ 𝔞) M₀ l e
    inferInstance inferInstance he ⟨w, hw⟩ hM₀
  obtain ⟨V', ev, nv, hH, -, hDl, hact, hbi, h1, -, -, -⟩ := hX
  have hLt := stdLatHolds l E L q U Λ 𝒬 J₀ J' hA O' LB 𝔇 W ι eb s ϖ A (I0 ⊔ 𝔞) lam V' hL hlam heb hJ' hH
  obtain ⟨d, Wm, ρC, wt, eV, hwtC, hlat, hwe, -, -, hWm⟩ := hLt
  have hww : wt' = wt := wt_eq ι eb _ wt wt' hwe hwt
  have hIsWt : AutomorphicCohomology.IsWt wt' ρC := by rw [hww]; exact hwtC
  have hFM : ∀ i, M₀.F i = maximalIdeal A ^ i • ⊤ := by
    obtain ⟨-, -, -, h⟩ := hM₀
    exact h
  exact ⟨d, Wm.comp (Subgroup.inclusion hle), ρC, M₀, coordQ f _ hker ev eV, hIsWt, lat_res hle ι hlat, hRed, hFM,
    coordQ_smul f _ hker ev eV, act_coordQ W hJ hle M₀ V' ev nv hDl hact hbi h1 Wm _ eV hWm f hker halg⟩
end ChangeOfWeight.IwahoriLatticeRestriction
end
end
