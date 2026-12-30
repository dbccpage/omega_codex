import Gln.Reciprocity.RegularWeight.Statements.WeightChange.GaloisPointData
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.LocalLimitInvariance
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.ConjugateDecompositionGroups
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.ContinuousFamilies
import Gln.Reciprocity.RegularWeight.Families.WeightChange.WeightCombinatorics
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.LimitConjugation
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.HodgeTateOperations
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.DecompositionRestriction
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical Matrix

noncomputable section
namespace ChangeOfWeight
namespace RefinedLimitAtPlace
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : Classicality.AuxiliaryLocalData L l q U} {𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)]
  {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}

set_option maxHeartbeats 1000000 in
theorem atPlace (hq : ResidueFieldCard) (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) {D : GlobalLiftingData l E LB.m} {cx : G}
    {Pd : PlacesOverPData l LB.m D.R₀.R LB.Emb LB.IwahoriDoubleCoset₃} {C : PlaceComparison W.D Pd} (Gl : PlaceGaloisData W.pa W.κa W.D D cx Pd C) (cj : Pd.V → Pd.V)
    (z : 𝔇.Tr l →+* Ql l) (y : D.R₀.R →+* Ql l) (Φ : Classicality.GlobalFieldFrame l L Rank.r) (ρ : (ℕ → G) → GL (Fin Rank.r) (Ql l))
    (lam w : LB.Emb → Fin LB.m → ℤ)
    (hind : ∀ v, PadicHodge.Ind (Pd.j v) (Pd.P v))
    (hsame : ∀ v δ δ', Classicality.SameFixedFieldEmbedding (Pd.H v) δ δ' → Pd.em v δ = Pd.em v δ') (hcx : AutomorphicRepresentationsGL.IsCx cx) (hΦ : Φ.cx = cx)
    (hcj : ∀ v, Gl.PT (cj v) = Gl.PT v ∧ Gl.b (cj v) = !Gl.b v)
    (hχ : ∀ v, ∀ g ∈ Pd.H v, ((((Φ.χ (PadicHodge.res (Gl.jj v) g) : (Ol l)ˣ) : Ol l) : Ql l) : PadicHodge.Qp l) =
      (((PadicHodge.epsL g)⁻¹ : (PadicHodge.Qp l)ˣ) : PadicHodge.Qp l))
    (hG : ∀ v, ∃ β : GL (Fin LB.m) (Ql l), ∀ γ ∈ Pd.H v,
      (ρ fun _ => PadicHodge.res (Gl.jj v) γ).val.submatrix (Fin.cast W.rk) (Fin.cast W.rk) * β.val =
        β.val * (Pd.ρ v (PadicHodge.res (Pd.j v) γ)).map y)
    (hDR : Pd.DeR y) (hEnd : EndC W z Φ ρ lam w) (v : Pd.V) :
    LimAt2 (Pd.H v) (Pd.f v) (Pd.T v) (Pd.π v) (fun γ => (Pd.ρ v (PadicHodge.res (Pd.j v) γ)).map y)
      (fun γ => (((Pd.ρ (cj v) (PadicHodge.res (Pd.j v) γ)).map y)⁻¹)ᵀ) (Pd.hw w v)
      (Pd.aU lam (fun t => z (𝔇.utT l t)) v) := by
  obtain ⟨β₁, h1⟩ := hG v
  obtain ⟨β₂, h2'⟩ := hG (cj v)
  have hjj : ∀ u x, Pd.j u (blockConjTwist cx (Gl.b u) x) = Gl.jj u x := fun u x => by
    rw [Gl.hj u x]
    unfold blockConjTwist
    split_ifs <;> rfl
  have hH : ∀ u, Pd.H u = PadicHodge.localGaloisComap (Pd.j u) L (Pd.P u) := fun u => by
    show PadicHodge.localGaloisComap _ Pd.k _ = _
    rw [Gl.hk]
  obtain ⟨V₀, hV⟩ := over_ex (W.pa (C.pv v)) (Gl.jj v) (Gl.pl v)
  have hHV : PadicHodge.localGaloisComap (Gl.jj v) L V₀.P = Pd.H v := by
    rw [hH v]
    exact locH_eq_of_comp (hind v) hV (hjj v) (blockConjTwist_conj_mem_gal_iff hcx _)
  have hPA : Classicality.PlaceAboveData W (C.pv v) V₀ (Gl.jj v) (Pd.f v) (Pd.em v) (Pd.T v) (Pd.tU v) :=
    { ind := hV
      qw := (hq l L (OE E) E W.LA W.pa W.κa W.loc (C.pv v)).symm.trans (C.q v)
      pl := Gl.epl v
      val := Gl.val v
      bij := C.em v
      same := fun δ δ' h => hsame v δ δ' (hHV ▸ h)
      cls := fun k hk => (C.tU v k hk).imp fun δ h => ⟨h.2, h.1⟩ }
  have hP' : Pd.P (cj v) = Pd.P v := by rw [Gl.hP, Gl.hP, (hcj v).1]
  have hI' : PadicHodge.Ind (Pd.j (cj v)) (Pd.P v) := by rw [← hP']; exact hind (cj v)
  have hex : ∃ γ : PadicHodge.Γ l, ∀ x, γ (Pd.j v x) = Pd.j (cj v) x :=
    LarsenPink.exists_gal (p := l) (PadicHodge.Ind.max (hind v)) (hind v) hI'
  obtain ⟨γ₀, hγ₀⟩ := hex
  have hres' : ∀ h, PadicHodge.res (Pd.j (cj v)) (γ₀ * h * γ₀⁻¹) = PadicHodge.res (Pd.j v) h := fun h => by
    rw [LarsenPink.res_conj hγ₀, show γ₀⁻¹ * (γ₀ * h * γ₀⁻¹) * γ₀ = h by group]
  have hmem' : ∀ h ∈ Pd.H v, γ₀ * h * γ₀⁻¹ ∈ Pd.H (cj v) := fun h hh => by
    have e1 : Pd.H (cj v) = PadicHodge.localGaloisComap (Pd.j (cj v)) Pd.k (Pd.P v) := by
      show PadicHodge.localGaloisComap _ _ _ = _
      rw [hP']
    rw [e1, LarsenPink.mem_localGaloisSubgroup_iff hI', hres']
    exact (LarsenPink.mem_localGaloisSubgroup_iff (hind v)).1 hh
  obtain ⟨E₁, fd1, ρ₁, γ₁, c1, r1, d1⟩ := hDR v
  obtain ⟨E₂, fd2, ρ₂', γ₂, c2, r2', d2'⟩ := hDR (cj v)
  haveI := fd1
  haveI := fd2
  have r2 : PeriodModule.Rp (Pd.H v) (fun h => (ρ₂' (γ₀ * h * γ₀⁻¹)).val) := rp_conj_of_isOpen γ₀ r1.op hmem' r2'
  have d2 : ∀ δ, ∃ wt, PhiModuleTheory.T.DBs (PadicHodge.toL fun g => ρ₂' (γ₀ * g * γ₀⁻¹)) δ wt := fun δ => by
    obtain ⟨wt, hw⟩ := d2' (δ * γ₀⁻¹)
    refine ⟨wt, (PhiModuleTheory.T.deRhamBasis_laws l).res _ (Pd.H v) (PadicHodge.toL ρ₂') _ 1 γ₀⁻¹ δ wt r1.op (fun g _ => ?_)
      ⟨Pd.H (cj v), PeriodModule.ContinuousFamilyRepresentation.isRep_extendScalars r2'⟩ hw⟩
    rw [inv_inv, one_mul, inv_one, mul_one]
    rfl
  have h2 : ∀ g ∈ Pd.H v, (ρ fun _ => Φ.cx * PadicHodge.res (Gl.jj v) g * Φ.cx⁻¹).val.submatrix (Fin.cast W.rk)
      (Fin.cast W.rk) * β₂.val = β₂.val * (Pd.ρ (cj v) (PadicHodge.res (Pd.j v) g)).map y := fun g hg => by
    have := h2' _ (hmem' g hg)
    rw [hres'] at this
    have e : Φ.cx * PadicHodge.res (Gl.jj v) g * Φ.cx⁻¹ = PadicHodge.res (Gl.jj (cj v)) (γ₀ * g * γ₀⁻¹) := by
      rw [hΦ, res_eq_conj_of_comp (hjj v), res_eq_conj_of_comp (hjj (cj v)), hres', conj_blockConjTwist_conj_eq_not hcx, (hcj v).2]
    rw [e]
    exact this
  have e2 : ∀ g ∈ Pd.H v, (Pd.ρ (cj v) (PadicHodge.res (Pd.j v) g)).map y * γ₂.val =
      γ₂.val * (ρ₂' (γ₀ * g * γ₀⁻¹)).val.map (PadicHodge.OE E₂).val := fun g hg => by
    have := c2 _ (hmem' g hg)
    rw [hres'] at this
    exact this
  have hyp := endHyp W.rk β₁ β₂ h1 h2 γ₁ γ₂ c1 e2 r1 r2 d1 d2
  rw [← hHV] at hyp
  have hL := hEnd (C.pv v) V₀ (Gl.jj v) (Pd.f v) (Pd.em v) (Pd.T v) (Pd.tU v) hPA hyp (by rw [hHV]; exact hχ v)
  rw [hHV] at hL
  have hT := limTr W.rk β₁ β₂ h1 h2 (π' := Pd.π v) (fun δ hδ => (C.π v δ hδ).symm) hL
  have ha : Pd.aU lam (fun t => z (𝔇.utT l t)) v = fun k => ((l : Ql l) ^ Pd.f v) ^ (k * (k - 1) / 2) *
      z (𝔇.utT l (Pd.tU v k)) * ∏ δ ∈ Pd.T v, (((LB.τ (Pd.em v δ) LB.ϖp : O') : E) : Ql l) ^
        PeriodModule.partialWeightSum (fun a : Fin LB.m => lam (Pd.em v δ) a.rev) k := by
    funext k
    unfold PlacesOverPData.aU
    congr 1
    exact Finset.prod_congr rfl fun δ hδ => by rw [C.π v δ hδ]
  rw [ha]
  exact hT

end RefinedLimitAtPlace
end ChangeOfWeight
end
end
section

namespace ChangeOfWeight

theorem trLimHolds (hq : RefinedLimitAtPlace.ResidueFieldCard) : ChangeOfWeight.T.TrLim := by
  intro l q _ n₀ _ E L _ _ U _ Λ 𝒬 ix J S hA _ O' _ LB 𝔇 W ϖ s _ _ _ D cx Pd C Gl cj z y Φ ρ lam w hOk hcx hΦ hcj hχ hG
    hDR hEnd v
  exact RefinedLimitAtPlace.atPlace hq W Gl cj z y Φ ρ lam w hOk.ind hOk.same hcx hΦ hcj hχ hG hDR hEnd v

end ChangeOfWeight
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open scoped Classical

noncomputable section
namespace ChangeOfWeight
namespace PartialWeightSums

theorem onePlace {l : ℕ} [Fact l.Prime] {m : ℕ} {R : Type} [CommRing R] (E' : Cf l)
    (H : Subgroup (PadicHodge.Γ l)) (j : Qb →+* Ql l) (ρ : G → Matrix (Fin m) (Fin m) R) (y : R →+* Ql l)
    (hy : ∀ a, y a ∈ LocalLiftingRing.OE E') (σ : Rep m (Ol l))
    (hσ : ∀ γ ∈ H, (gen σ (PadicHodge.res j γ)).val = (ρ (PadicHodge.res j γ)).map y)
    (hD : PadicHodge.DeR H (PadicHodge.localPullbackRep j σ)) :
    ∃ (ρ₁ : PadicHodge.Γ l → GL (Fin m) (PadicHodge.OE E')) (β : GL (Fin m) (PadicHodge.Qp l)),
      (∀ γ ∈ H, (ρ (PadicHodge.res j γ)).map y * β.val = β.val * (ρ₁ γ).val.map (PadicHodge.OE E').val) ∧
      PeriodModule.Rp H (fun h => (ρ₁ h).val) ∧ ∀ δ, ∃ wt, PhiModuleTheory.T.DBs (PadicHodge.toL ρ₁) δ wt := by
  obtain ⟨hr, hdb⟩ := ((PhiModuleTheory.T.deRhamBasis_laws l).dR m H (PadicHodge.localPullbackRep j σ)).1 hD
  have hI : PeriodModule.LocalRepContinuity.HasIntegralEntriesOn E' H (PadicHodge.localPullbackRep j σ) := by
    intro h hh s t
    have e : (PadicHodge.localPullbackRep j σ h).val s t = y (ρ (PadicHodge.res j h) s t) := by
      show (gen σ (PadicHodge.res j h)).val s t = _
      rw [hσ h hh]; rfl
    rw [e]; exact LocalLiftingRing.mem_coefficientRing_iff.1 (hy _)
  refine ⟨PeriodModule.LocalRepContinuity.glOf E' H _ hI hr.2.1, 1, fun γ hγ => ?_, PeriodModule.LocalRepContinuity.isContinuousRep_integralRep hr hI, fun δ => ?_⟩
  · rw [Units.val_one, Matrix.mul_one, Matrix.one_mul, ← hσ γ hγ]
    have h2 := congrArg Units.val (PeriodModule.LocalRepContinuity.coe_integralRep_eq hI hr.2.1 hγ)
    exact h2.symm
  · obtain ⟨w, hw⟩ := hdb δ
    exact ⟨w, ChangeOfWeight.ConjugateRefinedLimit.dbs_of_eq_on_open_subgroup hr.1 (fun g hg => PeriodModule.LocalRepContinuity.coe_integralRep_eq hI hr.2.1 hg) hw⟩

theorem deRhamOfBlockCondition_holds : ChangeOfWeight.T.DeRhamOfBlockCondition := by
  intro l _ E _ L _ O' LB LA pa κa Dc D cx Pd C Gl 𝒞 y _ hPd hl hC hup v
  obtain ⟨E', fE', hy⟩ := Classicality.CurvePointIntegral.ptInt l E D.R₀ y inferInstance
  have hfd : FiniteDimensional ℚ D.L := by
    have := hPd.fd
    rw [Gl.hk, ← Gl.hL] at this
    exact this
  have hH : Pd.H v = PadicHodge.localGaloisComap (Pd.j v) D.L (Gl.PT v).1 := by
    show PadicHodge.localGaloisComap _ Pd.k (Pd.P v) = _
    rw [Gl.hP v, Gl.hk]
    exact congrArg (fun k => PadicHodge.localGaloisComap (Pd.j v) k (Gl.PT v).1) Gl.hL.symm
  have hInd : PadicHodge.Ind (Pd.j v) (Gl.PT v).1 := by rw [← Gl.hP v]; exact hPd.ind v
  refine ⟨E', fE', ?_⟩
  rw [hH]
  obtain ⟨⟨σ₁, h₁, c₁⟩, ⟨σ₂, h₂, c₂⟩⟩ := hup (Gl.PT v) (hl v)
  cases hb : Gl.b v
  · refine onePlace E' _ (Pd.j v) (Pd.ρ v) (y : D.R₀.R →+* Ql l) (fun a => hy a) σ₂ (fun γ hγ => ?_)
      (hC _ _ _ _ hfd hInd c₂)
    rw [h₂ _ hγ, Gl.hρ v (PadicHodge.res _ γ)]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rfl
  · refine onePlace E' _ (Pd.j v) (Pd.ρ v) (y : D.R₀.R →+* Ql l) (fun a => hy a) σ₁ (fun γ hγ => ?_)
      (hC _ _ _ _ hfd hInd c₁)
    rw [h₁ _ hγ, Gl.hρ v (PadicHodge.res _ γ)]
    simp only [hb, ↓reduceIte]
    rfl

end PartialWeightSums
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace PartialWeightSums

theorem part2 {m : ℕ} (lam w : Fin m → ℤ) (hB : PhiModuleTheory.O.InBox w lam) (ha : Antitone lam) (lo hi : ℤ)
    (h : ∀ a : Fin m, lo + m ≤ lam a.rev + a.val ∧ lam a.rev + a.val + m ≤ hi) (a : Fin m) :
    lo ≤ w a.rev + a.val ∧ w a.rev + a.val ≤ hi := by
  have hm : 0 < m := Fin.pos a
  obtain ⟨x, y, hx, hy⟩ := hB a.rev
  have hlo := (h (⟨m - 1, by omega⟩ : Fin m).rev).1
  have hhi := (h (⟨0, hm⟩ : Fin m).rev).2
  rw [Fin.rev_rev] at hlo hhi
  have hz : ((⟨m - 1, by omega⟩ : Fin m).rev.val) = 0 := by simp only [Fin.val_rev]; omega
  have ho : ((⟨0, hm⟩ : Fin m).rev.val) = m - 1 := by simp only [Fin.val_rev]
  have hxl := x.isLt
  have h1 : lam ⟨m - 1, by omega⟩ ≤ lam x := ha (Fin.le_def.2 (show x.val ≤ m - 1 by omega))
  have h2 : lam y ≤ lam ⟨0, hm⟩ := ha (Fin.le_def.2 (Nat.zero_le _))
  have hal := a.isLt
  constructor <;> omega

end PartialWeightSums

theorem deRham_of_holds : ChangeOfWeight.T.DeRhamOfBlockCondition := PartialWeightSums.deRhamOfBlockCondition_holds

theorem lowIneqHolds : ChangeOfWeight.T.LowIneq := fun _ lam w hD hB ha =>
  ⟨fun i => PartialWeightSums.part1 lam w hD i, fun lo hi h a => PartialWeightSums.part2 lam w hB ha lo hi h a⟩

end ChangeOfWeight

end
end
