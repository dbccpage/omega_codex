import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.WeightStages
import Gln.Reciprocity.RegularWeight.Families.Patching.KonigLemma
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Gln.Reciprocity.RegularWeight.Families.Patching.TorsionFreeFiniteness
import Gln.Reciprocity.RegularWeight.Families.Patching.HeckeActionTransfer
import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.GramDeterminantTraces
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation

noncomputable section
namespace ChangeOfWeight.PrimeTransferLocalization
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r)

theorem peAlg (ξ : OPt W.𝓔) (x : W.𝓔.R) :
    GaloisRingLocalization.pe W ξ (algebraMap W.𝓔.R W.𝓔l x) = OPt.pt ξ x := by
  unfold GaloisRingLocalization.pe
  exact IsLocalization.Away.lift_eq _ _ x

theorem kerComap (ξ : OPt W.𝓔) (P : Ideal W.𝓔l) (h : P ≤ RingHom.ker (GaloisRingLocalization.pe W ξ)) :
    P.comap (algebraMap W.𝓔.R W.𝓔l) ≤ RingHom.ker ξ := by
  intro x hx
  have h1 := h hx
  rw [RingHom.mem_ker, peAlg] at h1
  rw [RingHom.mem_ker]
  exact Subtype.val_injective (by simpa [OPt.pt, Algebra.ofId_apply] using h1)

theorem kerMap (ξ : OPt W.𝓔) (P : Ideal W.𝓔.R) (h : P ≤ RingHom.ker ξ) :
    P.map (algebraMap W.𝓔.R W.𝓔l) ≤ RingHom.ker (GaloisRingLocalization.pe W ξ) := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  have h1 : ξ x = 0 := h hx
  rw [Ideal.mem_comap, RingHom.mem_ker, peAlg]
  simp [OPt.pt, h1]

theorem mapUnder (P : Ideal W.𝓔l) : (P.comap (algebraMap W.𝓔.R W.𝓔l)).map (algebraMap W.𝓔.R W.𝓔l) = P :=
  IsLocalization.map_under (Submonoid.powers ((l : ℕ) : W.𝓔.R)) W.𝓔l P

theorem dimEq (hDL : T.DimLoc) (fd : FiniteDimensional ℚ_[l] E) (P : Ideal W.𝓔l) (hP : P.IsPrime) :
    ringKrullDim (W.𝓔l ⧸ P) + 1 = quotientKrullDim W.𝓔 (P.comap (algebraMap W.𝓔.R W.𝓔l)) := by
  rw [dimQuot, ← hDL l E W.𝓔 _ fd (Ideal.comap_isPrime _ P) (notMem _ P hP), map_natCast]

def FixedParameterIdeal (s : Fin 2) (t : ℕ) : Ideal W.Rt.R :=
  W.J₁ ⊔ Ideal.span {x | ∃ i : Fin r, (i : ℕ) < t ∧ x = W.σR i - algebraMap (OE E) W.Rt.R (W.dg s (W.σR i))}

theorem map_fixedParameterIdeal_le_comap (s : Fin 2) (t : ℕ) (P : Ideal W.𝓔l) (h : GaloisRingLocalization.StageGaloisIdeal W s t ≤ P) :
    (FixedParameterIdeal W s t).map W.f' ≤ P.comap (algebraMap W.𝓔.R W.𝓔l) :=
  Ideal.map_le_iff_le_comap.mp h

theorem fixedParameterIdeal_at_zero (s : Fin 2) : FixedParameterIdeal W s 0 = W.J₁ := by
  unfold FixedParameterIdeal
  refine sup_eq_left.mpr (Ideal.span_le.mpr ?_)
  rintro x ⟨i, hi, -⟩
  exact absurd hi (Nat.not_lt_zero _)

end ChangeOfWeight.PrimeTransferLocalization
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation

noncomputable section
namespace ChangeOfWeight

theorem localizedCurveExistence_holds : ChangeOfWeight.T.CsEng := by
  intro l _ E m q k D U ex Q Dn A' Δ Tp _ _ Wt V J Ref x₀ r W hE hDL hok ξ hξ P hP hJ hker hdim
  have hP0 : (P.comap (algebraMap W.𝓔.R W.𝓔l)).IsPrime := Ideal.comap_isPrime _ P
  have hkd : ((W.dT + r + W.G₀ + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim W.𝓔 (P.comap (algebraMap W.𝓔.R W.𝓔l)) := by
    rw [← PrimeTransferLocalization.dimEq W hDL hok.fd P hP]
    exact PrimeTransferLocalization.withBot_add_one_le_of_le _ _ hdim
  have htan : TanLe W.J₁ (W.dT + r) (ξ.comp W.f') := by
    have h := hok.tanK 0 0 (Nat.zero_le _)
    rw [hξ.1, Nat.sub_zero] at *
    rwa [← PrimeTransferLocalization.FixedParameterIdeal, PrimeTransferLocalization.fixedParameterIdeal_at_zero] at h
  have hch : Chain W.ϖ W.c W.N W.J₁ (W.dT + r) (W.jΛ.comp (W.xΛ.comp W.f')) (ξ.comp W.f', W.a₀) (W.dg 1, W.a₀) := by
    rw [hξ.1]; exact hok.curve
  have hJ' : W.J₁.map W.f' ≤ P.comap (algebraMap W.𝓔.R W.𝓔l) := by
    have h := PrimeTransferLocalization.map_fixedParameterIdeal_le_comap W 0 0 P hJ
    rwa [PrimeTransferLocalization.fixedParameterIdeal_at_zero] at h
  obtain ⟨ξ₁, h1, h2, h3⟩ := hE l E W.ϖ W.b W.c W.N (W.dT + r) W.G₀ W.Rt W.𝓔 W.A₀ W.u₀ W.J₁ W.f' W.Λ W.xΛ W.jΛ
    ξ (W.dg 1) W.a₀ W.a₀ _ hok.fd hok.unif hok.cN.1 hok.cN.2.1 hok.cN.2.2 hok.disc hok.quasiProjective hξ.2 htan hch hP0 hJ'
    (PrimeTransferLocalization.kerComap W ξ P hker) hkd
  refine ⟨ξ₁, ⟨h1, h3⟩, ?_⟩
  rw [← PrimeTransferLocalization.mapUnder W P]
  exact PrimeTransferLocalization.kerMap W ξ₁ _ h2

theorem csUniqHolds : ChangeOfWeight.T.CsUniq := by
  intro l _ E m q k D U ex Q Dn A' Δ Tp _ _ Wt V J Ref x₀ r W hU hDL hok ξ t hξ ht P P' hP hP' hJ hJ' hk hk' hd hd'
  have hP0 : (P.comap (algebraMap W.𝓔.R W.𝓔l)).IsPrime := Ideal.comap_isPrime _ P
  have hP0' : (P'.comap (algebraMap W.𝓔.R W.𝓔l)).IsPrime := Ideal.comap_isPrime _ P'
  have hkd : ((W.dT + (r - t) + W.G₀ + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim W.𝓔 (P.comap (algebraMap W.𝓔.R W.𝓔l)) := by
    rw [← PrimeTransferLocalization.dimEq W hDL hok.fd P hP]
    exact PrimeTransferLocalization.withBot_add_one_le_of_le _ _ hd
  have hkd' : ((W.dT + (r - t) + W.G₀ + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim W.𝓔 (P'.comap (algebraMap W.𝓔.R W.𝓔l)) := by
    rw [← PrimeTransferLocalization.dimEq W hDL hok.fd P' hP']
    exact PrimeTransferLocalization.withBot_add_one_le_of_le _ _ hd'
  have htan : TanLe (PrimeTransferLocalization.FixedParameterIdeal W 1 t) (W.dT + (r - t)) (ξ.comp W.f') := by
    rw [hξ.1]; exact hok.tanK 1 t ht
  have hc1 : 3 * W.b + 3 ≤ W.c - W.b := by have := hok.cN.1; omega
  have hc2 : W.c - W.b ≤ W.N := by have := hok.cN.2.1; omega
  have heq := hU l E W.ϖ W.b (W.c - W.b) W.N (W.dT + (r - t)) W.G₀ W.Rt W.𝓔 W.A₀ W.u₀ (PrimeTransferLocalization.FixedParameterIdeal W 1 t) W.f' W.Λ
    W.xΛ W.jΛ ξ W.a₀ _ _ hok.fd hok.unif hc1 hc2 hok.cN.2.2 hok.disc hok.quasiProjective hξ.2 htan hP0 hP0'
    (PrimeTransferLocalization.map_fixedParameterIdeal_le_comap W 1 t P hJ) (PrimeTransferLocalization.map_fixedParameterIdeal_le_comap W 1 t P' hJ') (PrimeTransferLocalization.kerComap W ξ P hk) (PrimeTransferLocalization.kerComap W ξ P' hk') hkd hkd'
  rw [← PrimeTransferLocalization.mapUnder W P, ← PrimeTransferLocalization.mapUnder W P', heq]

theorem csDimFHolds : ChangeOfWeight.T.CsDimF := by
  intro l _ E m q k D U ex Q Dn A' Δ Tp _ _ Wt V J Ref x₀ r W hD hDL hok ξ t hξ ht P hP hJ hk
  have hP0 : (P.comap (algebraMap W.𝓔.R W.𝓔l)).IsPrime := Ideal.comap_isPrime _ P
  have htan : TanLe (PrimeTransferLocalization.FixedParameterIdeal W 1 (t + 1)) (W.dT + (r - (t + 1))) (ξ.comp W.f') := by
    rw [hξ.1]; exact hok.tanK 1 (t + 1) ht
  have hc1 : 3 * W.b + 3 ≤ W.c - W.b := by have := hok.cN.1; omega
  have hc2 : W.c - W.b ≤ W.N := by have := hok.cN.2.1; omega
  have hle := hD l E W.ϖ W.b (W.c - W.b) W.N (W.dT + (r - (t + 1))) W.G₀ W.Rt W.𝓔 W.A₀ W.u₀ (PrimeTransferLocalization.FixedParameterIdeal W 1 (t + 1))
    W.f' W.Λ W.xΛ W.jΛ ξ W.a₀ _ hok.fd hok.unif hc1 hc2 hok.cN.2.2 hok.disc hok.quasiProjective hξ.2 htan hP0
    (PrimeTransferLocalization.map_fixedParameterIdeal_le_comap W 1 (t + 1) P hJ) (PrimeTransferLocalization.kerComap W ξ P hk)
  rw [← PrimeTransferLocalization.dimEq W hDL hok.fd P hP] at hle
  exact PrimeTransferLocalization.withBot_le_of_add_one_le _ _ hle

end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace GaloisRingLocalization

theorem finite_iff_and_eulerChar_eq_of_le {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) {Di V : Ob} {m : Ideal T}
    (h : ClAt 𝒦 Di V m) (ξ : Ideal T) [hξ : ξ.IsPrime] (hm : ξ ≤ m) :
    (𝒦.Fin ξ Di ↔ 𝒦.Fin ξ V) ∧ 𝒦.chi ξ Di = 𝒦.chi ξ V := by
  have hj := h ξ hξ hm
  refine ⟨⟨fun hf j => by rw [← hj j]; exact hf j, fun hf j => by rw [hj j]; exact hf j⟩, ?_⟩
  simp only [DeltaFunctor.chi, alternatingLength, hj]

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r)

theorem Dk_zero_eq_Dk_zero (s s' : Fin 2) : StageModule W s 0 = StageModule W s' 0 := by
  unfold StageModule
  simp only [dif_pos (Nat.zero_le r)]
  congr 1
  funext i
  exact i.elim0
end
end GaloisRingLocalization

open GaloisRingLocalization in
theorem concreteStep_of (hH : T.HerbrandParameterLift) (hD : T.ParameterDescent) (hEE : T.PathPropagationExists) (hUE : T.BigPrimeUniqueness) (hDC : T.DimCatC)
    (hDL : T.DimLoc) (hDR : T.DeltaFunctorRestrictScalars₂) (hDRL : T.DResLen) (hGV : T.GenVan) (hCl : T.CsClAt) (hSt : T.CsStart)
    (hBk : T.CsBack) (hFUF : T.StageFamilyPrimeProperty) (hEng : T.CsEng) (hUq : T.CsUniq) (hFE : T.CsFibEnd) : T.ConcreteWeightStep := by
  have hFin : T.CsFin := csFinHolds
  have hSes : T.StageShortExactSequence := stageShortExactSequence_holds
  have hPar : T.CsPar := csParHolds
  have hCut : T.CsCut := csCutHolds
  have hFib : T.CsFibre := csFibreOf hFE hFin
  intro l _ E m q k D U ex Q Dn A' Δ Tp _ _ Wt V J Ref x₀ r W δ z₀ ξ₀ c₀ hc a ε₀ C hξ₀ hLk hGood
  obtain ⟨𝒦', hRel⟩ := hDR (W.𝒜.𝔇.Tr l) W.TT (ProfiniteCoefficientModule A'.R Δ) W.𝒜.𝒦 (αT W)
  have hRel' : IsRestrictScalarsDeltaFunctor W 𝒦' := hRel
  obtain ⟨ξ, hξp, hξm, hξd, hξf, hξc⟩ := hSt W δ c₀ hc a ε₀ 𝒦' C hRel' hDRL z₀ ξ₀ hξ₀ hLk hGood
  have hcl0 := hCl W δ c₀ hc a ε₀ 𝒦' C hRel' hGV hDRL 0 W.c ξ₀ (Nat.sub_le _ _) hξ₀
  rw [if_pos rfl] at hcl0
  obtain ⟨hF0, hC0⟩ := finite_iff_and_eulerChar_eq_of_le 𝒦' hcl0 ξ hξm
  obtain ⟨Z, hZp, hZm, hZf, hZc, hZd, hZx⟩ := ascent hH 𝒦' (StageModule W 0) (xk W 0) r δ _
    (fun t ht => (hFin W δ c₀ hc a ε₀ 𝒦' C hRel' hDC hDL hDRL 0 t ht).imp fun _ h => h.1)
    (fun t ht => hSes W δ c₀ hc a ε₀ 𝒦' C hRel' 0 t ht) ξ hξp hξm (hF0.2 hξf) (by rw [hC0]; exact hξc) hξd
  have hξ₀' : ξ₀ ∈ W.DiagonalGaloisPoints 0 (if (0 : Fin 2) = 0 then W.c else W.c - W.b) := by rw [if_pos rfl]; exact hξ₀
  obtain ⟨𝔮, h𝔮, hJ, hc𝔮, hk𝔮, hd𝔮⟩ := hFUF W δ c₀ hc a ε₀ 𝒦' C hRel' 0 ξ₀ 0 hξ₀' C.rpos Z hZp hZm (hZx C.rpos)
    hZf hZc (by simpa using hZd)
  obtain ⟨ξ₁, hξ₁, hk₁⟩ := hEng W hEE hDL C.ok ξ₀ hξ₀ 𝔮 h𝔮 hJ hk𝔮 (by
    rw [show W.dT + r + W.G₀ = δ + (r - 0) + W.fr by have := C.dlt; omega]; exact hd𝔮)
  have hZm₁ : Z ≤ RingHom.ker ((pe W ξ₁).comp (βT W)) := by
    intro x hx
    have h1 : βT W x ∈ 𝔮 := by rw [← Ideal.mem_comap, hc𝔮]; exact hx
    have h2 := hk₁ h1
    rw [RingHom.mem_ker] at h2 ⊢
    simpa using h2
  have hξ₁' : ξ₁ ∈ W.DiagonalGaloisPoints 1 (if (1 : Fin 2) = 0 then W.c else W.c - W.b) := by
    rw [if_neg (by decide)]; exact hξ₁
  have hD0 : StageModule W 1 0 = StageModule W 0 0 := Dk_zero_eq_Dk_zero W 1 0
  obtain ⟨ξ', hξ'p, hξ'm, hξ'f, hξ'c, hξ'd⟩ := descent hD 𝒦' (StageModule W 1) (xk W 1) (βT W) (pe W ξ₁) (StageGaloisIdeal W 1) r δ W.fr
    (fun I D Dx x P _ => hCut W.TT (ProfiniteCoefficientModule A'.R Δ) 𝒦' I D Dx x P)
    (fun t ht => hFin W δ c₀ hc a ε₀ 𝒦' C hRel' hDC hDL hDRL 1 t ht)
    (fun t ht => hSes W δ c₀ hc a ε₀ 𝒦' C hRel' 1 t ht)
    (fun t ht => hPar W δ c₀ hc a ε₀ 𝒦' C hRel' 1 (W.c - W.b) ξ₁ t hξ₁ ht)
    (fun t ht P hP h1 h2 h3 h4 h5 => hFUF W δ c₀ hc a ε₀ 𝒦' C hRel' 1 ξ₁ t hξ₁' ht P hP h1 h2 h3 h4 h5)
    (fun t ht q q' hq hq' h1 h2 h3 h4 h5 h6 => hUq W hUE hDL C.ok ξ₁ t hξ₁ ht.le q q' hq hq' h1 h2 h3 h4
      (by rwa [show W.dT + (r - t) + W.G₀ = δ + (r - t) + W.fr by have := C.dlt; omega])
      (by rwa [show W.dT + (r - t) + W.G₀ = δ + (r - t) + W.fr by have := C.dlt; omega]))
    (fun t ht P hP h1 h2 h3 => hFib W δ c₀ hc a ε₀ 𝒦' C hRel' hDC hDL hDRL hGV 1 (W.c - W.b) ξ₁ t le_rfl hξ₁ ht P hP h1 h2 h3)
    Z hZp hZm₁ (by rw [hD0]; exact hZf) (by rw [hD0]; exact hZc) hZd
  have hcl1 := hCl W δ c₀ hc a ε₀ 𝒦' C hRel' hGV hDRL 1 (W.c - W.b) ξ₁ le_rfl hξ₁
  rw [if_neg (by decide)] at hcl1
  obtain ⟨hF1, hC1⟩ := finite_iff_and_eulerChar_eq_of_le 𝒦' hcl1 ξ' hξ'm
  have hG : Good 𝒦' W.L.V₁ (RingHom.ker ((pe W ξ₁).comp (βT W))) δ :=
    ⟨ξ', hξ'p, hξ'm, hξ'd, hF1.1 hξ'f, by rw [← hC1]; exact hξ'c⟩
  obtain ⟨z₁, hLk₁, hG₁⟩ := hBk W δ c₀ hc a ε₀ 𝒦' C hRel' hDRL ξ₁ hξ₁ hG
  exact ⟨ξ₁, z₁, hξ₁, hLk₁, hG₁⟩

theorem concreteStep_of_abstract_inputs (hH : T.HerbrandParameterLift) (hD : T.ParameterDescent) (hEE : T.PathPropagationExists) (hUE : T.BigPrimeUniqueness) (hDC : T.DimCatC)
    (hDL : T.DimLoc) (hDR : T.DeltaFunctorRestrictScalars₂) (hDRL : T.DResLen) (hGV : T.GenVan) (hFUF : T.StageFamilyPrimeProperty) : T.ConcreteWeightStep :=
  concreteStep_of hH hD hEE hUE hDC hDL hDR hDRL hGV csClAtHolds csStartHolds csBackHolds hFUF localizedCurveExistence_holds csUniqHolds
    (csFibEndOf csClAtHolds)

end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace SupportOfEulerCharacteristic

variable {S Ω : Type} [CommRing S] [CommRing Ω] [IsDomain Ω]

theorem kerDisj (w : S →+* Ω) (n : ℕ) (hn : (n : Ω) ≠ 0) :
    Disjoint (Submonoid.powers (n : S) : Set S) (RingHom.ker w : Set S) := by
  rw [Set.disjoint_left]
  rintro x ⟨k, rfl⟩ hx
  have : w ((n : S) ^ k) = 0 := hx
  rw [map_pow, map_natCast] at this
  exact hn (pow_eq_zero_iff'.mp this).1

theorem mapPrime (w : S →+* Ω) (n : ℕ) (hn : (n : Ω) ≠ 0) :
    ((RingHom.ker w).map (algebraMap S (Localization.Away (n : S)))).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (n : S)) _ _ (RingHom.ker_isPrime w)
    (kerDisj w n hn)

theorem comapMap (w : S →+* Ω) (n : ℕ) (hn : (n : Ω) ≠ 0) :
    ((RingHom.ker w).map (algebraMap S (Localization.Away (n : S)))).comap (algebraMap S _) = RingHom.ker w := by
  exact IsLocalization.comap_map_of_isPrime_disjoint (Submonoid.powers (n : S)) (Localization.Away (n : S))
    (RingHom.ker_isPrime w) (kerDisj w n hn)

end SupportOfEulerCharacteristic
end ChangeOfWeight

namespace ChangeOfWeight
namespace SupportOfEulerCharacteristic
variable {S Ω : Type} [CommRing S] [CommRing Ω] [IsDomain Ω]

abbrev qAlg (w : S →+* Ω) (n : ℕ) : Algebra (S ⧸ RingHom.ker w)
    (Localization.Away (n : S) ⧸ (RingHom.ker w).map (algebraMap S (Localization.Away (n : S)))) :=
  (Ideal.quotientMap _ (algebraMap S (Localization.Away (n : S))) Ideal.le_comap_map).toAlgebra

theorem qLoc (w : S →+* Ω) (n : ℕ) (hn : (n : Ω) ≠ 0) :
    letI := qAlg w n
    IsLocalization (Submonoid.powers ((n : ℕ) : S ⧸ RingHom.ker w))
      (Localization.Away (n : S) ⧸ (RingHom.ker w).map (algebraMap S (Localization.Away (n : S)))) := by
  letI := qAlg w n
  have hu : IsUnit (algebraMap S (Localization.Away (n : S)) (n : S)) :=
    IsLocalization.Away.algebraMap_isUnit (n : S)
  have halg : ∀ a : S, algebraMap (S ⧸ RingHom.ker w) (Localization.Away (n : S) ⧸
      (RingHom.ker w).map (algebraMap S (Localization.Away (n : S)))) (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (algebraMap S _ a) := fun a => Ideal.quotientMap_mk
  constructor
  constructor
  · rintro ⟨_, k, rfl⟩
    have : ((n : S ⧸ RingHom.ker w) ^ k) = Ideal.Quotient.mk _ ((n : S) ^ k) := by simp
    show IsUnit (algebraMap _ _ ((n : S ⧸ RingHom.ker w) ^ k))
    rw [this, halg, map_pow, map_pow]
    exact (hu.map (Ideal.Quotient.mk _)).pow k
  · intro z
    obtain ⟨z', rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨a, s, k, rfl⟩, h⟩ := IsLocalization.surj (Submonoid.powers (n : S)) z'
    refine ⟨⟨Ideal.Quotient.mk _ a, ⟨(n : S ⧸ RingHom.ker w) ^ k, k, rfl⟩⟩, ?_⟩
    have : ((n : S ⧸ RingHom.ker w) ^ k) = Ideal.Quotient.mk _ ((n : S) ^ k) := by simp
    simp only [this, halg]
    rw [← map_mul, ← h]
  · intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨1, ?_⟩
    rw [halg, halg, Ideal.Quotient.eq, ← map_sub, ← Ideal.mem_comap, comapMap w n hn] at hxy
    simp only [OneMemClass.coe_one, one_mul]
    exact Ideal.Quotient.eq.mpr hxy

theorem dimQuot (w : S →+* Ω) (n : ℕ) (hn : (n : Ω) ≠ 0) :
    ringKrullDim (Localization.Away (n : S) ⧸ (RingHom.ker w).map (algebraMap S (Localization.Away (n : S)))) =
      ringKrullDim (Localization.Away ((n : ℕ) : S ⧸ RingHom.ker w)) := by
  letI := qAlg w n
  have := qLoc w n hn
  exact (ringKrullDim_eq_of_ringEquiv (IsLocalization.algEquiv (Submonoid.powers ((n : ℕ) : S ⧸ RingHom.ker w))
    (Localization.Away ((n : ℕ) : S ⧸ RingHom.ker w)) _).toRingEquiv).symm

end SupportOfEulerCharacteristic
end ChangeOfWeight

namespace ChangeOfWeight
namespace SupportOfEulerCharacteristic
variable {S Ω : Type} [CommRing S] [CommRing Ω] [IsDomain Ω]

theorem comapEq {R B : Type} [CommRing R] [CommRing B] (n : ℕ) (β : R →+* S) (w : S →+* Ω) (c : R →+* B)
    (ι : B →+* Ω) (hι : Function.Injective ι) (hw : ∀ p, w (β p) = ι (c p)) (hn : (n : Ω) ≠ 0)
    (βT : Localization.Away (n : R) →+* Localization.Away (n : S))
    (hβT : ∀ p, βT (algebraMap R _ p) = algebraMap S _ (β p)) (P : Ideal (Localization.Away (n : R)))
    (hker : ∀ p, c p = 0 ↔ algebraMap R _ p ∈ P) :
    ((RingHom.ker w).map (algebraMap S (Localization.Away (n : S)))).comap βT = P := by
  ext x
  obtain ⟨⟨p, s, hs⟩, hx⟩ := IsLocalization.surj (Submonoid.powers (n : R)) x
  have hsu : IsUnit (algebraMap R (Localization.Away (n : R)) s) := IsLocalization.map_units _ ⟨s, hs⟩
  simp only at hx
  rw [Ideal.mem_comap, ← Ideal.mul_unit_mem_iff_mem _ (hsu.map βT), ← map_mul, hx, hβT, ← Ideal.mem_comap,
    comapMap w n hn, ← Ideal.mul_unit_mem_iff_mem P hsu, hx, ← hker, RingHom.mem_ker, hw]
  exact ⟨fun h => hι (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩

end SupportOfEulerCharacteristic
end ChangeOfWeight

namespace ChangeOfWeight
namespace SupportOfEulerCharacteristic

theorem botFin (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] :
    ringKrullDim (R ⧸ (⊥ : Ideal R)) ≠ ⊤ := by
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)]
  exact ringKrullDim_ne_top

theorem dimNat (a : ℕ) (d kB : WithBot ℕ∞) (hd : (a : WithBot ℕ∞) ≤ d) (h1 : d + 1 ≤ kB) (hfin : kB ≠ ⊤) :
    ∃ D₀ : ℕ, d = D₀ ∧ ((D₀ + 1 : ℕ) : WithBot ℕ∞) ≤ kB := by
  induction d using WithBot.recBotCoe with
  | bot => exact absurd hd (by simp)
  | coe d =>
    induction d using ENat.recTopCoe with
    | top => exact absurd (top_le_iff.mp (le_trans (le_of_eq (by rw [← WithBot.coe_one, ← WithBot.coe_add, top_add]; rfl)) h1)) hfin
    | coe n => exact ⟨n, rfl, by exact_mod_cast h1⟩

theorem dimAdd (D₀ fr : ℕ) (e kE : WithBot ℕ∞) (h : ((D₀ + fr + 1 : ℕ) : WithBot ℕ∞) ≤ kE) (he : e + 1 = kE) :
    (D₀ : WithBot ℕ∞) + fr ≤ e := by
  subst he
  induction e using WithBot.recBotCoe with
  | bot => exact absurd h (by simp)
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => simp
    | coe n =>
      have : D₀ + fr + 1 ≤ n + 1 := by exact_mod_cast h
      exact_mod_cast (by omega : D₀ + fr ≤ n)

end SupportOfEulerCharacteristic
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace SupportOfEulerCharacteristic
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r)

theorem kerLeP (ξ : OPt W.𝓔) {Ω : CompleteNoetherianLocalAlgebra E} (w : W.𝓔.R →ₐ[OE E] Ω.R) (h : RingHom.ker w ≤ RingHom.ker ξ) :
    (RingHom.ker w).map (algebraMap W.𝓔.R W.𝓔l) ≤ RingHom.ker (GaloisRingLocalization.pe W ξ) := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  have hx' : ξ x = 0 := h hx
  rw [Ideal.mem_comap, RingHom.mem_ker, GaloisRingLocalization.pe, IsLocalization.Away.lift_eq]
  simp [OPt.pt, hx']

end SupportOfEulerCharacteristic
end ChangeOfWeight

namespace ChangeOfWeight
namespace SupportOfEulerCharacteristic
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r)

theorem stageGaloisIdeal_le_map_ker (hok : W.Ok) (s : Fin 2) (t : ℕ) {Ω B : CompleteNoetherianLocalAlgebra E} (w : W.𝓔.R →ₐ[OE E] Ω.R) (ι : B.R →ₐ[OE E] Ω.R)
    (cB : W.PP →+* B.R) (hw : ∀ p, w (W.β p) = ι (cB p)) (hJ : W.J₁ ≤ RingHom.ker (w.comp W.f'))
    (hσ : ∀ i : Fin r, (i : ℕ) < t → cB (MvPolynomial.C (W.L.σ i - GaloisRingLocalization.ep W s i)) = 0) :
    GaloisRingLocalization.StageGaloisIdeal W s t ≤ (RingHom.ker w).map (algebraMap W.𝓔.R W.𝓔l) := by
  refine Ideal.map_mono ?_
  rw [Ideal.map_le_iff_le_comap]
  refine sup_le hJ ?_
  rw [Ideal.span_le]
  rintro x ⟨i, hi, rfl⟩
  have hC : ∀ a, w (W.aE a) = ι (cB (MvPolynomial.C a)) := fun a => by
    rw [← hw]; simp [OneParameterSetting.β, MvPolynomial.eval₂Hom_C]
  have he : W.aE (GaloisRingLocalization.ep W s i) = algebraMap (OE E) W.𝓔.R (W.dg s (W.σR i)) := by
    have := hok.ae s i
    unfold GaloisRingLocalization.ep
    split_ifs at this ⊢ <;> exact this
  have h1 : w (W.f' (W.σR i)) = ι (cB (MvPolynomial.C (W.L.σ i))) := by rw [← hok.aσ i, hC]
  have h2 : w (W.f' (algebraMap (OE E) W.Rt.R (W.dg s (W.σR i)))) = ι (cB (MvPolynomial.C (GaloisRingLocalization.ep W s i))) := by
    rw [← hC, he, AlgHom.commutes, AlgHom.commutes]
  show w (W.f' _) = 0
  rw [map_sub, map_sub, h1, h2, ← map_sub, ← map_sub, ← map_sub, hσ i hi, map_zero]

end SupportOfEulerCharacteristic
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace SupportOfEulerCharacteristic

theorem sigma_sub_smul_eq_zero_of_lt {l : ℕ} [Fact l.Prime] {E : Cf l} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp]
    {U : Ultrafilter ℕ} {𝔇 : PatchedFunctor A'.R Δ Tp U} {t₀ : Tp} {u : A'.R} {p r : ℕ}
    (L : LocFamR A'.R Δ Tp U 𝔇 t₀ u p r) (a : Fin r → A'.R) (ha : ∀ i, a i ∈ L.Adm) :
    ∀ (k : ℕ) (hk : k ≤ r) (i : Fin r), (i : ℕ) < k → ∀ v : (L.Dp k (GaloisRingLocalization.pre a k hk)).X, (L.σ i - a i) • v = 0 := by
  intro k
  induction k with
  | zero => intro hk i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro hk i hi v
    have hkr : k < r := hk
    obtain ⟨g, -, hsurj, hex, -, -⟩ := L.fibR k hkr (GaloisRingLocalization.pre a (k + 1) hk) (fun j => ha _)
    obtain ⟨w, rfl⟩ := hsurj v
    rw [← LinearMap.map_smul]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · have := ih (le_of_lt hk) i h w
      exact (congrArg g.1 this).trans (map_zero _)
    · have hi' : i = ⟨k, hkr⟩ := Fin.ext h
      subst hi'
      have hmem : (L.σ ⟨k, hkr⟩ - GaloisRingLocalization.pre a (k + 1) hk (Fin.last k)) • w ∈ LinearMap.ker g.1 := by
        rw [← hex]; exact ⟨w, rfl⟩
      exact hmem

theorem supOfChi {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (P : Ideal T) [P.IsPrime] (a : Ob)
    (h : 𝒦.chi P a ≠ 0) : 𝒦.Sup P a := by
  by_contra hs
  apply h
  unfold DeltaFunctor.chi alternatingLength
  refine Finset.sum_eq_zero fun j _ => ?_
  have : lgP P (𝒦.K j a) = 0 := by
    by_contra hj
    exact hs ⟨j, hj⟩
  rw [this]
  simp

end SupportOfEulerCharacteristic
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight

theorem stageFamilyPrimeUniqueness_of_fullComponent (hB : T.HeckeB) (hF : T.FullComponentInFamily) : T.StageFamilyPrimeProperty := by
  intro l _ E m q k D U ex Q Dn A' Δ Tp _ _ Wt V J Ref x₀ r W δ c₀ hc a ε₀ 𝒦' C hRel s ξ t hξ ht
    P hP hPk hxk hFin hchi hdim
  have hadm : ∀ i, GaloisRingLocalization.ep W s i ∈ W.L.Adm := by
    intro i
    unfold GaloisRingLocalization.ep
    split_ifs
    exacts [W.L.adm₀ i, W.L.adm₁ i]
  have hDk : GaloisRingLocalization.StageModule W s t = W.L.Dp t (GaloisRingLocalization.pre (GaloisRingLocalization.ep W s) t ht.le) := by
    unfold GaloisRingLocalization.StageModule
    rw [dif_pos ht.le]
  rw [hDk] at hFin hchi
  have hM : ∃ (j : ℕ) (a' : Fin j → A'.R), (∀ i, a' i ∈ W.L.Adm) ∧
      W.L.Dp t (GaloisRingLocalization.pre (GaloisRingLocalization.ep W s) t ht.le) = W.L.Dp j a' := ⟨t, _, fun i => hadm _, rfl⟩
  have hs := LocalizedEulerCharacteristic.mk_annihilator_comp_localizedAlpha_surjective W _ _ (C.sur _ _ (Or.inr (Or.inr hM)) (Or.inr (Or.inr hM)))
  have hK : RingHom.ker ((Ideal.Quotient.mk (LocalizedEulerCharacteristic.jointAnnihilator W.𝒜.𝒦 (W.L.Dp t (GaloisRingLocalization.pre (GaloisRingLocalization.ep W s) t ht.le))
      (W.L.Dp t (GaloisRingLocalization.pre (GaloisRingLocalization.ep W s) t ht.le)))).comp (GaloisRingLocalization.αT W)) ≤ P := fun x hx =>
    LocalizedEulerCharacteristic.memOfChi 𝒦' P _ x (fun j => (LocalizedEulerCharacteristic.killAB (GaloisRingLocalization.αT W) W.𝒜.𝒦 𝒦' hRel.2.2.2 _ _ x hx j).1) hchi
  obtain ⟨PH, hPH, hPc, hIP, hPa⟩ := LocalizedEulerCharacteristic.primeUp (GaloisRingLocalization.αT W) _ hs P hK
  obtain ⟨z, hz, hIz⟩ := LocalizedEulerCharacteristic.liftPt (GaloisRingLocalization.αT W) _ hs ((GaloisRingLocalization.pe W ξ).comp (GaloisRingLocalization.βT W)) (hK.trans hPk)
  have hlk := LocalizedEulerCharacteristic.linked_of_comp_eq W z ξ hz
  have hPz : PH ≤ RingHom.ker z := LocalizedEulerCharacteristic.leKer (GaloisRingLocalization.αT W) _ PH P _ z hz hIz hPk hPa
  have hSup : W.𝒜.𝒦.Sup PH (W.L.Dp t (GaloisRingLocalization.pre (GaloisRingLocalization.ep W s) t ht.le)) := by
    apply SupportOfEulerCharacteristic.supOfChi
    rw [← LocalizedEulerCharacteristic.eulerChar_comap_eq (GaloisRingLocalization.αT W) W.𝒜.𝒦 𝒦' hRel.2.2.2 _ _ hs dResLenHolds hRel.1 PH hIP]
    subst hPc
    exact hchi
  have hdimH : ((δ + (r - t) : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (W.𝒜.𝔇.Tr l ⧸ PH) := by
    rw [← LocalizedEulerCharacteristic.dimEq (GaloisRingLocalization.αT W) _ hs PH hIP, hPc]
    exact hdim
  have hc' : W.c - W.b ≤ (if s = 0 then W.c else W.c - W.b) := by
    split_ifs <;> omega
  obtain ⟨B, cB, z₀, hHk, hker⟩ := hB W δ c₀ hc a ε₀ C s _ ξ hc' hξ t ht z hlk PH hPH hPz hSup hdimH
  obtain ⟨Ω, w, ι, hΩ, hlΩ, hι, hw, hkerw, hdimw, hJ1⟩ := hF W δ c₀ hc a ε₀ C s _ ξ hc' hξ B cB z₀ _ hHk
  have hker' : ∀ p, cB p = 0 ↔ algebraMap W.PP W.TT p ∈ P := fun p => by
    rw [hker, ← LocalizedEulerCharacteristic.localizedAlpha_algebraMap, ← hPc, Ideal.mem_comap]
  have hσ : ∀ i : Fin r, (i : ℕ) < t → cB (MvPolynomial.C (W.L.σ i - GaloisRingLocalization.ep W s i)) = 0 := fun i hi => by
    rw [hker]
    apply hIP
    rw [LocalizedEulerCharacteristic.mem_jointAnnihilator]
    have hk := C.kz (W.L.σ i - GaloisRingLocalization.ep W s i) _ (SupportOfEulerCharacteristic.sigma_sub_smul_eq_zero_of_lt W.L (GaloisRingLocalization.ep W s) hadm t ht.le i hi)
    have h1 : W.α (MvPolynomial.C (W.L.σ i - GaloisRingLocalization.ep W s i)) = W.𝒜.𝔇.alg l (W.L.σ i - GaloisRingLocalization.ep W s i) := by
      simp [OneParameterSetting.α]
    rw [h1]
    exact fun j => ⟨hk j, hk j⟩
  have hlw : ((l : ℕ) : W.𝓔.R) ∉ RingHom.ker w := by
    intro h
    apply hlΩ
    rw [RingHom.mem_ker, map_natCast] at h
    exact h
  refine ⟨(RingHom.ker w).map (algebraMap W.𝓔.R W.𝓔l), SupportOfEulerCharacteristic.mapPrime (w : W.𝓔.R →+* Ω.R) l hlΩ,
    SupportOfEulerCharacteristic.stageGaloisIdeal_le_map_ker W C.ok s t w ι cB hw hJ1 hσ, ?_, SupportOfEulerCharacteristic.kerLeP W ξ w hkerw, ?_⟩
  · exact SupportOfEulerCharacteristic.comapEq l W.β (w : W.𝓔.R →+* Ω.R) cB (ι : B.R →+* Ω.R) hι hw hlΩ (GaloisRingLocalization.βT W)
      (fun p => IsLocalization.Away.lift_eq _ _ p) P hker'
  · refine le_of_le_of_eq ?_ (SupportOfEulerCharacteristic.dimQuot (w : W.𝓔.R →+* Ω.R) l hlΩ).symm
    have := SupportOfEulerCharacteristic.dimAdd (δ + (r - t)) W.fr _ _ hdimw
      (dimLocHolds l E W.𝓔 (RingHom.ker w) C.ok.fd (RingHom.ker_isPrime _) hlw)
    push_cast at this ⊢
    exact this

end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight.HeckePointOfKernel

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A Δ Tp : Type}
  [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] (F : FixedWeightSetting E m q k D U A Δ Tp) (Dn : ℕ → Set G)

theorem heckePt (P : Ideal (F.𝒜.𝔇.Tr l)) [P.IsPrime] (j : ℕ) (hj : lgP P (F.𝒜.𝒦.K j F.V) ≠ 0)
    (hfin : IsFiniteAfterInvertingP ((F.𝒜.𝔇.alg l).comp (F.sA : F.S.R →+* A)) l (F.𝒜.𝒦.K j F.V)) (ξ : OPt F.Z.R)
    (hker : ∀ p, coeffToHecke F Dn p ∈ P → ξ (evCoef F Dn p) = 0) :
    ∃ z : F.𝒜.𝔇.Tr l →+* Ql l, F.HeckeGaloisLinkedPlain Dn z (OPt.pt ξ) ∧ P ≤ RingHom.ker z := by
  obtain ⟨z', hz', hP⟩ := exists_point_extension_of_isIntegral_quotient P (coeffToHeckeAway F Dn) (isIntegral_mk_comp_coeffToHeckeAway F Dn P j hj hfin) (zLoc F Dn ξ) (kerLe F Dn P ξ hker)
  have key : ∀ p : MvPolynomial (CoeffVariable Dn m) F.S.R, z' (coeffToHecke F Dn p) = zPol F Dn ξ p := fun p => by
    rw [← coeffToHeckeAway_algebraMap, hz', zLoc_alg]
  refine ⟨z', ⟨fun γ hγ i => ?_, fun s => ?_⟩, hP⟩
  · have := key (MvPolynomial.X (⟨γ, hγ⟩, i))
    rw [coeffToHecke_X] at this
    rw [this]
    simp only [zPol, RingHom.comp_apply, evCoef_X]
    rfl
  · have := key (MvPolynomial.C s)
    rw [coeffToHecke_C] at this
    rw [this]
    simp only [zPol, RingHom.comp_apply, evCoef_C]
    rfl

end ChangeOfWeight.HeckePointOfKernel
end
end
