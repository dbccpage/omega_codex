import Gln.Reciprocity.RegularWeight.Families.WeightChange.StepData
import Gln.Reciprocity.RegularWeight.Families.Patching.UltraproductAnnihilation
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.ClassicalAccumulation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.RootGaps
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.NonvanishingNearDiagonal
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
namespace BadModuleVanishing
theorem localLength_eq_zero_of_smul_eq_zero₂ {T : Type} [CommRing T] (P : Ideal T) [P.IsPrime] (M : Type) [AddCommGroup M]
    [Module T M] (f : T) (hf : f ∉ P) (hk : ∀ v : M, f • v = 0) : lgP P M = 0 := by
  unfold lgP
  rw [Module.length_eq_zero_iff, LocalizedModule.subsingleton_iff]
  intro m
  exact ⟨f, hf, hk m⟩

theorem of_not_van {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
    (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) (hp : p.Prime) {t : Tp} {u : A} {𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)}
    (hA : IsAnchoredToCones 𝔇 t u p 𝒦) {K : Type} [Field K] (z : 𝔇.Tr p →+* K) (M : ProfiniteCoefficientModule A Δ)
    (hV : ¬ 𝒦.Van (RingHom.ker z) M) :
    ∀ f : ∀ n, 𝔇.H n, (∀ᶠ n in (U : Filter ℕ), f n = 0) → z (algebraMap _ (𝔇.Tr p) f) = 0 := by
  intro f hf
  by_contra hz
  refine hV fun j => ?_
  have hk : ∀ v : 𝒦.K j M, algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) f • v = 0 :=
    (ChangeOfWeight.anchored_killing_holds A Δ Tp U 𝔇 p hp t u 𝒦 (Or.inl hA)).1 M f
      (fun W => by filter_upwards [hf] with n hn; intro i v; rw [hn, zero_smul]) j
  exact localLength_eq_zero_of_smul_eq_zero₂ _ _ _ (fun h => hz (RingHom.mem_ker.1 h)) hk

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}

theorem a2_core {b : WeightChangeBaseData E L D Q J S r Λp} {x : Cx D Λp} (hN : Need b x) {s : WeightChangeData₂ b} {k : ℕ}
    (hs : s.Pre x k) (e : Fin 2) (z : Tr b →+* Ql l) (ξ : OPt s.G.𝓔) (hdg : ξ.comp s.G.f' = s.R.dg e)
    (hnear : (PlainSetting b x).Near x.p₀ x.cm (ξ.comp s.G.g'))
    (hTh : ∀ γ (hγ : ∀ n, γ n ∈ b.GaloisSubsetSequence n) (j : ℕ) (hj : j < Rank.r),
      z (b.𝒜.Th γ j) = ((ξ (((b.Z.r γ).map s.G.g').toBlocks₁₁.charpoly.coeff j) : OE E) : Ql l))
    (hUt : ∀ t, z (b.𝒜.𝔇.utT l t) = ((ξ (s.G.f' (s.R.bR t)) : OE E) : Ql l))
    (hAz : ∀ a, z (b.𝒜.𝔇.alg l a) = ((ξ (s.G.aE a) : OE E) : Ql l)) (i : s.C.Lf.ι)
    (hi : if e = 0 then s.C.Lf.bad₀ i else s.C.Lf.bad₁ i) : s.C.𝒦.Van (RingHom.ker z) (s.C.Lf.Bad i) := by
  by_contra hV
  have hU := of_not_van b.𝒜.𝔇 l (Fact.out) hs.C.isAnchoredToCones₂ z _ hV
  obtain ⟨w, hw, hbad⟩ := hs.C.bad e i hi
  have hpt : (ξ.comp s.G.g').comp b.Z.f = x.yk (k + e) := by
    rw [AlgHom.comp_assoc, hs.G.push, ← AlgHom.comp_assoc, hdg]
    exact hs.R.pt e
  have hover : Over b x (k + e) (ξ.comp s.G.g') := ⟨by have := hs.hk; have := e.isLt; omega, hpt, hnear⟩
  obtain ⟨ε, hε, hg⟩ := hN.G.galoisCondition _ _ hover
  have hψ : ∀ y, OPt.pt (ξ.comp s.G.g') y = (((ξ.comp s.G.g') y : OE E) : Ql l) := fun _ => rfl
  have hLin : Lin b z := by
    intro o
    rw [hAz, AlgHom.commutes, AlgHom.commutes]
    try rfl
  have hdgv : ∀ y, ξ (s.G.f' y) = s.R.dg e y := fun y => by rw [← hdg]; rfl
  have hut : ∀ t, z (b.𝒜.𝔇.utT l t) = s.R.uE e t := by
    intro t
    rw [hUt t, hdgv]
    try rfl
  have hfu0 : (ξ.comp s.G.aE) (slopeElement b s.R.uc) = s.R.dg e (s.R.bR b.LocalRingAtRank.t0c) := by
    rw [hs.R.uy, AlgHom.comp_apply]
    simp only [slopeElement, map_mul, map_add, map_one, AlgHom.commutes, hs.G.ay, hdgv, Algebra.algebraMap_self_apply]
    try rfl
  have hfu : (ξ.comp s.G.aE) (slopeElement b s.R.uc) ≠ 0 := by
    intro h0
    apply hs.R.ne e b.LocalRingAtRank.t0c
    unfold WeightChangeLocalGaloisData.uE
    rw [← hfu0, h0]
    simp
  have hck := hN.A.ck
  have h46 : 4 * x.bb ≤ (x.Kn + 6) * x.bb := Nat.mul_le_mul_right _ (by omega)
  have fo := hN.H.fo s.R.ν₀ 0 x.c (by omega) hck.2
  have hcf : ∀ γ (j : ℕ), ((b.Z.r γ).map s.G.g').toBlocks₁₁.charpoly.coeff j = s.G.g' (cfZ b γ j) := by
    intro γ j
    have h : ((b.Z.r γ).map s.G.g').toBlocks₁₁ = (b.Z.r γ).toBlocks₁₁.map (s.G.g' : b.Z.R.R →+* s.G.𝓔.R) := rfl
    rw [h, Matrix.charpoly_map, Polynomial.coeff_map]
    try rfl
  have hG := hg (OPt.pt (ξ.comp s.G.g')) z hLin hU
    (fun γ hγ j hj => by
      refine ⟨?_, by rw [hψ, sub_self, norm_zero]; exact hε.le⟩
      rw [hTh γ hγ j hj, hcf]
      try rfl)
    (fun j a => by
      refine ⟨?_, by rw [hψ, sub_self, norm_zero]; exact hε.le⟩
      have h1 : b.sZ (MvPowerSeries.X j) = b.Z.η j a := (fo.sη j a).1
      have h2 : b.sA (MvPowerSeries.X j) = b.𝒜.η j a := (fo.sη j a).2
      rw [hAz, ← h2, hs.G.sE, h1]
      try rfl)
    (hN.G.ball _ hnear).1.2.2.2
    (fun t => by rw [hut]; exact hs.R.ne e t)
  have hbase : b.Pd.BaseAt (p := l) (((OPt.pt (ξ.comp s.G.g')).comp b.Z.f : D.R₀.R →ₐ[OE E] Ql l) : D.R₀.R →+* Ql l)
      s.R.Sv (s.R.lam e).1 (fun t => z (b.𝒜.𝔇.utT l t)) := by
    have e1 : (OPt.pt (ξ.comp s.G.g')).comp b.Z.f = OPt.pt (x.yk (k + e)) := by
      rw [← hpt]; rfl
    have e2 : (fun t => z (b.𝒜.𝔇.utT l t)) = s.R.uE e := funext hut
    rw [e1, e2]
    exact hs.R.base e
  exact hV (hN.G.a2 s.R.Sv (s.R.lam e) (s.R.av e) w (s.C.Lf.Bad i) (slopeElement b s.R.uc) s.C.𝒦 z (ξ.comp s.G.aE)
    _ hw hbad hs.C.isAnchoredToCones₂ ⟨s.C.h, hs.C.slope⟩ hAz hfu hG hbase)

theorem a2_step {b : WeightChangeBaseData E L D Q J S r Λp} {x : Cx D Λp} (hN : Need b x) {s : WeightChangeData₂ b} {k : ℕ}
    (hs : s.Pre x k) : LinkedDiagonalPointHypothesis (s.W x k) := by
  intro e c' z ξ hc hξ hlk i hi
  exact a2_core hN hs e z ξ hξ.1 (near_of_mem_Dg hs hc hξ) (fun γ hγ j hj => hlk.1 (⟨γ, hγ⟩, ⟨j, hj⟩))
    (fun t => hlk.2.1 t) (fun a => hlk.2.2 a) i hi

end BadModuleVanishing
end UnitaryCusps

namespace ChangeOfWeight.WeightChangeSteps
theorem badModules_vanish_at_diagonal_points : T.A2Y := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ b x hN s k hs
  exact UnitaryCusps.BadModuleVanishing.a2_step hN hs
end ChangeOfWeight.WeightChangeSteps
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open ChangeOfWeight FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
namespace StepLatticeTopCoefficient

abbrev trivialProfiniteModule (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] : ProfiniteCoefficientModule A Δ where
  X := PUnit
  act := 1
  F := fun _ => ⊤
  anti := fun _ _ _ => le_rfl
  stab := fun _ _ _ _ => Submodule.mem_top
  fin := fun _ => inferInstance

theorem latIn_self {A Δ : Type} [CommRing A] [Monoid Δ] (p : ℕ) (V : ProfiniteCoefficientModule A Δ) : LatIn p V V := by
  refine ⟨trivialProfiniteModule A Δ, 0, ⟨⟨LinearMap.id, fun _ _ => rfl, fun i => ⟨i, fun v hv => hv⟩⟩,
    ⟨0, fun _ _ => Subsingleton.elim _ _, fun i => ⟨0, fun _ _ => Submodule.mem_top⟩⟩, ?_⟩, fun _ => Subsingleton.elim _ _⟩
  refine ⟨Function.injective_id, fun w => ⟨0, Subsingleton.elim _ _⟩, ?_, fun i => ⟨i, fun v hv => hv⟩,
    fun i => ⟨0, fun w _ => ⟨0, Submodule.zero_mem _, Subsingleton.elim _ _⟩⟩⟩
  ext v
  exact ⟨fun _ => LinearMap.mem_ker.mpr (Subsingleton.elim _ _), fun _ => LinearMap.mem_range.mpr ⟨v, rfl⟩⟩

theorem near_mono {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A Δ Tp : Type}
    [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] (F : FixedWeightSetting E m q k D U A Δ Tp) (a : OPt F.A₀) {c c' : ℕ}
    (ξ : OPt F.Z.R) (h : F.Near a c' ξ) (hc : c ≤ c') : F.Near a c ξ := by
  intro r a' ha
  have h1 := h r a' ha
  unfold spanAlgebraMapPow at h1 ⊢
  rw [Ideal.mem_span_singleton] at h1 ⊢
  exact (pow_dvd_pow _ hc).trans h1

theorem linGen {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A Δ Tp : Type}
    [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] (F : FixedWeightSetting E m q k D U A Δ Tp) (z : F.𝒜.𝔇.Tr l →+* Ql l)
    (ξ : OPt F.Z.R) (h : ∀ s, z (F.𝒜.𝔇.alg l (F.sA s)) = OPt.pt ξ (F.sZ s)) (o : OE E) :
    z (F.𝒜.𝔇.alg l (algebraMap (OE E) A o)) = (o : Ql l) := by
  have h1 := h (algebraMap (OE E) F.S.R o)
  rw [AlgHom.commutes, AlgHom.commutes] at h1
  rw [h1]
  show algebraMap (OE E) (Ql l) (ξ (algebraMap (OE E) F.Z.R.R o)) = (o : Ql l)
  rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  rfl

theorem operator_top_coeff [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
    {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
    (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) (hH : AutomorphicDatumConditions b x) (γ : ℕ → G) (e : ℕ) (he : Rank.r ≤ e)
    (hγ : ∀ n, γ n ∈ b.GaloisSubsetSequence n) (n : ℕ) : b.levelwiseMap n (γ n) e = if e = Rank.r then 1 else 0 := by
  have key : b.levelwiseMap n (γ n) Rank.r = 1 ∧ ∀ e > Rank.r, b.levelwiseMap n (γ n) e = 0 := by
    rcases hH.hkD n (γ n) (hγ n) with ⟨i, hi⟩ | ⟨a, -, ⟨k, -, -, h1, h2⟩⟩
    · rw [hi]; exact ⟨(hH.hkQ n i).2.1, (hH.hkQ n i).2.2⟩
    · exact ⟨h1, h2⟩
  split_ifs with h
  · rw [h]; exact key.1
  · exact key.2 e (lt_of_le_of_ne he (Ne.symm h))

theorem thTop [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
    {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
    (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) (hH : AutomorphicDatumConditions b x) (γ : ℕ → G) (e : ℕ) (he : Rank.r ≤ e)
    (hγ : ∀ n, γ n ∈ b.GaloisSubsetSequence n) : b.𝒜.Th γ e = if e = Rank.r then 1 else 0 := by
  rw [hH.th]
  simp only [operator_top_coeff b x hH γ e he hγ]
  by_cases h : e = Rank.r
  · simp only [h, if_true, map_one]
    exact map_one _
  · simp only [h, if_false, map_zero]
    exact map_zero _

theorem topTh [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
    {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
    (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) (hH : AutomorphicDatumConditions b x) (γ : ℕ → G) (e : ℕ) (he : Rank.r ≤ e)
    (hγ : ∀ n, γ n ∈ b.GaloisSubsetSequence n) (z : Tr b →+* Ql l) : z (b.𝒜.Th γ e) = b.𝒜.th₀ γ e := by
  have h1 : z (b.𝒜.Th γ e) = if e = Rank.r then 1 else 0 := by
    rw [thTop b x hH γ e he hγ]; split_ifs <;> simp
  exact h1.trans (hH.top γ e hγ he).symm
end StepLatticeTopCoefficient
end UnitaryCusps

namespace ChangeOfWeight.WeightChangeSteps
open UnitaryCusps.StepLatticeTopCoefficient

set_option maxHeartbeats 400000 in
theorem at_step_ends_of_fixGalois (hF : ChangeOfWeight.T.FixGalOf) : T.AtY := by
  intro _ l _ E L _ _ q D Q J S r Λp b x hN hGN R k hk hR e c' ξ z hc hξ hSmallSpreadSmallDefect hLk hu hSup
  have hpt : ξ.comp b.Z.f = x.yk (k + e) := hξ.trans (hR.pt e)
  have he2 := e.isLt
  have hNm : (PlainSetting b x).Near x.p₀ x.cm ξ := UnitaryCusps.StepLatticeTopCoefficient.near_mono _ _ _ hSmallSpreadSmallDefect hc
  have hball := hN.G.ball ξ hNm
  obtain ⟨⟨hrig, hsp, hreg, hseed⟩, hwden, hηb, hthb⟩ := hball
  have hkc : 4 * x.bb + 4 ≤ x.c := by
    have h1 := hN.A.ck.1
    have h2 : 4 * x.bb ≤ (x.Kn + 6) * x.bb := Nat.mul_le_mul_right _ (by omega)
    omega
  have hfo := hN.H.fo (R.lam e) (R.av e) x.c hkc hN.A.ck.2
  have hlin : Lin b z := fun o => linGen ((PlainSetting b x).upd (R.EndCoefficientVariant e) D.J c' x.dF 1) z ξ hLk.2 o
  have hηz : ∀ i a, ‖z (b.𝒜.𝔇.alg l (b.𝒜.η i a))‖ ≤ b.𝒜.rad x.ε₀ := by
    intro i a
    have e1 := hLk.2 (((PlainSetting b x).upd (R.EndCoefficientVariant e) D.J c' x.dF 1).ηS i a)
    have e2 : ((PlainSetting b x).upd (R.EndCoefficientVariant e) D.J c' x.dF 1).sA (((PlainSetting b x).upd (R.EndCoefficientVariant e) D.J c' x.dF 1).ηS i a) = b.𝒜.η i a := (hfo.sη i a).2
    have e3 : ((PlainSetting b x).upd (R.EndCoefficientVariant e) D.J c' x.dF 1).sZ (((PlainSetting b x).upd (R.EndCoefficientVariant e) D.J c' x.dF 1).ηS i a) = b.Z.η i a := (hfo.sη i a).1
    have e4 : z (b.𝒜.𝔇.alg l (b.𝒜.η i a)) = ((ξ (b.Z.η i a) : OE E) : Ql l) :=
      (congrArg (fun s => z (b.𝒜.𝔇.alg l s)) e2).symm.trans
        (e1.trans (congrArg (fun s => ((ξ s : OE E) : Ql l)) e3))
    rw [e4]; exact hηb i a
  have hthz : ∀ γ, (∀ n, γ n ∈ b.GaloisSubsetSequence n) → ∀ e' (he' : e' < Rank.r),
      z (b.𝒜.Th γ e') = ((ξ (cfZ b γ e') : OE E) : Ql l) := fun γ hγ e' he' => hLk.1 γ hγ ⟨e', he'⟩
  have hthr : ∀ (γ : ℕ → G), (∀ n, γ n ∈ b.GaloisSubsetSequence n) → ∀ e' < Rank.r,
      ‖z (b.𝒜.Th γ e') - b.𝒜.th₀ γ e'‖ ≤ b.𝒜.rad x.ε₀ := by
    intro γ hγ e' he'
    rw [hthz γ hγ e' he']; exact hthb γ hγ e' he'
  have hG := hF E Rank.r q 1 D b.U (fun _ => 1) Q b.GaloisSubsetSequence b.A.R b.LocalRingAtRank.IwahoriTorusMonoid b.LocalRingAtRank.IwahoriDoubleCoset₃ (ClassicalWeightIndex b.LM.Emb Rank.r r) b.Vμ
    (fun μ => b.JA (b.Aμ μ)) (fun _ _ _ => True) (fun _ => 0) ((PlainSetting b x).upd (R.EndCoefficientVariant e) D.J c' x.dF 1) b.𝒜 (R.lam e, R.av e, true) x.ε₀ z
    (fun p => z (((PlainSetting b x).upd (R.EndCoefficientVariant e) D.J c' x.dF 1).α b.GaloisSubsetSequence p)) (by rw [hN.H.g1]; rfl) (fun p => rfl) (fun i a => (hfo.sη i a).2)
    hfo.εpos hfo.εlt _root_.ChangeOfWeight.latIsoHolds (hN.H.box (R.lam e, R.av e, true) rfl (hR.bd e)).symm hN.H.datumShortExactIff
    (_root_.ChangeOfWeight.anchored_killing_holds b.A.R b.LocalRingAtRank.IwahoriTorusMonoid b.LocalRingAtRank.IwahoriDoubleCoset₃ b.U b.𝒜.𝔇 l Fact.out b.𝒜.t b.𝒜.u b.𝒜.𝒦₀ (Or.inr b.𝒜.anchor₀)).2.1
    (latIn_self l _) hlin (fun γ e' he' hγ z' _ => topTh b x hN.H γ e' he' hγ z') hηz hthr
  have hgne := hN.G.gne (k + e) ξ ⟨by omega, hpt, hNm⟩
  obtain ⟨ε₂, hε₂, hg⟩ := hgne
  have hgen := hR.gen e
  have key : ∃ ε₃ > (0 : ℝ), ∀ u : b.LocalRingAtRank.IwahoriDoubleCoset₃ → Ql l, (∀ t, ‖u t - R.uE e t‖ ≤ ε₃) → x.iw ∨ BaseGenericCharacter b (R.lam e).1 u := by
    rcases hgen with h | h
    · exact ⟨1, one_pos, fun _ _ => Or.inl h⟩
    · have hh := hGN (R.lam e) (R.uE e) h
      obtain ⟨ε, hε, hg'⟩ := hh
      exact ⟨ε, hε, fun u hu' => Or.inr (hg' (R.lam e) u (fun _ _ => by simpa using hε.le) hu')⟩
  obtain ⟨ε₃, hε₃, hk3⟩ := key
  have htan : TanLe D.J x.dF (ξ.comp b.Z.f) :=
    (congrArg (TanLe D.J x.dF) hpt).mpr (hN.G.tan _ (by omega))
  have hz1 : z 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
  refine
    { near := hSmallSpreadSmallDefect, lk := hLk, zO := fun t => ⟨R.dg e (R.bR t), hu t⟩, rig := hrig, spans := hsp, reg := hreg,
      seed := hseed, frobeniusDensity₆ := hwden, tan := htan, gne := hz1, gal := hG ?_ }
  refine ⟨min ε₂ ε₃, lt_min hε₂ hε₃, fun z' hs hl hcl => ⟨?_, ?_⟩⟩
  · refine hg z' hl ?_ ?_ _
    · have hs' := hs
      obtain ⟨j, hj⟩ := hs'
      exact ⟨_, j, fun f hf => (RingHom.mem_ker).mp (NormFunctor.UltrametricNormEstimates.mem_of_lgP_ne_zero_of_smul_eq_zero _ _ _ (LinearEquiv.refl _ _) hj f hf)⟩
    · intro γ hγ e' he'
      have h1 := hcl (MvPolynomial.X (Sum.inl (⟨γ, hγ⟩, ⟨e', he'⟩)))
      simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inl] at h1
      rw [hthz γ hγ e' he'] at h1
      exact h1.trans (min_le_left _ _)
  · refine hN.H.dlp _ _ (hk3 _ fun t => ?_)
    have h1 := hcl (MvPolynomial.X (Sum.inr t))
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inr] at h1
    rw [hu t] at h1
    exact h1.trans (min_le_right _ _)
end ChangeOfWeight.WeightChangeSteps
end
end
