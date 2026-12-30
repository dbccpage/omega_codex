import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.RegularAlgebraicForms
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.HodgeTateWeightComparison
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.SplitFieldEmbeddings
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.QuadraticCuspidal
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.QuadraticFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
section
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace BaseChangeRegularAlgebraicTwist
open RegularReciprocity RegularReciprocity.World
open DworkFamily.St (Fld Qb Zb)

theorem fixes_of {K : Fld} [NumberField K] {u : Pl K} {n : ℕ} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) u)} (hs : ρ.Sph) :
    AutomorphicRepresentationsGL.Fixes ρ (AutomorphicRepresentationsGL.Iw u n) := by
  obtain ⟨y, hy, hf⟩ := hs
  exact ⟨y, hy, fun g hg => hf g (Subgroup.closure_le _ |>.2 (fun x hx => hx.1) hg)⟩

theorem fin_off {K : Fld} [NumberField K] (B : Finset ℕ) :
    {u : Pl K | ∃ l ∈ B, l.Prime ∧ (l : 𝓞 K) ∈ u.asIdeal}.Finite := by
  have : {u : Pl K | ∃ l ∈ B, l.Prime ∧ (l : 𝓞 K) ∈ u.asIdeal} ⊆
      ⋃ l ∈ B.filter Nat.Prime, {u : Pl K | u.asIdeal ∣ Ideal.span {(l : 𝓞 K)}} := by
    rintro u ⟨l, hl, hp, hm⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_filter]
    exact ⟨l, ⟨hl, hp⟩, Ideal.dvd_span_singleton.2 hm⟩
  refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) fun l hl => Ideal.finite_factors ?_) this
  rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  exact_mod_cast (Finset.mem_filter.1 hl).2.ne_zero

theorem off_of {K : Fld} [NumberField K] {B : Finset ℕ} {u : Pl K}
    (hu : u ∉ {u : Pl K | ∃ l ∈ B, l.Prime ∧ (l : 𝓞 K) ∈ u.asIdeal}) (v : UnitarySimilitudeShimura.Over K u) : AutomorphyLiftingStatement.Off B v.P := by
  intro l hl hp hP
  apply hu
  refine ⟨l, hl, hp, ?_⟩
  rw [v.ov, Ideal.mem_comap, map_natCast]
  exact hP

theorem ext_emb {k : Fld} (τ : k →+* ℂ) : ∃ j : Qb →+* ℂ, j.comp (algebraMap k Qb) = τ := by
  let _ := τ.toAlgebra
  have : Algebra.IsAlgebraic k Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  let J : Qb →ₐ[k] ℂ := IsAlgClosed.lift
  exact ⟨J.toRingHom, RingHom.ext fun x => J.commutes x⟩

theorem twAbs_regularAlgebraic_of_distinct_integral {k : Fld} [NumberField k] (N : ℕ) (Pi : AutomorphicRepresentationsGL.Cusp k (Fin N)) (e : ℤ)
    (h : ∀ τ : k →+* ℂ, (Pi.inf τ).Nodup ∧ ∀ z ∈ Pi.inf τ, ∃ m : ℤ, z + (e : ℂ) / 2 = m + ((N : ℂ) - 1) / 2) :
    (Pi.twAbs ((e : ℂ) / 2)).IsRegularAlgebraic := by
  have W : AutomorphicRepresentationsGL.T.WtOps := AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal)
  rw [(W k N (Pi.twAbs ((e : ℂ) / 2))).2.2.2.1]
  intro τ
  have ie : (Pi.twAbs ((e : ℂ) / 2)).inf τ = (Pi.inf τ).map (· + (e : ℂ) / 2) := by
    rw [((W k N (Pi.twAbs _)).1 τ).1, ((W k N Pi).1 τ).2.2.2.2.1, ((W k N Pi).1 τ).1, AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.pz, Multiset.map_map,
      Multiset.map_map]
    refine Multiset.map_congr rfl fun a _ => ?_
    simp only [Function.comp_apply]
    ring
  obtain ⟨hnd, hz⟩ := h τ
  let g : ℂ → ℤ := fun z => if hh : ∃ m : ℤ, z + (e : ℂ) / 2 = m + ((N : ℂ) - 1) / 2 then hh.choose else 0
  have hg : ∀ z ∈ Pi.inf τ, z + (e : ℂ) / 2 = (g z : ℂ) + ((N : ℂ) - 1) / 2 := fun z hz' => by
    simp only [g, dif_pos (hz z hz')]
    exact (hz z hz').choose_spec
  refine ⟨(Pi.inf τ).map g, hnd.map_on fun x hx y hy hxy => ?_, ?_⟩
  · have := (hg x hx).trans ((congrArg (fun m : ℤ => (m : ℂ) + ((N : ℂ) - 1) / 2) hxy).trans (hg y hy).symm)
    exact add_right_cancel this
  · rw [ie, Multiset.map_map]
    exact Multiset.map_congr rfl fun z hz' => hg z hz'

theorem bridge (hRS : WorldLaws W0) {p : ℕ} [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) {F K : Fld} [NumberField F] [IsCMField F]
    [NumberField K] [IsCMField K] (hFK : F ≤ K) (π : W0.C F) (πK : W0.C K) (hbc : IsBC {π} {πK}) (w : ℤ) (n : ℕ)
    (ρ : DworkFamily.St.Rep p n) (hrk : W0.rk π = n) (hA : Alg (W := W0) {π} w) (hRg : Reg (W := W0) {π})
    (hρ : DworkFamily.St.IsRep F ρ) (hss : RegularReciprocity.St.IsSemisimpleOver F ρ) (hu : RegularReciprocity.St.IsUnramifiedAlmostEverywhere F ρ) (hm : FrobeniusSatakeMatch ι {π} w ρ) :
    ∃ (P : Cusp K (Fin n)) (wt : (K →+* ℂ) → Fin n → ℤ) (r : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)), P.Wt wt ∧ AtN ι P r ∧
      RegularReciprocity.St.Iso K (AutomorphyLiftingStatement.gen r) ρ ∧ ∀ (u : Pl K) (v : UnitarySimilitudeShimura.Over K u), W0.sph π v.P → (P.loc u).Sph := by
  obtain ⟨B, -, -, L, C⟩ := hRS
  have hF : Nice F := ⟨inferInstance, Or.inr inferInstance⟩
  have hK : Nice K := ⟨inferInstance, Or.inr inferInstance⟩
  have rk : rank ({πK} : W0.I K) = rank ({π} : W0.I F) := (((C.a F hF).2.2 K hK hFK).1 {π} {πK} hbc).1
  have hmK : FrobeniusSatakeMatch ι {πK} w ρ := (((C.m F hF p ι n {π} w ρ hρ hu).2 hm).2.2.2.1 K {πK} hK hFK).1 hbc
  have oK := (B.ops p n F ρ inferInstance hρ).2.2.2.2.2 K inferInstance hFK
  have hss' : RegularReciprocity.St.IsSemisimpleOver K ρ := (B.bn p n F ρ inferInstance hρ).2.2.1 K inferInstance hFK hss
  have hinf : ∀ j, isobaricInfinityType ({πK} : W0.I K) j = isobaricInfinityType ({π} : W0.I F) j := L.baseChangeInput F K hF hK hFK {π} {πK} hbc
  have hsph : ∀ P : Ideal Zb, P.IsMaximal → W0.sph π P → W0.sph πK P := fun P hP h => by
    have := (L.bcx F K hF hK hFK {π} {πK} hbc P hP (by simpa [isobaricSpherical] using h)).1
    simpa [isobaricSpherical] using this
  clear hbc
  have hrkK : W0.rk πK = n := by
    rw [QuadraticCuspidalBaseChange.rank_single, QuadraticCuspidalBaseChange.rank_single] at rk
    exact rk.trans hrk
  have hinf' : ∀ j, W0.inf πK j = isobaricInfinityType ({π} : W0.I F) j := fun j => by rw [← hinf j, QuadraticCuspidalBaseChange.infI_singleton]
  clear rk hinf
  obtain ⟨fd, ⟨⟨m, Q⟩, hm0, uQ⟩⟩ := πK
  have hmn : m = n := hrkK
  subst hmn
  set N : ℤ := (m : ℤ) - 1 - w with hNdef
  have hN : 2 * ((N : ℝ) / 2) = N := by ring
  have hmt : FrobeniusSatakeMatch ι {ofUnitaryCuspForm Q hm0 uQ} ((m : ℤ) - 1 - N) ρ := by
    have e : (m : ℤ) - 1 - N = w := by rw [hNdef]; ring
    rw [e]
    exact hmK
  obtain ⟨X, R, hX⟩ := DworkFamily.T.lat p m K inferInstance ρ oK.1
  have att := NormFunctor.GaM.attached_twistAbsDet_of_conj ι hm0 uQ hN oK.1 (oK.2.2.2.1 hu) hmt hX
  have ex : (((N : ℝ) / 2 : ℝ) : ℂ) = (N : ℂ) / 2 := by push_cast; ring
  rw [ex] at att
  have ra : (Q.twAbs ((N : ℂ) / 2)).IsRegularAlgebraic := by
    refine twAbs_regularAlgebraic_of_distinct_integral m Q N fun τ => ?_
    obtain ⟨j, hj⟩ := ext_emb τ
    have e1 : Q.inf τ = isobaricInfinityType ({π} : W0.I F) j := by
      rw [← hj]
      exact hinf' j
    rw [e1]
    refine ⟨hRg j, fun z hz => ?_⟩
    obtain ⟨m', hm'⟩ := hA j z hz
    refine ⟨-m', ?_⟩
    rw [hm', hNdef]
    push_cast
    ring
  obtain ⟨wt, hwt⟩ := ra
  refine ⟨Q.twAbs ((N : ℂ) / 2), wt, R, hwt, ⟨att.1, NormFunctor.SemisimpleLiftConjugate.semisimple_integral_conj hss' hX, ?_⟩,
    ⟨X⁻¹, fun g hg => by rw [hX g hg]; group⟩, fun u v h => ?_⟩
  · obtain ⟨Bb, hB⟩ := att.2
    refine Filter.eventually_cofinite.2 ((fin_off Bb).subset fun u hu => ?_)
    by_contra hS
    apply hu
    intro _ v
    obtain ⟨-, fr⟩ := hB v.P v.max (off_of hS v)
    convert fr using 1
    have hv : (PolarisedDeformation.pt K v.P v.max).v = u := IsDedekindDomain.HeightOneSpectrum.ext v.ov.symm
    have hq : (SymplecticTransfer.qv u : ℂ) = (GaloisComparison.qq K v.P : ℂ) := by
      have h1 := NormFunctor.SemisimpleLiftConjugate.residueCard_eq_natCast (L := K) v.P v.max
      rw [show (WeilDeligneTheory.ptP K inferInstance v.P v.max).v = u from hv] at h1
      have h2 := congrArg (fun t : ℝ => (t : ℂ)) h1
      refine h2.trans ?_
      push_cast
      rfl
    have he : ((m : ℂ) - 1) / 2 = (((AutomorphyLifting.E.hf m : ℤ) : ℂ)) / 2 := by
      have hm1 : 1 ≤ m := hm0
      rw [AutomorphyLifting.E.hf, Nat.cast_sub hm1]
      push_cast
      ring
    rw [AutomorphyLifting.E.hp, UnitaryTraceFormula.NormalizedHeckePolynomial, hv, hq, he]
    exact Iff.rfl
  · obtain ⟨hP, s⟩ := hsph v.P v.max h
    have hv : (WeilDeligneTheory.ptP K fd v.P hP).v = u := IsDedekindDomain.HeightOneSpectrum.ext v.ov.symm
    rw [hv] at s
    exact AutomorphicTensorProduct.Sl.sph_abs _ s

end BaseChangeRegularAlgebraicTwist
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace BaseChangeTowerExistence
open RegularReciprocity RegularReciprocity.World
open DworkFamily.St (Fld Qb Zb)

theorem two_mul_card_CP_eq_finrank (K : Fld) [NumberField K] [IsCMField K] : 2 * Fintype.card (AutomorphicRepresentationsGL.CP K) = Module.finrank ℚ K := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [NumberField.IsTotallyComplex.nrRealPlaces_eq_zero, zero_add] at h
  have e : Fintype.card (AutomorphicRepresentationsGL.CP K) = NumberField.InfinitePlace.nrComplexPlaces K := by
    simp only [NumberField.InfinitePlace.nrComplexPlaces, Fintype.card_eq_nat_card]
  rw [e, h]

theorem conjugate_place_mem_ovP {K : Fld} [NumberField K] [IsCMField K] {p : ℕ} {a : Pl K} (h : a ∈ UnitaryTraceFormula.ovP K p) : cP a ∈ UnitaryTraceFormula.ovP K p :=
  (UnitarySimilitudeShimura.E.nat_mem_cPl a p).2 h

theorem cuspFormBaseChange_of_laws (h : WorldLaws W0) : RegularAlgebraicBaseChange True := by
  intro p _ F ι π w n ρ hNice hrk hAlg hReg hsph hρ hSS hUnr hMt
  obtain ⟨i1, i2⟩ := hNice
  obtain ⟨B, hH, hHP, L, C⟩ := h
  have hF : Nice F := ⟨inferInstance, Or.inr inferInstance⟩
  have hn : 0 < n := hrk ▸ (L.bas F hF π).1
  obtain ⟨T, hT⟩ := (L.bas F hF π).2.1
  obtain ⟨Y, fY, nY, hY⟩ := QuadraticCuspidalBaseChange.exists_nz B inferInstance ρ hρ hn
  obtain ⟨k₁, i3, i4, E₀, S₁⟩ := QuadraticTowerIteration.start (T := T) (M := 2 * n - 1) B L C UnitaryTraceFormula.qF ι w ρ hρ hUnr hMt fY nY hY
  obtain ⟨K, i5, i6, S, hdeg, rq⟩ := QuadraticTowerIteration.iter B L C UnitaryTraceFormula.qF ι w ρ hρ hUnr hMt fY nY hY
    (4 * Module.finrank ℚ F + 2 * (2 * n - 1) + 8) S₁
  have f1 : 0 < Module.finrank ℚ k₁ := Module.finrank_pos
  have hD : 4 * Module.finrank ℚ F + 2 * (2 * n - 1) + 8 ≤ Module.finrank ℚ K := by
    have t1 := Nat.lt_two_pow_self (n := 4 * Module.finrank ℚ F + 2 * (2 * n - 1) + 8 + 1)
    have t2 : 2 ^ (4 * Module.finrank ℚ F + 2 * (2 * n - 1) + 8 + 1) ≤
        2 ^ (4 * Module.finrank ℚ F + 2 * (2 * n - 1) + 8 + 1) * Module.finrank ℚ k₁ := Nat.le_mul_of_pos_right _ f1
    omega
  have bl := UnitaryTraceFormula.pLC.1 K E₀ (2 * n - 1) p Fact.out S.gd rq (le_trans (by omega) hD)
  obtain ⟨πK, hbc⟩ := S.bc
  obtain ⟨P, wt, r, hwt, hat, hiso, hsp⟩ := BaseChangeRegularAlgebraicTwist.bridge ⟨B, hH, hHP, L, C⟩ ι S.le π πK hbc w n ρ hrk hAlg hReg hρ hSS hUnr hMt
  have hPL := UnitaryTraceFormula.pLC.2.2.1 K
  refine ⟨K, i5, i6, πK, P, wt, r, S.le, hbc, ⟨⟨E₀, bl.1⟩, ?_, fun u hu => ⟨bl.2.2 u hu, ?_⟩, fun h => absurd trivial h⟩,
    hwt, fun u hu => ?_, hat, hiso, fun _ Q hQ hp => S.sp Q hQ hp, fun a ha => ?_⟩
  · have := bl.2.1
    rwa [show 2 * n - 1 + 1 = 2 * n by omega] at this
  · have c1 := SplitFieldEmbeddingCount.card_embeddings_over_place_le_finrank ι S.le S.sp u
    have c3 : 4 * Module.finrank ℚ F ≤ 2 * Fintype.card (AutomorphicRepresentationsGL.CP K) := le_trans (by omega) (hD.trans_eq (two_mul_card_CP_eq_finrank K).symm)
    calc 2 * (Finset.univ.filter fun τ => OvT (k := K) ι τ u).card ≤ 2 * Module.finrank ℚ F := by omega
      _ ≤ Fintype.card (AutomorphicRepresentationsGL.CP K) := by omega
  · let v : UnitarySimilitudeShimura.Over K u := Classical.choice (hPL.2.2.1 u)
    refine hsp u v ?_
    by_contra hs
    have ho : ¬ DworkFamily.St.Off T v.P := fun o => hs (hT v.P v.max o)
    simp only [DworkFamily.St.Off, not_forall, not_not] at ho
    obtain ⟨l, hl, hlp, hlv⟩ := ho
    have h1 := S.ts l hl hlp v.P v.max hlv
    have h2 := UnitaryTraceFormula.pLC.2.1 K E₀ u v S.gd.iq S.gd.le
    exact h2.2 (h2.1 h1) hu
  · intro u hu'
    have hup : u ∈ UnitaryTraceFormula.ovP K p := by
      rcases hu' with rfl | rfl
      · exact ha
      · exact conjugate_place_mem_ovP ha
    let v : UnitarySimilitudeShimura.Over K u := Classical.choice (hPL.2.2.1 u)
    have hpv : (p : Zb) ∈ v.P := (hPL.2.2.2.1 u v p).1 hup
    have s := hsp u v (hsph trivial v.P v.max hpv)
    exact ⟨fun _ => s, BaseChangeRegularAlgebraicTwist.fixes_of s⟩

end BaseChangeTowerExistence
end NonPolarizableAndCovers
end
end
section
noncomputable section
namespace NonPolarizableAndCovers
open RegularReciprocity
theorem tower_true_of_laws (h : WorldLaws W0) : RegularAlgebraicBaseChange True := BaseChangeTowerExistence.cuspFormBaseChange_of_laws h
end NonPolarizableAndCovers
end
end
