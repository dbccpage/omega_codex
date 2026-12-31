import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.IsobaricMembers
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.SphericalPlaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.NegativeDegreeTraces
section
open scoped NumberField Matrix Classical Pointwise
open NumberField Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace RegularReciprocity
namespace SatakeBaseChange
open World TensorDualLaws

theorem sum_multiset_map (t : Finset ℕ) (g : ℂ → ℂ) (S : ℕ → Multiset ℂ) :
    ∑ i ∈ t, (S i).map g = (∑ i ∈ t, S i).map g :=
  (map_sum (Multiset.mapAddMonoidHom g) S t).symm

theorem satakeBaseChangeRelation_of_twAbs (B : Basic) (T : RegularAlgebraicPatching.TwAbsF) : SatakeBaseChangeRelation₂ := by
  intro m π K _ x hm hu A' t c hk hK hkK hbc hsum
  obtain ⟨B1, h1⟩ := hbc
  obtain ⟨B2, h2⟩ := PolarisedDeformation.ka.sph_AE π.π
  obtain ⟨B3, h3⟩ := ae_fin (t := t) (p := fun i P => PolarisedDeformation.Sph ((c i).π.1.2 : AutomorphicRepresentationsGL.Cusp K (Fin (W0.rk (c i)))) P)
    fun i _ => PolarisedDeformation.ka.sph_AE _
  refine ⟨B1 ∪ B2 ∪ B3, fun P hP o => ?_⟩
  have o1 : Off B1 P := fun q hq => o q (by simp [hq])
  have o2 : Off B2 P := fun q hq => o q (by simp [hq])
  have o3 : Off B3 P := fun q hq => o q (by simp [hq])
  obtain ⟨_, s2⟩ := h2 P hP o2
  have s3 := h3 P hP o3
  have hq : GaloisComparison.qq K P = GaloisComparison.qq π.k P ^ (resDeg K P / resDeg π.k P) :=
    ExactBaseChange.qN_eq_pow_resDeg_div₂ B inferInstance inferInstance hkK hP
  have hF : AutomorphicRepresentationsGL.relativeResidueDegree₂ π.k K P = resDeg K P / resDeg π.k P := by
    have := hP
    exact AutomorphicRepresentationsGL.GaloisRepresentationBasics.relativeResidueDegree_eq_of_pow hq
  set r := resDeg K P / resDeg π.k P with hr
  have e1 : satI A' P = (satI {ofUnitaryCuspForm (π.π.twAbs (x : ℂ)) hm hu} P).map (· ^ r) := h1 P hP o1
  have eU : satI {ofUnitaryCuspForm (π.π.twAbs (x : ℂ)) hm hu} P =
      (AutomorphicTensorProduct.sat (π.π.loc (PolarisedDeformation.pt π.k P hP).v)).map (fun a => (SymplecticTransfer.qv (PolarisedDeformation.pt π.k P hP).v : ℂ) ^ (-(x : ℂ)) * a) := by
    rw [satI, Multiset.singleton_bind, sat_eq _ P hP]
    exact (T π.k m π.π (pl π.k P hP) (x : ℂ) hm s2).2
  have eA : satI A' P = ∑ i ∈ t, AutomorphicTensorProduct.sat (((c i).π.1.2 : AutomorphicRepresentationsGL.Cusp K (Fin (W0.rk (c i)))).loc (PolarisedDeformation.pt K P hP).v) := by
    rw [satI, Multiset.bind, Multiset.join, ← hsum (fun c => W0.sat c P)]
    exact Finset.sum_congr rfl fun i _ => sat_eq (c i) P hP
  have qpos : 0 < GaloisComparison.qq π.k P := by
    have := hP
    have := WeilDeligneTheory.one_lt_residueCard₁₃ π.k P
    omega
  have qk0 : (GaloisComparison.qq π.k P : ℂ) ≠ 0 := by exact_mod_cast qpos.ne'
  have qK0 : (GaloisComparison.qq K P : ℂ) ≠ 0 := AutomorphyLifting.E.HalfExponentBaseChange.qc_ne K hP
  have qkv : (SymplecticTransfer.qv (PolarisedDeformation.pt π.k P hP).v : ℂ) = (GaloisComparison.qq π.k P : ℂ) := (SphericalLocalCompatibility.cast_q_eq_qv (PolarisedDeformation.pt π.k P hP)).symm
  have qKv : (SymplecticTransfer.qv (PolarisedDeformation.pt K P hP).v : ℂ) = (GaloisComparison.qq K P : ℂ) := (SphericalLocalCompatibility.cast_q_eq_qv (PolarisedDeformation.pt K P hP)).symm
  have cp : ∀ z : ℂ, (GaloisComparison.qq K P : ℂ) ^ z = ((GaloisComparison.qq π.k P : ℂ) ^ z) ^ r := fun z => by
    have := ExactBaseChange.natCast_pow_cpow₂ qpos r z
    rw [hq]
    simpa using this
  have eRi : ∀ i ∈ t, AutomorphyLifting.E.HalfExponentBaseChange.tF (((c i).π.1.2 : AutomorphicRepresentationsGL.Cusp K (Fin (W0.rk (c i)))).twAbs
      ((((W0.rk (c i) : ℝ) - m) / 2 - x : ℝ) : ℂ)) (AutomorphyLifting.E.hf (W0.rk (c i))) P =
      (AutomorphicTensorProduct.sat (((c i).π.1.2 : AutomorphicRepresentationsGL.Cusp K (Fin (W0.rk (c i)))).loc (PolarisedDeformation.pt K P hP).v)).map
        ((GaloisComparison.qq K P : ℂ) ^ (((m : ℂ) - 1) / 2 + x) * ·) := fun i hi => by
    obtain ⟨_, s⟩ := s3 i hi
    have hd : 0 < W0.rk (c i) := (c i).π.2.1
    have eT := (T K (W0.rk (c i)) ((c i).π.1.2 : AutomorphicRepresentationsGL.Cusp K (Fin (W0.rk (c i)))) (PolarisedDeformation.pt K P hP).v
      ((((W0.rk (c i) : ℝ) - m) / 2 - x : ℝ) : ℂ) hd s).2
    rw [AutomorphyLifting.E.HalfExponentBaseChange.tF, dif_pos hP]
    erw [eT]
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun β _ => ?_
    simp only [Function.comp_apply, AutomorphyLifting.E.HalfExponentBaseChange.sq]
    erw [qKv]
    rw [← mul_assoc, ← Complex.cpow_add _ _ qK0]
    congr 2
    simp only [AutomorphyLifting.E.hf]
    push_cast [Nat.cast_sub (by omega : 1 ≤ W0.rk (c i))]
    ring
  beta_reduce
  rw [Finset.sum_congr rfl eRi, sum_multiset_map, ← eA, e1, eU, AutomorphyLifting.E.HalfExponentBaseChange.tF, dif_pos hP, hF, Multiset.map_map,
    Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun α _ => ?_
  simp only [Function.comp_apply, AutomorphyLifting.E.HalfExponentBaseChange.sq]
  have key : (GaloisComparison.qq π.k P : ℂ) ^ (((AutomorphyLifting.E.hf m : ℤ) : ℂ) / 2) =
      (GaloisComparison.qq π.k P : ℂ) ^ (((m : ℂ) - 1) / 2 + x) * (GaloisComparison.qq π.k P : ℂ) ^ (-(x : ℂ)) := by
    rw [← Complex.cpow_add _ _ qk0]
    congr 1
    simp only [AutomorphyLifting.E.hf]
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
    ring
  erw [qkv]
  rw [cp, key]
  ring

end SatakeBaseChange
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Classical
open NumberField Polynomial Filter
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace SatakeBaseChange
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open BaseChangeMemberGaloisRep

theorem galOne' (GM : W0.GaloisRepOfForms False) (hB : W0.CuspFormBasicLaws) (LA : DworkFamily.T.StableLatticeExists₅) (hE : ExUnit) (hI : InfTw) (hH : UnitaryTwistExponentHalfIntegral)
    (hT : RegularAlgebraicPatching.TwAbsF) (K : Fld) [NumberField K] (hK : St.IsTotallyRealOrCM K) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (N : ℕ)
    (Q : AutomorphicRepresentationsGL.Cusp K (Fin N)) (hN : 0 < N) (hQ : Q.IsRegularAlgebraic) :
    ∃ σ : Rep N (Ol l), IsRep (Gal K) σ ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen σ) ∧
      ∀ᶠ u in cofinite, ∀ v' : UnitarySimilitudeShimura.Over K u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v'.P σ (UnitaryTraceFormula.NormalizedHeckePolynomial N u (AutomorphicTensorProduct.sat (Q.loc u))) := by
  obtain ⟨x, U, hU, rfl⟩ := hE K N Q hN
  obtain ⟨m, hm⟩ := hH K N U x hK hN hU hQ
  have hw : (x : ℂ) = (m : ℂ) / 2 := by
    have := congrArg (fun t : ℝ => (t : ℂ)) hm
    push_cast at this
    linear_combination this / 2
  obtain ⟨a, ha⟩ := hQ
  have alg : World.Alg (W := W0) {ofUnitaryCuspForm U hN hU} ((N : ℤ) - 1 - m) := by
    intro j z hz
    rw [inf_one] at hz
    have h2 : z + (x : ℂ) ∈ (U.twAbs x).inf (j.comp (algebraMap K Qb)) := by
      rw [hI]; exact Multiset.mem_map_of_mem _ hz
    rw [(ha _).2] at h2
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h2
    refine ⟨a (j.comp (algebraMap K Qb)) i + N - 1 - (i : ℕ), ?_⟩
    rw [AutomorphicRepresentationsGL.rhoB] at hi
    push_cast
    linear_combination -hi - hw
  have reg : World.Reg (W := W0) {ofUnitaryCuspForm U hN hU} := by
    intro j
    rw [inf_one]
    have h3 := (ha (j.comp (algebraMap K Qb))).2
    rw [hI] at h3
    exact Multiset.Nodup.of_map (· + (x : ℂ)) (h3 ▸ nodup_wt a _ (ha _).1)
  obtain ⟨ρ, hρ, hss, ⟨B1, hB1⟩, ⟨B2, hB2⟩⟩ :=
    GM K ⟨inferInstance, hK⟩ l ι (ofUnitaryCuspForm U hN hU) ((N : ℤ) - 1 - m) N rfl alg reg (fun h => h.elim)
  obtain ⟨-, ⟨B3, hB3⟩, -⟩ := hB K ⟨inferInstance, hK⟩ (ofUnitaryCuspForm U hN hU)
  obtain ⟨X, r, hr⟩ := LA l N K inferInstance ρ hρ
  have key : ∀ (u : Pl K) (v' : UnitarySimilitudeShimura.Over K u), Off (B1 ∪ B2 ∪ B3) v'.P →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v'.P r (UnitaryTraceFormula.NormalizedHeckePolynomial N u (AutomorphicTensorProduct.sat ((U.twAbs x).loc u))) := by
    rintro u ⟨P', hP', ov⟩ o'
    have hv := RegularAlgebraicPatching.eq_placeUnderMaximalIdeal hP' ov
    subst hv
    have o1 : Off B1 P' := fun p hp => o' p (by simp [hp])
    have o2 : Off B2 P' := fun p hp => o' p (by simp [hp])
    have o3 : Off B3 P' := fun p hp => o' p (by simp [hp])
    have sph := sph_one U hN hU P' hP' (hB3 P' hP' o3)
    refine ⟨unram_conj hr P' (hB1 P' hP' o1), fun φ hφ => ?_⟩
    rw [charpoly_conj hr ((Gal K).inv_mem hφ.1), hB2 P' hP' o2 φ hφ, Polynomial.map_map]
    have hid : ι.toRingHom.comp ι.symm.toRingHom = RingHom.id _ := by ext z; simp
    rw [hid, Polynomial.map_id, sat_one U hN hU P' hP', (hT K N U _ (x : ℂ) hN sph).2, hw,
      RegularAlgebraicPatching.hp_eq N m _ _ (RegularAlgebraicPatching.q_eq _)]
    have hq : (RamanujanSelberg.q (RegularAlgebraicPatching.placeUnderMaximalIdeal K P' hP') : ℝ) = (DworkFamily.St.qN K P' : ℝ) := by
      rw [RegularAlgebraicPatching.q_eq, SymplecticTransfer.qv]; exact_mod_cast TensorDualLaws.absNorm_place_eq_qN P' hP'
    rw [St.heckePoly, hq]
  exact ⟨r, isRep_conj hr hρ, semisimple_gen_of_conj hr hss, LocalLanglandsCorrespondence.pg.ev_of_off (B := B1 ∪ B2 ∪ B3) fun P hP o v' =>
    key _ v' (off_over hP o v')⟩

theorem hp_HP' {K : Fld} [NumberField K] {n : ℕ} (hn : 0 < n) (τ : AutomorphicRepresentationsGL.Cusp K (Fin n)) (Q : Ideal Zb) (hQ : Q.IsMaximal) :
    UnitaryTraceFormula.NormalizedHeckePolynomial n (PolarisedDeformation.pt K Q hQ).v (AutomorphicTensorProduct.sat (τ.loc (PolarisedDeformation.pt K Q hQ).v)) = AutomorphyLifting.E.hp τ (AutomorphyLifting.E.hf n) Q hQ := by
  unfold UnitaryTraceFormula.NormalizedHeckePolynomial AutomorphyLifting.E.hp
  refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
  have hq : ((GaloisComparison.qq K Q : ℕ) : ℂ) = (SymplecticTransfer.qv (PolarisedDeformation.pt K Q hQ).v : ℂ) := SphericalLocalCompatibility.cast_q_eq_qv (PolarisedDeformation.pt K Q hQ)
  have hfN : ((AutomorphyLifting.E.hf n : ℤ) : ℂ) = (n : ℂ) - 1 := by
    simp only [AutomorphyLifting.E.hf]
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
    ring
  rw [hq, hfN]

theorem galK_of_galoisRepExistsAlmostEverywhere (GM : St.GaloisRepExistsAlmostEverywhere → W0.GaloisRepOfForms False) (cc : St.GaloisRepExistsConjUnramified → St.GaloisRepExistsAlmostEverywhere) (hB : W0.CuspFormBasicLaws) (LA : DworkFamily.T.StableLatticeExists₅) (hE : ExUnit) (hI : InfTw) (hH : UnitaryTwistExponentHalfIntegral)
    (hT : RegularAlgebraicPatching.TwAbsF) : GalK := by
  intro l3 l n _ ι K _ hK τ hn hra
  obtain ⟨σ, rσ, sσ, hev⟩ := galOne' (GM (cc l3)) hB LA hE hI hH hT K hK l ι n τ hn hra
  obtain ⟨B, hB'⟩ := LocalLanglandsCorrespondence.pg.off_of_ev hev
  obtain ⟨B2, h2⟩ := PolarisedDeformation.ka.sph_AE τ
  refine ⟨σ, ⟨rσ, B ∪ B2, fun Q hQ o => ?_⟩, sσ⟩
  have o1 : Off B Q := fun q hq => o q (Finset.mem_union_left _ hq)
  have o2 : Off B2 Q := fun q hq => o q (Finset.mem_union_right _ hq)
  have F := hB' Q hQ o1 ⟨Q, hQ, ((PolarisedDeformation.pt K Q hQ).ov).symm⟩
  exact ⟨h2 Q hQ o2, F.1, fun φ hφ => (F.2 φ hφ).trans (hp_HP' hn τ Q hQ)⟩

end SatakeBaseChange
end RegularReciprocity
end
end
section
open scoped NumberField Classical Polynomial Pointwise
open NumberField Polynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
noncomputable section
namespace RegularReciprocity.RestrictedParameterSupport

theorem frobAE : FrobAE := by
  intro l _ ι K _ _ m r t d τ hd hB
  obtain ⟨B, hB⟩ := hB
  have key : ∀ (u : Pl K) (v' : UnitarySimilitudeShimura.Over K u), Off B v'.P →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v'.P r (∏ i : t, UnitaryTraceFormula.NormalizedHeckePolynomial (d i) u (AutomorphicTensorProduct.sat ((τ i).loc u))) := by
    rintro u ⟨P', hP', ov⟩ o'
    have hv := RegularAlgebraicPatching.eq_placeUnderMaximalIdeal hP' ov
    subst hv
    have e : (∏ i : t, UnitaryTraceFormula.NormalizedHeckePolynomial (d i) (RegularAlgebraicPatching.placeUnderMaximalIdeal K P' hP') (AutomorphicTensorProduct.sat ((τ i).loc (RegularAlgebraicPatching.placeUnderMaximalIdeal K P' hP')))) =
        ∏ i ∈ t, AutomorphyLifting.E.hp (τ i) (AutomorphyLifting.E.hf (d i)) P' hP' := by
      rw [← Finset.prod_coe_sort t (fun i => AutomorphyLifting.E.hp (τ i) (AutomorphyLifting.E.hf (d i)) P' hP')]
      exact Finset.prod_congr rfl fun (i : t) _ => SatakeBaseChange.hp_HP' (hd i i.2) (τ i) P' hP'
    rw [e]
    exact hB P' hP' o' hP'
  exact LocalLanglandsCorrespondence.pg.ev_of_off (B := B) fun P hP o v' => key _ v' (BaseChangeMemberGaloisRep.off_over hP o v')

end RegularReciprocity.RestrictedParameterSupport
end
end
