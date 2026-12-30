import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.WeightZeroStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.Signs
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp coE CP Hecke)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.CongruenceRelationTwist
open _root_.Crystallinity _root_.Crystallinity.CrystallineWeightTwist
open PadicHodge (localPullbackRep)
variable {p : ℕ} [Fact p.Prime]

theorem aeval_smul_prod {N : ℕ} (A : Matrix (Fin N) (Fin N) (Ql p)) (c : Ql p) (s : Multiset (Ql p)) :
    aeval (c • A) ((s.map fun β => X - C (c * β)).prod) = c ^ Multiset.card s • aeval A ((s.map fun β => X - C β).prod) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    have e : aeval (c • A) (X - C (c * b)) = c • aeval A (X - C b) := by
      rw [map_sub, map_sub, aeval_X, aeval_X, aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, smul_sub, mul_smul]
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, ih, e, Multiset.map_cons, Multiset.prod_cons, map_mul,
      Multiset.card_cons, pow_succ, smul_mul_smul_comm, mul_comm (c ^ Multiset.card s) c]

variable {k : Fld} [NumberField k] [IsCMField k]

theorem hp_map (ι : Ql p ≃+* ℂ) (N : ℕ) (w : Pl k) (s : Multiset ℂ) : (NormalizedHeckePolynomial N w s).map ι.symm.toRingHom =
    ((s.map fun α => ι.symm ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α)).map fun β => X - C β).prod := by
  unfold UnitaryTraceFormula.NormalizedHeckePolynomial
  rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun α _ => ?_
  simp

theorem hp_map_tw (ι : Ql p ≃+* ℂ) (N : ℕ) (w : Pl k) (s : Multiset ℂ) (z : ℂ) : (NormalizedHeckePolynomial N w (s.map (· * z))).map ι.symm.toRingHom =
    ((s.map fun α => ι.symm ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α)).map fun β => X - C (ι.symm z * β)).prod := by
  unfold UnitaryTraceFormula.NormalizedHeckePolynomial
  rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun α _ => ?_
  simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  congr 2
  rw [← map_mul, mul_comm z, ← mul_assoc]
  rfl

theorem aeval_hp_eq_zero_of_twist (ι : Ql p ≃+* ℂ) {N : ℕ} (A : Matrix (Fin N) (Fin N) (Ql p)) (w : Pl k) (s : Multiset ℂ) (z : ℂ)
    (hz : z ≠ 0) (h : aeval (ι.symm z • A) ((NormalizedHeckePolynomial N w (s.map (· * z))).map ι.symm.toRingHom) = 0) :
    aeval A ((NormalizedHeckePolynomial N w s).map ι.symm.toRingHom) = 0 := by
  rw [hp_map_tw, aeval_smul_prod] at h
  rw [hp_map]
  have c0 : ι.symm z ≠ 0 := by simpa using hz
  exact (smul_eq_zero.1 h).resolve_left (pow_ne_zero _ c0)
end EichlerShimuraIwahori.CongruenceRelationTwist
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp coE CP Hecke)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.CongruenceRelationAnyWeight
open _root_.Crystallinity _root_.Crystallinity.CrystallineWeightTwist EichlerShimuraIwahori.CongruenceRelationTwist
open PadicHodge (localPullbackRep)

theorem eichlerShimuraBaseFieldOfInputs_holds : EichlerShimuraBaseFieldOfInputs := by
  intro I hGW hEX hLc hEI k _ _ p _ ι E₀ M n P a S r ev n0 bl coh hb sph fS at' w v hw hsph hsp hfree
  obtain ⟨hRD, hR1, hCW, hLS⟩ := hLc
  have hN : 0 < n + 1 := Nat.succ_pos n
  have gl : BaseChangeAndInduction.Glob := AttachedGaloisRepresentation.i_gl I
  have unr : UnitaryLift.Unr k := bl.2.1.1.1
  have nM : n ≤ M := by
    obtain ⟨τ⟩ : Nonempty (k →+* ℂ) := inferInstance
    have h1 := hb τ
    have h2 := (coh.2.2 τ).1 (Fin.zero_le (Fin.last n))
    omega
  let t : AutomorphicRepresentationsGL.CP k → ℤ := fun i => -a (coE i) (Fin.last n)
  obtain ⟨P₁, P₂, -, cP₁, -, s1, -, sT⟩ := hEX k unr {w, cP w} (bt t) (bt_conjugate_eq_neg t)
  have e1 := eq_cusp_char P₁
  have wχ : (ch P₁).cusp.Wt (bt t) := e1 ▸ cP₁.2.2
  obtain ⟨θ, hθ⟩ := LocalCoefficients.rChar (ch P₁) _ (LocalCoefficients.alg_of_wt wχ) ι
  have hpv : (p : Zb) ∈ v.P := by
    have : (p : 𝓞 k) ∈ w.asIdeal := hw
    rw [v.ov, Ideal.mem_comap] at this
    simpa using this
  have coh' := coh_tw (AttachedGaloisRepresentation.strongMultiplicityOneSplit_holds I) hN coh cP₁
  have ac := UnitarySimilitudeShimura.HeckePolynomialTransfer.weight_conjugate_eq_neg_rev coh'.2.1 coh'.2.2
  obtain ⟨l, hl⟩ := AttachedGaloisRepresentation.exists_algebraicWeight_of_antitone I (k := k) (n := n) (fun i j => a (coE i) j + bt t (coE i) 0) (fun i => (coh'.2.2 _).1)
  have la : l.a = fun τ j => a τ j + bt t τ 0 := AttachedGaloisRepresentation.a_eq l.cj ac fun i => congrFun hl i
  have coh2 : Coh l.a (P.tw (ch P₁)) := by rw [la]; exact coh'
  have uP := coh.1
  have sph' : SphIn (P.tw (ch P₁)) := fun u hu => (tw_sph hN uP P₁ (sph u hu) (s1 u hu)).1
  have rc : P.IsRegularAlgebraicConjSelfDual := ⟨⟨a, coh.2.2⟩, coh.2.1⟩
  obtain ⟨r', hr', ss', -, fr'⟩ := hGW k p ι (n + 1) P hN rc
  let S₁ : Set (Pl k) := ovP k p ∪ {u | ¬ (P.loc u).Sph} ∪ {u | ¬ (P₁.loc u).Sph}
  have fS₁ : S₁.Finite := (AttachedGaloisRepresentation.finite_placesOver₄.union (BaseChangeAndInduction.SupportCharacterSeparation.sph_ae gl P hN)).union (BaseChangeAndInduction.SupportCharacterSeparation.sph_ae gl P₁ Nat.one_pos)
  have rθ := CrystallineTwistLimits.rep_tw hr' (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => hθ.ch)
  have at₂ : AtS ι E₀ S₁ (fun u => AutomorphicTensorProduct.sat ((P.tw (ch P₁)).loc u)) (TensorProductLifting.tw r' θ) := by
    refine ⟨rθ, AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.semisimple_of_scalar_multiple (fun g _ => ⟨((θ g : Ol p) : Ql p), fun h => (θ g).ne_zero (Subtype.ext h), gen_tw r' θ g⟩) ss',
      fun u v' hu hs => ?_⟩
    have h1 : (P.loc u).Sph := not_not.1 fun h => hu (.inl (.inr h))
    have h2 : (P₁.loc u).Sph := not_not.1 fun h => hu (.inr h)
    have h3 : u ∉ ovP k p := fun h => hu (.inl (.inl h))
    have h3' : (p : Zb) ∉ v'.P := fun c => h3 (by
      show (p : 𝓞 k) ∈ u.asIdeal
      rw [v'.ov, Ideal.mem_comap]
      simpa using c)
    have ur : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((ch P₁).loc u) := (AttachedGaloisRepresentation.sph_iff _ u).1 (e1 ▸ h2)
    show UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P (TensorProductLifting.tw r' θ) (UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) u (AutomorphicTensorProduct.sat ((P.tw (ch P₁)).loc u)))
    rw [(tw_sph hN uP P₁ h1 h2).2]
    exact frob_tw (fr' u v' h3 h1) (CMHeckeCharacter.frob_w ι θ hθ.rc v'.max h3' v'.ov ur)
  have wl : ∀ i j, wt l i j = a (coE i) j + t i := fun i j => by
    have := congrFun (congrFun hl i) j
    rwa [bt_coE_zero] at this
  have s1w : (P₁.loc w).Sph := (sT w (by simp)).1
  have es := hEI k p ι E₀ M n (P.tw (ch P₁)) l S₁ (TensorProductLifting.tw r' θ) ev n0 nM bl coh2 sph' fS₁ at₂ w v hw
    (tw_sph hN uP P₁ hsph s1w).1 hsp hfree (fun i _ => by
      have := hb (coE i)
      have ti : t i = -a (coE i) (Fin.last n) := rfl
      rw [wl, wl]
      constructor <;> omega)
  rw [(tw_sph hN uP P₁ hsph s1w).2] at es
  have fo : (ovP k p ∪ {u | ¬ (P.loc u).Sph}).Finite := AttachedGaloisRepresentation.finite_placesOver₄.union (BaseChangeAndInduction.SupportCharacterSeparation.sph_ae gl P hN)
  have hfr : ∀ᶠ u in cofinite, ∀ v' : UnitarySimilitudeShimura.Over k u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P r' (UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) u (AutomorphicTensorProduct.sat (P.loc u))) := by
    refine Filter.eventually_cofinite.2 (fo.subset fun u hu => ?_)
    by_contra hc
    exact hu fun v' => fr' u v' (fun h => hc (.inl h)) (not_not.1 fun h => hc (.inr h))
  have box := hCW k p ι n P a r' n0 rc coh.2.2 hr' ss' hfr w v hw hsph
  have cr : PadicHodge.cris (n + 1) p k v.P r' := box.1
  have fR := fS.union fo
  have eI : UnitarySimilitudeShimura.IsoOfChebotarevBrauerNesbitt := UnitarySimilitudeShimura.E.eIso
  have hRR : ∃ R : Finset (Pl k), ∀ u ∉ R, UnitarySimilitudeShimura.SplitE E₀ u → ∀ v' : UnitarySimilitudeShimura.Over k u, (p : Zb) ∉ v'.P →
      ∃ H, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P r H ∧ UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P r' H := ⟨fR.toFinset, fun u hu hs v' hl =>
    ⟨_, at'.2.2 u v' (fun h => hu (fR.mem_toFinset.2 (.inl h))) hs,
      fr' u v' (fun h => hu (fR.mem_toFinset.2 (.inr (.inl h)))) (not_not.1 fun h => hu (fR.mem_toFinset.2 (.inr (.inr h))))⟩⟩
  obtain ⟨X, hX⟩ := eI k E₀ (n + 1) p ι r r' bl.1 at'.1 hr' at'.2.1 ss' hRR
  have urw : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((ch P₁).loc w) := (AttachedGaloisRepresentation.sph_iff _ w).1 (e1 ▸ s1w)
  have f1 := (hR1 k p ι (ch P₁) _ θ w v hθ hpv urw).2
  have z0 : ((((ch P₁).loc w) (SymplecticTransfer.unif w) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  intro j hj f hf
  have L := (hLS p).1
  have op : IsOpen (PadicHodge.localGaloisComap j k v.P : Set (PadicHodge.Γ p)) := LarsenPink.isOpen_localGaloisSubgroup hj k
  have rd := ((hRD p k w v hpv).2 j hj f hf).1
  obtain ⟨A, hA⟩ := L.ex _ _ _ f rd (cr.2 j hj)
  have ftw := L.tw _ _ (localPullbackRep j r') (localPullbackRep j (TensorProductLifting.tw r' θ)) (localPullbackRep j (r1 θ)) f A _ (fun g _ => by
    simp only [localPullbackRep]
    rw [gen_tw, LocalCoefficients.Gal.gen_r1]) hA (f1 j hj f hf)
  have e2 := (L.iff _ _ _ f _ _ op rd ftw).1 (es j hj f hf)
  have e3 := (L.iff _ _ _ f _ _ op rd hA).2 (aeval_hp_eq_zero_of_twist ι A w _ _ z0 e2)
  refine L.res _ _ _ (localPullbackRep j r') (localPullbackRep j r) X⁻¹ f _ le_rfl (fun g hg => ?_) e3
  have hg' : PadicHodge.res j g ∈ Gal k := (LarsenPink.mem_localGaloisSubgroup_iff hj).1 hg
  simp only [localPullbackRep]
  rw [hX _ hg', inv_inv]
  group
end EichlerShimuraIwahori.CongruenceRelationAnyWeight
end
end
