import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorAndSymmetricSquare.TensorIrreducible
import Gln.Functoriality.SmallRank.AutomorphicForms.IsobaricTwists.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.TransposeSemisimple
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.WeightGapEstimate
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FrobeniusElements
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.ConjugatePlace
section
open scoped NumberField Matrix Classical Topology Pointwise
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.MemberPolarisation
open RegularReciprocity.World

theorem sgn_one (k : Fld) [NumberField k] : RegularReciprocity.IsConstantSignCharacter k fun _ => 1 :=
  ⟨fun a _ b _ => (mul_one 1).symm, ⟨k, inferInstance, le_rfl, fun _ _ => rfl⟩, fun _ _ _ _ => rfl⟩

theorem satake_singleton {k : Fld} [NumberField k] (σ : RegularReciprocity.W0.C k) (P : Ideal Zb) :
    satI (W := RegularReciprocity.W0) {σ} P = RegularReciprocity.W0.sat σ P := by
  rw [satI, Multiset.singleton_bind]

theorem infinityType_singleton₂ {k : Fld} [NumberField k] (σ : RegularReciprocity.W0.C k) (j : Qb →+* ℂ) :
    isobaricInfinityType (W := RegularReciprocity.W0) {σ} j = RegularReciprocity.W0.inf σ j := by
  rw [isobaricInfinityType, Multiset.singleton_bind]

theorem place_smul_complexConj {k : Fld} [NumberField k] [IsCMField k] {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) (hc2 : c⁻¹ = c) (P : Ideal Zb)
    (hP : P.IsMaximal) (hm : (c • P).IsMaximal) :
    RegularReciprocity.TensorDualLaws.pl k (c • P) hm = cP (RegularReciprocity.TensorDualLaws.pl k P hP) := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  rw [RegularReciprocity.TensorDualLaws.place_asIdeal_eq_under]
  have := UnitarySimilitudeShimura.SemisimpleMatrixFamilies.under_c hc (P := P) (w := RegularReciprocity.TensorDualLaws.pl k P hP) (RegularReciprocity.TensorDualLaws.place_asIdeal_eq_under P hP)
  rw [hc2] at this
  exact this

theorem polarised_of_unitary_conjSelfDual (I : AutomorphicTensorProduct.In) (B : RegularReciprocity.Basic) {k : Fld} [NumberField k] [IsCMField k] (u : AutomorphicTensorProduct.CF k) (hu : u.f.Unitary)
    (hd : UnitaryTraceFormula.TwistInfinitesimalCharacter.ConjugateDual₂ u = u) : IsPolarisedIf (W := RegularReciprocity.W0) True {RegularReciprocity.TensorDualLaws.ofF u hu} := by
  intro _
  refine ⟨fun _ => 1, sgn_one k, fun c hc => ?_⟩
  have hc2 : c⁻¹ = c := inv_eq_of_mul_eq_one_right (B.cm.2.1 c hc).1
  refine RegularReciprocity.TensorDualLaws.almostEvery_of_eventually_cofinite (Q := fun v => (u.f.loc v).Sph) (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae u.f) fun P hP hs f _ => ?_
  have hm : (c • P).IsMaximal := WeilDeligneTheory.max_smul _ hP
  rw [satake_singleton, satake_singleton, RegularReciprocity.TensorDualLaws.sat_eq _ _ hm, RegularReciprocity.TensorDualLaws.sat_eq _ _ hP, RegularReciprocity.TensorDualLaws.toF_ofF,
    place_smul_complexConj hc hc2 P hP hm]
  have e := UnitaryTraceFormula.TwistInfinitesimalCharacter.satake_conjugateDual I u hu (cP (RegularReciprocity.TensorDualLaws.pl k P hP)) (by rw [UnitaryLift.conjPlace_conjPlace₆]; exact hs)
  rw [hd, UnitaryLift.conjPlace_conjPlace₆] at e
  rw [e]
  simp

end NonPolarizableAndCovers.MemberPolarisation
end
end
section
open scoped NumberField Matrix Classical Topology Pointwise
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.MemberDataAssembly
open RegularReciprocity.World NonPolarizableAndCovers.MemberPolarisation NonPolarizableAndCovers.TraceCharpolyIso

structure UnitaryMemberData {k : Fld} [NumberField k] [IsCMField k] (n : ℕ) (a : (k →+* ℂ) → Fin (n + 1) → ℤ)
    (lam : Pl k → Multiset ℂ) (J : Type) [Fintype J] (u : J → AutomorphicTensorProduct.CF k) (t : J → ℤ) : Prop where
  unit : ∀ i, (u i).f.Unitary
  dc : ∀ i, UnitaryTraceFormula.TwistInfinitesimalCharacter.ConjugateDual₂ (u i) = u i
  rk : ∑ i, (u i).rk = n + 1
  inf : ∀ τ, ∑ i, ((u i).f.inf τ).map (· + (t i : ℂ) / 2) =
    Finset.univ.val.map fun x => (n : ℂ) / 2 - (exW (a τ) x : ℂ)
  reg : ∀ i τ, ((u i).f.inf τ).Nodup
  alg : ∀ i τ, ∀ z ∈ (u i).f.inf τ, ∃ m : ℤ, z = (((n : ℤ) - t i : ℤ) : ℂ) / 2 - m
  sat : ∀ᶠ w in cofinite, cP w ≠ w →
    lam w = ∑ i, (AutomorphicTensorProduct.sat ((u i).f.loc w)).map (· * (SymplecticTransfer.qv w : ℂ) ^ (-(t i : ℂ) / 2))

theorem alg_of {k : Fld} [NumberField k] (u : AutomorphicTensorProduct.CF k) (hu : u.f.Unitary) (w : ℤ)
    (h : ∀ τ, ∀ z ∈ u.f.inf τ, ∃ m : ℤ, z = (w : ℂ) / 2 - m) : Alg (W := RegularReciprocity.W0) {RegularReciprocity.TensorDualLaws.ofF u hu} w := by
  intro j z hz
  rw [infinityType_singleton₂, RegularReciprocity.TensorDualLaws.inf_eq, RegularReciprocity.TensorDualLaws.toF_ofF] at hz
  exact h _ z hz

theorem reg_of {k : Fld} [NumberField k] (u : AutomorphicTensorProduct.CF k) (hu : u.f.Unitary) (h : ∀ τ, (u.f.inf τ).Nodup) :
    Reg (W := RegularReciprocity.W0) {RegularReciprocity.TensorDualLaws.ofF u hu} := fun j => by
  rw [infinityType_singleton₂, RegularReciprocity.TensorDualLaws.inf_eq, RegularReciprocity.TensorDualLaws.toF_ofF]
  exact h _

theorem gal_ex (hRSL : WorldLaws RegularReciprocity.W0) (I : AutomorphicTensorProduct.In) {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime]
    (ι : Ql p ≃+* ℂ) {n : ℕ} {a : (k →+* ℂ) → Fin (n + 1) → ℤ} {lam : Pl k → Multiset ℂ} {J : Type} [Fintype J]
    {u : J → AutomorphicTensorProduct.CF k} {t : J → ℤ} (hd : UnitaryMemberData n a lam J u t) (i : J) :
    ∃ ρ : DworkFamily.St.Rep p (u i).rk, DworkFamily.St.IsRep k ρ ∧ RegularReciprocity.St.IsSemisimpleOver k ρ ∧ RegularReciprocity.St.IsUnramifiedAlmostEverywhere k ρ ∧
      FrobeniusSatakeMatch (W := RegularReciprocity.W0) ι {RegularReciprocity.TensorDualLaws.ofF (u i) (hd.unit i)} ((n : ℤ) - t i) ρ :=
  hRSL.2.2.2.1.gal k ⟨inferInstance, Or.inr inferInstance⟩ p ι _ _ _ rfl
    (alg_of _ _ _ (hd.alg i)) (reg_of _ _ (hd.reg i)) (polarised_of_unitary_conjSelfDual I hRSL.1 _ _ (hd.dc i))

theorem place_of_maximal_eq {k : Fld} [NumberField k] (P : Ideal Zb) (hP : P.IsMaximal) :
    RegularReciprocity.TensorDualLaws.pl k P hP = @CharactersWithLocalConditions.placeUnderMaximalIdeal₃ k _ P hP := IsDedekindDomain.HeightOneSpectrum.ext rfl

theorem q_pos {k : Fld} [NumberField k] (w : Pl k) : 0 < SymplecticTransfer.qv w := SymplecticTransfer.residueCard_pos₃ w

theorem coef {k : Fld} [NumberField k] (w : Pl k) (n t : ℤ) :
    ((Real.sqrt (SymplecticTransfer.qv w) : ℝ) : ℂ) ^ (n - t) = (SymplecticTransfer.qv w : ℂ) ^ ((n : ℂ) / 2) * (SymplecticTransfer.qv w : ℂ) ^ (-(t : ℂ) / 2) := by
  rw [UnitaryTraceFormula.AttachedGaloisRepresentation.sq_zpow (q_pos w), ← Complex.cpow_add _ _ (by exact_mod_cast (q_pos w).ne')]
  congr 1
  push_cast
  ring

theorem multiset_sum_finset_sum {J : Type} [Fintype J] (M : J → Multiset ℂ) : (∑ i, M i).sum = ∑ i, (M i).sum :=
  map_sum Multiset.sumAddMonoidHom M Finset.univ

theorem tr_eq {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {n : ℕ}
    {a : (k →+* ℂ) → Fin (n + 1) → ℤ} {lam : Pl k → Multiset ℂ} {J : Type} [Fintype J] {u : J → AutomorphicTensorProduct.CF k} {t : J → ℤ}
    (hd : UnitaryMemberData n a lam J u t) {r : AutomorphyLiftingStatement.Rep (n + 1) (Ol p)} (hat : AtL ι lam r) {E₀ : Fld} (hb : UnitarySimilitudeShimura.Base k E₀)
    (ρ : ∀ i, DworkFamily.St.Rep p (u i).rk) (hρ : ∀ i, DworkFamily.St.IsRep k (ρ i))
    (hm : ∀ i, FrobeniusSatakeMatch (W := RegularReciprocity.W0) ι {RegularReciprocity.TensorDualLaws.ofF (u i) (hd.unit i)} ((n : ℤ) - t i) (ρ i)) :
    ∀ g ∈ CharactersWithLocalConditions.Gal k, (gen r g).val.trace = ∑ i, RegularReciprocity.trc (ρ i) g := by
  choose Bm hBm using hm
  have good : ∀ᶠ w in cofinite, cP w ≠ w →
      lam w = (∑ i, (AutomorphicTensorProduct.sat ((u i).f.loc w)).map (· * (SymplecticTransfer.qv w : ℂ) ^ (-(t i : ℂ) / 2))) ∧
        ∀ v : UnitarySimilitudeShimura.Over k w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) w (lam w)) :=
    (hd.sat.and hat.2.2).mono fun w h hs => ⟨h.1 hs, h.2 hs⟩
  obtain ⟨B0, hB0⟩ := UnitaryTraceFormula.AttachedGaloisRepresentation.ex_B (eventually_cofinite.1 good)
  have hc : ContinuousOn (fun g => ∑ i, RegularReciprocity.trc (ρ i) g) (CharactersWithLocalConditions.Gal k : Set G) :=
    continuousOn_finsetSum _ fun i _ => continuous_id.matrix_trace.comp_continuousOn (hρ i).2
  refine UnitaryTraceFormula.AttachedGaloisRepresentation.tr_dense (UnitaryTraceFormula.AttachedGaloisRepresentation.cont_tr hat.1) hc (B0 ∪ Finset.univ.biUnion Bm) fun P hP o hD φ hφ => ?_
  have := hP
  have o0 : AutomorphyLiftingStatement.Off B0 P := fun q hq => o q (Finset.mem_union_left _ hq)
  have oi : ∀ i, DworkFamily.St.Off (Bm i) P := fun i q hq =>
    o q (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hq⟩))
  obtain ⟨g1, g2⟩ := not_not.1 (hB0 P o0) (UnitaryTraceFormula.AttachedGaloisRepresentation.split_ne (UnitaryShimuraModels.GenericFibreUniqueness.split_of_dec hb P hD))
  let v : UnitarySimilitudeShimura.Over k (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ k P) := ⟨P, hP, rfl⟩
  have ha := UnitaryTraceFormula.AttachedGaloisRepresentation.tr_hp (Nat.succ_pos n) (g2 v) hφ
  apply ι.injective
  rw [ha, map_sum]
  have hcp : ∀ i, ι (RegularReciprocity.trc (ρ i) φ⁻¹) = ((RegularReciprocity.W0.sat (RegularReciprocity.TensorDualLaws.ofF (u i) (hd.unit i)) P).map fun z =>
      ((Real.sqrt (DworkFamily.St.qN k P) : ℝ) : ℂ) ^ ((n : ℤ) - t i) * z).sum := fun i => by
    have h1 := hBm i P hP (oi i) φ hφ
    rw [satake_singleton] at h1
    have h2 : ((RegularReciprocity.W0.sat (RegularReciprocity.TensorDualLaws.ofF (u i) (hd.unit i)) P).map fun z =>
        Polynomial.X - Polynomial.C (((Real.sqrt (DworkFamily.St.qN k P) : ℝ) : ℂ) ^ ((n : ℤ) - t i) * z)).prod =
        (((RegularReciprocity.W0.sat (RegularReciprocity.TensorDualLaws.ofF (u i) (hd.unit i)) P).map fun z =>
          ((Real.sqrt (DworkFamily.St.qN k P) : ℝ) : ℂ) ^ ((n : ℤ) - t i) * z).map fun z => Polynomial.X - Polynomial.C z).prod := by
      rw [Multiset.map_map]; rfl
    rw [h2] at h1
    exact trace_eq_sum_of_charpoly ι (u i).2 h1
  simp only [hcp]
  rw [g1, multiset_sum_finset_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RegularReciprocity.TensorDualLaws.sat_eq _ _ hP, RegularReciprocity.TensorDualLaws.toF_ofF, place_of_maximal_eq, ← RegularReciprocity.RegularAlgebraicWeight.residueCard_eq_qN P hP, ← place_of_maximal_eq P hP,
    Multiset.sum_map_mul_left, Multiset.sum_map_mul_right, place_of_maximal_eq, coef]
  have e : ∀ h, (WeilDeligneTheory.ptP k h P hP).v = CharactersWithLocalConditions.placeUnderMaximalIdeal₃ k P := fun h => place_of_maximal_eq P hP
  simp only [e]
  push_cast
  rw [add_sub_cancel_right]
  ac_rfl

theorem assemble (I1 : AutomorphicTensorProduct.In) (hRSL : WorldLaws RegularReciprocity.W0) {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime]
    (ι : Ql p ≃+* ℂ) {n : ℕ} (l : AlgebraicWeight₂ (A0 k n)) {lam : Pl k → Multiset ℂ} {r : AutomorphyLiftingStatement.Rep (n + 1) (Ol p)}
    (hat : AtL ι lam r) {E₀ : Fld} (hb : UnitarySimilitudeShimura.Base k E₀) {J : Type} [Fintype J] {u : J → AutomorphicTensorProduct.CF k} {t : J → ℤ}
    (hd : UnitaryMemberData n l.a lam J u t) :
    ∃ (J : Type) (_ : Fintype J) (d : J → ℕ) (σ : J → RegularReciprocity.W0.C k) (wt : J → ℤ) (ρ : ∀ i, DworkFamily.St.Rep p (d i)),
      RegularReciprocity.IsSum (CharactersWithLocalConditions.Gal k) (gen r) ρ ∧
      (∀ i, RegularReciprocity.W0.rk (σ i) = d i ∧ Alg (W := RegularReciprocity.W0) {σ i} (wt i) ∧ Reg (W := RegularReciprocity.W0) {σ i} ∧
        IsPolarisedIf (W := RegularReciprocity.W0) True {σ i} ∧ RegularReciprocity.St.IsSemisimpleOver k (ρ i) ∧ FrobeniusSatakeMatch (W := RegularReciprocity.W0) ι {σ i} (wt i) (ρ i)) ∧
      ∀ (μ : J → RegularReciprocity.HTw p), (∀ i, WtI (W := RegularReciprocity.W0) ι {σ i} (wt i) (μ i)) →
        ∀ j, ∑ i, μ i j = Finset.univ.val.map (exW (l.a (emb ι k j))) := by
  choose ρ hρ using gal_ex hRSL I1 ι hd
  have hR := isRep_bsum hd.rk ρ fun i => (hρ i).1
  have hS := isSum_bsum hd.rk ρ (CharactersWithLocalConditions.Gal k)
  have B := hRSL.1
  obtain ⟨-, -, htr, hss, -⟩ := (B.bn p (n + 1) k (repDirectSum₂ hd.rk ρ) inferInstance hR).2.2.2.2 J _ ρ hS
  have hgen := RegularReciprocity.RegularAlgebraicWeight.rep_gen hat.1
  have hiso := (B.bn p (n + 1) k (gen r) inferInstance hgen).1 (repDirectSum₂ hd.rk ρ) hR hat.2.1 (hss fun i => (hρ i).2.1)
    fun g hg => by
      rw [(htr g hg).1]
      exact tr_eq ι hd hat hb ρ (fun i => (hρ i).1) (fun i => (hρ i).2.2.2) g hg
  refine ⟨J, inferInstance, fun i => (u i).rk, fun i => RegularReciprocity.TensorDualLaws.ofF (u i) (hd.unit i), fun i => (n : ℤ) - t i, ρ,
    sum_of_iso hiso hS, fun i => ⟨rfl, alg_of _ _ _ (hd.alg i), reg_of _ _ (hd.reg i), polarised_of_unitary_conjSelfDual I1 B _ _ (hd.dc i),
      (hρ i).2.1, (hρ i).2.2.2⟩, ?_⟩
  intro μ hμ j
  have e := hd.inf (emb ι k j)
  have hi : ∀ i, ((u i).f.inf (emb ι k j)).map (· + (t i : ℂ) / 2) = (μ i j).map fun m : ℤ => (n : ℂ) / 2 - m :=
    fun i => by
      have h1 := hμ i j
      rw [infinityType_singleton₂, RegularReciprocity.TensorDualLaws.inf_eq, RegularReciprocity.TensorDualLaws.toF_ofF] at h1
      have h2 : (u i).f.inf (emb ι k j) = (μ i j).map fun m : ℤ => ((((n : ℤ) - t i : ℤ)) : ℂ) / 2 - m := h1
      rw [h2, Multiset.map_map]
      refine Multiset.map_congr rfl fun m _ => ?_
      simp only [Function.comp]
      push_cast
      ring
  simp only [hi] at e
  have g_inj : Function.Injective fun m : ℤ => (n : ℂ) / 2 - m := fun a b h => by
    have := sub_right_injective h
    exact_mod_cast this
  apply Multiset.map_injective g_inj
  have hs := map_sum (Multiset.mapAddMonoidHom fun m : ℤ => (n : ℂ) / 2 - m) (fun i => μ i j) Finset.univ
  simp only [Multiset.mapAddMonoidHom_apply] at hs
  rw [hs, e, Multiset.map_map]
  rfl

end NonPolarizableAndCovers.MemberDataAssembly
end
end
section
open scoped NumberField Matrix Classical Topology Pointwise
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.BaseChangeMemberData
open NonPolarizableAndCovers.MemberDataAssembly

theorem neg_weight_add_rho_multiset_eq {n : ℕ} (a : Fin (n + 1) → ℤ) : Finset.univ.val.map (fun i => -((a i : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) i)) =
    Finset.univ.val.map fun x => (n : ℂ) / 2 - (exW a x : ℂ) := by
  refine Multiset.map_congr rfl fun i _ => ?_
  simp only [AutomorphicRepresentationsGL.rhoB, exW]
  push_cast [Nat.cast_sub (Nat.le_of_lt_succ i.2)]
  ring

theorem weight_add_rho_multiset_eq_conj {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} (l : AlgebraicWeight₂ (A0 k n)) (τ : k →+* ℂ) :
    Finset.univ.val.map (fun j => (l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) =
      Finset.univ.val.map fun x => (n : ℂ) / 2 - (exW (l.a (ComplexEmbedding.conjugate τ)) x : ℂ) := by
  rw [← neg_weight_add_rho_multiset_eq, ← UnitaryTraceFormula.TwistInfinitesimalCharacter.map_neg_rev_add_rho_eq]
  refine Multiset.map_congr rfl fun j _ => ?_
  rw [l.cj]

theorem inf_all {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} (l : AlgebraicWeight₂ (A0 k n)) {B : AutomorphicTensorProduct.Isob k}
    (hI : HasInfinitesimalCharacterOfWeight B (wt l)) (τ : k →+* ℂ) :
    B.bind (fun π => π.f.inf τ) = Finset.univ.val.map fun x => (n : ℂ) / 2 - (exW (l.a τ) x : ℂ) := by
  obtain ⟨i, rfl | rfl⟩ := UnitaryTraceFormula.TwistInfinitesimalCharacter.emb_cases' τ
  · rw [(hI i).1, ← neg_weight_add_rho_multiset_eq]
    rfl
  · rw [(hI i).2, ← weight_add_rho_multiset_eq_conj]
    rfl

theorem unitaryMemberData_of_baseChange (I : SpectralInputs) {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} {l : AlgebraicWeight₂ (A0 k n)} (D : DefiniteUnitaryForms₂ l)
    {S : Finset (Pl k)} {Y : Submodule ℂ D.M.Y} {lam : Pl k → Multiset ℂ} (irr : IsIrreducibleSubrepresentation D.M Y)
    (off : D.Off Y (S : Set (Pl k)) lam) {Pi : Cusp k (Fin (n + 1))} (h : D.IsUnitaryBaseChange₃ Y Pi) :
    UnitaryMemberData n l.a lam Unit (fun _ => AutomorphicTensorProduct.cf Pi (Nat.succ_pos n)) (fun _ => 0) where
  unit _ := h.1.1
  dc _ := by
    show AutomorphicTensorProduct.cf ((Pi.cj _).dual) _ = AutomorphicTensorProduct.cf Pi _
    rw [h.1.2.1, AutomorphicRepresentationsGL.Cusp.dual_dual]
  rk := by simp
  inf τ := by
    simp only [Finset.univ_unique, Finset.sum_singleton, Int.cast_zero, zero_div, add_zero, Multiset.map_id']
    rw [← neg_weight_add_rho_multiset_eq, ← (h.1.2.2 τ).2]
  reg _ τ := by
    show (Pi.inf τ).Nodup
    rw [(h.1.2.2 τ).2]
    exact UnitaryTraceFormula.TwistInfinitesimalCharacter.nodup_neg_add_rho_of_antitone (h.1.2.2 τ).1
  alg _ τ z hz := by
    change z ∈ Pi.inf τ at hz
    rw [(h.1.2.2 τ).2, neg_weight_add_rho_multiset_eq] at hz
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.1 hz
    exact ⟨exW _ x, by push_cast; ring⟩
  sat := (S.finite_toSet.eventually_cofinite_notMem).mono fun w hw hs => by
    obtain ⟨ρ, hl, hsph, he⟩ := off w hw hs
    have z := UnitaryTraceFormula.AttachedGaloisRepresentation.sat_eq I hl.1 (UnitaryTraceFormula.AttachedGaloisRepresentation.uniq I D irr hs hl (h.2.2 w hs)) hsph
    simp only [Finset.univ_unique, Finset.sum_singleton, Int.cast_zero, neg_zero, zero_div, Complex.cpow_zero,
      mul_one, Multiset.map_id']
    exact (z.2.trans he).symm

end NonPolarizableAndCovers.BaseChangeMemberData
end
end
section
open scoped NumberField Matrix Classical Topology Pointwise
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.NonCuspidalMemberData
open NonPolarizableAndCovers.MemberDataAssembly NonPolarizableAndCovers.BaseChangeMemberData

theorem sum_get {α M : Type} [AddCommMonoid M] (L : List α) (f : α → M) :
    ∑ i : Fin L.length, f (L.get i) = (L.map f).sum := by
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem L f

theorem bind_toList {α β : Type} (B : Multiset α) (f : α → Multiset β) : B.bind f = (B.toList.map f).sum := by
  conv_lhs => rw [← Multiset.coe_toList B]
  rw [Multiset.bind, Multiset.join, Multiset.map_coe, Multiset.sum_coe]

theorem get_mem {α : Type} (B : Multiset α) (i : Fin B.toList.length) : B.toList.get i ∈ B :=
  Multiset.mem_toList.1 (List.get_mem _ i)

theorem lam_eq (I : SpectralInputs) (hL : ConjugatePlaceComponent) {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} {l : AlgebraicWeight₂ (A0 k n)} (D : DefiniteUnitaryForms₂ l)
    {S : Finset (Pl k)} {Y : Submodule ℂ D.M.Y} {lam : Pl k → Multiset ℂ} (irr : IsIrreducibleSubrepresentation D.M Y)
    (off : D.Off Y (S : Set (Pl k)) lam) (W : UnitaryTraceComparison.Half k) {lam' : Pl k → Multiset ℂ} (hsat : D.Sat W Y lam')
    {B : AutomorphicTensorProduct.Isob k} (hi : IsIsobaricOfWeightAndSatakeSystem W (wt l) lam' B) : ∀ᶠ w in cofinite, cP w ≠ w → lam w = AutomorphicTensorProduct.satI B w := by
  have cc : ∀ w : Pl k, cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl
  have e1 := hsat.and hi.2.2
  have fin := eventually_cofinite.1 e1
  have fT := (S.finite_toSet.union (fin.union (fin.image (conjPlace k))))
  refine fT.eventually_cofinite_notMem.mono fun w hw hs => ?_
  have w1 : w ∉ (S : Set (Pl k)) := fun q => hw (.inl q)
  have w2 : w ∉ {u | ¬ ((u ∈ W.W → ∃ ρ, IsSplitLocalComponent D.q D.M Y u ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = lam' u) ∧
      (u ∈ W.W → AutomorphicTensorProduct.satI B u = lam' u ∧ AutomorphicTensorProduct.satI B (cP u) = (lam' u).map (·⁻¹)))} := fun q => hw (.inr (.inl q))
  have w3 : cP w ∉ {u | ¬ ((u ∈ W.W → ∃ ρ, IsSplitLocalComponent D.q D.M Y u ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = lam' u) ∧
      (u ∈ W.W → AutomorphicTensorProduct.satI B u = lam' u ∧ AutomorphicTensorProduct.satI B (cP u) = (lam' u).map (·⁻¹)))} := fun q =>
    hw (.inr (.inr ⟨_, q, cc w⟩))
  obtain ⟨ρ₁, a₁, b₁, c₁⟩ := off w w1 hs
  rcases (W.spec w).1 hs with h | h
  · obtain ⟨q1, q2⟩ := not_not.1 w2
    obtain ⟨ρ, a, b, e⟩ := q1 h
    rw [(q2 h).1, ← e, ← c₁]
    exact (UnitaryTraceFormula.AttachedGaloisRepresentation.sat_eq I a₁.1 (UnitaryTraceFormula.AttachedGaloisRepresentation.uniq I D irr hs a₁ a) b₁).2.symm
  · obtain ⟨q1, q2⟩ := not_not.1 w3
    obtain ⟨ρ, a, b, e⟩ := q1 h
    have hu : cP (cP w) ≠ cP w := by rw [cc]; exact hs.symm
    obtain ⟨ρ', a', -, f, e'⟩ := UnitaryTraceFormula.AttachedGaloisRepresentation.loc_conj hL D (cc w) hu a
    have t := (q2 h).2
    rw [cc] at t
    rw [t, ← e, ← e' b, ← c₁]
    exact (UnitaryTraceFormula.AttachedGaloisRepresentation.sat_eq I a₁.1 (UnitaryTraceFormula.AttachedGaloisRepresentation.uniq I D irr hs a₁ a') b₁).2.symm

theorem herm (I : SpectralInputs) {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} {l : AlgebraicWeight₂ (A0 k n)} (D : DefiniteUnitaryForms₂ l)
    {Y : Submodule ℂ D.M.Y} (irr : IsIrreducibleSubrepresentation D.M Y) (sph : IsSphericalAtInertPlaces D.q D.M Y) (W : UnitaryTraceComparison.Half k) {lam' : Pl k → Multiset ℂ}
    (hsat : D.Sat W Y lam') : ∀ᶠ w in cofinite, w ∈ W.W → (lam' w).map (starRingEnd ℂ) = (lam' w).map (·⁻¹) := by
  obtain ⟨ι', c, Ys, σ, g⟩ := UnitaryTraceFormula.AttachedGaloisRepresentation.gx I D W
  obtain ⟨i, hiY⟩ := g.all Y irr sph
  exact hsat.mono fun w h hw => by
    obtain ⟨ρ, a, b, e⟩ := h hw
    have hs : cP w ≠ w := (W.spec w).2 (.inl hw)
    have a' := hiY w hw
    have z := UnitaryTraceFormula.AttachedGaloisRepresentation.sat_eq I a.1 (UnitaryTraceFormula.AttachedGaloisRepresentation.uniq I D irr hs a a') b
    rw [← e, ← z.2]
    exact UnitaryTraceFormula.AttachedGaloisRepresentation.sat_unit (UnitaryTraceFormula.AttachedGaloisRepresentation.heckePreservesSpherical_holds I) (UnitaryTraceFormula.AttachedGaloisRepresentation.localOrbitalIntegralBasics_holds I) (UnitaryTraceFormula.AttachedGaloisRepresentation.i_lr I) (Nat.succ_pos n) a'.1 z.1
      ((g.irr i).2.2 w hw).2.2

theorem exists_unitaryMemberData_of_isobaric (I : SpectralInputs) (hL : ConjugatePlaceComponent) {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} {l : AlgebraicWeight₂ (A0 k n)} (D : DefiniteUnitaryForms₂ l)
    {S : Finset (Pl k)} {Y : Submodule ℂ D.M.Y} {lam : Pl k → Multiset ℂ} (irr : IsIrreducibleSubrepresentation D.M Y) (sph : IsSphericalAtInertPlaces D.q D.M Y)
    (off : D.Off Y (S : Set (Pl k)) lam) (W : UnitaryTraceComparison.Half k) {lam' : Pl k → Multiset ℂ} (hsat : D.Sat W Y lam')
    {B : AutomorphicTensorProduct.Isob k} (hi : IsIsobaricOfWeightAndSatakeSystem W (wt l) lam' B) :
    ∃ t : Fin B.toList.length → ℤ, UnitaryMemberData n l.a lam (Fin B.toList.length) (fun i => BaseChangeAndInduction.UnitarityOfLifts.U (B.toList.get i)) t := by
  obtain ⟨φ₀⟩ : Nonempty (k →+* ℂ) := inferInstance
  let i₀ : AutomorphicRepresentationsGL.CP k := ⟨InfinitePlace.mk φ₀, IsTotallyComplex.isComplex _⟩
  have hm := fun π (hπ : π ∈ B) => UnitaryTraceFormula.TwistInfinitesimalCharacter.member CyclicBaseChange.Top.inn CyclicBaseChange.Top.pInf CyclicBaseChange.Top.exponentDictionary_holds (UnitaryTraceFormula.AttachedGaloisRepresentation.strongMultiplicityOneSplit_holds I) W
    (fun i => l.anti _) hi (herm I D irr sph W hsat) hπ i₀
  have ht : ∀ i : Fin B.toList.length, ∃ t : ℤ, (t : ℝ) = 2 * BaseChangeAndInduction.UnitarityOfLifts.yy (B.toList.get i) := fun i =>
    UnitaryTraceFormula.TwistInfinitesimalCharacter.two_y hi.2.1 (get_mem B i) i₀ ((hm _ (get_mem B i)).2 i₀)
  choose t ht using ht
  have htc : ∀ i, (t i : ℂ) / 2 = (BaseChangeAndInduction.UnitarityOfLifts.yy (B.toList.get i) : ℂ) := fun i => by
    have h2 : ((t i : ℤ) : ℂ) = 2 * (BaseChangeAndInduction.UnitarityOfLifts.yy (B.toList.get i) : ℂ) := by
      exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (ht i)
    rw [h2]; ring
  refine ⟨t, ⟨fun i => BaseChangeAndInduction.UnitarityOfLifts.unitaryNormalisation_unitary _, fun i => (hm _ (get_mem B i)).1, ?_, ?_, ?_, ?_, ?_⟩⟩
  · show ∑ i, (B.toList.get i).rk = n + 1
    rw [sum_get, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
    exact hi.1
  · intro τ
    have e : ∀ i, ((BaseChangeAndInduction.UnitarityOfLifts.U (B.toList.get i)).f.inf τ).map (· + (t i : ℂ) / 2) = (B.toList.get i).f.inf τ :=
      fun i => by rw [htc, UnitaryTraceFormula.TwistInfinitesimalCharacter.inf_U (B.toList.get i)]
    simp only [e]
    rw [sum_get B.toList (fun π : AutomorphicTensorProduct.CF k => π.f.inf τ), ← bind_toList, inf_all l hi.2.1]
  · intro i τ
    have h1 : ((B.toList.get i).f.inf τ).Nodup := Multiset.nodup_of_le (Multiset.le_bind (f := fun π : AutomorphicTensorProduct.CF k => π.f.inf τ) B (get_mem B i))
      (by rw [inf_all l hi.2.1, ← neg_weight_add_rho_multiset_eq]; exact UnitaryTraceFormula.TwistInfinitesimalCharacter.nodup_neg_add_rho_of_antitone (l.anti τ))
    rw [UnitaryTraceFormula.TwistInfinitesimalCharacter.inf_U] at h1
    exact Multiset.Nodup.of_map _ h1
  · intro i τ z hz
    have h1 : z + (BaseChangeAndInduction.UnitarityOfLifts.yy (B.toList.get i) : ℂ) ∈ (B.toList.get i).f.inf τ := by
      rw [UnitaryTraceFormula.TwistInfinitesimalCharacter.inf_U]; exact Multiset.mem_map_of_mem _ hz
    have h2 : z + (BaseChangeAndInduction.UnitarityOfLifts.yy (B.toList.get i) : ℂ) ∈ B.bind (fun π => π.f.inf τ) := Multiset.mem_bind.2 ⟨_, get_mem B i, h1⟩
    rw [inf_all l hi.2.1] at h2
    obtain ⟨x, _, hx⟩ := Multiset.mem_map.1 h2
    refine ⟨exW (l.a τ) x, ?_⟩
    rw [← htc] at hx
    push_cast
    linear_combination -hx
  · refine ((lam_eq I hL D irr off W hsat hi).and (UnitaryTraceFormula.TwistInfinitesimalCharacter.eventually_unitaryPart_spherical CyclicBaseChange.Top.inn B)).mono fun w h hs => ?_
    rw [h.1 hs, AutomorphicTensorProduct.satI, bind_toList, ← sum_get]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(BaseChangeAndInduction.UnitarityOfLifts.satake_eq_map_unitaryNormalisation CyclicBaseChange.Top.inn.glob CyclicBaseChange.Top.inn.exp _ w (h.2 _ (get_mem B i))).2]
    refine Multiset.map_congr rfl fun x _ => ?_
    rw [neg_div, htc]

end NonPolarizableAndCovers.NonCuspidalMemberData
end
end
section
namespace NonPolarizableAndCovers

theorem weightAscentImplication_holds : NonPolarizableAndCovers.WeightAscentImplication := by
  intro hI hUp hMem hRSL k _ _ p _ ι n l D S T Y lam α r hGF hPl hPt
  have hL : UnitaryTraceFormula.ConjugatePlaceComponent := UnitaryTraceFormula.conjugatePlaceReduction_holds hI.1 (UnitaryTraceFormula.AttachedGaloisRepresentation.i_lr hI) (UnitaryTraceFormula.AttachedGaloisRepresentation.i_gl hI)
  obtain ⟨E₀, hBl⟩ := hGF.bl
  obtain ⟨W⟩ := UnitaryTraceComparison.Loc.half_ex (E := k)
  rcases (hUp k n hGF.bs l D Y hPt.pt.irr hPt.pt.sph).1 W with ⟨Pi, hPi⟩ | ⟨lam', hsat, B, -, hi⟩
  · exact MemberDataAssembly.assemble CyclicBaseChange.Top.inn hRSL ι l hPt.att hBl.1 (BaseChangeMemberData.unitaryMemberData_of_baseChange hI D hPt.pt.irr hPt.pt.off hPi)
  · obtain ⟨t, hd⟩ := NonCuspidalMemberData.exists_unitaryMemberData_of_isobaric hI hL D hPt.pt.irr hPt.pt.sph hPt.pt.off W hsat hi
    exact MemberDataAssembly.assemble CyclicBaseChange.Top.inn hRSL ι l hPt.att hBl.1 hd

theorem endGaloisOfEndWeights_holds : NonPolarizableAndCovers.EndGaloisOfEndWeights := SeparatedMemberWeights.endGaloisOfEndWeights_holds₂

end NonPolarizableAndCovers
end
