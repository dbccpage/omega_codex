import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriTower.QuadraticSteps
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTheorems.TowerPrescribedCompletion
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.LiftingTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.QuadraticFields
import Gln.Reciprocity.RegularWeight.NumberFields.CyclicTowers.ResidueBoundSplitField
section
open scoped NumberField Classical Pointwise Topology
open NumberField Polynomial Filter IsDedekindDomain IntermediateField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions LocalLiftingRing
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace TraceFieldTower
section cyc
variable {p : ℕ} [Fact p.Prime]
theorem two_of_dec {K : Fld} [NumberField K] (ι : Ql p ≃+* ℂ) {w : Pl K} (v : UnitarySimilitudeShimura.Over K w) (hp : (p : Zb) ∈ v.P)
    {g : G} (hg : g ∈ Dec v.P) (hg' : g ∉ Gal K) : ∃ τ τ' : K →+* ℂ, τ ≠ τ' ∧ OvT ι τ w ∧ OvT ι τ' w := by
  obtain ⟨j, hj⟩ := LocalLiftingRing.B.exists_j v.max hp
  have mw : ∀ x : 𝓞 K, x ∈ w.asIdeal ↔ algebraMap (𝓞 K) Zb x ∈ v.P := fun x => by rw [v.ov]; rfl
  have gP : g • v.P = v.P := hg
  have e1 : ∀ y, ι.symm (ι.toRingHom y) = y := ι.symm_apply_apply
  refine ⟨ι.toRingHom.comp (j.comp (algebraMap K Qb)),
    ι.toRingHom.comp (j.comp (g.toRingEquiv.toRingHom.comp (algebraMap K Qb))), fun e => hg' ?_, fun x => ?_, fun x => ?_⟩
  · refine (IntermediateField.mem_fixingSubgroup_iff K g).2 fun y hy => ?_
    have := RingHom.congr_fun e ⟨y, hy⟩
    simp only [RingHom.comp_apply] at this
    exact (j.injective (ι.injective this)).symm
  · rw [mw, hj]
    simp only [RingHom.comp_apply, e1]
    exact Iff.rfl
  · rw [mw, ← Ideal.smul_mem_pointwise_smul_iff (a := g), gP, hj]
    simp only [RingHom.comp_apply, e1]
    exact Iff.rfl

theorem ord_two : orderOf ((p : ℕ) : ZMod (p + 1)) = 2 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have e : ((p : ℕ) : ZMod (p + 1)) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast ZMod.natCast_self (p + 1)
  rw [e]
  apply orderOf_eq_prime
  · simp
  · intro h
    have : ((2 : ℕ) : ZMod (p + 1)) = 0 := by
      have h2 : (-1 : ZMod (p + 1)) + 1 = 0 := neg_add_cancel 1
      rw [h] at h2
      exact_mod_cast (by simpa [one_add_one_eq_two] using h2 : (2 : ZMod (p + 1)) = 0)
    rw [ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
theorem cyc_ne (hL : UnitaryTraceFormula.PlaceSplittingProperties) : ∃ F : Fld, FiniteDimensional ℚ F ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ¬ Dec P ≤ Gal F := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p + 1)
  have : IsCyclotomicExtension {p + 1} ℚ ℚ⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have fF : FiniteDimensional ℚ ℚ⟮ζ⟯ := IsCyclotomicExtension.finiteDimensional {p + 1} ℚ ℚ⟮ζ⟯
  have : NumberField ℚ⟮ζ⟯ := NumberField.mk
  have : NumberField (⊥ : Fld) := NumberField.mk
  refine ⟨ℚ⟮ζ⟯, fF, fun P hP hp hD => ?_⟩
  let w : Pl ℚ⟮ζ⟯ := (PolarisedDeformation.pt ℚ⟮ζ⟯ P hP).v
  obtain ⟨⟨u, hu⟩, hs, -⟩ := hL.2.2.2 ⊥ ℚ⟮ζ⟯ bot_le w (BaseChangePlaces.overUnderPlace P hP)
  have hq := (hs fun g hg => hD hg.1).2
  have hw : ((p : ℕ) : 𝓞 ℚ⟮ζ⟯) ∈ w.asIdeal := by
    show algebraMap (𝓞 ℚ⟮ζ⟯) Zb (p : 𝓞 ℚ⟮ζ⟯) ∈ P
    simpa using hp
  have lo : w.asIdeal.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) := ⟨(Int.ideal_span_isMaximal_of_prime p).eq_of_le
    (Ideal.IsPrime.ne_top inferInstance) ((Ideal.span_singleton_le_iff_mem _).2 (by simpa using hw))⟩
  have h2 := IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (m := p + 1) p ℚ⟮ζ⟯ w.asIdeal (fun d => by
    have := (Nat.dvd_add_right (dvd_refl p)).1 d
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 this))
  rw [ord_two] at h2
  have h1 : Ideal.absNorm w.asIdeal = p ^ 2 := by rw [← Ideal.pow_inertiaDeg p w.asIdeal, h2]
  have hu' : ((p : ℕ) : 𝓞 (⊥ : Fld)) ∈ (AutomorphicTensorProduct.und bot_le w).asIdeal := by
    rw [u.ov, hu]
    show algebraMap (𝓞 (⊥ : Fld)) Zb (p : 𝓞 (⊥ : Fld)) ∈ P
    simpa using hp
  have h4 : Ideal.absNorm (AutomorphicTensorProduct.und bot_le w).asIdeal ∣ p := by
    have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hu')
    rw [Ideal.absNorm_span_singleton] at this
    have e : ((p : ℕ) : 𝓞 (⊥ : Fld)) = algebraMap ℤ (𝓞 (⊥ : Fld)) (p : ℤ) := by simp
    rw [e, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, IntermediateField.finrank_bot, pow_one] at this
    simpa using this
  have h5 : Ideal.absNorm w.asIdeal = Ideal.absNorm (AutomorphicTensorProduct.und bot_le w).asIdeal := by
    unfold SymplecticTransfer.qv at hq
    exact_mod_cast hq
  rw [← h5, h1] at h4
  have := Nat.le_of_dvd (Fact.out : p.Prime).pos h4
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  nlinarith
end cyc
open PolarisedDeformation
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
theorem exFieldX {K : Fld} [NumberField K] {r : Rep (n + 1) (Ol p)} (hr : IsRep (Gal K) r) :
    ∃ X : Fld, FiniteDimensional ℚ X ∧ GalOver (kp K) X ∧ ∀ x ∈ Gal K, x ∈ Gal X → (gen r x).val.trace ≠ 0 := by
  have c0 : ContinuousOn (fun g => (gen r g).val.trace) (Gal K) := continuous_id.matrix_trace.comp_continuousOn hr.2
  have hc := c0.continuousAt ((isOpen_Gal K).mem_nhds (Gal K).one_mem)
  have h1 : (gen r 1).val.trace ≠ 0 := by
    rw [hr.1.gen.one]
    simp only [Units.val_one, Matrix.trace_one, Fintype.card_fin]
    exact_mod_cast Nat.succ_ne_zero n
  have hV : {g | (gen r g).val.trace ≠ 0} ∩ (Gal K : Set G) ∈ 𝓝 (1 : G) :=
    Filter.inter_mem (hc.preimage_mem_nhds (isOpen_ne.mem_nhds h1)) ((isOpen_Gal K).mem_nhds (Gal K).one_mem)
  obtain ⟨N₁, fN₁, hs⟩ := LocalLiftingRing.nhds_Gal hV
  obtain ⟨X, fX, leX, nX⟩ := CharactersWithLocalConditions.exists_normal (N₁ ⊔ K)
  refine ⟨X, fX, ⟨inf_le_left.trans (le_sup_right.trans leX), fun g _ h hh => nX g h hh⟩, fun x hx hX => ?_⟩
  exact (hs (Gal_anti (le_sup_left.trans leX) hX)).1

theorem exists_iwahori_tower_disjoint (hL : UnitaryTraceFormula.PlaceSplittingProperties) {K : Fld} [NumberField K] [IsCMField K] (hK : Fd K) {Pi : Cusp K (Fin (n + 1))}
    (u : Pi.Unitary) {r : Rep (n + 1) (Ol p)} (hr : IsRep (Gal K) r) :
    ∃ X K₁ N : Fld, FieldTower₃ K K₁ ∧ Fd K₁ ∧ LinearlyDisjointFromGalois K K₁ X ∧ (∀ x ∈ Gal K, x ∈ Gal X → (gen r x).val.trace ≠ 0) ∧
      (∀ (K' : Fld) [NumberField K'] (π' : Cusp K' (Fin (n + 1))), FieldTower₃ K K' → π'.Unitary → IsWeakBaseChangeOf Pi π' →
        ∀ P : Ideal Zb, P.IsMaximal → loc K' P ≤ Gal N → HasIwahoriFixedVector π' P) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl K₁ P ∧ loc K₁ P ≤ Gal N ∧ ∃ g ∈ Dec P, g ∉ Gal K₁ := by
  obtain ⟨X, fX, gX, hX⟩ := exFieldX hr
  obtain ⟨N, fN, hN⟩ := AutomorphyLifting.potentiallyIwahoriLevel_holds (n + 1) K Pi (Nat.succ_pos n) hK u
  obtain ⟨F, fF, hF⟩ := TraceFieldTower.cyc_ne (p := p) hL
  obtain ⟨N₀, fN₀, leN, nN⟩ := CharactersWithLocalConditions.exists_normal (N ⊔ F)
  have gN : GalOver ⊥ N₀ := ⟨bot_le, fun g _ h hh => nN g h hh⟩
  obtain ⟨K₁, t, f1, dis, -, hZ⟩ := AutomorphyLifting.PrescribedCompletionTower.exists_tower_enlarge_split PolarisedDeformation.flMain hK fX gX fN₀ gN (S := ∅)
    (Z := {P | P.IsMaximal ∧ ¬ Off {p} P}) (B := {p}) (fun P h => h.elim) (fun P h => h) (fun P h => h.elim)
    (fun P hP g _ => ⟨LocalLiftingRing.smul_max g hP.1, fun o => hP.2 fun q hq qq a => o q hq qq (PolarisedDeformation.mh1.nat_mem_smul.2 a)⟩)
    (fun P _ h => h)
  refine ⟨X, K₁, N, t, f1, dis, hX, hN, fun P hP hp => ?_⟩
  have hoff : ¬ Off {p} P := fun o => o p (Finset.mem_singleton_self p) Fact.out hp
  obtain ⟨s, l⟩ := hZ P ⟨hP, hoff⟩
  refine ⟨s, l.trans (Gal_anti (le_sup_left.trans leN)), ?_⟩
  by_contra hc
  push Not at hc
  exact hF P hP hp fun g hg => Gal_anti (le_sup_right.trans leN) (l ⟨hg, hc g hg⟩)
end TraceFieldTower
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
theorem iwahoriBaseChange_holds : IwahoriBaseChange := by
  intro k _ _ p _ ι n P a r rc wt at'
  obtain ⟨T, K, iK, cK, E₀, Pi, hA, hT, S, G, sph, rq, deg, oth⟩ :=
    QuadraticTowerSteps₂.phaseA UnitaryTraceFormula.pLC UnitaryTraceFormula.qF rc wt at' (n + 2) (2 * (n + 1) + 8)
  have u : Pi.Unitary := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC S.rc
  have hFd : PolarisedDeformation.Fd K := PolarisedDeformation.flMain.2.2.2.2.2.2.1 K ⟨G.unr, E₀, G.iq, G.le, rq, G.two⟩
  obtain ⟨X, K₁, N, t, f1, dis, hX, hIw, hPp⟩ := TraceFieldTower.exists_iwahori_tower_disjoint UnitaryTraceFormula.pLC hFd u S.rep
  have A := SphericalAscent.atWeak_of_stepData UnitaryTraceFormula.pLC hT S
  obtain ⟨i1, c1, hB, π₁, u₁, w₁, A₁⟩ := WeakBaseChangeTower.exists_weakBaseChange_tower UnitaryTraceFormula.pLC t hFd (Nat.succ_pos n) u S.rep A dis hX
  have bc : PolarisedDeformation.IsWeakBaseChangeOf Pi π₁ := ⟨hB, Nat.succ_pos n, w₁⟩
  refine ⟨K₁, i1, c1, hA.trans hB, π₁, ?_, ?_, SphericalAscent.sph_up UnitaryTraceFormula.pLC hFd t hB u u₁ bc sph,
    SphericalAscent.isAttachedAlmostEverywhere_of_atWeak hB S.rep S.ss A₁,
    SphericalAscent.fixes_iwahori_of_over₂ (fun Q hQ hp => hIw K₁ π₁ t u₁ bc Q hQ (hPp Q hQ hp).2.1) UnitaryTraceFormula.pLC⟩
  · obtain ⟨m, x, hm, hx, e⟩ := rq
    refine SphericalAscent.isGoodField_of_parts UnitaryTraceFormula.pLC ι (SphericalAscent.good_of_le_field hB G) (by omega) ⟨m, x, hm, hB hx, e⟩
      (deg.trans (IntermediateField.finrank_le_of_le_right hB)) (SphericalAscent.exists_third_place_of_le UnitaryTraceFormula.pLC hB oth) fun w hw => ?_
    let v : UnitarySimilitudeShimura.Over K₁ w := Classical.choice ((UnitaryTraceFormula.pLC.2.2.1 K₁).2.2.1 w)
    have hp : (p : Zb) ∈ v.P := ((UnitaryTraceFormula.pLC.2.2.1 K₁).2.2.2.1 w v p).1 hw
    obtain ⟨-, -, g, hg, hg'⟩ := hPp v.P v.max hp
    exact TraceFieldTower.two_of_dec ι v hp hg hg'
  · have c := SphericalAscent.coh_up hFd t hB u u₁ bc S.rc S.wt
    have e : (fun τ : K₁ →+* ℂ => a (τ.comp (IntermediateField.inclusion (hA.trans hB)).toRingHom)) =
        fun τ => (fun φ : K →+* ℂ => a (φ.comp (AutomorphicRepresentationsGL.incl hA))) (τ.comp (AutomorphicRepresentationsGL.incl hB)) :=
      funext fun τ => congrArg a (QuadraticTowerSteps₂.comp_incl hA hB τ).symm
    rw [e]
    exact c
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Classical Pointwise Topology
open NumberField Filter IntermediateField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions LocalLiftingRing
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace CyclicTowerAvoidance
open PolarisedDeformation
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem exists_field_trace_ne_zero {K : Fld} [NumberField K] {r : Rep (n + 1) (Ol p)} (hr : IsRep (Gal K) r) :
    ∃ X : Fld, DeRhamReciprocity.IsAvoidField K X ∧ ∀ x ∈ Gal K, x ∈ Gal X → (gen r x).val.trace ≠ 0 := by
  have c0 : ContinuousOn (fun g => (gen r g).val.trace) (Gal K) := continuous_id.matrix_trace.comp_continuousOn hr.2
  have hc := c0.continuousAt ((isOpen_Gal K).mem_nhds (Gal K).one_mem)
  have h1 : (gen r 1).val.trace ≠ 0 := by
    rw [hr.1.gen.one]
    simp only [Units.val_one, Matrix.trace_one, Fintype.card_fin]
    exact_mod_cast Nat.succ_ne_zero n
  have hV : {g | (gen r g).val.trace ≠ 0} ∩ (Gal K : Set G) ∈ 𝓝 (1 : G) :=
    Filter.inter_mem (hc.preimage_mem_nhds (isOpen_ne.mem_nhds h1)) ((isOpen_Gal K).mem_nhds (Gal K).one_mem)
  obtain ⟨N₁, fN₁, hs⟩ := LocalLiftingRing.nhds_Gal hV
  obtain ⟨X, fX, leX, nX⟩ := CharactersWithLocalConditions.exists_normal (N₁ ⊔ K)
  refine ⟨X, ⟨fX, le_sup_right.trans leX, ⟨inf_le_left.trans (le_sup_right.trans leX), fun g _ h hh => nX g h hh⟩⟩,
    fun x hx hX => ?_⟩
  exact (hs (Gal_anti (le_sup_left.trans leX) hX)).1

theorem tower (K : Fld) [NumberField K] [IsCMField K] (hK : Fd K) {Pi : Cusp K (Fin (n + 1))}
    (u : Pi.Unitary) {r : Rep (n + 1) (Ol p)} (hr : IsRep (Gal K) r) (d : ℕ) :
    ∃ X K₁ N : Fld, FieldTower₃ K K₁ ∧ AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 K₁ ∧ LinearlyDisjointFromGalois K K₁ X ∧ (∀ x ∈ Gal K, x ∈ Gal X → (gen r x).val.trace ≠ 0) ∧
      (∀ (K' : Fld) [NumberField K'] (π' : Cusp K' (Fin (n + 1))), FieldTower₃ K K' → π'.Unitary → IsWeakBaseChangeOf Pi π' →
        ∀ P : Ideal Zb, P.IsMaximal → loc K' P ≤ Gal N → HasIwahoriFixedVector π' P) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc K₁ P ≤ Gal N ∧
        ∀ K'' : Fld, K₁ ≤ K'' → FiniteDimensional ℚ K'' → d ≤ GaloisComparison.qq K'' P := by
  obtain ⟨X, av, hX⟩ := exists_field_trace_ne_zero hr
  obtain ⟨N, fN, hN⟩ := AutomorphyLifting.potentiallyIwahoriLevel_holds (n + 1) K Pi (Nat.succ_pos n) hK u
  obtain ⟨K₁, tw, bf, dj, hB, -⟩ := DeRhamReciprocity.W.auxiliaryTowerImplication_holds PolarisedDeformation.flMain p 2 d K N X {p} ∅ (Fact.out) hK fN av
    (Finset.disjoint_empty_right _) (Finset.mem_singleton_self p)
    (fun P _ o => (o fun q hq => absurd hq (Finset.notMem_empty q)).elim)
  refine ⟨X, K₁, N, tw, bf, dj, hX, hN, fun P hP hp => ?_⟩
  have hoff : ¬ Off {p} P := fun o => o p (Finset.mem_singleton_self p) Fact.out hp
  obtain ⟨-, l, q⟩ := hB P hP hoff
  exact ⟨l, q⟩

end CyclicTowerAvoidance
end NonPolarizableAndCovers
end
end
