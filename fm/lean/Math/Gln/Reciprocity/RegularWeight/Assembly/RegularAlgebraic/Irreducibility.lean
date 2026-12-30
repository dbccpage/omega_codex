import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.PatchingRepresentations
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Oddness.AutomorphicHypotheses
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.TotallyRealCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Oddness.Main
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.HodgeTateWeightComparison
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.PolarisedStatement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.LevelFixedVector
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ArchimedeanParameters
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.TwistingAndInduction
section
open scoped NumberField Polynomial
open Polynomial
namespace RegularReciprocity.HalfIntegerPowers
open AdelicSymplecticBasics (Pl)
theorem q_eq {F : DworkFamily.St.Fld} [NumberField F] (w : Pl F) : RamanujanSelberg.q w = SymplecticTransfer.qv w := rfl
theorem cpow_half_int_eq_sqrt_zpow {q : ℝ} (hq : 0 < q) (m : ℤ) : (q : ℂ) ^ ((m : ℂ) / 2) = ((√q : ℝ) : ℂ) ^ m := by
  have e : ((m : ℂ) / 2) = ((((m : ℝ) / 2 : ℝ)) : ℂ) := by push_cast; ring
  rw [e, ← Complex.ofReal_cpow hq.le, Real.sqrt_eq_rpow, ← Complex.ofReal_zpow, ← Real.rpow_intCast,
    ← Real.rpow_mul hq.le]
  congr 2
  ring_nf
theorem hp_eq {k : DworkFamily.St.Fld} [NumberField k] (N : ℕ) (e : ℤ) (w : Pl k) (a : Multiset ℂ) (hq : RamanujanSelberg.q w = SymplecticTransfer.qv w) :
    UnitaryTraceFormula.NormalizedHeckePolynomial N w (a.map fun z => (SymplecticTransfer.qv w : ℂ) ^ (-((e : ℂ) / 2)) * z) = RegularReciprocity.St.heckePoly ((N : ℤ) - 1 - e) w a := by
  simp only [UnitaryTraceFormula.NormalizedHeckePolynomial, RegularReciprocity.St.heckePoly, Multiset.map_map, Function.comp_def]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  have hpos : 0 < SymplecticTransfer.qv w := by
    rw [SymplecticTransfer.qv]
    exact_mod_cast Nat.pos_of_ne_zero (by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot)
  have h0 : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [hq, ← mul_assoc, ← Complex.cpow_add _ _ h0, ← cpow_half_int_eq_sqrt_zpow hpos]
  congr 3
  push_cast
  ring_nf
end RegularReciprocity.HalfIntegerPowers
end
section
open scoped NumberField Polynomial Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.IrreducibilityTransfer
open RegularReciprocity RegularReciprocity.St World

theorem irr_w0 (hirr : St.GaloisRepresentationIrreducible) {p : ℕ} [Fact p.Prime] (k : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C k) (n : ℕ)
    (hH : SignApproximation.AutomorphicPairingHypotheses k π n) (ρ : Rep p n) (h1 : IsRep k ρ) (h2 : IsSemisimpleOver k ρ)
    (h4 : FrobeniusSatakeMatch (W := W0) ι {π} ((n : ℤ) - 1) ρ) : Irr k ρ := by
  have L := w0Laws
  obtain ⟨hC, hrk, ha, hreg, polarization_condition⟩ := hH
  obtain ⟨_, hCM⟩ := id hC
  have hk : Nice k := ⟨inferInstance, Or.inr hCM⟩
  have hkF : IsTotallyRealOrCM k := Or.inr hCM
  have hpos : 0 < n := hrk ▸ (L.bas k hk π).1
  obtain ⟨φ, hc, hs, hi⟩ := L.up k n π hkF hrk
  let f : RamanujanSelberg.Form k := ⟨n, hpos, φ, hc⟩
  have hsat : HasSatakeAlmostEverywhere φ := GaloisAlmostEverywhereTransfer.satake_almostEverywhere_of_spherical (L.bas k hk π).2.1 hs
  have hreg' : UnitaryTraceFormula.RegAlgTw f 0 := by
    intro τ
    obtain ⟨j, rfl⟩ := GaloisAlmostEverywhereTransfer.ext_emb k τ
    refine ⟨W0.inf π j, hi j, ?_, fun z hz => ?_⟩
    · have := hreg j
      rwa [GaloisAlmostEverywhereTransfer.infinityType_singleton_eq] at this
    · obtain ⟨m, hm⟩ := ha j z (by rwa [GaloisAlmostEverywhereTransfer.infinityType_singleton_eq])
      exact ⟨-m, by rw [hm]; push_cast; ring⟩
  have hAtt : AttachedAlmostEverywhere ι f.φ 0 ρ := by
    obtain ⟨B1, hB1⟩ := h4
    obtain ⟨B2, hB2⟩ := (L.bas k hk π).2.1
    refine ⟨B1 ∪ B2, fun P v hP hO hv => ⟨W0.sat π P,
      hs P v hP hv (hB2 P hP (fun q hq => hO q (Finset.mem_union_right _ hq))), fun f' hf => ?_⟩⟩
    rw [hB1 P hP (fun q hq => hO q (Finset.mem_union_left _ hq)) f' hf, GaloisAlmostEverywhereTransfer.satake_singleton₂]
    simp only [heckePoly, GaloisAlmostEverywhereTransfer.place_norm_eq_qN hv, f, sub_zero]
  exact hirr p k ι f 0 hkF hreg' hsat ρ h1 h2 hAtt

end EichlerShimuraIwahori.IrreducibilityTransfer
end
end
section
open scoped NumberField Polynomial Classical
open Polynomial NumberField Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.SatakeCharpolyMatch
open RegularReciprocity World

theorem satake_cfN {k : Fld} [NumberField k] (π : W0.C k) {N : ℕ} (h : W0.rk π = N) (Q : Ideal Zb) (hQ : Q.IsMaximal) :
    W0.sat π Q = AutomorphicTensorProduct.sat ((HeckeEigenvalueInterpolation.cfN π h).loc (TensorDualLaws.pl k Q hQ)) := by
  subst h
  exact TensorDualLaws.sat_eq π Q hQ

theorem charpoly_map_map_symm {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (A : Matrix (Fin N) (Fin N) (Ql p)) :
    (A.charpoly.map ι.toRingHom).map ι.symm.toRingHom = A.charpoly := by
  rw [Polynomial.map_map]
  have hid : ι.symm.toRingHom.comp ι.toRingHom = RingHom.id _ := by ext z; simp
  rw [hid, Polynomial.map_id]

theorem mt_of_eventually_frobH {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {k : Fld} [NumberField k] [IsCMField k] {n : ℕ}
    (r : Rep (n + 1) (Ol p)) (π : W0.C k) (h : W0.rk π = n + 1)
    (frob : ∀ᶠ w in cofinite, ∀ v : UnitarySimilitudeShimura.Over k w,
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat ((HeckeEigenvalueInterpolation.cfN π h).loc w)))) :
    FrobeniusSatakeMatch (W := W0) ι {π} (((n + 1 : ℕ) : ℤ) - 1) (gen r) := by
  obtain ⟨B, hB⟩ := HeckeEigenvalueInterpolation.exB (k := k) (Filter.eventually_cofinite.1 frob)
  refine ⟨B, fun Q hQ hO f hf => ?_⟩
  have hw := hB Q hQ hO
  simp only [Set.mem_setOf_eq, not_not] at hw
  have hfr := (hw ⟨Q, hQ, rfl⟩).2 f hf
  rw [GaloisAlmostEverywhereTransfer.satake_singleton₂, satake_cfN π h Q hQ, ← charpoly_map_map_symm ι, hfr, UnitaryTraceFormula.NormalizedHeckePolynomial]
  congr 2
  refine Multiset.map_congr rfl fun z _ => ?_
  have hpos : (0 : ℝ) < (DworkFamily.St.qN k Q : ℝ) := by
    have := SymplecticTransfer.residueCard_pos₃ (WeilDeligneTheory.ptP k inferInstance Q hQ).v
    rwa [NormFunctor.SemisimpleLiftConjugate.residueCard_eq_natCast] at this
  have hq : (SymplecticTransfer.qv (TensorDualLaws.pl k Q hQ) : ℂ) = ((DworkFamily.St.qN k Q : ℝ) : ℂ) := by
    have := NormFunctor.SemisimpleLiftConjugate.residueCard_eq_natCast (L := k) Q hQ
    exact_mod_cast this
  have he : (((n + 1 : ℕ) : ℂ) - 1) / 2 = (((((n + 1 : ℕ) : ℤ) - 1 : ℤ) : ℂ) / 2) := by push_cast; ring
  rw [hq, he, HalfIntegerPowers.cpow_half_int_eq_sqrt_zpow hpos]

end EichlerShimuraIwahori.SatakeCharpolyMatch
end
end
section
open scoped NumberField Polynomial Classical
open NumberField Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori
namespace GenericFibreRepresentation

theorem isRep_gen {p N : ℕ} [Fact p.Prime] {k : Fld} {r : Rep N (Ol p)} (h : IsRep (Gal k) r) :
    DworkFamily.St.IsRep k (gen r) :=
  ⟨fun a ha b hb => by simp only [gen, h.1 a ha b hb, map_mul], h.2⟩

end GenericFibreRepresentation

theorem approximantIrreducible_of (h : RegularReciprocity.St.GaloisRepresentationIrreducible) : IwahoriCharpolyStatements.ApproximantIrreducible := by
  intro k _ _ p _ ι n P r hA
  obtain ⟨-, -, -, -, rc, rep, ss, frob⟩ := hA
  have u : P.Unitary := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC rc
  obtain ⟨⟨a, wt⟩, conjSelfDual₂⟩ := rc
  have cj := UnitarySimilitudeShimura.HeckePolynomialTransfer.weight_conjugate_eq_neg_rev conjSelfDual₂ wt
  obtain ⟨l, hl⟩ := NonPolarizableAndCovers.EigenvalueInterpolation.exists_weight_of_antitone_of_conjugate UnitaryTraceFormula.Top.in1 a (fun τ => (wt τ).1) cj
  have coh : UnitaryTraceFormula.Coh l.a P := ⟨u, conjSelfDual₂, hl ▸ wt⟩
  obtain ⟨π, hrk, hcf, hH⟩ := RegularReciprocity.HeckeEigenvalueInterpolation.toW k n l P coh
  subst hcf
  have hmt := SatakeCharpolyMatch.mt_of_eventually_frobH ι r π hrk frob
  exact IrreducibilityTransfer.irr_w0 h k ι π (n + 1) hH (gen r) (GenericFibreRepresentation.isRep_gen rep) ss hmt

end EichlerShimuraIwahori
end
end
