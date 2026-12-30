import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.Steps
import Gln.Results.Clauses.LFunctions.RankinSelberg.Main
import Gln.Results.Clauses.LFunctions.Poles.NormCharacters
import Gln.Reciprocity.LocalLanglands.WeilGroups.SatakeParameters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Dict
open WeilDeligneTheory LocalLanglandsTheory
open SymmetricPowerDeduction.Loc (tenP Unr sat)

theorem satake_tensor_of_unramified {l : SymmetricPowerDeduction.Loc} (L : l.Laws) (hq : (l.q : ℂ) ≠ 0) {φ ψ : l.Par} (u : Unr φ) (u' : Unr ψ) : sat (tenP φ ψ) = GeneralLinearForms.SatakeSystemBackground.ten (sat φ) (sat ψ) := by
  rw [sat, sat, sat, tenP, GeneralLinearForms.SatakeSystemBackground.ten, Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr fun a ha => ?_
  rw [Multiset.map_bind, Multiset.map_map, ← Multiset.bind_singleton ψ]
  refine Multiset.bind_congr fun b hb => ?_
  obtain ⟨c, e, -, ev⟩ := L.unramifiedTensor₂ _ _ (u a ha) (u' b hb)
  simp only [e, Multiset.map_singleton, ev, Function.comp_apply, ofReal_add, neg_add, cpow_add _ _ hq]
  exact congrArg _ (by ring)

theorem ev_one {l : SymmetricPowerDeduction.Loc} (L : l.Laws) (u : l.unr l.one) : l.ev l.one = 1 := by
  obtain ⟨c, e, -, ev⟩ := L.unramifiedTensor₂ _ _ u u
  rw [L.oneTensor, Multiset.singleton_inj] at e
  subst e
  exact mul_left_cancel₀ (norm_ne_zero_iff.1 (by rw [(L.unr_dim _ u).2]; exact one_ne_zero)) (ev.symm.trans (mul_one _).symm)

theorem eventually_satake {K : Type} [Field K] [NumberField K] (O : GeneralLinearForms.MainStatements₂.OverField K) (P : GeneralLinearForms.MainStatements₂.Isobaric K) :
    ∀ᶠ v in cofinite, GeneralLinearForms.MainStatements₂.Satake P v (P.roots v) :=
  ((eventually_all_finset P.toFinset).2 fun π _ => (O.foundations.invariants π).unramified).mono fun _ h =>
    ⟨Multiset.sum_eq_zero fun _ m => by
      obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 m
      exact (h π (Multiset.mem_toFinset.2 hπ)).1, rfl⟩

theorem s_products : St_products := fun E k _ => by
  have O := E k
  have F := O.functoriality.1
  refine ⟨?_, fun P A h => ⟨⟨LocalLanglandsTheory.Dict.unit_dual h.1, ?_⟩, fun Q B Y h' hY => ?_⟩⟩
  · rw [normPower, LFunctionPoles.twist_zero]
    have u := Pairs.unit (π := AutomorphicTensorProduct.cf (AutomorphicRepresentationsGL.Hecke.one k).cusp one_pos) LFunctionPoles.one_unitary
    refine ⟨u, (Loc.sph_ae compatibilityPrerequisites_holds {AutomorphicTensorProduct.cf (AutomorphicRepresentationsGL.Hecke.one k).cusp one_pos}).mono fun v s => ?_⟩
    obtain ⟨a, b⟩ := Loc.unr compatibilityPrerequisites_holds u s
    have e := (Loc.recF_one (AutomorphicTensorProduct.cf (AutomorphicRepresentationsGL.Hecke.one k).cusp one_pos) v).trans (Loc.one_par (ptV k v) (localGlobal.1.1 _))
    rw [e] at a b
    rw [(F.of_one v).2, ← b, sat, Multiset.map_singleton, ev_one (LocalCoefficients.wlf.laws _) (a _ (Multiset.mem_singleton_self _))]
    simp
  · filter_upwards [h.2, Loc.sph_ae compatibilityPrerequisites_holds A, eventually_satake O P] with v e s p
    rw [LocalLanglandsTheory.Dict.satake_dual_eq_map_conj compatibilityPrerequisites_holds.inn.glob compatibilityPrerequisites_holds.inn.exp h.1 s, e, (F.of_dual P v _ p).2]
  · obtain ⟨Z, u, -, hF, hR, hC, -⟩ := pairs.1 k A B h.1 h'.1
    obtain rfl : Y = Z := by
      refine compatibilityPrerequisites_holds.inn.smo k Y Z hY.1 u ?_
      filter_upwards [h.2, h'.2, hY.2, Loc.sph_ae compatibilityPrerequisites_holds A, Loc.sph_ae compatibilityPrerequisites_holds B, Loc.sph_ae compatibilityPrerequisites_holds Z, eventually_satake O P, eventually_satake O Q] with v a b y sA sB sZ p q
      have A' := Loc.unr compatibilityPrerequisites_holds h.1 sA
      have B' := Loc.unr compatibilityPrerequisites_holds h'.1 sB
      rw [y, (F.of_tensor P Q v _ _ p q).2, ← (Loc.unr compatibilityPrerequisites_holds u sZ).2, hF, tensorParameterFinite,
        satake_tensor_of_unramified (LocalCoefficients.wlf.laws _) ((ofReal_natCast _).trans_ne (Loc.q_ne (ptV k v))) A'.1 B'.1, A'.2, B'.2, a, b]
    exact ⟨hF, hR, hC⟩

end MainClauses.ArithmeticGeometry.Dict
