import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Moments
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.RealExponents

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open NumberField Filter Complex
open GeneralLinearForms.MainStatements₂ (PrimeSum CuspidalRep Isobaric expImaginaryMul₂)
open GeneralLinearForms.MainStatements₂.Sato2 (Normal twist)

namespace MainClauses.ArithmeticGeometry.Joint
open WeilDeligneTheory LocalLanglandsTheory SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF satI)

variable {k : Fld} [NumberField k]

theorem isNormalised_single {π : CF k} : IsNormalised {π} ↔ AutomorphicRepresentationsGL.Cen π.f.1 0 :=
  ⟨fun h => h π (Multiset.mem_singleton_self _), fun h _ m => Multiset.mem_singleton.1 m ▸ h⟩

theorem exists_twist {π : CF k} (u : π.f.Unitary) : ∃! t : ℝ, IsNormalised {normTwist (t * I) π} := by
  obtain ⟨s, s0, hs⟩ := u
  have n : (Fintype.card (Fin π.rk) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ((Fintype.card_fin _).trans_ne π.2.ne')
  have d : (AutomorphicRepresentationsGL.dK k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 AutomorphicRepresentationsGL.dK_pos.ne'
  have iff (t : ℝ) : IsNormalised {normTwist (t * I) π} ↔ s + Fintype.card (Fin π.rk) * (t * I * AutomorphicRepresentationsGL.dK k) = 0 :=
    isNormalised_single.trans ⟨(π.f.twAbs _).cen_unique (π.f.cen_twAbs _ hs), fun e => e ▸ π.f.cen_twAbs _ hs⟩
  refine existsUnique_of_exists_of_unique ⟨-s.im / (Fintype.card (Fin π.rk) * AutomorphicRepresentationsGL.dK k), (iff _).2 ?_⟩ fun a b x y => ?_
  · have e := re_add_im s
    rw [s0] at e
    push_cast at e ⊢
    field_simp
    linear_combination -e
  · exact ofReal_injective (mul_right_cancel₀ I_ne_zero (mul_right_cancel₀ d (mul_left_cancel₀ n (add_left_cancel (((iff a).1 x).trans ((iff b).1 y).symm)))))

theorem satI_normTwist (π : CF k) (t : ℝ) : satI {normTwist (t * I) π} =ᶠ[cofinite] twist (satI {π}) t := by
  filter_upwards [LocalLanglandsTheory.Dict.sph_ae compatibilityPrerequisites_holds.inn.glob {π}, LocalLanglandsTheory.Dict.sph_ae compatibilityPrerequisites_holds.inn.glob {normTwist (t * I) π}] with v s s'
  rw [twist, satI, satI, Multiset.singleton_bind, Multiset.singleton_bind]
  refine (AutomorphicTensorProduct.sat_twAbs compatibilityPrerequisites_holds.inn π.2 _ (s π (Multiset.mem_singleton_self _)) (s' _ (Multiset.mem_singleton_self _))).trans (Multiset.map_congr rfl fun z _ => congrArg (· * z) ?_)
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (SymplecticTransfer.residueCard_pos₃ v).ne'), ← ofReal_log (SymplecticTransfer.residueCard_pos₃ v).le, expImaginaryMul₂, ofReal_mul, ofReal_neg]
  exact congrArg exp (show (Real.log (RamanujanSelberg.q v) : ℂ) * _ = _ by ring)

theorem sum_tens (a b : Multiset ℂ) : (AutomorphicTensorProduct.tens a b).sum = a.sum * b.sum := by
  rw [AutomorphicTensorProduct.tens, Multiset.sum_bind]
  exact (congrArg Multiset.sum (Multiset.map_congr rfl fun x _ => ((AddMonoidHom.mulLeft x).map_multiset_sum b).symm)).trans ((AddMonoidHom.mulRight b.sum).map_multiset_sum a).symm

variable (D : AutomorphicFormDictionary)
include D

variable (k) in
theorem prime_ideal : PrimeSum (fun _ : RamanujanSelberg.Pl k => 1) fun x => x := by
  have s := (D.2 k).products.1
  have p := (D.2 k).primes _ s.1 (fun _ => 1) (s.2.mono fun v e => by simp only [e, ((D.2 k).chosen.2.1.of_one v).2, Multiset.sum_singleton])
  have z := LFunctionPoles.poles_power (k := k) 0
  rw [ofReal_zero, zero_mul, neg_zero] at z
  simpa [z, expImaginaryMul₂] using p

theorem s_twists (G : GaloisRepDefinitionsComparison) (N : GeneralLinearForms.MainStatements₂.Result ∧ GeneralLinearForms.MainStatements₂.AllFieldsComplements) (H : PolesOfProducts) : St_twists := fun means k _ π => by
  classical
  refine ⟨fun h => ⟨0, rfl, isNormalised_single.1 h⟩, fun u => ⟨exists_twist u, satI_normTwist π, fun h => ?_⟩⟩
  have M := means k (prime_ideal k D)
  obtain ⟨t, ht, -⟩ := exists_twist u
  have c : AutomorphicRepresentationsGL.Cen (contragredient (normTwist (t * I) π)).f.1 0 := neg_zero (G := ℂ) ▸ AutomorphicRepresentationsGL.Cusp.cen_dual _ (isNormalised_single.1 ht)
  obtain ⟨a, sa⟩ := exists_same D u
  obtain ⟨b, sb⟩ := exists_same D (ρ := contragredient (normTwist (t * I) π)) ⟨0, rfl, c⟩
  have na : Normal {a} := h.imp (fun ⟨m, pos, e⟩ => ⟨a, rfl, .inr ⟨m, pos, (e.and sa.2).mono fun v e => by rw [← Dict.roots_single, ← e.2, e.1]⟩⟩)
    fun e => (e.and sa.2).mono fun v e => e.2 ▸ e.1
  obtain ⟨m, p⟩ := primeSum_of_normal N (fun i : Bool => cond i {a} {b}) (Bool.rec (.inl ⟨b, rfl, .inl (normalised D G sb c)⟩) na) (fun s => s true * s false)
    fun _ _ _ _ x => (x true).mul (x false)
  obtain ⟨⟨Y, uY, w⟩, count⟩ := H k _ _ sa.1 sb.1
  have q := (D.2 k).primes Y uY (fun v => (Isobaric.roots {a} v).sum * (Isobaric.roots {b} v).sum) (by
    filter_upwards [w, sa.2, sb.2] with v e x y
    rw [e, x, y, sum_tens])
  have e : contragredient (normTwist (t * I) π) = normTwist (-(t * I)) (contragredient π) := congrArg (AutomorphicTensorProduct.cf · π.2) (BaseChangeAndInduction.CuspFormLocalComponents₂.dual_twAbs _ _)
  obtain rfl := M.zero _ _ m q (M.weighted _ m p) t (Multiset.count_ne_zero.1 ((count Y uY w t).trans_ne (by simp [e])))
  rwa [ofReal_zero, zero_mul, LFunctionPoles.twist_zero] at ht

end MainClauses.ArithmeticGeometry.Joint
