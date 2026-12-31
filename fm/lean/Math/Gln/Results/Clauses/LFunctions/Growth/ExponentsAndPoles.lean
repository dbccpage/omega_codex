import Gln.Results.Clauses.LFunctions.Growth.UnitarySums
import Gln.Results.Clauses.EtaleCohomology.Automorphy.WeilConjectures

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Growth
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob dualI)

variable {k : Fld} [NumberField k] {A B : Isob k} {π π' : CF k} {x y : ℝ}

theorem exists_twist (π : CF k) : ∃ (π₀ : CF k) (x : ℝ), π₀.f.Unitary ∧ π = normTwist x π₀ := by
  obtain ⟨π₀, x, u, e⟩ := ReciprocityAllWeights.GaloisAwayFromEll.exists_unitary π.2 π.f
  exact ⟨AutomorphicTensorProduct.cf π₀ π.2, x, u, congrArg (AutomorphicTensorProduct.cf · π.2) e⟩

theorem snd_eq (u : π.f.Unitary) (v) : ∀ a ∈ finiteParameter (ptV k v) ({normTwist x π} : Isob k), a.2 = x := fun a m => by
  rw [← Multiset.map_singleton, (Grand.shift_twist {π} x).1] at m
  obtain ⟨b, m', rfl⟩ := Multiset.mem_map.1 m
  exact (congrArg (· + x) (Pairs.bounded group (Pairs.unit u) v b m')).trans (zero_add x)

theorem exists_mem (π : CF k) (v) : ∃ a, a ∈ finiteParameter (ptV k v) ({π} : Isob k) := Multiset.exists_mem_of_ne_zero fun e => by
  have := Grand.dim {π} v
  rw [e] at this
  exact π.2.ne (this.trans (by simp [AutomorphicTensorProduct.rank]))

theorem mem_recF {v a} : a ∈ finiteParameter (ptV k v) A ↔ ∃ π ∈ A, a ∈ finiteParameter (ptV k v) ({π} : Isob k) :=
  Multiset.mem_bind.trans (exists_congr fun π => and_congr_right fun _ => by rw [finiteParameter, Multiset.singleton_bind])

theorem exponents_eq (A : Isob k) (v) : exponents A = {x | ∃ a ∈ finiteParameter (ptV k v) A, a.2 = x} := Set.ext fun x => by
  refine ⟨fun ⟨π, u, m⟩ => ?_, fun ⟨a, m, e⟩ => ?_⟩
  · obtain ⟨a, h⟩ := exists_mem (normTwist x π) v
    exact ⟨a, mem_recF.2 ⟨_, m, h⟩, snd_eq u v a h⟩
  · obtain ⟨π, m, h⟩ := mem_recF.1 m
    obtain ⟨π, y, u, rfl⟩ := exists_twist π
    exact ⟨π, u, e ▸ (snd_eq u v a h).symm ▸ m⟩

theorem place (k : Fld) [NumberField k] : Nonempty (AutomorphicTensorProduct.Pl k) := (Etale.infinite_places k).nonempty

theorem exponent_unique (u : π.f.Unitary) (u' : π'.f.Unitary) (e : normTwist x π = normTwist y π') : x = y := by
  obtain ⟨v⟩ := place k
  obtain ⟨a, h⟩ := exists_mem (normTwist x π) v
  exact (snd_eq u v a h).symm.trans (snd_eq u' v a (e ▸ h))

theorem exponents_single (u : π.f.Unitary) (x : ℝ) : exponents {normTwist x π} = {x} :=
  Set.eq_singleton_iff_unique_mem.2 ⟨⟨π, u, Multiset.mem_singleton_self _⟩, fun _ ⟨_, u', m⟩ => exponent_unique u' u (Multiset.mem_singleton.1 m)⟩

theorem exponents_add (A B : Isob k) : exponents (A + B) = exponents A ∪ exponents B := Set.ext fun x => by
  simp only [exponents, Multiset.mem_add, and_or_left, exists_or, Set.mem_union, Set.mem_setOf_eq]

theorem imaginary {z : ℂ} (u : π.f.Unitary) (u' : (normTwist z π).f.Unitary) : ∃ t : ℝ, z = t * I := by
  have : z.re = 0 := exponent_unique (LFunctionPoles.twist_unitary u z.im) u' (by rw [LFunctionPoles.twist_twist, LFunctionPoles.twist_twist, add_comm, re_add_im, ofReal_zero, add_zero])
  exact ⟨z.im, by conv_lhs => rw [← re_add_im z, this, ofReal_zero, zero_add]⟩

theorem allPoles_add (A B : Isob k) : allPoles (A + B) = allPoles A + allPoles B := Multiset.add_bind ..

theorem count_allPoles (A : Isob k) (z : ℂ) : (allPoles A).count z = A.count (normPower k (-z)) := by
  induction A using Multiset.induction_on with
  | empty => simp [allPoles]
  | cons π A ih =>
    rw [← Multiset.singleton_add, allPoles_add, Multiset.count_add, Multiset.count_add, ih, allPoles, Multiset.singleton_bind, Multiset.count_singleton]
    congr 1
    by_cases h : ∃ z : ℂ, π = normPower k (-z)
    · rw [dif_pos h, Multiset.count_singleton]
      exact if_congr ⟨fun e => e ▸ h.choose_spec.symm, fun e => neg_injective (LFunctionPoles.power_inj (e.trans h.choose_spec))⟩ rfl rfl
    · rw [dif_neg h, Multiset.count_zero, if_neg fun e => h ⟨z, e.symm⟩]

theorem twist_inj (z : ℂ) : Function.Injective (normTwist (k := k) z) := fun _ _ h =>
  ((LFunctionPoles.twist_eq_iff _ _ _).1 rfl).symm.trans ((LFunctionPoles.twist_eq_iff _ _ _).1 h)

theorem count_twist (A : Isob k) (c z : ℂ) : (allPoles (A.map (normTwist c))).count z = A.count (normPower k (-(z + c))) := by
  rw [count_allPoles, show normPower k (-z) = normTwist c (normPower k (-(z + c))) by rw [normPower, normPower, LFunctionPoles.twist_twist]; congr 1; ring,
    Multiset.count_map_eq_count' _ _ (twist_inj c)]

theorem count_zero (u : AutomorphicTensorProduct.Unit A) {z : ℂ} (h : ∀ t : ℝ, z ≠ t * I) : A.count (normPower k (-z)) = 0 := Multiset.count_eq_zero.2 fun m => by
  obtain ⟨t, e⟩ := imaginary (π := AutomorphicTensorProduct.cf (Hecke.one k).cusp one_pos) LFunctionPoles.one_unitary (u _ m)
  exact h (-t) (by rw [ofReal_neg, neg_mul, ← e, neg_neg])

theorem allPoles_twist (u : AutomorphicTensorProduct.Unit A) (x : ℝ) : allPoles (A.map (normTwist x)) = (poles A).map fun τ : ℝ => τ * I - x := Multiset.ext.2 fun z => by
  rw [count_twist]
  by_cases h : ∃ t : ℝ, z + x = t * I
  · obtain ⟨t, e⟩ := h
    rw [e, ← LFunctionPoles.count_poles, eq_sub_of_add_eq e]
    exact (Multiset.count_map_eq_count' (fun τ : ℝ => τ * I - x) _ (fun a b e => by simpa using e) t).symm
  · rw [count_zero u (not_exists.1 h)]
    refine (Multiset.count_eq_zero.2 fun m => h ?_).symm
    obtain ⟨t, -, rfl⟩ := Multiset.mem_map.1 m
    exact ⟨t, sub_add_cancel _ _⟩

theorem dual_twist (z : ℂ) (π : CF k) : contragredient (normTwist z π) = normTwist (-z) (contragredient π) := congrArg (AutomorphicTensorProduct.cf · π.2) (BaseChangeAndInduction.CuspFormLocalComponents₂.dual_twAbs _ z)

theorem exponents_main : Exponents := fun k _ => by
  obtain ⟨v⟩ := place k
  refine ⟨fun π => ?_, fun A => ⟨?_, exponents_eq A, ⟨fun u x ⟨π, u', m⟩ => ?_, fun h π m => ?_⟩, Set.ext fun x => ?_, count_allPoles A, Multiset.ext.2 fun z => ?_⟩⟩
  · obtain ⟨π, x, u, rfl⟩ := exists_twist π
    exact ⟨x, exponents_single u x⟩
  · rw [exponents_eq A v]
    exact (Multiset.finite_toSet _).image Prod.snd
  · exact exponent_unique u' (u _ m) (LFunctionPoles.twist_zero _).symm
  · obtain ⟨π, x, u, rfl⟩ := exists_twist π
    obtain rfl : x = 0 := h ⟨π, u, m⟩
    exact (LFunctionPoles.twist_zero π).symm ▸ u
  · rw [exponents_eq A v, exponents_eq _ v, (Grand.dual_par A).1]
    refine ⟨fun ⟨a, m, e⟩ => ?_, fun ⟨a, m, e⟩ => ⟨_, Multiset.mem_map_of_mem _ m, neg_eq_iff_eq_neg.2 e⟩⟩
    obtain ⟨b, m', rfl⟩ := Multiset.mem_map.1 m
    exact ⟨b, m', neg_eq_iff_eq_neg.1 e⟩
  · rw [count_allPoles, ← LFunctionPoles.dual_power, ← neg_neg z, Multiset.count_map_eq_count' _ _ neg_injective, count_allPoles]
    exact Multiset.count_map_eq_count' contragredient A (Function.LeftInverse.injective LFunctionPoles.dual_dual) _

end MainClauses.ArithmeticGeometry.Growth
