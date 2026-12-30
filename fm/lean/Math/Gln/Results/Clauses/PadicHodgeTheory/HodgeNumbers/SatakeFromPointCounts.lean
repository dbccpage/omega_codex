import Gln.Results.Clauses.PadicHodgeTheory.HodgeNumbers.Statement
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.ParityZetaMultiplicities
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.InfinitesimalCharacter
import Gln.Reciprocity.LocalLanglands.WeilGroups.SatakeParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.NonunitaryBaseChange

set_option autoImplicit false

noncomputable section

open NumberField Filter Finset ReciprocityAllWeights.EtaleCohomologyOfVarieties GeneralLinearForms.MainStatements₂
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Hodge

theorem eq_of_alternating {d : ℕ} {s : ℝ} (hs : 1 < s) {E A : ℕ → Multiset ℂ} (hE : ∀ i ≤ 2 * d, ∀ z ∈ E i, ‖z‖ = s ^ i)
    (hA : ∀ i ≤ 2 * d, ∀ z ∈ A i, ‖z‖ = s ^ i) (h : ∀ n, 0 < n → alternating d E n = alternating d A n) {i : ℕ} (hi : i ≤ 2 * d) : E i = A i := by
  refine Multiset.ext.2 fun z => ?_
  by_cases hz : ‖z‖ = s ^ i
  · have ne : z ≠ 0 := norm_pos_iff.1 (hz ▸ pow_pos (one_pos.trans hs) i)
    obtain ⟨T, mem, sE, sA⟩ := ZetaMultiplicityParity.exists_support d E A z
    have zero := HyperplaneVariance.coeff_eq_zero (T := T)
      (c := fun z => ((∑ i ∈ range (2 * d + 1), (-1 : ℤ) ^ i * (E i).count z : ℤ) : ℂ) -
        ((∑ i ∈ range (2 * d + 1), (-1 : ℤ) ^ i * (A i).count z : ℤ) : ℂ)) (by
          filter_upwards [Filter.eventually_gt_atTop 0] with n pos
          simp only [sub_mul, sum_sub_distrib]
          rw [← ZetaMultiplicityParity.alternating_eq_sum d sE, ← ZetaMultiplicityParity.alternating_eq_sum d sA, h n pos, sub_self]) mem ne
    have eq := Int.cast_injective (α := ℂ) (sub_eq_zero.1 zero)
    have other (j : ℕ) (ne : j ≠ i) : ‖z‖ ≠ s ^ j := fun e => ne ((pow_right_strictMono₀ hs).injective (e.symm.trans hz))
    rw [sum_eq_single_of_mem i (mem_range.2 (Nat.lt_succ_of_le hi)) fun j hj ne => by
        rw [Multiset.count_eq_zero_of_notMem fun m => other j ne (hE j (Nat.le_of_lt_succ (mem_range.1 hj)) z m), Nat.cast_zero, mul_zero],
      sum_eq_single_of_mem i (mem_range.2 (Nat.lt_succ_of_le hi)) fun j hj ne => by
        rw [Multiset.count_eq_zero_of_notMem fun m => other j ne (hA j (Nat.le_of_lt_succ (mem_range.1 hj)) z m), Nat.cast_zero, mul_zero]] at eq
    exact Nat.cast_injective (R := ℤ) (mul_left_cancel₀ (pow_ne_zero i (by norm_num)) eq)
  · rw [Multiset.count_eq_zero_of_notMem fun m => hz (hE i hi z m), Multiset.count_eq_zero_of_notMem fun m => hz (hA i hi z m)]

theorem eventually_members {α β : Type} {l : Filter β} (P : Multiset α) {p : α → β → Prop} (h : ∀ π, ∀ᶠ v in l, p π v) : ∀ᶠ v in l, ∀ π ∈ P, p π v :=
  ((Filter.eventually_all_finset P.toFinset).2 fun π _ => h π).mono fun _ hv π hπ => hv π (Multiset.mem_toFinset.2 hπ)

variable {k : CharactersWithLocalConditions.Fld} [NumberField k]

theorem eventually_roots (O : OverField k) (P : Isobaric k) : ∀ᶠ v in cofinite, (P.roots v).card = P.rank ∧ ∀ z ∈ P.roots v, ‖z‖ = 1 := by
  filter_upwards [eventually_members P fun π => (O.foundations.invariants π).unramified] with v hv
  refine ⟨?_, fun z hz => ?_⟩
  · rw [Isobaric.roots, Multiset.card_bind, Isobaric.rank]
    refine congrArg _ (Multiset.map_congr rfl fun π hπ => ?_)
    obtain ⟨φ, -, sat⟩ := ((O.foundations.invariants π).satake v _).2 ⟨(hv π hπ).1, rfl⟩
    exact sat.1
  · obtain ⟨π, hπ, hz⟩ := Multiset.mem_bind.1 hz
    exact (O.ramanujan.1 π).unramified v (hv π hπ).1 z hz

theorem exists_sum (I : AutomorphicTensorProduct.In) (U : RamanujanSelberg.Dn) (O : OverField k) (P : Isobaric k) (τ : k →+* ℂ) (y : ℂ) : ∃ B : AutomorphicTensorProduct.Isob k,
    (∀ᶠ v in cofinite, (∀ π ∈ B, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc v) α) ∧ AutomorphicTensorProduct.satI B v = (P.roots v).map fun a => (SymplecticTransfer.qv v : ℂ) ^ (-y) * a) ∧
    (B.bind fun π => π.f.inf τ) = (P.exponents τ).map (· + y) := by
  have each (π : CuspidalRep k) : ∃ ρ : AutomorphicTensorProduct.CF k,
      (∀ᶠ v in cofinite, (∃ α, AutomorphicRepresentationsGL.HeckeM (ρ.f.loc v) α) ∧ AutomorphicTensorProduct.sat (ρ.f.loc v) = (π.roots v).map fun a => (SymplecticTransfer.qv v : ℂ) ^ (-y) * a) ∧
      ρ.f.inf τ = (π.exponents τ).map (· + y) := by
    have inv := O.foundations.invariants π
    obtain ⟨φ, mem, inf⟩ := (inv.infinite τ _).2 rfl
    have cusp : RamanujanSelberg.IsCuspForm φ := ((π.generates φ mem.1).ge mem.1).1
    obtain ⟨ρ, -, sat, inf', -⟩ := U k ⟨π.n, π.pos, φ, cusp⟩
    refine ⟨AutomorphicTensorProduct.cf (ρ.1.2.twAbs y) ρ.2.1, ?_, ?_⟩
    · filter_upwards [mem.2.1, LocalLanglandsTheory.Dict.sph_ae I.glob {AutomorphicTensorProduct.cf (ρ.1.2.twAbs y) ρ.2.1}] with v ⟨a, ha⟩ sph
      have sph' := sph _ (Multiset.mem_singleton_self _)
      obtain ⟨α, hα, -⟩ := ((I.glob k _ (ρ.1.2.twAbs y) v ρ.2.1).2.2.2.2.2.2.2.2.2.1 sph').1
      refine ⟨⟨α, hα⟩, (AutomorphicTensorProduct.sat_twAbs I ρ.2.1 y (sat v a ha).1 sph').trans ?_⟩
      rw [((inv.satake v a).1 ⟨φ, mem, ha⟩).2, ← (sat v a ha).2]
      rfl
    · rw [← inf' τ _ inf]
      exact ReciprocityAllWeights.GaloisAwayFromEll.inf_twAbs ρ.2.1 y τ
  choose ρ sat inf using each
  refine ⟨P.map ρ, ?_, ?_⟩
  · filter_upwards [eventually_members P sat] with v hv
    refine ⟨fun π hπ => ?_, ?_⟩
    · obtain ⟨π, mem, rfl⟩ := Multiset.mem_map.1 hπ
      exact (hv π mem).1
    · rw [AutomorphicTensorProduct.satI, Multiset.bind_map, Isobaric.roots, Multiset.map_bind]
      exact Multiset.bind_congr fun π mem => (hv π mem).2
  · rw [Multiset.bind_map, Isobaric.exponents, Multiset.map_bind]
    exact Multiset.bind_congr fun π _ => inf π

variable {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)} {ε : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ} {h : Multiset ℤ}

omit [NumberField k] in
theorem card_weights (hw : ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights R ε h) : h.card = r := by
  obtain ⟨_, a, rfl, -⟩ := hw
  simp

theorem inf_eq {A : AutomorphicTensorProduct.Isob k} {wt : AutomorphicTensorProduct.CF k → ℤ} (exact : IsExact σ R A wt) (hw : ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights R ε h) :
    (A.bind fun π => π.f.inf (σ.toRingHom.comp (ε.comp (algebraMap k CharactersWithLocalConditions.Qb)))) = h.map fun b : ℤ => -(b : ℂ) := by
  obtain ⟨a, rfl, par⟩ := (exact.weights ε).2 h hw
  rw [Multiset.map_bind]
  refine Multiset.bind_congr fun π mem => ?_
  rw [ReciprocityAllWeights.GaloisAwayFromEll.infinitesimalCharacter_eq_of_archimedeanParameter, par π mem, AutomorphicRepresentationsGL.pz, Multiset.map_map]
  refine Multiset.map_congr rfl fun b _ => ?_
  simp only [Function.comp_apply]
  push_cast
  ring

section

variable {ι : Type} [Fintype ι] (Z : Set (ι → ℂ)) (i : ℕ)

theorem card_hodgeTypes : (hodgeTypes Z i).card = ∑ a ∈ range (i + 1), hodgeNumber Z i a := by
  simp [hodgeTypes]

theorem count_hodgeTypes {a : ℕ} (le : a ≤ i) : (hodgeTypes Z i).count (a : ℤ) = hodgeNumber Z i a := by
  rw [hodgeTypes, Multiset.count_sum', sum_eq_single_of_mem a (mem_range.2 (Nat.lt_succ_of_le le)) fun b _ ne => by
    rw [Multiset.count_replicate, if_neg (by exact_mod_cast ne)], Multiset.count_replicate_self]

theorem symm_of_map (h : (hodgeTypes Z i).map ((i : ℤ) - ·) = hodgeTypes Z i) {a : ℕ} (le : a ≤ i) : hodgeNumber Z i (i - a) = hodgeNumber Z i a := by
  rw [← count_hodgeTypes Z i le, ← count_hodgeTypes Z i (Nat.sub_le i a), Nat.cast_sub le]
  conv_lhs => rw [← h]
  exact Multiset.count_map_eq_count' _ _ sub_right_injective _

theorem eq_of_exponents {h : Multiset ℤ} (e : (h.map fun b : ℤ => -(b : ℂ)) =
    (∑ a ∈ range (i + 1), Multiset.replicate (hodgeNumber Z i a) ((a : ℂ) - (i : ℂ) / 2)).map (· + -((i : ℂ) / 2))) :
    h = (hodgeTypes Z i).map ((i : ℤ) - ·) := by
  refine Multiset.map_injective (f := fun b : ℤ => -(b : ℂ)) (neg_injective.comp Int.cast_injective) ?_
  rw [e, Multiset.map_map, hodgeTypes]
  refine (map_sum (Multiset.mapAddMonoidHom _) _ _).trans (.trans (sum_congr rfl fun a _ => ?_) (map_sum (Multiset.mapAddMonoidHom _) _ _).symm)
  rw [Multiset.coe_mapAddMonoidHom, Multiset.coe_mapAddMonoidHom, Multiset.map_replicate, Multiset.map_replicate]
  congr 1
  simp only [Function.comp_apply]
  push_cast
  ring

end

end MainClauses.ArithmeticGeometry.Hodge
