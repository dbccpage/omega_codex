import Gln.Results.Clauses.LFunctions.SerreFactors.UnitaryTwist
import Gln.Results.Clauses.LFunctions.SerreFactors.PolesStatement
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.AlmostEverywhereMatching

set_option autoImplicit false

open NumberField Filter Matrix

namespace MainClauses.ArithmeticGeometry.Factor

theorem polesOfExact (away : St_away) (inv : St_involution) (E : St_embeddings) (one : St_unique) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (root : LocalLanglandsTheory.RootNumber)
    (grand : GrandRiemannWithPoles) (tate : PolesOfGaloisRepresentations) : SerrePolesOfExact := fun F _ ℓ _ σ r R ρ A w h cont alg k => by
  obtain ⟨m, eq, odd, even, -⟩ := (tate F ℓ σ r ρ A cont alg k).2 w
  obtain ⟨D, -, -, k, done⟩ := exists_factors away inv E S root h
  replace k := k ℓ σ R h
  have same (D') (k' : IsSerreFactors σ R D' w) : D' = D := (one F ℓ σ r R D' D w w k' k).2 rfl
  obtain ⟨C, η, Λ, a, b⟩ := (grand F _ (unit h)).1
  rw [show poles (twist A w) = _ from eq] at a
  exact ⟨m, ⟨odd, even⟩, ⟨D, k, same⟩, fun D' k' => same D' k' ▸ ⟨C, η, _, done _ C η Λ a b⟩⟩

theorem Occurs.irreducible {G E : Type} [Group G] [Field E] {r m : ℕ} {ρ : G →* GL (Fin r) E} {χ : G → E} (h : Occurs ρ χ m)
    (irr : IsIrreducible ρ) : m ≤ 1 ∧ (m = 1 ↔ ∀ g, (ρ g).val = χ g • 1) := by
  have : Nonempty (Fin r) := ⟨⟨0, irr.1⟩⟩
  have eq := h 1 (fun i => if i = 0 then ⊥ else ⊤) rfl rfl fun i lt => by
    obtain rfl : i = 0 := by omega
    exact ⟨⟨bot_lt_top, fun _ _ _ => trivial⟩, fun U hU _ => ((irr.2 U hU.2).resolve_left hU.1.ne').ge⟩
  have iff : (∀ g, ∀ v ∈ (⊤ : Submodule E (Fin r → E)), (ρ g).val *ᵥ v - χ g • v ∈ (⊥ : Submodule E (Fin r → E))) ↔ ∀ g, (ρ g).val = χ g • 1 :=
    forall_congr' fun g => ⟨fun k => Matrix.mulVec_injective (funext fun v => by
      rw [smul_mulVec, one_mulVec]; exact sub_eq_zero.1 (k v trivial)), fun k v _ => by simp [k, smul_mulVec]⟩
  by_cases k : ∀ g, (ρ g).val = χ g • 1
  · have : m = 1 := eq.trans (Set.ncard_eq_one.2 ⟨0, Set.eq_singleton_iff_unique_mem.2 ⟨⟨one_pos, iff.2 k⟩, fun i hi => Nat.lt_one_iff.1 hi.1⟩⟩)
    exact ⟨this.le, fun _ => k, fun _ => this⟩
  · have : m = 0 := eq.trans ((congrArg Set.ncard (Set.eq_empty_of_forall_notMem fun i hi => by
      obtain rfl := Nat.lt_one_iff.1 hi.1
      exact k (iff.1 hi.2))).trans (Set.ncard_empty _))
    exact ⟨by omega, by omega, fun h => (k h).elim⟩

theorem polesIrreducible (main : SerrePolesOfExact) (recip : ReciprocityAllWeights.GaloisAwayFromEll.Reciprocity) (un : ReciprocityAllWeights.LocalGlobalCompatibility.Untwisted) (good : ReciprocityAllWeights.LocalGlobalCompatibility.GoodPlaces) :
    SerrePoles := fun F _ i ℓ _ σ r ρ pos g => by
  obtain ⟨P, alg, k⟩ := (recip.2 F i ℓ σ r pos).automorphic ρ g
  obtain ⟨w, -, ex⟩ := exists_isExact recip un good i pos g k
  obtain ⟨m, ⟨odd, even⟩, has⟩ := main F ℓ σ r _ ρ _ w ex g.continuous (fun π mem => Multiset.mem_singleton.1 mem ▸ alg) (k.mono fun v ⟨α, a, b⟩ =>
    ⟨fun π mem => Multiset.mem_singleton.1 mem ▸ ⟨α, a⟩, fun 𝔓 max lies s acts =>
      (b 𝔓 max lies s acts).trans (by rw [AutomorphicTensorProduct.satI, Multiset.singleton_bind]; exact (IsobaricReciprocityDirectSums.sat_eq a).symm)⟩)
  refine ⟨w, m, has, ?_⟩
  rcases Int.even_or_odd' w with ⟨j, rfl | rfl⟩
  · obtain ⟨a, b⟩ := Occurs.irreducible (even j rfl) ⟨pos, g.irreducible⟩
    refine ⟨a, fun e => ⟨j, rfl, b.1 e⟩, fun ⟨j', e, k⟩ => ?_⟩
    obtain rfl : j = j' := by omega
    exact b.2 k
  · have := odd ⟨j, rfl⟩
    exact ⟨by omega, by omega, fun ⟨j', e, _⟩ => by omega⟩

end MainClauses.ArithmeticGeometry.Factor
