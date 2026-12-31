import Gln.Motives.Weights.Statement
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Weights.NumberField.Places

noncomputable section
namespace Weights.Field
open Weights.Statement NumberField Filter Asymptotics

variable {K : Type} [Field K] [NumberField K]

theorem below_eq_of_placeNorm_eq {p : ℕ} (hp : p.Prime) {v : Place K} (h : ResidueFieldSize v = p) : below v = p := by
  rw [below, h, hp.minFac_eq]

theorem card_ofNorm (n : ℕ) : (ofNorm K n).card ≤ Module.finrank ℚ K :=
  card_le_finrank (p := n.minFac) fun v hv => by rw [below, mem_ofNorm.1 hv]

theorem pow_placeNorm_sub_mem (v : Place K) (x : 𝓞 K) : x ^ ResidueFieldSize v - x ∈ v.asIdeal := by
  let _ := Ideal.Quotient.field v.asIdeal
  have := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  rw [← Ideal.Quotient.eq, map_pow, norm_eq_card_residueField, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card _

theorem placeNorm_eq_below_of_pow_sub_mem {v : Place K} (h : ∀ x : 𝓞 K, x ^ below v - x ∈ v.asIdeal) : ResidueFieldSize v = below v := by
  let _ := Ideal.Quotient.field v.asIdeal
  have := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have h1 := (below_prime v).one_lt
  refine le_antisymm ?_ (below_le v)
  rw [norm_eq_card_residueField, Nat.card_eq_fintype_card, ← FiniteField.X_pow_card_sub_X_natDegree_eq (𝓞 K ⧸ v.asIdeal) h1]
  refine Polynomial.card_le_degree_of_subset_roots fun x _ => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine (Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ h1)).2 ?_
  simpa using Ideal.Quotient.eq_zero_iff_mem.2 (h x)

theorem exists_intCast_rat (x : 𝓞 ℚ) : ∃ n : ℤ, x = n :=
  ⟨Rat.ringOfIntegersEquiv x, Rat.ringOfIntegersEquiv.injective (by rw [map_intCast]; rfl)⟩

theorem intCast_mem_iff (v : Place K) (n : ℤ) : (n : 𝓞 K) ∈ v.asIdeal ↔ (below v : ℤ) ∣ n :=
  ⟨dvd_of_mem v.isPrime (below_prime v) (below_mem v), by
    rintro ⟨m, rfl⟩
    simpa using v.asIdeal.mul_mem_right (m : 𝓞 K) (below_mem v)⟩

theorem placeNorm_rat_eq_below (v : Place ℚ) : ResidueFieldSize v = below v := by
  refine placeNorm_eq_below_of_pow_sub_mem fun x => ?_
  obtain ⟨n, rfl⟩ := exists_intCast_rat x
  have := Fact.mk (below_prime v)
  simpa using (intCast_mem_iff v (n ^ below v - n)).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simp))

theorem below_rat_injective : Function.Injective (below (K := ℚ)) := by
  intro v w h
  ext x
  obtain ⟨n, rfl⟩ := exists_intCast_rat x
  rw [intCast_mem_iff, intCast_mem_iff, h]

theorem tendsto_primeVal : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop :=
  Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite

theorem densityOne_primes {P : Place K → Prop} (h : DensityOne ResidueFieldSize P) :
    DensityOne (fun p : Nat.Primes => p.val) fun p => ∀ v : Place K, ResidueFieldSize v = p.val → P v := by
  classical
  rw [densityOne_iff tendsto_placeNorm₂] at h
  rw [densityOne_iff tendsto_primeVal]
  let b (v : Place K) : Nat.Primes := ⟨below v, below_prime v⟩
  refine ((IsBigO.of_norm_le fun x => ?_).trans_isLittleO h).trans_isBigO
    (isBigO_of_le' (c := Module.finrank ℚ K) _ fun x => ?_)
  · rw [Real.norm_natCast, Nat.cast_le]
    have fin : {v : Place K | ResidueFieldSize v ≤ x ∧ ¬ P v}.Finite := (finite_placeNorm_le₂ K x).subset fun _ h => h.1
    refine (Set.ncard_le_ncard ?_ (fin.image b)).trans (Set.ncard_image_le fin)
    rintro p ⟨hx, hp⟩
    push Not at hp
    obtain ⟨v, hv, hP⟩ := hp
    exact ⟨v, ⟨hv.trans_le hx, hP⟩, Subtype.ext (below_eq_of_placeNorm_eq p.2 hv)⟩
  · rw [Real.norm_natCast, Real.norm_natCast, Set.ncard_eq_toFinset_card _ (finite_placeNorm_le₂ K x),
      Set.ncard_eq_toFinset_card _ (finite_le tendsto_primeVal x)]
    norm_cast
    refine Finset.card_le_mul_card_image_of_maps_to (f := b) (fun v hv => ?_) _ fun p _ => ?_
    · rw [Set.Finite.mem_toFinset] at hv ⊢
      exact (below_le v).trans hv
    · exact card_le_finrank (p := p.val) fun v hv => congrArg Subtype.val (Finset.mem_filter.1 hv).2

end Weights.Field
