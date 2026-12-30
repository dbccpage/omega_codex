import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Ranks.Defs
import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Roots.SimpleRootsModPrime
import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Roots.RootOfFactor

open Polynomial Finset

namespace FontaineMazurTheory.DeRham.Algebraic

open Roots UniqueFactorizationMonoid

theorem exists_common_poles : ∃ C : ℕ, ∀ {Big s D β Y w K} {F : ℕ → Ideal ℤ[X]} {y : ℕ → ℤ[X]},
    AreRanks Big s F D β Y w K → C ≤ D → D ^ C ≤ β → β ^ C ≤ Y → 0 ≤ w →
    (∀ p ∈ s, y p ≠ 0 ∧ y p ∈ polyBox D β ∧ y p ∈ F p) →
    ∃ t ⊆ s, #t ≤ (D * Nat.log 2 β) ^ C ∧ ∃ exceptions : Finset ℕ, #exceptions ≤ (β : ℝ) ^ C * w ∧
      ∀ p ∈ s, p ∉ exceptions → ∃ g : ℤ[X], g ≠ 0 ∧ g.natDegree ≤ C * K ∧ g * (∏ q ∈ t, y q) ^ D ∈ F p := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℕ, 10 ^ 5 ≤ c := ⟨_, le_rfl⟩
  refine ⟨c, fun {Big s D β Y w K F y} ranks hD hβ hY hw hy => ?_⟩
  have le : D ≤ β := (Nat.le_self_pow (by omega) D).trans hβ
  obtain ⟨N, hN, small⟩ : ∃ N, (5 * β) ^ 252 ≤ N ∧ N * N ≤ β ^ c := ⟨(β ^ 2) ^ 252, Nat.pow_le_pow_left (by nlinarith) _,
    by rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)⟩
  let class' (l r : ℕ) := {p ∈ s | ∃ x : ℤ, (x : ZMod l) = r ∧ ¬Big p l x}
  let exceptions := {x ∈ Ioc 0 N ×ˢ range N | #(class' x.1 x.2) < w}.biUnion fun x => class' x.1 x.2
  let poles := (s \ exceptions).biUnion fun p =>
    {f ∈ (normalizedFactors (y p)).toFinset | 0 < f.natDegree ∧ ¬IsSeen (Big p) β Y f}
  have mem f : f ∈ poles ↔ ∃ p ∈ s, p ∉ exceptions ∧ f ∈ normalizedFactors (y p) ∧ 0 < f.natDegree ∧
      ¬IsSeen (Big p) β Y f := by
    simp only [poles, mem_biUnion, mem_sdiff, mem_filter, Multiset.mem_toFinset, and_assoc]
  choose! q hq usual factor pos unseen using fun f => (mem f).1
  have few : #poles < 20 * D ^ 2 := by
    by_contra! many
    obtain ⟨t, sub, card⟩ := exists_subset_card_eq many
    obtain ⟨l, hl, prime, u, big, roots⟩ := exists_residues (H := 5 * β) (by omega) (by omega) (by omega) card
      (fun f hf => by
        obtain ⟨ne, box, -⟩ := hy _ (hq f (sub hf))
        have dvd := dvd_of_mem_normalizedFactors (factor f (sub hf))
        exact ⟨irreducible_of_normalized_factor _ (factor f (sub hf)), pos f (sub hf), mem_polyBox_of_dvd box box
          (mul_ne_zero ne ne) (dvd.mul_left _) ((natDegree_le_of_dvd dvd ne).trans_lt box.1) le⟩)
      fun f hf g hg dvd => by
        have hf := factor f (sub hf)
        have hg := factor g (sub hg)
        exact ((irreducible_of_normalized_factor _ hf).associated_of_dvd (irreducible_of_normalized_factor _ hg)
          dvd).eq_of_normalized (normalize_normalized_factor _ hf) (normalize_normalized_factor _ hg)
    have fact := Fact.mk prime
    replace hl := hl.trans hN
    have lY : l ≤ Y := hl.trans ((Nat.le_mul_self N).trans (small.trans hY))
    refine big.not_gt (ranks.residues l prime lY u fun r hr => ?_)
    obtain ⟨f, hf, root, simple⟩ := roots r hr
    obtain ⟨z, x, hz, near, eq⟩ := exists_lift root simple (Nat.log l (2 ^ β))
    by_contra! light
    refine usual f (sub hf) (mem_biUnion.2 ⟨(l, r.val), mem_filter.2 ⟨by simp [prime.pos, hl, r.val_lt.trans_le hl], ?_⟩,
      mem_filter.2 ⟨hq f (sub hf), x, by simpa using eq, fun big => unseen f (sub hf) ⟨l, fact, z, x, lY, hz, near, big⟩⟩⟩)
    rw [← Set.ncard_coe_finset]
    simpa only [class', coe_filter, ZMod.natCast_zmod_val] using light
  refine ⟨poles.image q, image_subset_iff.2 hq, ?_, exceptions, ?_, fun p hp out => ?_⟩
  · calc _ ≤ D * D ^ 2 := card_image_le.trans (few.le.trans (by gcongr; omega))
      _ ≤ D ^ c := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (Nat.log_pos one_lt_two (by omega))) _
  · refine (Nat.cast_le.2 card_biUnion_le).trans ?_
    push_cast
    refine (sum_le_card_nsmul _ _ w fun x hx => (mem_filter.1 hx).2.le).trans ?_
    rw [nsmul_eq_mul]; gcongr; norm_cast
    exact (card_filter_le ..).trans (by simpa using small)
  obtain ⟨ne, box, inside⟩ := hy p hp
  obtain ⟨a, n, hn, ha, generates⟩ := exists_generator inside ne
  have dvd := generates _ inside
  obtain ⟨g, hg, ⟨I, anti, last, steps⟩, key⟩ := exists_hasChain (Big := Big p) (Y := Y)
    (Δ := ∏ i ∈ poles.image q, y i) box ne le (fun f irreducible pos dvd unseen => by
      obtain ⟨g, hg, same⟩ := exists_mem_normalizedFactors_of_dvd ne irreducible dvd
      have pole : g ∈ poles := (mem g).2 ⟨p, hp, out, hg,
        pos.trans_le (natDegree_le_of_dvd same.dvd (ne_zero_of_mem_normalizedFactors hg)),
        fun ⟨l, _, z, x, hl, root, rest⟩ => unseen ⟨l, _, z, x, hl, aeval_eq_zero_of_dvd_aeval_eq_zero same.symm.dvd root, rest⟩⟩
      exact same.dvd.trans ((dvd_of_mem_normalizedFactors (factor g pole)).trans
        (dvd_prod_of_mem _ (mem_image_of_mem _ pole)))) dvd
  have short := ranks.chain p hp _ I ((natDegree_le_of_dvd (hg.trans dvd) ne).trans box.1.le) anti
    (fun f hf => last (Ideal.mem_span_singleton.2 (hg.trans (generates f hf)))) steps
  refine ⟨C n * g, mul_ne_zero (C_ne_zero.2 hn) (ne_zero_of_dvd_ne_zero ne (hg.trans dvd)), ?_, Ideal.mem_of_dvd _ ?_ ha⟩
  · rw [natDegree_C_mul hn]
    exact short.trans (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans short) (by norm_cast; omega))
  · rw [mul_assoc]
    exact mul_dvd_mul_left _ (key.trans (mul_dvd_mul_left _ (pow_dvd_pow _ ((natDegree_le_of_dvd dvd ne).trans box.1.le))))

end FontaineMazurTheory.DeRham.Algebraic
