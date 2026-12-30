import Gln.GaussianModel.Ramanujan.Variety.Smooth.Frobenius.Defs
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularLocalRings

noncomputable section
namespace RamanujanBound.RegularLocal
open IsLocalRing Ideal RingTheory.Sequence
variable {R : Type} [CommRing R]

private def len (I : Ideal R) : ℕ∞ := Module.length R (R ⧸ I)

private theorem len_pow {J : Ideal R} {a : R} (r : ∀ b, a * b ∈ J → b ∈ J) (n : ℕ) : len (span {a ^ n} ⊔ J) = n * len (span {a} ⊔ J) := by
  induction n with
  | zero => simp only [pow_zero, span_singleton_one, top_sup_eq]; simp [len]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← ih]
    have e : Submodule.comap (LinearMap.lsmul R R a) (span {a ^ (n + 1)} ⊔ J) = span {a ^ n} ⊔ J := by
      ext b
      simp only [Submodule.mem_comap, LinearMap.lsmul_apply, smul_eq_mul, mem_span_singleton_sup]
      exact exists_congr fun c => ⟨fun ⟨j, m, e⟩ => ⟨b - c * a ^ n, r _ (by convert m; linear_combination -e), by ring⟩,
        fun ⟨j, m, e⟩ => ⟨a * j, J.mul_mem_left a m, by linear_combination a * e⟩⟩
    refine Module.length_eq_add_of_exact (Submodule.mapQ _ _ _ e.ge)
      (Submodule.factor (sup_le_sup_right (span_singleton_le_span_singleton.2 (dvd_pow_self a n.succ_ne_zero)) J))
      (by rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, e, Submodule.mkQ_map_self]) (Submodule.factor_surjective _) fun b => ?_
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨c, j, m, rfl⟩ := mem_span_singleton_sup.1 ((Submodule.Quotient.mk_eq_zero _).1 h)
      exact ⟨Submodule.Quotient.mk c, (Submodule.Quotient.eq _).2 (mem_sup_right (by simpa [mul_comm]))⟩
    · rintro ⟨⟨c⟩, h⟩
      exact h ▸ (Submodule.Quotient.mk_eq_zero _).2 (mem_sup_left (mem_span_singleton.2 ⟨c, rfl⟩))

variable [IsRegularLocalRing R]

private theorem len_map {Q : ℕ} (hQ : Q ≠ 0) (l t : List R) (h : (ofList l ⊔ ofList t).radical = maximalIdeal R)
    (d : (l.length + t.length : ℕ) ≤ (maximalIdeal R).height) :
    len (ofList (l.map (· ^ Q)) ⊔ ofList t) = Q ^ l.length * len (ofList l ⊔ ofList t) := by
  induction l generalizing t with
  | nil => simp
  | cons a l ih =>
    have e : (ofList (l ++ t ++ [a])).radical = maximalIdeal R := by
      rw [← h]; simp only [ofList_append, ofList_cons, ofList_nil, sup_bot_eq]; ac_rfl
    have r := ((isWeaklyRegular_append_iff ..).1 (isWeaklyRegular (fun b m => e.le (le_radical (subset_span m))) (by
      rw [height_eq_inf_minimalPrimes]
      refine le_iInf₂ fun P m => le_trans (le_trans (Nat.cast_le.2 (by simp; omega)) d) (height_mono (e.ge.trans (m.1.1.radical_le_iff.2 m.1.2)))))).2
    rw [isWeaklyRegular_singleton_iff, isSMulRegular_quotient_iff_mem_of_smul_mem] at r
    simp only [smul_eq_mul, mul_top, ofList_append] at r
    have := ih (a ^ Q :: t) (by
      rw [ofList_cons, sup_left_comm, radical_sup, ← span_singleton_pow, radical_pow _ hQ, ← radical_sup, ← h, ofList_cons, sup_assoc])
      (le_trans (Nat.cast_le.2 (by simp; omega)) d)
    simp only [ofList_cons, List.map_cons, sup_assoc, sup_left_comm _ (span {a ^ Q}), len_pow r] at this ⊢
    rw [this, List.length_cons, pow_succ, mul_assoc]

variable (R) in
theorem length_frob (p : ℕ) [hp : Fact p.Prime] [CharDvd R p] (n : ℕ) {d : ℕ} (h : ringKrullDim R = d) :
    Module.length R (R ⧸ (maximalIdeal R).map (frob R p n)) = ((p ^ n) ^ d : ℕ) := by
  obtain ⟨s, card, e⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank (IsNoetherian.noetherian (maximalIdeal R))
  have e : ofList s.toList = maximalIdeal R := by simpa [ofList] using e
  have card : s.card = d := card.trans (mod_cast IsRegularLocalRing.spanFinrank_maximalIdeal.trans h)
  have := len_map (pow_ne_zero n hp.out.ne_zero) s.toList [] (by simpa [e] using IsPrime.radical inferInstance)
    (by simpa [card] using (WithBot.coe_injective (maximalIdeal_height_eq_ringKrullDim.trans h)).ge)
  have one : len (maximalIdeal R) = 1 := Module.length_eq_one_iff.2 (isSimpleModule_iff_isCoatom.2 (maximalIdeal.isMaximal R).1)
  change len _ = _
  rw [← e, map_ofList]
  simpa [e, one, card] using! this

end RamanujanBound.RegularLocal
