import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.InvariantsOrbit

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian Polynomial

theorem exists_invariant_relation {T H : Type*} [CommRing T] [IsDomain T] [CharZero T] [Group H] [Fintype H]
    [MulSemiringAction H T] (u : Fin (Fintype.card H + 1) → T) :
    ∃ c : Fin (Fintype.card H + 1) → T, (∀ i (h : H), h • c i = c i) ∧ ∑ i, c i * u i = 0 ∧ ∃ i, c i ≠ 0 := by
  classical
  have dep : ¬ LinearIndependent T fun i (h : H) => h • u i := fun li => by
    simpa using li.fintype_card_le_finrank
  obtain ⟨c, hc, i₀, h₀⟩ := Fintype.not_linearIndependent_iff.1 dep
  let m : T := ∏ h ∈ Finset.univ.erase (1 : H), h • c i₀
  have hm : m * c i₀ = ∏ h : H, h • c i₀ := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (1 : H)), one_smul]
  refine ⟨fun i => ∑ h : H, h • (m * c i), fun i h => ?_, ?_, i₀, ?_⟩
  · rw [Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun h' => by rw [smul_smul, Equiv.coe_mulLeft]
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun h _ => ?_
    have h1 : ∑ i, c i * h⁻¹ • u i = 0 := by simpa using congrFun hc h⁻¹
    have h2 : h • (m * ∑ i, c i * h⁻¹ • u i) = 0 := by rw [h1, mul_zero, smul_zero]
    simpa only [Finset.mul_sum, Finset.smul_sum, smul_mul', smul_inv_smul, mul_assoc] using h2
  · simp only [hm, Finset.smul_prod_perm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Finset.prod_ne_zero_iff.2 fun h _ => ?_)
    exact (smul_ne_zero_iff_ne h).2 h₀

theorem exists_relation_tower {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [IsDomain T] (φ : R →+* S)
    (ψ : S →+* T) (hφ : Function.Injective φ) (hψ : Function.Injective ψ) {d n : ℕ}
    (hd : ∀ u : Fin (d + 1) → S, ∃ c : Fin (d + 1) → R, ∑ i, φ (c i) * u i = 0 ∧ ∃ i, c i ≠ 0)
    (hn : ∀ u : Fin (n + 1) → T, ∃ c : Fin (n + 1) → S, ∑ i, ψ (c i) * u i = 0 ∧ ∃ i, c i ≠ 0)
    (u : Fin (d * n + 1) → T) : ∃ c : Fin (d * n + 1) → R, ∑ i, ψ (φ (c i)) * u i = 0 ∧ ∃ i, c i ≠ 0 := by
  have : IsDomain S := hψ.isDomain
  have : IsDomain R := hφ.isDomain
  algebraize [φ, ψ, ψ.comp φ]
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 hφ
  have : FaithfulSMul S T := (faithfulSMul_iff_algebraMap_injective S T).2 hψ
  have r1 : Module.rank R S < (d + 1 : ℕ) := not_le.1 fun h => by
    obtain ⟨v, hv⟩ := Module.le_rank_iff.1 h
    exact Fintype.not_linearIndependent_iff.2 (hd v) hv
  have r2 : Module.rank S T < (n + 1 : ℕ) := not_le.1 fun h => by
    obtain ⟨v, hv⟩ := Module.le_rank_iff.1 h
    exact Fintype.not_linearIndependent_iff.2 (hn v) hv
  have p1 : 0 < Module.rank R S := rank_pos
  have p2 : 0 < Module.rank S T := rank_pos
  obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.1 (r1.trans Cardinal.natCast_lt_aleph0)
  obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.1 (r2.trans Cardinal.natCast_lt_aleph0)
  have tower := Module.finrank_mul_finrank' (R := R) (S := S) T
  simp only [Module.finrank, ha, hb, Cardinal.toNat_natCast] at tower
  rw [ha] at r1 p1
  rw [hb] at r2 p2
  have a1 : a ≤ d := Nat.lt_succ_iff.1 (by exact_mod_cast r1)
  have b1 : b ≤ n := Nat.lt_succ_iff.1 (by exact_mod_cast r2)
  have a0 : 0 < a := by exact_mod_cast p1
  have b0 : 0 < b := by exact_mod_cast p2
  have e : Module.rank R T = (a * b : ℕ) := (Cardinal.toNat_eq_iff (mul_pos a0 b0).ne').1 tower.symm
  refine Fintype.not_linearIndependent_iff.1 fun li : LinearIndependent R u => ?_
  have h := Module.le_rank_iff.2 ⟨u, li⟩
  rw [e, Nat.cast_le] at h
  have := Nat.mul_le_mul a1 b1
  omega

theorem exists_relation_subalgebra {k R A : Type} [CommRing k] [CommRing R] [CommRing A] [IsDomain A] [Algebra k R]
    [Algebra k A] (φ : R →ₐ[k] A) (hφ : Function.Injective φ) {S T : Subalgebra k A} (hS : ∀ P, φ P ∈ S) (hT : S ≤ T)
    {d n : ℕ} (hd : ∀ u : Fin (d + 1) → S, ∃ c : Fin (d + 1) → R, c ≠ 0 ∧ ∑ i, φ (c i) * (u i : A) = 0)
    (hn : ∀ u : Fin (n + 1) → T, ∃ c : Fin (n + 1) → S, ∑ i, (c i : A) * u i = 0 ∧ ∃ i, c i ≠ 0)
    (u : Fin (d * n + 1) → T) : ∃ c : Fin (d * n + 1) → R, c ≠ 0 ∧ ∑ i, φ (c i) * (u i : A) = 0 := by
  obtain ⟨c, hc, hi⟩ := exists_relation_tower (φ.codRestrict S hS).toRingHom (Subalgebra.inclusion hT).toRingHom
    (fun P Q h => hφ (congrArg Subtype.val h)) (Subalgebra.inclusion_injective hT) (d := d) (n := n)
    (fun v => by
      obtain ⟨P, h0, hP⟩ := hd v
      exact ⟨P, Subtype.ext (by simpa using hP), Function.ne_iff.1 h0⟩)
    (fun v => by
      obtain ⟨c, h1, h2⟩ := hn v
      exact ⟨c, Subtype.ext (by simpa using h1), h2⟩) u
  exact ⟨c, Function.ne_iff.2 hi, by simpa using congrArg T.val hc⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {g r : ℕ}

theorem card_deckGroup (j : ℕ) : Fintype.card (DeckGroup ℓ g j) = (ℓ ^ j) ^ (2 * g) := by
  rw [Fintype.card_multiplicative, Fintype.card_fun, ZMod.card, Fintype.card_sum, Fintype.card_fin, two_mul]

theorem Generic'.exists_relation_level_zero {C : Tower ℓ g r} {d : ℕ} {δ : Qbar[X]} (G : Generic' C d δ) (j : ℕ) {n : ℕ}
    (hn : Fintype.card (DeckGroup ℓ g j) = n) (v : Fin (n + 1) → C.level j) :
    ∃ c : Fin (n + 1) → C.level 0, ∑ i, (c i : C.A) * v i = 0 ∧ ∃ i, c i ≠ 0 := by
  subst hn
  let _ := G.deckAction j
  have := G.domain
  have : CharZero (C.level j) := charZero_of_injective_algebraMap (algebraMap Qbar _).injective
  obtain ⟨c, h1, h2, i, h3⟩ := exists_invariant_relation (H := DeckGroup ℓ g j) v
  refine ⟨fun i => ⟨c i, G.mem_level_zero (c i).2 fun b => congrArg Subtype.val (h1 i b)⟩, ?_, i, fun h => h3 ?_⟩
  · simpa using congrArg (C.level j).val h2
  · have h' : (c i : C.A) = 0 := congrArg Subtype.val h
    exact Subtype.ext h'

theorem Generic'.aeval_injective {C : Tower ℓ g r} {d : ℕ} {δ : Qbar[X]} (G : Generic' C d δ) :
    Function.Injective (aeval (R := Qbar) C.t) := fun P Q h => by
  have h' := congrArg C.taylor h
  rw [G.taylor_aeval, G.taylor_aeval] at h'
  exact Polynomial.coe_injective Qbar h'

variable (ℓ g r)

theorem lRank : ArtinFixedFieldRankBound ℓ g r := fun C _ _ G j u =>
  have := G.domain
  exists_relation_subalgebra (aeval (R := Qbar) C.t) G.aeval_injective
    (fun P => Tower.mem_level.2 fun _ => G.deck_aeval _ P) (Tower.level_mono (Nat.zero_le j)) G.rank
    (G.exists_relation_level_zero j (card_deckGroup j)) u

end AbelianMotives.ClassicalResults₂.Curves
