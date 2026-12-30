import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.GeometricSums
open scoped Classical
noncomputable section
namespace NormFunctor.EsymmOfInverses

theorem esymm_cons {K : Type} [CommRing K] (a : K) (s : Multiset K) (k : ℕ) :
    (a ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + a * s.esymm k := by
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_map, Multiset.prod_cons,
    Multiset.sum_map_mul_left]

theorem esymm_card {K : Type} [CommRing K] (s : Multiset K) : s.esymm (Multiset.card s) = s.prod := by
  simp [Multiset.esymm, Multiset.powersetCard_self]

theorem esymm_zero' {K : Type} [CommRing K] (s : Multiset K) : s.esymm 0 = 1 := by
  simp [Multiset.esymm]

theorem esymm_big {K : Type} [CommRing K] (s : Multiset K) {k : ℕ} (h : Multiset.card s < k) : s.esymm k = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty _ h]

theorem esymm_inv {K : Type} [Field K] (s : Multiset K) (h0 : (0 : K) ∉ s) :
    ∀ k ≤ Multiset.card s, (s.map (·⁻¹)).esymm k * s.prod = s.esymm (Multiset.card s - k) := by
  induction s using Multiset.induction_on with
  | empty => intro k hk; simp at hk; subst hk; simp [esymm_zero']
  | cons a s ih =>
    have ha : a ≠ 0 := fun e => h0 (e ▸ Multiset.mem_cons_self _ _)
    have hs : (0 : K) ∉ s := fun e => h0 (Multiset.mem_cons_of_mem e)
    intro k hk
    rw [Multiset.card_cons] at hk ⊢
    rcases k with _ | j
    · rw [Nat.sub_zero, ← Multiset.card_cons, esymm_card, esymm_zero', one_mul]
    · rw [Multiset.map_cons, esymm_cons]
      have e1 := ih hs j (by omega)
      rcases Nat.lt_or_ge j (Multiset.card s) with hj | hj
      · have e2 := ih hs (j + 1) hj
        obtain ⟨r, hr⟩ : ∃ r, Multiset.card s - j = r + 1 := ⟨Multiset.card s - j - 1, by omega⟩
        have e3 : Multiset.card s + 1 - (j + 1) = r + 1 := by omega
        have e4 : Multiset.card s - (j + 1) = r := by omega
        rw [e3, esymm_cons, ← hr, Multiset.prod_cons]
        rw [e4] at e2
        calc _ = a * ((s.map (·⁻¹)).esymm (j + 1) * s.prod) + (a⁻¹ * a) * ((s.map (·⁻¹)).esymm j * s.prod) := by ring
          _ = _ := by rw [e2, e1, inv_mul_cancel₀ ha, one_mul]; ring
      · have hj' : j = Multiset.card s := by omega
        subst hj'
        rw [esymm_big _ (by simp), zero_add, Nat.sub_self, Multiset.prod_cons, esymm_zero']
        rw [Nat.sub_self, esymm_zero'] at e1
        calc _ = (a⁻¹ * a) * ((s.map (·⁻¹)).esymm (Multiset.card s) * s.prod) := by ring
          _ = _ := by rw [e1, inv_mul_cancel₀ ha, one_mul]

variable {E : Type} [Field E] [NumberField E]

theorem ev_zero (w : AdelicSymplecticBasics.Pl E) (m : ℕ) (s : Multiset ℂ) : UnitaryTraceFormula.ev w m 0 s = 1 := by
  simp [UnitaryTraceFormula.ev, esymm_zero']

theorem ev_top (w : AdelicSymplecticBasics.Pl E) {m : ℕ} (s : Multiset ℂ) (hc : Multiset.card s = m) : UnitaryTraceFormula.ev w m m s = s.prod := by
  have ep : s.esymm m = s.prod := hc ▸ esymm_card s
  simp [UnitaryTraceFormula.ev, ep]

theorem ev_inv (w : AdelicSymplecticBasics.Pl E) {m k : ℕ} (s : Multiset ℂ) (hc : Multiset.card s = m) (h0 : (0 : ℂ) ∉ s) (hk : k ≤ m) :
    UnitaryTraceFormula.ev w m k (s.map (·⁻¹)) = UnitaryTraceFormula.ev w m (m - k) s / UnitaryTraceFormula.ev w m m s := by
  have e := esymm_inv s h0 k (hc ▸ hk)
  rw [hc] at e
  have hp : s.prod ≠ 0 := Multiset.prod_ne_zero h0
  rw [ev_top w s hc, eq_div_iff hp]
  simp only [UnitaryTraceFormula.ev]
  rw [Nat.sub_sub_self hk, mul_comm (m - k) k, mul_assoc, e]
end NormFunctor.EsymmOfInverses
