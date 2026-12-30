import Gln.Reciprocity.LocalLanglands.Compatibility.Propositions

open NumberField Filter Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace LocalLanglandsTheory.Arch
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction SymmetricPowerDeduction.Loc

def shR (a : SymmetricPowerDeduction.RI × ℝ) : Multiset ℂ := a.1.elim (fun c => {(c.1.toNat : ℂ) + (a.2 + c.2 * I)})
  fun c => {((c.1 : ℕ) : ℂ) / 2 + (a.2 + c.2 * I), ((c.1 : ℕ) : ℂ) / 2 + 1 + (a.2 + c.2 * I)}
def shC (a : ℤ × ℂ) : Multiset ℂ := {(a.1.natAbs : ℂ) / 2 + a.2, (a.1.natAbs : ℂ) / 2 + 1 + a.2}

theorem prod_map_sum {ι : Type} (S : Finset ι) (m : ι → Multiset ℂ) (f : ℂ → ℂ) : ((∑ w ∈ S, m w).map f).prod = ∏ w ∈ S, ((m w).map f).prod := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Multiset.map_add, Multiset.prod_add, ih]

theorem dup (h u s : ℂ) : (Gammaℝ (s + (h + u)))⁻¹ * (Gammaℝ (s + (h + 1 + u)))⁻¹ = (Gammaℂ (s + u + h))⁻¹ := by
  have e1 : s + (h + u) = s + u + h := by ring
  have e2 : s + (h + 1 + u) = s + u + h + 1 := by ring
  rw [e1, e2, ← mul_inv, Gammaℝ_mul_Gammaℝ_add_one]

theorem Gq_pair_eq_gammaComplex_quotient (h : ℕ) (u s : ℂ) (hu : conj u = -u) :
    GammaRealQuotient {(h : ℂ) / 2 + u, (h : ℂ) / 2 + 1 + u} s = (Gammaℂ (s + u + h / 2))⁻¹ / (Gammaℂ (1 - s - u + h / 2))⁻¹ := by
  have h2 : conj ((h : ℂ) / 2) = h / 2 := by rw [map_div₀, map_natCast, map_ofNat]
  simp only [GammaRealQuotient, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton, map_add, map_one, h2, hu]
  rw [div_mul_div_comm, dup, dup, sub_eq_add_neg (1 - s) u]

theorem gC_eq_mul_gammaRealQuotient (a : ℤ × ℂ) (ha : a.2.re = 0) (s : ℂ) : gC a.1 a.2 s = I ^ a.1.natAbs * GammaRealQuotient (shC a) s := by
  rw [shC, Gq_pair_eq_gammaComplex_quotient _ a.2 _ (Complex.ext (by simp [ha]) (by simp)), gC, RankinSelbergTheory.iC, RankinSelbergTheory.iC, mul_div_assoc]

theorem gR_eq_mul_gammaRealQuotient (e : Bool) (u s : ℂ) (hu : conj u = -u) : gR e.toNat u s = I ^ e.toNat * GammaRealQuotient {(e.toNat : ℂ) + u} s := by
  have h : e.toNat % 2 = e.toNat := by cases e <;> rfl
  have e1 : s + ((e.toNat : ℂ) + u) = s + u + e.toNat := by ring
  have e2 : 1 - s + ((e.toNat : ℂ) + -u) = 1 - s - u + e.toNat := by ring
  simp only [GammaRealQuotient, Multiset.map_singleton, Multiset.prod_singleton, map_add, map_natCast, hu, gR, RankinSelbergTheory.iR, h, e1, e2, mul_div_assoc]

theorem gR_mul_gR_eq_mul_gammaRealQuotient (G : St_gamma) (h e : ℕ) (u : ℂ) (hu : conj u = -u) : ∀ᶠ s in codiscrete ℂ,
    gR (h + 1 + e) (u + h / 2) s * gR e (u - h / 2) s = I ^ (h + 1) * GammaRealQuotient {(h : ℂ) / 2 + u, (h : ℂ) / 2 + 1 + u} s := by
  filter_upwards [G.2.2.2 h e u] with s hs
  rw [Gq_pair_eq_gammaComplex_quotient _ _ _ hu, ← mul_div_assoc]
  exact hs

variable {n : ℕ}
def InducingCharacters₂ (β : SymplecticTransfer.Blocks n) (φ : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ) (a : Fin n) : ℕ × ℂ :=
  match φ (β.blk a) with
  | (.inl c, x) => (c.1.toNat, x + c.2 * I)
  | (.inr c, x) => if ∃ b, a < b ∧ β.blk b = β.blk a then ((c.1 : ℕ) + 1 + ε (β.blk a), x + c.2 * I + ((c.1 : ℕ) : ℂ) / 2)
    else (ε (β.blk a), x + c.2 * I - ((c.1 : ℕ) : ℂ) / 2)

theorem realInducingCharacter_eq (β : SymplecticTransfer.Blocks n) (φ ε) : realInducingCharacter β φ ε = fun a => chR (InducingCharacters₂ β φ ε a).1 (InducingCharacters₂ β φ ε a).2 := by
  funext a
  unfold realInducingCharacter InducingCharacters₂
  rcases φ (β.blk a) with ⟨c | c, x⟩
  · rfl
  · by_cases h : ∃ b, a < b ∧ β.blk b = β.blk a
    · simp only [if_pos h]
    · simp only [if_neg h]

theorem two {α : Type} [Fintype α] [LinearOrder α] (h : Fintype.card α = 2) : ∃ p q : α, p < q ∧ ∀ x, x = p ∨ x = q := by
  obtain ⟨p, q, hne, e⟩ := Finset.card_eq_two.1 h
  have k : ∀ x, x = p ∨ x = q := fun x => by
    have := Finset.mem_univ x
    rw [e] at this
    simpa using this
  rcases lt_or_gt_of_ne hne with l | l
  · exact ⟨p, q, l, k⟩
  · exact ⟨q, p, l, fun x => (k x).symm⟩

theorem block (G : St_gamma) (β : SymplecticTransfer.Blocks n) (φ : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε) (j) [Fintype (β.B j)] (hc : Fintype.card (β.B j) = (φ j).1.dim) (ht : (φ j).2 = 0) :
    ∀ᶠ s in codiscrete ℂ, ∏ i : β.B j, gR (InducingCharacters₂ β φ ε i).1 (InducingCharacters₂ β φ ε i).2 s = realEpsilon (φ j).1 0 * GammaRealQuotient (shR (φ j)) s := by
  have hu : ∀ t : ℝ, conj (((0 : ℝ) : ℂ) + t * I) = -(((0 : ℝ) : ℂ) + t * I) := fun t => by simp
  rcases e : φ j with ⟨c | c, x⟩ <;> rw [e] at hc ht <;> obtain rfl : x = 0 := ht
  · refine Eventually.of_forall fun s => ?_
    have k : ∀ i : β.B j, InducingCharacters₂ β φ ε i = (c.1.toNat, ((0 : ℝ) : ℂ) + c.2 * I) := fun i => by
      unfold InducingCharacters₂
      simp only [i.2, e]
    have hc' : Fintype.card (β.B j) = 1 := hc
    simp only [k]
    rw [Finset.prod_const, Finset.card_univ, hc', pow_one, gR_eq_mul_gammaRealQuotient _ _ _ (hu _)]
    rfl
  · obtain ⟨p, q, l, k⟩ := two (α := β.B j) hc
    have hp : InducingCharacters₂ β φ ε p = ((c.1 : ℕ) + 1 + ε j, ((0 : ℝ) : ℂ) + c.2 * I + ((c.1 : ℕ) : ℂ) / 2) := by
      have : ∃ b, p.1 < b ∧ β.blk b = j := ⟨q, l, q.2⟩
      unfold InducingCharacters₂
      simp only [p.2, e, if_pos this]
    have hq : InducingCharacters₂ β φ ε q = (ε j, ((0 : ℝ) : ℂ) + c.2 * I - ((c.1 : ℕ) : ℂ) / 2) := by
      have : ¬ ∃ b, q.1 < b ∧ β.blk b = j := fun ⟨b, h1, h2⟩ => by
        have h3 : q < ⟨b, h2⟩ := h1
        rcases k ⟨b, h2⟩ with h | h <;> rw [h] at h3
        · exact lt_asymm l h3
        · exact lt_irrefl _ h3
      unfold InducingCharacters₂
      simp only [q.2, e, if_neg this]
    have hU : (Finset.univ : Finset (β.B j)) = {p, q} := by
      ext y
      simpa using k y
    filter_upwards [gR_mul_gR_eq_mul_gammaRealQuotient G c.1 (ε j) _ (hu c.2)] with s hs
    rw [hU, Finset.prod_pair l.ne, hp, hq]
    exact hs

theorem blocks (G : St_gamma) (β : SymplecticTransfer.Blocks n) (φ : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε) [∀ j, Fintype (β.B j)] (hc : ∀ j, Fintype.card (β.B j) = (φ j).1.dim) (ht : ∀ j, (φ j).2 = 0) :
    ∀ᶠ s in codiscrete ℂ, ∏ i, gR (InducingCharacters₂ β φ ε i).1 (InducingCharacters₂ β φ ε i).2 s = ∏ j, realEpsilon (φ j).1 0 * GammaRealQuotient (shR (φ j)) s := by
  filter_upwards [eventually_all.2 fun j => block G β φ ε j (hc j) (ht j)] with s hs
  rw [← Fintype.prod_fiberwise β.blk]
  refine Finset.prod_congr rfl fun j _ => ?_
  convert hs j

theorem prod_inv_gammaReal_shR_eq_Linv (a : SymmetricPowerDeduction.RI × ℝ) (s : ℂ) : ((shR a).map fun x => (Gammaℝ (s + x))⁻¹).prod = a.1.RealWeilLFactorInv (s + a.2) := by
  rcases a with ⟨c | c, x⟩
  · simp only [shR, Sum.elim_inl, Multiset.map_singleton, Multiset.prod_singleton, SymmetricPowerDeduction.RI.RealWeilLFactorInv]
    congr 2
    ring
  · simp only [shR, Sum.elim_inr, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton, SymmetricPowerDeduction.RI.RealWeilLFactorInv]
    rw [dup, ← add_assoc]

theorem prod_inv_gammaReal_shC_eq_inv_gammaComplex (a : ℤ × ℂ) (s : ℂ) : ((shC a).map fun x => (Gammaℝ (s + x))⁻¹).prod = (Gammaℂ (s + a.2 + (a.1.natAbs : ℂ) / 2))⁻¹ := by
  simp only [shC, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton]
  rw [dup]

theorem re_pair (h : ℕ) (u x : ℂ) (hu : u.re = 0) (hx : x ∈ ({(h : ℂ) / 2 + u, (h : ℂ) / 2 + 1 + u} : Multiset ℂ)) : 0 ≤ x.re := by
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp [hu] <;> positivity

theorem re_R (a : SymmetricPowerDeduction.RI × ℝ) (ha : a.2 = 0) (x : ℂ) (hx : x ∈ shR a) : 0 ≤ x.re := by
  rcases a with ⟨c | c, y⟩ <;> obtain rfl : y = 0 := ha
  · obtain rfl := Multiset.mem_singleton.1 hx
    simp
  · exact re_pair c.1 (((0 : ℝ) : ℂ) + c.2 * I) x (by simp) hx

end LocalLanglandsTheory.Arch
