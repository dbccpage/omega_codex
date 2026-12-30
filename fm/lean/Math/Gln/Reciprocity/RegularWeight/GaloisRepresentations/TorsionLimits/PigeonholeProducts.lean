import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Multiset.Powerset
import Mathlib.Tactic

namespace Classicality
namespace MultisetProductPigeonhole

theorem split_le {α : Type*} [DecidableEq α] {c s t : Multiset α} (h : c ≤ s + t) :
    ∃ c₁ c₂, c₁ ≤ s ∧ c₂ ≤ t ∧ c = c₁ + c₂ := by
  refine ⟨c ∩ s, c - c ∩ s, Multiset.inter_le_right, ?_, (add_tsub_cancel_of_le Multiset.inter_le_left).symm⟩
  rw [Multiset.le_iff_count] at h ⊢
  intro x
  have := h x
  rw [Multiset.count_add] at this
  rw [Multiset.count_sub, Multiset.count_inter]
  omega

theorem le_map_mul {K : Type*} [Field K] {x : K} (hx : x ≠ 0) {d b : Multiset K} (h : d ≤ b.map (· * x)) :
    ∃ b₂, b₂ ≤ b ∧ d = b₂.map (· * x) := by
  have hid : ∀ t : Multiset K, (t.map (· * x)).map (· * x⁻¹) = t ∧ (t.map (· * x⁻¹)).map (· * x) = t := by
    intro t
    simp only [Multiset.map_map]
    constructor
    · conv_rhs => rw [← Multiset.map_id t]
      exact Multiset.map_congr rfl fun y _ => by simp [hx]
    · conv_rhs => rw [← Multiset.map_id t]
      exact Multiset.map_congr rfl fun y _ => by simp [hx]
  refine ⟨d.map (· * x⁻¹), ?_, (hid d).2.symm⟩
  have := Multiset.map_le_map (f := (· * x⁻¹)) h
  rwa [(hid b).1] at this

theorem prod_map_mul_const {K : Type*} [CommMonoid K] (x : K) (s : Multiset K) :
    (s.map (· * x)).prod = s.prod * x ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih, pow_succ]
    simp only [mul_assoc, mul_comm, mul_left_comm]

def pairs {K : Type*} (m : ℕ) (a b : Multiset K) : Multiset (Multiset K × Multiset K) :=
  (Finset.antidiagonal m).val.bind fun ij => Multiset.powersetCard ij.1 a ×ˢ Multiset.powersetCard ij.2 b

theorem mem_pairs {K : Type*} {m : ℕ} {a b : Multiset K} {p : Multiset K × Multiset K}
    (h1 : p.1 ≤ a) (h2 : p.2 ≤ b) (hc : Multiset.card p.1 + Multiset.card p.2 = m) : p ∈ pairs m a b := by
  rw [pairs, Multiset.mem_bind]
  exact ⟨(Multiset.card p.1, Multiset.card p.2), Finset.mem_val.mpr (Finset.mem_antidiagonal.mpr hc),
    Multiset.mem_product.mpr ⟨Multiset.mem_powersetCard.mpr ⟨h1, rfl⟩, Multiset.mem_powersetCard.mpr ⟨h2, rfl⟩⟩⟩

theorem card_pairs {K : Type*} (m : ℕ) (a b : Multiset K) (ha : Multiset.card a = m)
    (hb : Multiset.card b = m) : Multiset.card (pairs m a b) = (2 * m).choose m := by
  rw [pairs, Multiset.card_bind, two_mul, Nat.add_choose_eq]
  simp only [Function.comp_def, Multiset.card_product, Multiset.card_powersetCard, ha, hb]
  rfl

theorem pigeonhole_prod_eq (K : Type*) [Field K] (m l₂ : ℕ) (a b : Multiset K) (ζ ω : K) (hl : l₂.Prime)
    (hch : (2 * m).choose m ≤ l₂) (hml : m < l₂) (hζ : IsPrimitiveRoot ζ l₂) (ha : Multiset.card a = m)
    (hb : Multiset.card b = m) (hb0 : (0 : K) ∉ b) (ha0 : (0 : K) ∉ a)
    (H : ∀ e : ℕ, ∃ c : Multiset K, Multiset.card c = m ∧ c ≤ a + b.map (· * ζ ^ e) ∧ c.prod = ω) :
    ω = a.prod := by
  classical
  by_contra hω
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hl.ne_zero
  have key : ∀ e : ℕ, ∃ p : Multiset K × Multiset K, p.1 ≤ a ∧ p.2 ≤ b ∧
      Multiset.card p.1 + Multiset.card p.2 = m ∧ p ≠ (a, 0) ∧
      p.1.prod * p.2.prod * ζ ^ (e * Multiset.card p.2) = ω := by
    intro e
    obtain ⟨c, hc, hcle, hcp⟩ := H e
    obtain ⟨c₁, c₂, h₁, h₂, rfl⟩ := split_le hcle
    obtain ⟨b₂, hb₂, rfl⟩ := le_map_mul (pow_ne_zero e hζ0) h₂
    refine ⟨(c₁, b₂), h₁, hb₂, by simpa using hc, ?_, ?_⟩
    · intro hp
      simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact hω (by simpa using hcp.symm)
    · rw [← hcp, Multiset.prod_add, prod_map_mul_const, pow_mul, mul_assoc]
  choose f hf using key
  have hinj : Set.InjOn f (Finset.range l₂) := by
    intro e he e' he' hee
    simp only [Finset.coe_range, Set.mem_Iio] at he he'
    obtain ⟨h1, h2, hc, hne, hp⟩ := hf e
    obtain ⟨-, -, -, -, hp'⟩ := hf e'
    rw [hee] at h1 h2 hc hne hp
    have hk0 : Multiset.card (f e').2 ≠ 0 := by
      intro hk
      apply hne
      have e2 : (f e').2 = 0 := Multiset.card_eq_zero.mp hk
      have e1 : (f e').1 = a := Multiset.eq_of_le_of_card_le h1 (by omega)
      exact Prod.ext e1 e2
    have hprod0 : (f e').1.prod * (f e').2.prod ≠ 0 :=
      mul_ne_zero (Multiset.prod_ne_zero fun h => ha0 (Multiset.mem_of_le h1 h))
        (Multiset.prod_ne_zero fun h => hb0 (Multiset.mem_of_le h2 h))
    have hpow := mul_left_cancel₀ hprod0 (hp.trans hp'.symm)
    generalize Multiset.card (f e').2 = k at hk0 hc hpow
    have h3 : ζ ^ ((e * k : ℕ) : ℤ) = ζ ^ ((e' * k : ℕ) : ℤ) := by simp only [zpow_natCast, hpow]
    have h4 : ζ ^ (((e * k : ℕ) : ℤ) - ((e' * k : ℕ) : ℤ)) = 1 := by
      rw [zpow_sub₀ hζ0, h3, div_self (zpow_ne_zero _ hζ0)]
    rw [hζ.zpow_eq_one_iff_dvd] at h4
    push_cast at h4
    rw [← sub_mul] at h4
    rcases (Nat.prime_iff_prime_int.mp hl).dvd_or_dvd h4 with h5 | h5
    · have := Int.eq_zero_of_abs_lt_dvd h5 (by rw [abs_lt]; omega)
      omega
    · have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp h5)
      omega
  have hmaps : ∀ e ∈ Finset.range l₂, f e ∈ (pairs m a b).toFinset.erase (a, 0) := by
    intro e he
    obtain ⟨h1, h2, hc, hne, -⟩ := hf e
    exact Finset.mem_erase.mpr ⟨hne, Multiset.mem_toFinset.mpr (mem_pairs h1 h2 hc)⟩
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  have hmem : (a, (0 : Multiset K)) ∈ (pairs m a b).toFinset :=
    Multiset.mem_toFinset.mpr (mem_pairs (p := (a, 0)) le_rfl (Multiset.zero_le _) (by simp [ha]))
  rw [Finset.card_range, Finset.card_erase_of_mem hmem] at hcard
  have h6 := Multiset.toFinset_card_le (pairs m a b)
  rw [card_pairs m a b ha hb] at h6
  have h7 : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  omega

end MultisetProductPigeonhole
end Classicality
