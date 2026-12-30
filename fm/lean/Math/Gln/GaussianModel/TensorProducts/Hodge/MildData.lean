import Gln.GaussianModel.TensorProducts.Hodge.Comparison
import Gln.GaussianModel.TensorProducts.Base.Separation

noncomputable section
namespace GaussianTensorProducts.Hodge
open Grand Grand.𝔸 Grand.Limit Real Filter Theory Finset

variable {I P ι J : Type} {n : I → ℕ} [Fintype I] [Setting I n P] [Fintype J] {R : ι → ℝ} {F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ} {ρ r : ℝ} {N q C a : ℕ}
  {β : ∀ k, GaussianFoundations.Ideles.Place ℚ → Fin (n k) → ℂ}

open Classical in
def badPrimes (N q C : ℕ) (r : ℝ) : Finset ℕ := {a ∈ Iic ⌊6 * N + big r ^ C⌋₊ | a.Prime ∧ a ∉ goodPrimes N q C r}

theorem mem_goodPrimes (ne : N ≠ 0) (l : 6 * N + big r ^ C < a) : a ∈ goodPrimes N q C r :=
  ⟨Nat.not_dvd_of_pos_of_lt (by omega) (by rify; linarith [pow_pos (big_pos r) C]), .inr (by linarith [N.cast_nonneg (α := ℝ)])⟩

theorem badPrimes_le (m : a ∈ badPrimes N q C r) : a.Prime ∧ a ≤ 6 * N + big r ^ C ∧ a ∉ goodPrimes N q C r := by
  have := big_pos r
  simp only [badPrimes, mem_filter, mem_Iic] at m
  exact ⟨m.2.1, (Nat.le_floor_iff (by positivity)).1 m.1, m.2.2⟩

theorem mem_badPrimes (ne : N ≠ 0) (pr : a.Prime) (m : a ∉ goodPrimes N q C r) : a ∈ badPrimes N q C r := by
  simp only [badPrimes, mem_filter, mem_Iic]
  exact ⟨Nat.le_floor (le_of_not_gt (mt (mem_goodPrimes ne) m)), pr, m⟩

variable (P) in
abbrev places (N q C : ℕ) (R : ι → ℝ) (i : ι) : Set P := placesOver (goodPrimes N q C (R i))

theorem places_le (i) : places P N q C R i ⊆ placesOver {q | ¬q ∣ 6 * N} := over_mono fun _ => And.left

variable (P) in
structure Fixed (F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ) (β : ∀ k, GaussianFoundations.Ideles.Place ℚ → Fin (n k) → ℂ) (ρ : ℝ) (N q C : ℕ) : Prop where
  vector (k) : IsVector N (β k) (F k)
  pos : 0 < ρ
  small : ρ ≤ 1 / 10
  killed (k) {ι : Type} {R α : ι → ℝ} : (Bounded R fun i => exp |α i|) → ∀ᶠ B in wide R, ∀ᶠ Q in wide R, ∀ {𝒯 : Theory R P} {y},
    (∀ i, 𝒯.good i ⊆ places P N q C R i) → 𝒯.Ready (fun _ => chain k) Q y → (𝒯.Slim fun i => strip ρ (α i)) →
      ∃ x E, Killed 𝒯 F ρ B α k x E ∧ 𝒯.Slim fun i p => y i p - x i p

variable (P) in
theorem exists_fixed (v : ∀ k, IsVector N (β k) (F k)) (r : 0 < ρ) (r' : ρ ≤ 1 / 10) (prime : q.Prime) (out : ¬q ∣ N) : ∃ C, Fixed P F β ρ N q C :=
  (eventually_all.2 fun k => exists_killed (P := P) (v k) r r' prime out).exists.imp fun _ h => ⟨v, r, r', h⟩

variable (f : Fixed P F β ρ N q C)
include f

theorem Fixed.eighth : ρ ≤ 1 / 8 := by linarith [f.small]

theorem Fixed.cycles {α : J → ι → ℝ} (b : ∀ j, Bounded R fun i => exp |α j i|) : ∃ B, Bounded R B ∧ ∀ᶠ Q in wide R, ∀ {A : Type} [Fintype A] {D : I → A → Datum P ι} {H} (a),
    IsHodge R (places P N q C R) Q D H → (∀ k b i p, z p = 0 → (D k a).x i p ≤ (D k b).x i p) → ∀ j, ∃ x E,
      (∀ k i, ∀ p ∈ places P N q C R i, x k i p ≤ (D k a).x i p) ∧ ∀ᶠ L in wide R, ∀ {r},
        letI 𝒮 : Theory R P := ⟨places P N q C R, H, r⟩; (𝒮.HasVerticalGraphs fun i => log (big (L i))) → Cycles 𝒮 F ρ B (α j) x E := by
  have := Factors.neZero P
  obtain ⟨B, bB, -, h⟩ := exists_wide (eventually_all.2 fun j => eventually_all.2 fun k => f.killed k (b j))
  obtain ⟨Q₀, bQ, one, h⟩ := exists_wide (eventually_all.2 fun j => eventually_all.2 (h j))
  refine ⟨B, bB, ?_⟩
  filter_upwards [wide_ge (bQ.add (.const 1)), eventually_all.2 fun k => wide_clears (n k) bB] with Q l clears A _ D H a d le j
  obtain ⟨L, bL, -, ready, strip⟩ := exists_wide ((eventually_all.2 fun k => (d.datum k a).ready (obeying (𝒯 := bare R (places P N q C R)) places_le k)).and
    (wide_strip (b j) (2 * ρ)))
  have roofed := plain_roofed (G := places P N q C R) (H := H) places_le bL
  have good {r} : Theory.Good (R := R) ⟨places P N q C R, H, r⟩ H := Cvx.good_hodge d.cvx
  choose x E killed slim using fun k => h j k (𝒯 := plain R _ H L) (fun _ => subset_rfl)
    (ready k rfl roofed (d.good (𝒯 := plain R _ H L) places_le good k a) bQ fun i => ⟨one_pos.trans_le (one i), l i⟩) (roofed.slim_strip_of_le f.pos strip)
  have early (k i p m) := sub_nonneg.1 ((slim k).nonneg i p m)
  refine ⟨x, E, early, ?_⟩
  filter_upwards [(d.splits (𝒯 := plain R _ H L) places_le good clears (killed · |>.weighs) fun k b i p m => (early k i p m).trans (le k b i p (z_of_over m))).cycles
    killed places_le f.pos f.eighth (b j), wide_top (P := P) bL] with L' c top r roofed
  exact c ⟨fun _ => subset_rfl, (top _).trans roofed.vertical, good⟩ rfl roofed

variable (R) in
structure Mild (f : Fixed P F β ρ N q C) (α : J → ℝ) where
  (B Q L : ι → ℝ)
  D : I → Datum P ι
  H : ι → P → ℝ
  (x E : J → I → ι → P → ℝ)
  hodge : IsHodge R (places P N q C R) Q (fun k (_ : Unit) => D k) H
  clears (k) : Clears (n k) R B Q
  bB : Bounded R B
  bL : Bounded R L
  range (j i) : |α j| + 2 * ρ ≤ log (big (L i))
  le (j k i) : ∀ p ∈ places P N q C R i, x j k i p ≤ (D k).x i p
  cycles (j) : Cycles (plain R (places P N q C R) H L) F ρ B (fun _ => α j) (x j) (E j)

theorem Fixed.nonempty_mild (R : ι → ℝ) (α : J → ℝ) : Nonempty (Mild R f α) := by
  have := Factors.neZero P
  obtain ⟨B, bB, h⟩ := f.cycles (R := R) (α := fun j _ => α j) fun _ => .const _
  obtain ⟨Q, bQ, one, h, clears⟩ := exists_wide (h.and (eventually_all.2 fun k => wide_clears (n k) bB))
  choose D d using fun k => exists_datum (chains P k) bQ one
  obtain ⟨H, d⟩ := exists_hodge (G := places P N q C R) places_le fun k (_ : Unit) => d k
  choose x E le c using h () d fun _ _ _ _ _ => le_rfl
  obtain ⟨L, bL, -, c⟩ := exists_wide (eventually_all.2 fun j => (c j).and (wide_strip (α := fun _ => α j) (.const _) (2 * ρ)))
  exact ⟨B, Q, L, D, H, x, E, d, clears, bB, bL, (c · |>.2), le, fun j => (c j).1 (plain_roofed places_le bL)⟩

namespace Mild
variable [Nonempty I] {f} {α : J → ℝ} (m : Mild R f α) {χ : J → ι → ℝ → ℂ}

abbrev theory : Theory R P := plain R (places P N q C R) m.H m.L

theorem roofed : m.theory.HasVerticalGraphs fun i => log (big (m.L i)) := plain_roofed places_le m.bL

@[simps ϑ B tube X] def seed (pr : ∀ j, IsProfile R (fun _ => α j) (χ j)) : m.theory.Seed J where
  ϑ j _ p := strip ρ (α j) p / 2
  B j i p := actual ρ (α j) (badPrimes N q C (R i)) p / 2
  tube j i := core F ρ (R i) (α j)
  X j i := cycleAt ρ (α j) (χ j i) (product R (fun _ => α j) (m.x j) (m.E j) F ρ i)
  convex := m.hodge.convex
  size := m.hodge.size
  cycle j := (m.cycles j).isCycle (pr j)
    (m.roofed.actual_band_of_bounded_primes (Q := fun i => 6 * N + big (R i) ^ C) f.pos (m.range j) (by bounded) fun _ _ h => (badPrimes_le h).imp_right And.left)
    (fun _ => actual_nonneg) (fun _ _ => actual_of_good f.pos fun _ h => (badPrimes_le h).imp_right And.right) (actual_linear P (α j) R f.pos _)
  flat j := ((m.roofed.null_strip f.pos (m.range j) (under f.pos f.eighth (m.cycles j).slim).slim
    fun _ _ _ h => (z_eq_zero_of_band_ne_zero (div_ne_zero_iff.1 h).1).2).smul (Bounded.const 2⁻¹).ofReal).congr fun _ => by simp only [div_eq_inv_mul, divisor_const_mul, mul_smul_comm]
  legs := ⟨_, .const 0, fun _ _ _ _ pr _ a b => (actual_legs f.pos pr (by simpa using b)).1 a⟩
  large := ⟨fun i => 6 * N + big (R i) ^ C + 1, by bounded, fun _ _ a pr l pos =>
    ⟨a, mem_goodPrimes (f.vector (Classical.arbitrary I)).level_ne (by linarith), pr, pos⟩⟩
  K := I × Bool
  killer j := annihilatingDivisors R m.B (m.x j)
  good j a := have := Factors.neZero P; good_killer ((m.cycles j).killed a.1).weighs.ends a.2
  kills j a := (m.cycles j).null (pr j) (kills (m.cycles j).killed a)
  ratio i := 2 * (4 * log (big (m.L i)) + 5)
  bounded := by have := m.bL.big.log fun _ => one_le_big _; bounded

end Mild

end GaussianTensorProducts.Hodge
