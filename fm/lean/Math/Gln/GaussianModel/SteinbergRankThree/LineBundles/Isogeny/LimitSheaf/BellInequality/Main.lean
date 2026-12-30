import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.BellInequality.Comparison
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.BellInequality.Mixture
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.BellInequality.Taylor
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.BellInequality.FiniteTests
namespace SteinbergRankThree.Isogeny.Limit
open Finset Bell
open scoped UpperHalfPlane Nat
variable (R H : Type) [Ring R] [Algebra ℂ R] [HasDim R] [AddCommGroup H] [Module R H] [Module ℂ H] [IsScalarTower ℂ R H] (τ : Bool → ℍ)
  {ι : Type} [Fintype ι]

theorem Bell.exists_test (e : Bool ↪ ι) : ∃ C ≥ (0 : ℝ), ∀ {k ν T : ℕ} {z : Bool → Fin (8 * ((2 * k)! * k)) → ℂ} (ap : ∀ f, Apart (τ f) (z f))
    {g : Bool → Matrix ι ι ℝ} {M : Bool → Matrix ι ι ℤ}, 1000 ≤ k → 0 < ν → T = (2 * k)! * k * ν ^ 2 → (∀ f i j, |M f i j - g f i j| ≤ 1) →
      ∃ E : Entries _, size g ≤ T / 100 → Exceeds e T (8 * T / k) M ((E.test ap).probe ν).a ((E.test ap).probe ν).b ((E.test ap).probe ν).c ∧
        poly e T g ≤ ν ^ 8 * (E.test ap).bound + C * T ^ 4 / k := by
  obtain ⟨C, hC, lip⟩ := exists_lipschitz
  refine ⟨7 * C, by positivity, fun {k ν T z} ap {g M} hk hν eT near => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (2 * k)! * ν ^ 2 := ⟨_, rfl⟩
  have hT : T = k * u := by simp [eT, hu]; ring
  by_cases good : size g ≤ T / 100
  swap
  · have l (_ : Bool) : |(0 : ℝ)| ≤ T / 100 := by rw [abs_zero]; positivity
    exact (exists_entries hk hν hu hT l l l).imp fun _ _ h => (good h).elim
  have two : 2 ≤ u := by
    rw [hu]; norm_cast
    exact le_mul_of_le_of_one_le (le_trans (by omega) (2 * k).self_le_factorial) (pow_pos hν 2)
  have large : 1000 * u ≤ T := by rw [hT]; gcongr; exact_mod_cast hk
  have : (k : ℝ) ≠ 0 := by positivity
  have l (f i j) := (abs_entry_le g f (e i) (e j)).trans good
  obtain ⟨E, hE⟩ := exists_entries hk hν hu hT (fun f => l f f f) (fun f => l f true false) fun f => l f (!f) (!f)
  refine ⟨E, fun _ => ⟨fun f => ?_, ?_⟩⟩
  · obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ := hE f
    have n (i j) := abs_le.1 (near f (e i) (e j))
    rw [show 8 * (T : ℝ) / k = 8 * u by rw [hT]; field_simp]
    simp only [← Int.cast_le (R := ℝ)]
    push_cast
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [n f f, n true false, n (!f) (!f)]
  · refine (lip (T := T) (δ := 7 * u) ![fun f => g f (e f) (e f), fun f => g f (e true) (e false), fun f => g f (e !f) (e !f)]
      ![fun f => ν ^ 2 * E.a f - T, fun f => 2 * ν ^ 2 * E.b f - 2 * T, fun f => ν ^ 2 * E.c f - 5 * T] (by linarith) (by linarith) ?_ ?_).trans_eq ?_
    · intro i f
      fin_cases i <;> exact (l _ _ _).trans (by linarith)
    · intro i f
      obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ := hE f
      fin_cases i <;> change |_ - _ - g f _ _| ≤ _ <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    · congr 1
      · have d (f) : (E.a f * (8 * ((2 * k)! * k) - E.e f) : ℝ) = E.a f * (8 * ((2 * k)! * k) - E.c f) + 4 * E.b f ^ 2 := by
          have := E.det f; rify at this; linarith
        simp only [Test.bound]
        push_cast
        simp only [d, form, Fintype.sum_bool, Fintype.prod_bool, hT, hu,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring
      · rw [hT]; field_simp

variable [DecidableEq ι]

theorem exists_bell_tests (e : Bool ↪ ι) : ∃ (C : ℝ) (𝒮 : Finset (ι → ℤ)), ∀ η > (0 : ℝ), ∃ m > (0 : ℕ), ∃ 𝒯 : Finset (Test τ),
    ∀ {N P Q} {S : Stage R H τ N Q} (W : ∀ i, S.Piece P i) {ν : ℕ}, Room τ P Q → 0 < ν → (∀ T ∈ 𝒯, ∀ f j, T.grid f j ∈ P) →
      ∃ (G : Finset (Fin N.n)) (T : Fin N.n → 𝒯), ∀ x, Over P x → ∑ i ∈ G, ((W i).value e ((T i).1.probe ν) x - N.r i * ν ^ 8 * (T i).1.bound) ≤
        (m * ν ^ 2) ^ 2 * (N.before (bellForm e) - N.after (bellForm e) + C * (N.error 𝒮 (m * ν ^ 2) + η * (m * ν ^ 2) ^ 2 * Fintype.card N.Idx)) := by
  obtain ⟨C, hC, choice⟩ := exists_test τ e
  refine ⟨10 ^ 11 + C, axes e, fun η hη => ?_⟩
  obtain ⟨k, hk, small⟩ := ((Filter.eventually_ge_atTop 1000).and (tendsto_inv_atTop_nhds_zero_nat.eventually_le_const hη)).exists
  choose z ap _ using fun f => exists_apart (τ f) (Fin (8 * ((2 * k)! * k))) Set.countable_empty
  refine ⟨(2 * k)! * k, by positivity, (Set.finite_range (Entries.test · ap)).toFinset, fun {N P Q S} W {ν} room hν grid => ?_⟩
  obtain ⟨T, eT⟩ : ∃ T, T = (2 * k)! * k * ν ^ 2 := ⟨_, rfl⟩
  have hT : 0 < T := by rw [eT]; positivity
  have hT' : (0 : ℝ) < T := by positivity
  choose E hE using fun i => choice ap hk hν eT (W i).near
  obtain ⟨E₀, -⟩ := choice ap (g := 0) (M := 0) hk hν eT (by simp)
  set G : Finset (Fin N.n) := {i | size (N.g i) ≤ T / 100}
  refine ⟨G, fun i => ⟨(E i).test ap, (Set.Finite.mem_toFinset _).2 ⟨_, rfl⟩⟩, fun x hx => ?_⟩
  have card : Fintype.card ((E₀.test ap).probe ν).Pt = 8 * T := by simp [eT]; ring
  have hy (f j) : ((E₀.test ap).probe ν).grid f j ∈ P := by
    simpa [Rat.smul_def, div_eq_inv_mul, smallPeriod, mul_add] using P.smul_mem (ν : ℚ)⁻¹
      (add_mem (grid (E₀.test ap) ((Set.Finite.mem_toFinset _).2 ⟨_, rfl⟩) f j.1) (room.period f (j.2.1.1, j.2.2.1)))
  have compare := sum_value_le W e room.le hT card hy (apart_aux _ hν) hx (G := G) (by positivity) fun i h => (hE i (mem_filter.1 h).2).1
  have mixture := (value_last_le S e hT card (fun f j => room.le (hy f j)) (apart_aux _ hν) fun f i => room.le (hx f i)).trans
    (sum_le_sum fun _ _ => guess_le e hT' _)
  rw [sum_add_distrib, ← mul_sum] at mixture
  change _ ≤ N.before (taylor e T) + _ * N.before (cubic T) at mixture
  have pieces : N.after (taylor e T) - 10 ^ 10 * T ^ 2 * N.after (cubic T) - C * T ^ 4 / k * Fintype.card N.Idx ≤
      ∑ i ∈ G, N.r i * ν ^ 8 * ((E i).test ap).bound := by
    simp only [Numbers.after, ← N.sum_r, mul_sum, ← sum_sub_distrib, G, sum_filter]
    refine sum_le_sum fun i _ => ?_
    have r := N.r_nonneg i
    split_ifs with h
    · linear_combination N.r i * (hE i h).2 + N.r i * (abs_le.1 (near_taylor e hT' h)).1
    · linear_combination N.r i * (far_taylor e hT' h + le_abs_self (taylor e T (N.g i)) + (by positivity : (0 : ℝ) ≤ (8 * T) ^ 4 + C * T ^ 4 / k))
  have err : N.before (cubic T) + N.after (cubic T) ≤ N.error (axes e) T := le_add_of_nonneg_right <| mul_nonneg hT'.le <|
    add_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => N.e_nonneg ..)
  have pos : 0 ≤ N.error (axes e) T :=
    (add_nonneg (sum_nonneg fun _ _ => cubic_nonneg hT' _) (sum_nonneg fun i _ => mul_nonneg (N.r_nonneg i) (cubic_nonneg hT' _))).trans err
  have slack : 0 ≤ T ^ 2 * ((9 * 10 ^ 10 - 10000 + C) * N.error (axes e) T + (10 ^ 11 - 80000) * η * T ^ 2 * Fintype.card N.Idx) := by
    norm_num; positivity
  rw [show (((2 * k)! * k : ℕ) : ℝ) * ν ^ 2 = T by simp [eT], sum_sub_distrib]
  linear_combination compare + mixture + pieces + before_sub_after e N T + 10 ^ 10 * T ^ 2 * err + (80000 + C) * T ^ 4 * Fintype.card N.Idx * small + slack
