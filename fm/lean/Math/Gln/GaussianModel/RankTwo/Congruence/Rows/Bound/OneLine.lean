import Gln.GaussianModel.RankTwo.Congruence.Rows.Defs
import Gln.GaussianModel.RankTwo.Congruence.Rows.Bound.ZeroCount

noncomputable section
namespace RankTwoForms.Congruence.Rows.Bound
open Lattices Finset
open scoped Classical

def part (b : Bool) (x : ℝ) : ℝ := max (if b then x else -x) 0

theorem min_part (x u v : ℝ) : min (x + u) v - min x 0 = min (part true x + u) (part false x + v) := by
  simp only [part]; grind

structure Masses (H δ κ u : ℝ) (χ d : Bool) (m : Bool → ℝ) : Prop where
  mem (b) : m b ∈ Set.Icc 0 (4 * (H + 1))
  false_eq : m false = 2 * (H + 1)
  true_le (x) : m true ≤ 2 * (H + 1) + (κ - clip H x) + 2 * δ + |clip (H + 1) x - u|
  ge (x) : 2 * (H + 1) + χ.toNat * (κ - clip H x) ≤ m d + 2 * δ + |clip (H + 1) x - u|
  side (x) : |clip (H + 1) x - u| ≤ δ / 2 → |x| ≤ H → χ = d
  near (x) : |clip (H + 1) x - u| ≤ δ / 2 → |part d (x - κ) - part d (u - κ)| ≤ |clip (H + 1) x - u|
  margin (x) : |clip (H + 1) x - u| ≤ δ / 2 → part d (x - κ) + m d + δ / 2 ≤ part (!d) (x - κ) + m !d

theorem exists_masses {H δ κ : ℝ} (hδ : δ ∈ Set.Ioc 0 (1 / 2)) (hκ : |κ| ≤ H) (u χ) : ∃ d m, Masses H δ κ u χ d m := by
  obtain ⟨_, _⟩ := hδ
  obtain ⟨_, _⟩ := abs_le.1 hκ
  obtain ⟨d, ψ, h⟩ : ∃ (d : Bool) (ψ : ℝ), d = false ∧ H + δ ≤ u ∧ ψ = H ∨ d = true ∧ u ≤ -H - δ ∧ ψ = -H ∨
      χ = d ∧ u ≤ H + δ ∧ -H - δ ≤ u ∧ (d = true ∧ ψ = u + δ ∨ d = false ∧ ψ = u - δ) := by
    rcases le_total (H + δ) u with a | a
    · exact ⟨false, H, by simp [a]⟩
    rcases le_total u (-H - δ) with b | b
    · exact ⟨true, -H, by simp [b]⟩
    · exact ⟨χ, if χ then u + δ else u - δ, by grind⟩
  have c x : x ≤ -H - 1 ∧ clip H x = -H ∧ clip (H + 1) x = -H - 1 ∨ H + 1 ≤ x ∧ clip H x = H ∧ clip (H + 1) x = H + 1 ∨
      clip (H + 1) x = x ∧ (x ≤ -H ∧ clip H x = -H ∨ H ≤ x ∧ clip H x = H ∨ -H ≤ x ∧ x ≤ H ∧ clip H x = x) := by
    clear h hκ; unfold clip; grind
  clear hκ
  refine ⟨d, fun b => if b then 2 * (H + 1) + κ - ψ else 2 * (H + 1), fun b => by clear c; grind, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro x <;> specialize c x <;> generalize clip H x = y at * <;> generalize clip (H + 1) x = z at * <;>
    obtain ⟨_, _⟩ := abs_le.1 (le_refl |z - u|) <;> generalize |z - u| = e at *
  · grind
  · cases χ <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul] <;> grind (splits := 20)
  · grind
  · simp only [part, abs_le]; grind (splits := 20)
  · simp only [part]; grind (splits := 20)

variable (p : RayPrime) (n : ℕ) (T : Finset G) (a H δ η : ℝ) (χ : Lattices.Lat → Bool) (W X γ β err bad : G → ℝ)

def Rises : Prop := ∀ (φ : G → ℝ) (m : Bool → Lattices.Lat → ℝ) (μ : ℝ), (∀ g, φ g ∈ Set.Icc 0 1) → (∀ b Λ, m b Λ ∈ Set.Icc 0 (4 * (H + 1))) →
  μ ∈ Set.Icc 0 (4 * (H + 1)) → (∀ b, ∑ g ∈ T, m b (neighbour p g) ≤ #T * μ) → ∃ u : Bool → G → ℝ,
    Regular p T (p * (a + μ)) β (fun g => min (part true (W g) + u true g) (part false (W g) + u false g)) ∧
    ∀ Λ, (∃ g ∈ T, neighbour p g = Λ ∧ bad g < 1) → ∃ inside ⊆ {g ∈ T | neighbour p g = Λ}, ∃ outside ⊆ {g ∈ T | neighbour p g = Λ},
      (#{g ∈ T | neighbour p g = Λ} : ℝ) ≤ 2 * #outside ∧ n / p * ∑ g ∈ T with neighbour p g = Λ, (φ g - η) ≤ ∑ g ∈ inside, φ g ∧
      (∀ g ∈ inside, err g < 1 → ∀ b, m b Λ + m b Λ / n + (if χ Λ = b then X g + γ g / n else 0) ≤ u b g + δ / n) ∧
      ∀ g ∈ outside, err g < 1 → ∀ b, u b g ≤ m b Λ + (if χ Λ = b then X g else 0) + δ / n

variable {p n T a H δ η χ W X γ β err bad}

theorem line_le {C κ : ℝ} {u x : Lattices.Lat → ℝ} (h : Rises p n T a H δ η χ (W · - κ) X γ β err bad) (hp : 0 < p.1) (hn : 2 ≤ n)
    (hδ : δ ∈ Set.Ioc 0 (1 / 2)) (hη : 0 ≤ η) (hκ : |κ| ≤ H) (mean : ∑ g ∈ T, (κ - clip H (W g)) = 0) (hX : ∀ g, err g < 1 → X g ∈ Set.Icc 0 (δ / 4))
    (hγ : ∀ g, γ g ∈ Set.Icc 0 (C - 4 * (H + 1))) (hβ : ∀ g, 0 ≤ β g) (hb : ∀ g, 0 ≤ bad g) (large_n : C / n ≤ δ / 4)
    (large_p : 2 * (C * n / δ) * (a + 4 * (H + 1)) / p ≤ δ)
    (he : ∀ g, |clip (H + 1) (W g) - u (neighbour p g)| + |X g - x (neighbour p g)| + β g ≤ err g) :
    ∑ g ∈ T, ((if |W g| ≤ H then γ g else 0) + (χ (neighbour p g)).toNat * (κ - clip H (W g))) ≤
      #T * (a + 9 * δ + C * η) + C * ∑ g ∈ T, bad g + (2 * (C * n / δ) + 2) * ∑ g ∈ T, err g := by
  rcases T.eq_empty_or_nonempty with rfl | ne
  · simp
  have T0 : (0 : ℝ) < #T := by positivity
  have ⟨δ0, δ1⟩ := hδ
  have H0 := (abs_nonneg _).trans hκ
  have C0 : 0 < C := by linarith [(hγ 1).1, (hγ 1).2]
  have n2 : (2 : ℝ) ≤ n := mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have p0 : (0 : ℝ) < p := mod_cast hp
  have δn : δ / n ≤ δ / 2 := by gcongr
  have e1 g : |clip (H + 1) (W g) - u (neighbour p g)| ≤ err g := by linarith [he g, hβ g, abs_nonneg (X g - x (neighbour p g))]
  have e0 g := (abs_nonneg _).trans (e1 g)
  have E0 := sum_nonneg fun g (_ : g ∈ T) => e0 g
  choose d m hm using fun Λ => exists_masses hδ hκ (u Λ) (χ Λ)
  let f g := (if |W g| ≤ H then γ g else 0) + m (neighbour p g) (d (neighbour p g))
  have hf g : f g ≤ C := by have := (hm (neighbour p g)).mem (d (neighbour p g)); simp only [f]; split_ifs <;> linarith [(hγ g).1, (hγ g).2, this.2]
  let μ := min (4 * (H + 1)) (2 * (H + 1) + 2 * δ + (∑ g ∈ T, err g) / #T)
  have hμ : #T * μ = min (#T * (4 * (H + 1))) (∑ g ∈ T, (2 * (H + 1) + 2 * δ + err g)) := by
    rw [mul_min_of_nonneg _ _ T0.le, sum_add_distrib, sum_const, nsmul_eq_mul]; congr 1; field_simp
  obtain ⟨v, ⟨U, up, down⟩, rows⟩ := h _ (fun b Λ => m Λ b) μ (score_mem_Icc C0 δ0 n0 hf e0) (fun b Λ => (hm Λ).mem b)
    ⟨by positivity, min_le_left ..⟩ fun b => by
      refine hμ ▸ le_min (by simpa using sum_le_sum fun g (_ : g ∈ T) => ((hm (neighbour p g)).mem b).2) ?_
      cases b
      · exact sum_le_sum fun g _ => by linarith [(hm (neighbour p g)).false_eq, e0 g]
      · refine le_trans ?_ (add_le_of_nonpos_right mean.le)
        rw [← sum_add_distrib]
        exact sum_le_sum fun g _ => by linarith [(hm (neighbour p g)).true_le (W g), e1 g]
  set F := fun g => min (part true (W g - κ) + v true g) (part false (W g - κ) + v false g)
  have hF b g : F g = min (part b (W g - κ) + v b g) (part (!b) (W g - κ) + v (!b) g) := by cases b; exacts [min_comm .., rfl]
  have key : ∑ g ∈ T, f g ≤ ∑ g ∈ T, (4 * δ + C * η + p * max 0 (F g - U (neighbour p g) - β g) +
      2 * (C * n / δ) * (max 0 (U (neighbour p g) - F g - β g) + err g) + C * bad g) := by
    have maps g (m : g ∈ T) := mem_image_of_mem (neighbour p) m
    rw [← sum_fiberwise_of_maps_to maps, ← sum_fiberwise_of_maps_to maps]
    refine sum_le_sum fun Λ _ => ?_
    by_cases good : ∃ g ∈ T, neighbour p g = Λ ∧ bad g < 1; swap
    · refine sum_le_sum fun g k => le_add_of_nonneg_of_le (by have := e0 g; positivity) ((hf g).trans (le_mul_of_one_le_right C0.le ?_))
      exact not_lt.1 fun l => good ⟨g, (mem_filter.1 k).1, (mem_filter.1 k).2, l⟩
    obtain ⟨inside, si, outside, so, most, fair, hi, ho⟩ := rows Λ good
    refine (row_le (F := F) (β := β) (part (d Λ) (u Λ - κ) + m Λ (d Λ) + if χ Λ = d Λ then x Λ else 0) (U Λ) C0 δ0 n0 p0 hη hf e0 si so most fair
      (fun g k l => ?_) fun g k l => ?_).trans (sum_le_sum fun g k => by rw [(mem_filter.1 k).2]; linarith [mul_nonneg C0.le (hb g)])
    · obtain rfl := (mem_filter.1 (si k)).2
      have s := ((e1 g).trans l).trans δn
      have he := he g
      have fn : f g / n ≤ δ / 4 := by grw [hf g, large_n]
      have fl : f g / n ≤ (if χ (neighbour p g) = d (neighbour p g) then γ g / n else 0) + m (neighbour p g) (d (neighbour p g)) / n := by
        have := (hm _).side _ s
        have := div_nonneg (hγ g).1 n0.le
        simp only [f, add_div]; split_ifs <;> first | tauto | simp [this]
      specialize hi g k (by linarith)
      specialize hX g (by linarith)
      generalize neighbour p g = Λ at *
      have a := (abs_le.1 ((hm Λ).near _ s)).1
      have b := neg_abs_le (X g - x Λ)
      have b0 := abs_nonneg (X g - x Λ)
      rw [hF (d Λ), le_sub_iff_add_le, le_min_iff, sub_div, mul_div_assoc]
      constructor
      · have := hi (d Λ)
        split_ifs at this fl ⊢ <;> linarith
      · have := hi (!d Λ)
        split_ifs at this ⊢ <;> linarith [(hm Λ).margin _ s, div_nonneg ((hm Λ).mem (!d Λ)).1 n0.le, div_nonneg (hγ g).1 n0.le, hX.1, hX.2]
    · obtain rfl := (mem_filter.1 (so k)).2
      have a := (abs_le.1 ((hm _).near _ (((e1 g).trans l).trans δn))).2
      have := ho g k (by linarith) (d (neighbour p g))
      grw [hF (d (neighbour p g)), min_le_left]
      split_ifs at this ⊢ <;> linarith [he g, le_abs_self (X g - x (neighbour p g)), abs_nonneg (X g - x (neighbour p g))]
  have low : ∑ g ∈ T, ((if |W g| ≤ H then γ g else 0) + (χ (neighbour p g)).toNat * (κ - clip H (W g))) ≤
      ∑ g ∈ T, (f g + (2 * δ - 2 * (H + 1)) + err g) := sum_le_sum fun g _ => by linarith [(hm (neighbour p g)).ge (W g), e1 g]
  have μ1 := hμ.le.trans (min_le_right ..)
  have up : p * ∑ g ∈ T, max 0 (F g - U (neighbour p g) - β g) ≤ #T * (a + μ) := by grw [up]; apply le_of_eq; field_simp
  have down : 2 * (C * n / δ) * ∑ g ∈ T, max 0 (U (neighbour p g) - F g - β g) ≤ #T * δ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left large_p T0.le)
    grw [down, show μ ≤ _ from min_le_left ..]; apply le_of_eq; field_simp
  refine low.trans ?_
  clear_value f
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at key μ1 ⊢
  linarith

end RankTwoForms.Congruence.Rows.Bound
