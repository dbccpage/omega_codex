import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.SummandTotals

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Order.Ideal Products.Lat Products.Lat.Stage

variable {P ι : Type} [Divisors P] {d e q : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} (K : Rounding F.first) {a σ b₀ b₁ : ℚ≥0} {B : Finset ℚ≥0} {ε η : ℝ}

theorem Densities.mono {W : Stage F} {ρ g} {S : W.Sub} {x Z} (h : Densities (σ := σ) (k := q) e ρ g S B b₀ b₁ x Z ε) (l : ε ≤ η) : Densities e ρ g S B b₀ b₁ x Z η :=
  ⟨fun b m I A => by grw [h.1 b m, l], fun b m I A s => by grw [h.2 b m I A s, l], fun b m s A => (h.3 b m s A).trans (by gcongr)⟩

theorem abs_div_sub_le {f c : ℝ} {b : ℚ≥0} (p : 0 < b₀) (l : b₀ ≤ b) (h : |f - c * b ^ e| ≤ ε * b₀ ^ e) : |f / b ^ e - c| ≤ ε := by
  have z := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) (by positivity)
  have : (0 : ℝ) < b ^ e := by positivity [p.trans_le l]
  rw [div_sub' this.ne', abs_div, abs_of_pos this, div_le_iff₀ this, mul_comm]; exact h.trans (by gcongr)

theorem exists_cone (e C) (l : K.ℓ < a) (nonzero : ∀ b ∈ B, 0 < b) (mem : σ ∈ B) {R : ℚ≥0} (half : 2⁻¹ ≤ R) (pos : 0 < η) :
    ∃ (b₀ b₁ : ℚ≥0) (q : ℕ), 0 < b₀ ∧ (∀ b ∈ B, b₀ ≤ b ∧ b ≤ b₁) ∧ ∃ ω₀ > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ {E₀ E : Stage F} {π : ∀ n, Shifted (E.M n) 0}, IsCone E₀ e C δ → IsLike E₀ π →
      ω₀ * exc (apex a 1 + b₀ • ray) (crown K π) (K.family E).bot ≤ η * b₀ ^ e ∧
      ∃ x Z, (∀ s ∈ ({0, 1} : Finset ℚ≥0), ∀ t ≤ R, Densities (σ := σ) (k := q) e ray (apex (a + s) (2⁻¹ + t)) (part K π) B b₀ b₁ x Z η) ∧
        ∀ {Δ : Deform F} [Δ.Fits (K.family E)] {k : ℕ} {ω}, IsLinear K Δ → k * ω = steep d - (steep d)⁻¹ → ω ≤ ω₀ → ∀ τ > 0,
          ∃ (V : ℕ → (K.on E).Part) (N : ℕ → (K.on E).Sub) (ξ : ℕ → ℝ), Monotone V ∧ Monotone N ∧ V 0 = (K.family E).bot ∧ ω * ∑ j ∈ range k, ξ j ≤ η ∧ ∀ j < k,
            Best Δ (K.family E) (apex a 1 + b₀ • ray) ((steep d)⁻¹ + j * ω) (crown K π) (V j) τ ∧ V j ≤ crown K π ∧ 0 ≤ ξ j ∧
              IsSlice e (K.family E) (apex a 1) B b₀ Z b₁ (crown K π) (V j) (N j) (ξ j) := by
  obtain ⟨c, cp, size⟩ := exists_part_le K
  obtain ⟨ε, p, le, small⟩ : ∃ ε > 0, ε ≤ η ∧ steep d * (2 * (#B + 1) * (steep d + 5) + 6) * ε ≤ η :=
    let ⟨ε, p, h⟩ := exists_pos_mul_lt pos (steep d * (2 * (#B + 1) * (steep d + 5) + 6))
    ⟨ε ⊓ η, by positivity, inf_le_right, le_trans (mul_le_mul_of_nonneg_left inf_le_left (by positivity [steep_pos d])) h.le⟩
  obtain ⟨m, z, big⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((eventually_all_finset {0, 1}).2 fun s _ => eventually_ge_atTop (2 * c * (2⁻¹ + R) * |C (a + s)|))).exists
  obtain ⟨θ, b₀, b₁, q, θp, p₀, between, scales⟩ := exists_scales (F := F) e nonzero mem (div_pos p z)
  have range b (i : b ∈ insert b₁ B) : b₀ ≤ b ∧ b ≤ b₁ := (mem_insert.1 i).elim (fun h => ⟨((between σ mem).1.trans (between σ mem).2).trans h.ge, h.le⟩) (between b)
  refine ⟨b₀, b₁, q, p₀, between, ε / m, by positivity, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < (θ ⊓ b₀ : ℚ≥0) ^ e by positivity), (eventually_all_finset {0, 1}).2 fun s _ =>
    eventually_whole K e C (l.trans_le (le_self_add (b := s))) b₁ (show 0 < ε * b₀ ^ e by positivity)] with δ tiny hom E₀ E π cone like
  have bound s (i : s ∈ ({0, 1} : Finset ℚ≥0)) t (r : t ≤ R) b (h : θ ⊓ b₀ ≤ b) : (part K π).size (apex (a + s) (2⁻¹ + t) + b • ray) ≤ m * b ^ e := by
    have : δ ≤ b ^ e := tiny.2.trans (by gcongr)
    refine (size like _).trans ((mul_le_mul_of_nonneg_left (cone.le (l.pos.trans_le le_self_add) ((lt_min θp p₀).trans_le h) t) cp.le).trans ?_)
    calc _ ≤ c * ((2⁻¹ + R) * |C (a + s)| * (b ^ e + b ^ e)) := by gcongr ?_ * (?_ * (_ + ?_)); exacts [by positivity [tiny.1], by grw [le_abs_self (C _), r]]
      _ ≤ _ := by grw [← big s i]; linarith
  have first : ε / m * exc (apex a 1 + b₀ • ray) (crown K π) (K.family E).bot ≤ ε * b₀ ^ e := by
    have := bound 0 (by simp) _ half b₀ inf_le_right
    rw [add_zero, halves] at this
    exact (mul_le_mul_of_nonneg_left ((excess_crown_le_size ..).trans this) (by positivity)).trans_eq (by field_simp)
  obtain ⟨_, gen⟩ := like.exists_generates K cone θp
  obtain ⟨x, Z, D⟩ := scales gen
  replace D s i t r := (D _ ⟨a + s, l.pos.trans_le le_self_add, t, rfl⟩ m fun b h => (excess_principal_bot ..).trans_le (bound s i t r b (inf_le_left.trans h))).mono (div_mul_cancel₀ ε z.ne').le
  refine ⟨first.trans (by gcongr), x, Z, fun s i t r => (D s i t r).mono le, fun {Δ _ k ω} lin total narrow τ τp => ?_⟩
  refine (exists_slices (Δ := Δ) (x := x) ⟨rfl, apex a 2⁻¹ + b₀ • ray, has_apex K E l (by norm_num) p₀ _, by rw [add_right_comm, apex_slow, halves]⟩ rfl
    (fun t => lows_crown_steep K π ((has_apex K E l one_pos p₀).add t)) total p p₀ τp
    ((mul_le_mul_of_nonneg_right narrow (excess_nonneg₃ ..)).trans first) (fun s i => ⟨?_, ?_⟩) fun b i => ⟨(range b i).1, ?_⟩).imp
      fun V ⟨N, ξ, a, n, b, c, h⟩ => ⟨N, ξ, a, n, b, c.trans small, h⟩
  · rw [apex_one]; simpa only [halves] using D s i _ half
  · obtain ⟨c, h⟩ := (hom s i cone like lin).2
    exact ⟨c, fun b i => apex_one a s 1 ▸ abs_div_sub_le p₀ (range b i).1 (h b ⟨p₀.trans_le (range b i).1, (range b i).2⟩)⟩
  · obtain ⟨c, h⟩ := (hom 0 (by simp) cone like lin).1
    rw [add_zero] at h
    have u := abs_le.1 (abs_div_sub_le p₀ (range b i).1 (h b ⟨p₀.trans_le (range b i).1, (range b i).2⟩))
    have v := abs_le.1 (abs_div_sub_le p₀ le_rfl (h b₀ ⟨p₀, (range b i).1.trans (range b i).2⟩))
    unfold crown at u v; linarith

end FormsAsCovers.Summit.Products.First
