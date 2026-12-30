import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.Main
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.Mixtures
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.Width

noncomputable section
namespace SteinbergRankThree.Hodge.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Variety Finset Hulls
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {X Y K : Sys Ω} {α β ζ : V.Cl} {a d s u w δ ε η Λ : ℝ} {p q : Sys Ω × ℝ}

variable (V) in
def own (s : ℝ) (p : Sys Ω × ℝ) (Y : Sys Ω) (u : ℝ) : ℝ := (p.1 * Y).hull V.const (p.2 * s ^ 2 * u) / (p.2 * s ^ 2)

def Level (β : V.Cl) (w : ℝ) (X : Sys Ω) : Prop := ∀ K : Sys Ω, K.IsSub V.const X → β ⬝ V.chern K ≤ K.rank + w * X.rank

theorem eventually_narrow (ζ : V.Cl) (e : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, ∀ s > 0, ∀ᶠ p in V.pads (η * s), V.Finite p.1 ∧ 0 < p.2 ∧ ζ ⬝ V.cls p.1 / s ≤ ε := by
  obtain ⟨B, b⟩ := V.exists_norm_cls_le
  obtain ⟨C, c⟩ := V.pad_width
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (((continuous_const_mul (‖ζ‖ * B * C)).tendsto' 0 0 (by simp)).eventually_le_const e)]
    with η (n : 0 < η) (l : _ ≤ ε) s s0
  refine (c _ (mul_pos n s0)).mono fun p ⟨w, k⟩ => ⟨.of_width w, k, ?_⟩
  grw [div_le_iff₀ s0, le_abs_self (ζ ⬝ _), abs_dot_le, b _ _ w]
  linear_combination s * l

theorem eventually_rank_mul_own_le_chern (sharp : V.IsSharp) (z : Nef ζ) (u0 : 0 ≤ u) (l : u ≤ ζ ⬝ ζ) (e : 0 < ε) : ∀ᶠ η in 𝓝[>] 0, ∀ s > 0, ∀ Y : Sys Ω,
    (0 < Y.rank → V.Finite Y) → ∀ᶠ q in V.pads (η * s), Y.rank * own V s q Y u ≤ ζ ⬝ V.chern Y / s + ε * Y.rank := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (1 + √u)
  filter_upwards [self_mem_nhdsWithin, eventually_narrow ζ d] with η (n : 0 < η) h s s0 Y y
  obtain r | r := Y.rank_nonneg.eq_or_lt'
  · simp [chern, r]
  have root (v) (v0 : 0 ≤ v) : (s * √u)⁻¹ * min v (s ^ 2 * u) ≤ √v := inv_mul_le_of_le_mul₀ (by positivity) (by positivity) <| by
    rw [← Real.mul_self_sqrt (show 0 ≤ min v (s ^ 2 * u) by positivity)]
    gcongr
    · grw [min_le_right, Real.sqrt_mul' _ u0, Real.sqrt_sq s0.le]
    · exact min_le_left ..
  filter_upwards [h s s0, sharp.sum_hull_le (s := {()}) (c := fun _ => (s * √u)⁻¹) (Λ := fun _ => s ^ 2 * u) (y r) (mul_pos n s0) (mul_pos d s0)
    (fun _ _ => by positivity) (fun _ _ => by positivity) (by simpa only [sum_singleton] using root)] with q ⟨f, k, narrow⟩ b
  suffices own V s q Y u ≤ ζ ⬝ V.cls Y / s + ε by rw [chern, dot_smul]; linear_combination Y.rank * this
  obtain rfl | u0 := u0.eq_or_lt
  · have := z.dot_nonneg (nef_cls Y)
    simp only [own, mul_zero, Sys.hull_zero, zero_div]; positivity
  have index := z.sqrt_mul_le (nef_cls (q.1 * Y))
  grw [← l] at index
  rw [sum_singleton, ← mul_assoc q.2] at b
  generalize √(V.cls _ ⬝ _) = t at b index
  rw [cls_mul f (y r), dot_add] at index
  have := Real.sqrt_pos.2 u0
  unfold own
  linear_combination (norm := (apply le_of_eq; field)) √u / s * b + index / s + narrow + small.le

variable (V) in
theorem eventually_controls (n : 0 < η) (e : 0 < ε) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ᶠ p in V.pads (η * m), ∀ᶠ q in V.pads (θ * m), V.Controls ε p q := by
  obtain ⟨δ, d, h⟩ := Variety.stable V e
  filter_upwards [Ioc_mem_nhdsGT (mul_pos d n)] with θ ⟨t, l⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop n).eventually (h (θ / η) ⟨by positivity, (div_le_iff₀ n).2 l⟩)] with m h
  simpa [← mul_assoc, n.ne'] using h 1 (V.width_mono V.width_one (by positivity))

omit [Complete Ω] in
theorem rank_mul_own_sub_le (h : V.Controls a p q) (s0 : 0 < s) (f : p.1.Over V.const V.field) (k : 0 < p.2) (y : Y.Over V.const V.field)
    (sub : K.IsSub V.const (p.1 * Y)) (u0 : 0 ≤ u) :
    (p.1 * Y).rank * (own V s q Y u - a * u) ≤ K.rank * own V s q K u + ((p.1 * Y).size - K.size) / (p.2 * s ^ 2) := by
  have r := (f.mul y).pos
  simp only [own, mul_assoc q.2, ← div_div]
  have := h y.top sub (show 0 ≤ s ^ 2 * u by positivity)
  generalize Sys.hull (q.1 * Y) _ _ / _ = b, Sys.hull (q.1 * K) _ _ / _ = c at this ⊢
  linear_combination (norm := (apply le_of_eq; field)) (p.1 * Y).rank / s ^ 2 * this

theorem layers {F : Filter (Sys Ω × ℝ)} (J : ℕ) (na : Nef α) (nb : Nef β) (s0 : 0 < s) (d : 0 ≤ δ) (f : V.Finite p.1) (k : 0 < p.2) (y : V.Finite Y)
    (level : Level β w (p.1 * Y)) (late : ∀ᶠ q in F, (q.1.Over V.const V.field ∧ 0 < q.2) ∧ V.Controls a p q)
    (bog : ∀ j ≤ J, ∀ X : Sys Ω, (0 < X.rank → V.Finite X) →
      ∀ᶠ q in F, 2 * (X.rank * own V s q X (j * δ)) ≤ (α + (j * δ) • β) ⬝ V.chern X + ε * X.rank) :
    ∀ᶠ q in F, own V s p Y (J * δ) ≤ α ⬝ V.cls (p.1 * Y) + J * δ * w + δ + ε +
      2 * ∑ j ∈ range (J + 1), (own V s p Y (j * δ) - own V s q Y (j * δ) + a * (j * δ)) := by
  obtain ⟨N, A, eq⟩ := (p.1 * Y).exists_rep
  have x : V.Finite (sys N A) := eq ▸ f.mul y
  obtain ⟨n, -, r⟩ := Sys.over_sys.1 x.over
  let M (j : ℕ) := minimiser V.const (p.2 * s ^ 2 * (j * δ)) N A
  have min (j : ℕ) : IsMinimiser V.const (p.2 * s ^ 2 * (j * δ)) N A (M j) := isMinimiser n (by positivity) A
  have raw (u) : rawHull V.const (p.2 * s ^ 2 * u) N A = p.2 * s ^ 2 * (exc N A * own V s p Y u) := by rw [own, ← eq, Sys.hull_sys]; field
  let err (q) (j : ℕ) := own V s p Y (j * δ) - own V s q Y (j * δ) + a * (j * δ)
  let value (u : ℝ) (C) := (α + u • β) ⬝ V.chern (sys C A) + (ε - 2 * u) * exc C A
  have layer {j C} (l : j ≤ J) (c : V.const C) (le : C ≤ M j) : ∀ᶠ q in F, value (j * δ) C ≤ value (j * δ) (M j) + 2 * exc N A * err q j := by
    have u0 : 0 ≤ j * δ := by positivity
    have m := min j
    filter_upwards [late, bog j l (sys (M j) (A ⊔ C)) fun z => x.piece m.mem c m.le (le.trans m.le) (by simpa using z)] with q ⟨⟨o, k'⟩, h⟩ b
    simp only [value, err]
    generalize j * δ = u at *
    have sub := rank_mul_own_sub_le h s0 f.over k y.over (eq ▸ Sys.isSub_sys m.mem m.le A) u0
    have quot : exc (M j) (A ⊔ C) * (u - own V s q (sys (M j) (A ⊔ C)) u) ≤ exc (M j) A * (u - own V s q (sys (M j) A) u) := by
      simp only [own, mul_comm q.1]
      linear_combination (norm := (apply le_of_eq; field))
        Sys.deficit_mul_quot m.mem o (show 0 ≤ q.2 * s ^ 2 * u by positivity) (le_sup_left : A ≤ A ⊔ C) / (q.2 * s ^ 2)
    have chain : V.chern (sys C A) + V.chern (sys (M j) (A ⊔ C)) ≤ V.chern (sys (M j) A) := by
      obtain z | z := (exc_nonneg (M j) A).eq_or_lt'
      · have := exc_sup_eq_sub_of_le le A; have := exc_nonneg C A; have := exc_nonneg (M j) (A ⊔ C)
        simp only [chern, Sys.rank_sys, z, show exc C A = 0 by linarith, show exc (M j) (A ⊔ C) = 0 by linarith, zero_smul, add_zero, le_rfl]
      exact chern_add_le (x.sub m.mem m.le z) c le
    replace chain := (na.add (nb.smul u0)).dot_le chain
    have cost := m.eq
    rw [raw, excess_of_ge₂ m.le] at cost
    rw [dot_add] at chain
    simp only [← eq, Sys.rank_sys, Sys.size_sys, exc_sup_eq_sub_of_le le] at sub quot b
    linear_combination (norm := (apply le_of_eq; field)) chain + b + 2 * (sub + quot + cost.ge / (p.2 * s ^ 2))
  have main (j) (l : j ≤ J) : ∀ᶠ q in F, exc N A * own V s p Y (j * δ) + value (j * δ) (M j) + δ * exc (M j) A ≤
      exc N A * (α ⬝ V.cls (p.1 * Y) + j * δ * w + δ + ε + 2 * ∑ i ∈ range j, err q i) := by
    induction j with
    | zero => exact .of_forall fun _ => le_of_eq (by simp [value, M, own, minimiser_of_le_one n, chern, ← eq]; ring)
    | succ j i =>
      have m := min (j + 1)
      filter_upwards [i (by omega), layer (j := j) (by omega) m.mem (minimiser_mono n n (min j).nonneg (by gcongr; omega) le_rfl le_rfl)] with q i h
      have t := (min j).tangent m.nonneg
      have b := level _ (eq ▸ Sys.isSub_sys m.mem m.le A)
      simp only [raw, ← eq, Sys.rank_sys, value, add_dot, smul_dot, sum_range_succ, Nat.cast_succ] at t b i h ⊢
      generalize own V s p Y ((j + 1) * δ) = b₁, own V s p Y (j * δ) = b₂ at t i ⊢
      linear_combination (norm := (apply le_of_eq; field)) i + h + δ * b + t / (p.2 * s ^ 2)
  filter_upwards [main J le_rfl, layer le_rfl V.const.bot bot_le] with q i h
  rw [show value _ ⊥ = 0 by simp [value, chern, exc]] at h
  rw [sum_range_succ]
  exact le_of_mul_le_mul_left (by linear_combination i + h + δ * exc_nonneg (M J) A) r

theorem eventually_le_of_level (sharp : V.IsSharp) (na : Nef α) (nb : Nef β) (two : β ⬝ α = 2) (l : 0 ≤ Λ) (d0 : 0 < d) (e : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ Y w, V.Finite Y → (∀ G, V.Finite G → β ⬝ V.cls G / m ≤ d → Level ((m : ℝ)⁻¹ • β) w (G * Y)) →
      ∀ᶠ p in V.pads (η * m), own V m p Y Λ ≤ α ⬝ V.cls Y / m + Λ * w + 6 * ε := by
  obtain ⟨J, δ, δ0, le, rfl⟩ : ∃ J : ℕ, ∃ δ ≥ 0, δ ≤ ε ∧ J * δ = Λ := by
    obtain ⟨J, h⟩ := exists_nat_gt (Λ / ε)
    have p : (0 : ℝ) < J := h.trans_le' (by positivity)
    exact ⟨J, Λ / J, by positivity, (div_le_comm₀ e p).1 h.le, by field⟩
  let C := ∑ j ∈ range (J + 1), j * δ
  have hull {η : ℝ} {m : ℕ} {Y} (n : 0 < η) (m0 : 0 < m) (y : V.Finite Y) : ∀ᶠ p in V.pads (η * m), IsHull (own V m p Y) :=
    (V.pad_over (by positivity)).mono fun p ⟨o, k⟩ => isHull_sys (o.mul y.over).source (by positivity)
  have bog := (eventually_all_finset (Iic J)).2 fun (j : ℕ) _ => eventually_rank_mul_own_le_chern (u := j * δ) sharp
    ((na.add (nb.smul (t := j * δ) (by positivity))).smul (t := 2⁻¹) (by simp)) (by positivity) (by
      simp only [dot_smul, smul_dot, add_dot, dot_add, dot_comm α β, two]
      linear_combination (na.dot_nonneg na + (j * δ) ^ 2 * nb.dot_nonneg nb) / 4) e
  have main (i : ℕ) : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ Y w, V.Finite Y →
      (∀ G, V.Finite G → β ⬝ V.cls G / m ≤ d → Level ((m : ℝ)⁻¹ • β) w (G * Y)) → ∀ᶠ p in V.pads (η * m),
        i * (own V m p Y (J * δ) - (α ⬝ V.cls Y / m + J * δ * w + 5 * ε)) + 2 * ∑ j ∈ range (J + 1), own V m p Y (j * δ) ≤ 2 * C := by
    induction i with
    | zero =>
      filter_upwards [self_mem_nhdsWithin] with η n
      filter_upwards [eventually_gt_atTop 0] with m m0 Y w y _
      filter_upwards [hull n m0 y] with p h
      simpa using sum_le_sum fun (j : ℕ) _ => h.le (show 0 ≤ j * δ by positivity)
    | succ i h =>
      obtain ⟨η, h, ha, hb, (n : 0 < η)⟩ := (h.and ((eventually_narrow α e).and ((eventually_narrow β d0).and self_mem_nhdsWithin))).exists
      obtain ⟨a, a0, small⟩ := exists_pos_mul_lt e ((i + 1) * (J * δ) + 2 * C)
      filter_upwards [eventually_controls V n a0, bog, self_mem_nhdsWithin] with θ c bog (t : 0 < θ)
      filter_upwards [h, c, eventually_gt_atTop 0] with m h c m0 Y w y level
      replace m0 : (0 : ℝ) < m := by simpa
      have := V.pads_neBot (mul_pos n m0)
      have o := V.pad_over (mul_pos t m0)
      obtain ⟨p, h, c, ⟨f, k, ha⟩, -, -, hb⟩ := ((h Y w y level).and (c.and ((ha m m0).and (hb m m0)))).exists
      filter_upwards [o, c, layers (ε := 2 * ε) J (na.smul (inv_pos.2 m0).le) (nb.smul (inv_pos.2 m0).le) m0 δ0 f k y (level _ f hb) (o.and c)
        fun j l X x => (bog j (mem_Iic.2 l) m m0 X x).mono fun q h => by
          simp only [add_dot, smul_dot] at h ⊢; linear_combination 2 * h] with q o c step
      have mono : own V m q Y (J * δ) ≤ own V m p Y (J * δ) + a * (J * δ) := by
        simp only [own, mul_assoc q.2, mul_assoc p.2, ← div_div]
        grw [c.hull_le ⟨f.over, k⟩ o y.over.source (by positivity) a0.le, add_div, mul_left_comm a, mul_div_cancel_left₀ _ (by positivity)]
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, smul_dot, cls_mul f y, dot_add] at step
      push_cast
      linear_combination h + (i + 1) * mono + step + small.le + ha + le
  obtain ⟨i, i0, large⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * C / ε))).exists
  filter_upwards [main i, self_mem_nhdsWithin] with η h n
  filter_upwards [h, eventually_gt_atTop 0] with m h m0 Y w y level
  filter_upwards [h Y w y level, hull n m0 y] with p h k
  have := sum_nonneg (s := range (J + 1)) fun j _ => k.nonneg (show 0 ≤ j * δ by positivity)
  exact le_of_mul_le_mul_left (by linear_combination h + 2 * this + (div_le_iff₀ e).1 large) (Nat.cast_pos.2 i0)

end SteinbergRankThree.Hodge.Count
