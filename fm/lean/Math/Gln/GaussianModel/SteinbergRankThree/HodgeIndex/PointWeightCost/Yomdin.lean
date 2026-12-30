import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.PointWeightCost.ImposingPoint

noncomputable section

namespace SteinbergRankThree.Hodge.Points
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hulls Finset

theorem sum_weights_ge {e : ℕ → ℝ} {a : ℝ} (p : 0 < a) (h : ∀ j, e j ∈ Set.Icc 0 1) (n : ℕ) :
    (a + ∑ j ∈ range n, (1 - e j))⁻¹ - (a + n)⁻¹ ≤ ∑ j ∈ range n, ((a + j)⁻¹ - (a + j + 1)⁻¹) * e j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have lo : 0 ≤ ∑ j ∈ range n, (1 - e j) := sum_nonneg fun j _ => sub_nonneg.2 (h j).2
    have hi : ∑ j ∈ range n, (1 - e j) ≤ n := by simpa using sum_nonneg fun j (_ : j ∈ range n) => (h j).1
    rw [sum_range_succ, sum_range_succ, Nat.cast_succ, ← add_assoc, ← add_assoc]
    generalize ∑ j ∈ range n, (1 - e j) = m at *
    have z := sub_nonneg.2 (h n).2
    have o : 1 - e n ≤ 1 := by linarith [(h n).1]
    have : ((a + n)⁻¹ - (a + n + 1)⁻¹) * (1 - e n) ≤ (a + m)⁻¹ - (a + m + (1 - e n))⁻¹ := by
      rw [inv_sub_inv (by positivity) (by positivity), inv_sub_inv (by positivity) (by positivity), add_sub_cancel_left, add_sub_cancel_left,
        one_div_mul_eq_div]
      gcongr
    linarith

theorem sum_weights_ge_of_sums {e : ℕ → ℝ} {x : ℝ} {m : ℕ} (p : 0 < m) (h : ∀ j, e j ∈ Set.Icc 0 1) (x0 : 0 ≤ x) (x1 : x ≤ 1)
    (low : ∑ j ∈ range m, (1 - e j) ≤ (1 - x) * m + 1) (all : ∑ j ∈ range (m + m ^ 2), (1 - e j) ≤ m + 1) :
    1 + 2 * x ^ 2 - 18 / m ≤ m * ∑ j ∈ range (m + m ^ 2), ((2 + j : ℝ)⁻¹ - (2 + j + 1 : ℝ)⁻¹) * e j := by
  have m0 : (0 : ℝ) < m := by positivity
  have a := sum_weights_ge two_pos h m
  have b := sum_weights_ge (a := 2 + m) (by positivity) (fun j => h (m + j)) (m ^ 2)
  rw [sum_range_add] at all ⊢
  simp only [Nat.cast_add, ← add_assoc]
  have u0 : 0 ≤ ∑ j ∈ range m, (1 - e j) := sum_nonneg fun j _ => sub_nonneg.2 (h j).2
  have v0 : 0 ≤ ∑ j ∈ range (m ^ 2), (1 - e (m + j)) := sum_nonneg fun j _ => sub_nonneg.2 (h _).2
  generalize ∑ j ∈ range m, (1 - e j) = u at *
  generalize ∑ j ∈ range (m ^ 2), (1 - e (m + j)) = v at *
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add a b) m0.le)
  have tangent {q : ℝ} (p : 0 < q) (t : ℝ) : 2 * t - t ^ 2 * q / m ≤ m * q⁻¹ := by
    have : 0 ≤ (m - t * q) ^ 2 / (m * q) := by positivity
    exact sub_nonneg.1 (this.trans_eq (by field_simp; ring))
  have c₁ : m * (2 + m : ℝ)⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ (by positivity)]; linarith
  have c₂ : m * (2 + m + (m ^ 2 : ℕ) : ℝ)⁻¹ ≤ 1 / m := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) m0]; push_cast; linarith
  have c₃ : (1 + x) ^ 2 * (2 + u) / m + (1 - x) ^ 2 * (2 + m + v) / m ≤ 2 - 2 * x ^ 2 + 17 / m := by
    rw [← add_div, div_le_iff₀ m0, add_mul _ (17 / (m : ℝ)), div_mul_cancel₀ _ m0.ne']
    nlinarith [mul_le_mul_of_nonneg_left low x0, mul_le_mul_of_nonneg_left all (sq_nonneg (1 - x))]
  have : (18 : ℝ) / m = 17 / m + 1 / m := by ring
  linarith [tangent (q := 2 + u) (by positivity) (1 + x), tangent (q := 2 + m + v) (by positivity) (1 - x)]

variable {Ω : Lin} [Tensor Ω] {V : Polarised Ω} (P : Points V.const V.field) {N A : Ω.Sub Unit} {s l Λ c τ δ ε u : ℝ}

def cost (s l Λ : ℝ) (N A : Ω.Sub Unit) : ℝ := sInf {c | P.Has s l Λ N A c}

variable {P}

theorem Has.cost_vanishingCodim_le_of_has (h : P.Has s l Λ N A c) (p : 0 < s) (l0 : 0 ≤ l) (z : 0 ≤ Λ) : P.cost s l Λ N A ≤ c :=
  csInf_le ⟨0, fun _ h => (Has.pos h p l0 z).le⟩ h

variable (P) in
structure Optimal (s l Λ τ : ℝ) (N A A' : Ω.Sub Unit) (Y : P.Pt → Ω.Sub Unit) : Prop where
  field : V.field A'
  new : IsNew V.const Y
  defect : Λ * P.defect s A' Y ≤ P.cost s l Λ N A + τ
  slope {l'} : 0 ≤ l' → P.cost s l' Λ N A + (l - l') * exc A' A ≤ P.cost s l Λ N A + τ
  share {Z} : V.const Z → Z ≤ N → ∀ᶠ y in P.generic, exc Z (Y y) ≤ l * exc Z (A ⊔ A') + 2 * τ

theorem Has.exists_optimal (h : P.Has s l Λ N A c) (p : 0 < s) (l0 : 0 ≤ l) (z : 0 ≤ Λ) (t : 0 < τ) : ∃ A' Y, P.Optimal s l Λ τ N A A' Y := by
  obtain ⟨c', h, lt⟩ := exists_lt_of_csInf_lt (s := {c | P.Has s l Λ N A c}) ⟨c, h⟩ (lt_add_of_pos_right (P.cost s l Λ N A) t)
  obtain ⟨A', Y, f, n, h⟩ := Has.mono h p le_rfl le_rfl z le_rfl lt.le
  refine ⟨A', Y, f, n, ?_, fun {l'} l0' => ?_, fun {Z} k le => ?_⟩
  · obtain ⟨y, h⟩ := h.exists
    linarith [mul_nonneg l0 (exc_nonneg A' A), exc_nonneg N (Y y)]
  · exact le_sub_iff_add_le.1 (Has.cost_vanishingCodim_le_of_has ⟨A', Y, f, n, h.mono fun y h => by linarith⟩ p l0' z)
  · by_contra bad
    suffices P.Has s l Λ N A (P.cost s l Λ N A - τ) by linarith [this.cost_vanishingCodim_le_of_has p l0 z]
    refine ⟨A' ⊔ Z, _, Class.sup _ f (V.le k), n.sup (.const k), ?_⟩
    filter_upwards [h, Ultrafilter.eventually_not.2 bad] with y h bad
    have d := mul_le_mul_of_nonneg_left (defect_sup_const p f n k) z
    have e : exc (A' ⊔ Z) A = exc A' A + exc Z (A ⊔ A') := by rw [sup_comm, excess_sup_eq_add₅]
    rw [Pi.sup_apply, exc_sup_eq_sub_of_le le, e]
    linarith [not_le.1 bad]

variable [Complete Ω]

theorem saves_of_potential (Ψ : ℝ → ℝ) (p : 0 < s) (a : V.field A) (e : 0 ≤ ε)
    (step : ∀ Z, V.const Z → Z ≤ N → 0 < Ψ (exc N Z) → ∃ A' Y, V.field A' ∧ IsNew V.const Y ∧ P.defect s A' Y ≤ ε ∧ δ ≤ exc Z (A ⊔ A') ∧
      ∀ᶠ y in P.generic, Ψ (exc N Z) ≤ Ψ (exc N Z + exc Z (Y y)) + exc Z (A ⊔ A')) (r : ℕ) :
    ∀ Z, V.const Z → Z ≤ N → P.Saves (sys Z A) s r (min (Ψ (exc N Z)) (r * δ)) (r * ε) := by
  induction r with
  | zero => exact fun Z _ _ => (saves_zero le_rfl).mono le_rfl (by simp) (by simp)
  | succ r ih =>
    intro Z z le
    obtain h | h := le_or_gt (Ψ (exc N Z)) 0
    · exact (saves_zero le_rfl).mono le_rfl (min_le_of_left_le h) (by positivity)
    obtain ⟨A', Y, f, n, d, g, h⟩ := step Z z le h
    have new := (IsNew.const z).inf n
    refine (saves_step (t := min (Ψ (exc N Z) - exc Z (A ⊔ A')) (r * δ)) (ε := r * ε) p a f new (n := z) (fun _ => inf_le_left)
      (h.mono fun y h => (ih _ (new.mem y) (inf_le_of_left_le le)).mono le_rfl (min_le_min_right _ ?_) le_rfl)).mono le_rfl ?_ ?_
    · rw [Pi.inf_apply, excess_inf_eq_add₂, inf_eq_right.2 le]; linarith
    · rw [← min_add_add_right]; push_cast; exact min_le_min (by linarith) (by linarith)
    · push_cast; linarith [defect_le p f f new n inf_le_right le_rfl]

theorem price_saves_of_graded_families {Δ : ℝ} {x : ℕ → ℝ} {n : ℕ} (p : 0 < s) (k : V.const N) (a : V.field A) (e : 0 ≤ ε) (d : 0 < Δ)
    (step : ∀ j < n, ∀ Z, V.const Z → Z ≤ N → exc N Z < x j → ∃ A' Y, V.field A' ∧ IsNew V.const Y ∧ P.defect s A' Y ≤ ε ∧
      δ ≤ exc Z (A ⊔ A') ∧ ∀ᶠ y in P.generic, exc Z (Y y) ≤ (2 + j) * Δ * exc Z (A ⊔ A')) (r : ℕ) :
    P.Saves (sys N A) s r (min ((∑ j ∈ range n, ((2 + j : ℝ)⁻¹ - (2 + j + 1 : ℝ)⁻¹) * max (x j) 0) / Δ) (r * δ)) (r * ε) := by
  classical
  have w0 (j : ℕ) : 0 ≤ (2 + j : ℝ)⁻¹ - (2 + j + 1 : ℝ)⁻¹ := sub_nonneg.2 (inv_anti₀ (by positivity) (by simp))
  have := saves_of_potential (P := P) (N := N) (δ := δ)
    (fun t => (∑ j ∈ range n, ((2 + j : ℝ)⁻¹ - (2 + j + 1 : ℝ)⁻¹) * max (x j - t) 0) / Δ) p a e (fun Z z le pos => ?_) r N k le_rfl
  · simpa using this
  have ex : ∃ j, j < n ∧ exc N Z < x j := by
    by_contra! h
    rw [sum_eq_zero fun j m => by rw [max_eq_right (sub_nonpos.2 (h j (mem_range.1 m))), mul_zero]] at pos
    simp at pos
  obtain ⟨j, ⟨jn, lt⟩, least⟩ : ∃ j, (j < n ∧ exc N Z < x j) ∧ ∀ i < j, ¬(i < n ∧ exc N Z < x i) := ⟨_, Nat.find_spec ex, fun _ => Nat.find_min ex⟩
  obtain ⟨A', Y, f, new, small, g, h⟩ := step j jn Z z le lt
  refine ⟨A', Y, f, new, small, g, h.mono fun y h => ?_⟩
  have c0 := exc_nonneg Z (Y y)
  generalize exc Z (Y y) = c at *
  generalize exc N Z = t at *
  have key : ∀ m, j ≤ m → ∑ i ∈ range m, ((2 + i : ℝ)⁻¹ - (2 + i + 1 : ℝ)⁻¹) * max (x i - t) 0 ≤
      ∑ i ∈ range m, ((2 + i : ℝ)⁻¹ - (2 + i + 1 : ℝ)⁻¹) * max (x i - (t + c)) 0 + ((2 + j : ℝ)⁻¹ - (2 + m : ℝ)⁻¹) * c := by
    refine Nat.le_induction ?_ fun m _ ih => ?_
    · rw [sub_self, zero_mul, add_zero]
      refine sum_le_sum fun i m => mul_le_mul_of_nonneg_left (le_max_of_le_right (max_le ?_ le_rfl)) (w0 i)
      have := mem_range.1 m
      exact sub_nonpos.2 (not_lt.1 fun h => least i this ⟨this.trans jn, h⟩)
    · have : max (x m - t) 0 ≤ max (x m - (t + c)) 0 + c := by rw [← max_add_add_right]; exact max_le_max (by linarith) (by linarith)
      rw [sum_range_succ, sum_range_succ, Nat.cast_succ, ← add_assoc 2]
      linarith [mul_le_mul_of_nonneg_left this (w0 m)]
  rw [div_add' _ _ _ d.ne', div_le_div_iff_of_pos_right d]
  rw [mul_assoc, ← inv_mul_le_iff₀ (by positivity)] at h
  linarith [key n jn.le, show 0 ≤ (2 + n : ℝ)⁻¹ * c by positivity]

theorem saves_of_has {Δ x : ℝ} {m : ℕ} (p : 0 < s) (k : V.const N) (a : V.field A) (pos : 0 < exc N A) (d : 0 < Δ) (m0 : 0 < m) (z : 0 < Λ) (u0 : 0 < u)
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (d0 : 0 < δ) (small : 3 * δ * (m + m ^ 2 : ℕ) ≤ 1) (full : (1 - δ) * u * exc N A ≤ rawHull V.const u N A)
    (high : P.Has s ((m + m ^ 2 : ℕ) * Δ) Λ N A (m * Δ * exc N A)) (low : x = 0 ∨ P.Has s (m * Δ) Λ N A ((1 - x) * (m * Δ) * exc N A)) (r : ℕ) :
    P.Saves (sys N A) s r (min ((1 + 2 * x ^ 2 - 18 / m) * (u / (m * Δ))) (r * δ) * exc N A) (r * ((m + δ) * Δ * exc N A / Λ)) := by
  set n := m + m ^ 2
  set ρ := exc N A
  have has (j) (l : j < n) : P.Has s ((j + 1 : ℕ) * Δ) Λ N A (m * Δ * ρ) := high.mono p le_rfl (by gcongr; exact l) z.le le_rfl le_rfl
  choose! A' Y o using fun j l => (has j l).exists_optimal (τ := Δ * δ * ρ / 2) p (by positivity) z.le (by positivity)
  let e (j) := max (1 - exc (A' j) A / ρ - 2 * δ) 0
  have mem j : e j ∈ Set.Icc 0 1 := ⟨le_max_right .., max_le (by linarith [div_nonneg (exc_nonneg (A' j) A) pos.le]) zero_le_one⟩
  have sums : ∀ i ≤ n, (∑ j ∈ range i, (1 - e j) - 3 * δ * i) * (Δ * ρ) ≤ P.cost s (i * Δ) Λ N A := by
    intro i
    induction i with
    | zero => intro; simpa using show 0 ≤ P.cost s 0 Λ N A from Real.sInf_nonneg fun _ h => (Has.pos h p le_rfl z.le).le
    | succ i ih =>
      intro l
      have h₁ := (o i l).slope (l' := i * Δ) (by positivity)
      have h₂ : (1 - e i - 2 * δ) * ρ ≤ exc (A' i) A := (le_div_iff₀ pos).1 (by linarith [show _ ≤ e i from le_max_left ..])
      rw [sum_range_succ]; push_cast at h₁ ⊢
      linarith [ih (by omega), mul_le_mul_of_nonneg_left h₂ d.le, show 0 ≤ Δ * δ * ρ by positivity]
  have bound := sum_weights_ge_of_sums m0 mem x0 x1 (by
      obtain rfl | low := low
      · simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; linarith [sum_nonneg fun j (_ : j ∈ range m) => (mem j).1]
      · have := le_of_mul_le_mul_right (((sums m (by omega)).trans (low.cost_vanishingCodim_le_of_has p (by positivity) z.le)).trans_eq
          (show _ = (1 - x) * m * (Δ * ρ) by ring)) (by positivity)
        linarith [show 3 * δ * m ≤ 3 * δ * n by gcongr; omega]) (by
      linarith [le_of_mul_le_mul_right (((sums n le_rfl).trans (high.cost_vanishingCodim_le_of_has p (by positivity) z.le)).trans_eq (mul_assoc ..)) (by positivity)])
  refine (price_saves_of_graded_families (δ := δ * ρ) (ε := (m + δ) * Δ * ρ / Λ) (x := fun j => e j * (u * ρ)) (n := n) p k a (by positivity) d
    (fun j l Z c le lt => ?_) r).mono le_rfl ?_ le_rfl
  · have gain : δ * ρ ≤ exc Z (A ⊔ A' j) := by
      have : e j = 1 - exc (A' j) A / ρ - 2 * δ := (max_choice ..).resolve_right fun h : e j = 0 => by
        rw [h, zero_mul] at lt; exact lt.not_ge (exc_nonneg ..)
      rw [this, show (1 - exc (A' j) A / ρ - 2 * δ) * (u * ρ) = u * (ρ - exc (A' j) A - 2 * δ * ρ) by field_simp] at lt
      have tri := excess_triangle₄ Z (A ⊔ A' j) A
      have := excess_sup_le₂ A (A' j) A
      rw [excess_self₃] at this
      nlinarith [rawHull_le (N := N) (A := A) u0.le c]
    refine ⟨_, _, (o j l).field, (o j l).new, (le_div_iff₀' z).2 ?_, gain, ((o j l).share c le).mono fun y h => ?_⟩
    · linarith [(o j l).defect, (has j l).cost_vanishingCodim_le_of_has p (by positivity) z.le, show 0 ≤ Δ * δ * ρ by positivity]
    · push_cast at h; linarith [mul_le_mul_of_nonneg_left gain d.le]
  · rw [min_mul_of_nonneg _ _ pos.le]
    refine min_le_min ?_ (mul_assoc ..).le
    simp only [fun j => max_eq_left (mul_nonneg (mem j).1 (mul_pos u0 pos).le), ← mul_assoc _ (e _), ← sum_mul]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bound (by positivity)) pos.le).trans_eq ?_
    generalize ∑ j ∈ range n, ((2 + j : ℝ)⁻¹ - (2 + j + 1 : ℝ)⁻¹) * e j = t
    field_simp

variable (P) in
theorem saves_greedy (d : 0 < δ) : ∃ M ≥ (1 : ℝ), ∀ R > 0, ∀ r : ℕ, M * R ≤ r → ∀ ε > 0, ∃ Λ ≥ M, ∀ (X : Sys Ω) (s c x : ℝ), 0 < s → 0 < c →
    X.Over V.const V.field → x ∈ Set.Icc 0 1 → (1 - M⁻¹) * (R * c) ≤ X.hull V.const (R * c) → ¬P.VanishingCodimGe X s (Λ * c) (Λ * c) c →
      x = 0 ∨ ¬P.VanishingCodimGe X s c (Λ * c) ((1 - x) * c) → P.Saves X s r ((1 + 2 * x ^ 2 - δ) * R * X.rank) (ε * X.rank) := by
  obtain ⟨m, fine, m0⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (18 : ℝ)).eventually_le_const d).and (eventually_gt_atTop 0)).exists
  have n1 : (1 : ℝ) ≤ (m + m ^ 2 : ℕ) := by exact_mod_cast Nat.le_add_right_of_le m0
  obtain ⟨n, en⟩ : ∃ n : ℝ, (m + m ^ 2 : ℕ) = n := ⟨_, rfl⟩
  rw [en] at n1
  refine ⟨9 * n, by linarith, fun R R0 r many ε e0 => ⟨9 * n + 2 * r / ε, by simp; positivity, fun X s c x p c0 o ⟨x0, x1⟩ full high low => ?_⟩⟩
  have big : n ≤ 9 * n + 2 * r / ε := by linarith [show 0 ≤ 2 * r / ε by positivity]
  have big' : 2 * r ≤ (9 * n + 2 * r / ε) * ε := (div_le_iff₀ e0).1 (by linarith)
  generalize 9 * n + 2 * r / ε = Λ at *
  have Λ0 : 0 < Λ := by linarith
  have z : 0 ≤ Λ * c := by positivity
  obtain ⟨Q, q, ne, high, low⟩ : ∃ Q, V.const Q ∧ Q ≠ ⊥ ∧ P.HasVanishingWithCodimCost s (Λ * c) (Λ * c) (X * sys Q ⊥) (c * (X.rank * rk Q)) ∧
      (x = 0 ∨ P.HasVanishingWithCodimCost s c (Λ * c) (X * sys Q ⊥) ((1 - x) * c * (X.rank * rk Q))) := by
    obtain ⟨Q, q, ne, high⟩ := not_vanishingCodimGe_iff.1 high
    obtain low | low := low
    · exact ⟨Q, q, ne, high, .inl low⟩
    obtain ⟨Q', q', ne', low⟩ := not_vanishingCodimGe_iff.1 low
    obtain ⟨T, t, nt, e⟩ := Sys.exists_const_mul q ne q' ne'
    have r : rk Q * rk Q' = rk T := by simpa using congrArg Sys.rank e
    refine ⟨T, t, nt, ?_, .inr ?_⟩ <;> rw [← e, ← r]
    · simpa only [mul_assoc] using high.mul_const p z q' ne'
    · simpa only [mul_assoc, mul_comm (rk Q'), mul_comm (sys Q' ⊥)] using low.mul_const p z q ne
  rw [← saves_mul_const o.source q ne]
  rw [← Sys.hull_mul_const V.polarised_const_rich o.source (Sys.over_const q ne) (by positivity)] at full
  have o' := o.mul (Sys.over_const q ne)
  obtain ⟨N, A, e⟩ := (X * sys Q ⊥).exists_rep
  have rk : exc N A = X.rank * rk Q := by simpa using congrArg Sys.rank e
  simp only [← e, ← rk, cost_sys_vanishing_bound_iff_has p z, mul_assoc _ X.rank] at high low o' full ⊢
  have pos : 0 < exc N A := by simpa using o'.pos
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have mc : m * (c / m) = c := by field_simp
  have := saves_of_has (P := P) (N := N) (A := A) (Δ := c / m) (δ := (3 * n)⁻¹) (u := R * c) (Λ := Λ * c) p (by simpa using o'.source) (by simpa using o'.kernel) pos
    (by positivity) m0 (by positivity) (by positivity) x0 x1 (by positivity) (by rw [en]; field_simp; rfl)
    (by rw [← le_div_iff₀ pos, ← Sys.hull_sys]; exact le_trans (by gcongr; norm_num) full)
    (high.mono p le_rfl (by rw [en]; gcongr; exact div_le_self c0.le m1) z le_rfl (by rw [mc])) (by rwa [mc]) r
  refine this.mono le_rfl (mul_le_mul_of_nonneg_right (le_min ?_ ?_) pos.le) ?_
  · rw [mc, mul_div_cancel_right₀ _ c0.ne']; gcongr
  · refine le_trans (b := 3 * R) (by gcongr; nlinarith) ((le_mul_inv_iff₀ (by positivity)).2 (by linarith))
  · have : (3 * n)⁻¹ ≤ m := (inv_le_one_of_one_le₀ (by linarith)).trans m1
    calc _ ≤ r * ((m + m) * (c / m) * exc N A / (Λ * c)) := by gcongr
      _ = 2 * r / Λ * exc N A := by field_simp; ring
      _ ≤ _ := by gcongr; exact (div_le_iff₀' Λ0).2 big'

end SteinbergRankThree.Hodge.Points
