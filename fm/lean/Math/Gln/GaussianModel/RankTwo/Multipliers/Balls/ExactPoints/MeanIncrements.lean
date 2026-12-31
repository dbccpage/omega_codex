import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.NefClasses
import Gln.GaussianModel.MaassForms.Variety.Volume.Main

namespace RankTwoForms.Exact
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf Finset
open scoped BigOperators

section
variable {α : Type} [Fintype α] [DecidableEq α] {n m q : ℕ} {h : (α → ℕ) → ℝ} {x : α → ℝ} {B c : ℝ}

theorem abs_mean_le (p : 0 < n) (b : ∀ e : α → ℕ, (∀ i, e i ≤ n) → |h e| ≤ B) (i) :
    |𝔼 e : α → Fin n, (h (Fin.val ∘ e + Pi.single i 1) - h (Fin.val ∘ e))| ≤ 2 * B / n := by
  have : NeZero n := .of_pos p
  let f (e : {j // j ≠ i} → Fin n) (a : ℕ) := h fun j => if k : j = i then a else e ⟨j, k⟩
  have l (e a) (l : a ≤ n) : |f e a| ≤ B := b _ fun j => by split <;> simp [l]
  rw [Fintype.expect_equiv (Equiv.funSplitAt i _) _ (fun e => f e.2 (e.1 + 1) - f e.2 e.1) fun e => by
    congr 2 <;> ext j <;> by_cases k : j = i <;> simp [k], ← univ_product_univ, expect_product, expect_comm]
  refine (abs_expect_le ..).trans (expect_le univ_nonempty fun e _ => ?_)
  rw [Fintype.expect_eq_sum_div_card, ← sum_range fun a => f e (a + 1) - f e a, sum_range_sub, abs_div, Nat.abs_cast, Fintype.card_fin]
  grw [abs_sub, l e n le_rfl, l e 0 p.le, two_mul]

theorem abs_mean_sub_le (p : 0 < m) (p' : 0 < q) (mono : Monotone h) (x0 : ∀ i, 0 ≤ x i)
    (b : ∀ g : α → ℕ, (∀ i, g i ≤ q + 1) → |h (m • g) - c - ∑ i, g i * x i| ≤ B) (i) :
    |m * 𝔼 e : α → Fin (q * m), (h (Fin.val ∘ e + Pi.single i 1) - h (Fin.val ∘ e)) - x i| ≤ 2 * (B + ∑ i, x i) / q := by
  have : NeZero (q * m) := .of_pos (by positivity)
  have m0 : (0 : ℝ) < m := by positivity
  have k := abs_mean_le (h := fun e => h e - c - ∑ i, e i / m * x i) (B := B + ∑ i, x i) (mul_pos p' p) (fun e l => by
    have l (i) : e i / m ≤ q := Nat.div_le_of_le_mul (mul_comm q m ▸ l i)
    have lo := b (e · / m) fun i => (l i).step
    have hi := b (e · / m + 1) fun i => Nat.succ_le_succ (l i)
    have : h (m • (e · / m)) ≤ h e := mono fun i => Nat.mul_div_le ..
    have : h e ≤ h (m • (e · / m + 1)) := mono fun i => (Nat.lt_mul_div_succ _ p).le
    have : ∑ i, (e i / m : ℕ) * x i ≤ ∑ i, e i / m * x i := by gcongr; exacts [x0 _, Nat.cast_div_le]
    have : ∑ i, e i / m * x i ≤ ∑ i, (e i / m + 1 : ℕ) * x i := by
      gcongr; exacts [x0 _, (div_le_iff₀' m0).2 (mod_cast (Nat.lt_mul_div_succ _ p).le)]
    simp only [Nat.cast_add_one, add_one_mul, sum_add_distrib, abs_le] at *
    constructor <;> linarith) i
  have e (e : α → ℕ) : h (e + Pi.single i 1) - c - ∑ j, (e + Pi.single i 1 : α → ℕ) j / m * x j - (h e - c - ∑ j, e j / m * x j) =
      h (e + Pi.single i 1) - h e - x i / m := by
    simp [add_div, add_mul, sum_add_distrib, Pi.single_apply, ite_div]; ring
  simp only [e] at k
  rw [expect_sub_distrib, Fintype.expect_const, sub_div' m0.ne', abs_div, Nat.abs_cast, Nat.cast_mul, ← div_div, div_le_div_iff_of_pos_right m0] at k
  rwa [mul_comm (m : ℝ)]

end

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {α : Type} {X : Sys (Fun k)} {Z : α → Sys (Fun k)} {ξ : S.SystemClass₂} {ε : ℝ}

theorem exists_pad (s : Finset α) (z : ∀ a, S.Fixed (Z a)) {Λ : α → ℝ} (l : ∀ a ∈ s, dot (S.cls (Z a)) (S.cls (Z a)) / 2 ≤ Λ a) (e : 0 < ε) :
    ∃ T : Sys (Fun k), T.Over S.V.const S.V.field ∧ ∃ m > 0, ∃ κ > 0, ∀ a ∈ s,
      |(T * Z a ^ m).hull S.V.const (Λ a * κ) / κ - dot (S.cls (Z a)) (S.cls (Z a)) / 2| ≤ ε := by
  classical
  have l0 (a h) : 0 ≤ Λ a := (div_nonneg ((nef_cls _).dot_nonneg (nef_cls _)) two_pos.le).trans (l a h)
  obtain ⟨η, h, p⟩ := ((s.eventually_all.2 fun a h => Varieties.hasVolume (z a) _ (l0 a h) _ (half_pos e)).and eventually_mem_nhdsWithin).exists
  obtain ⟨m, h, m0⟩ := ((s.eventually_all.2 h).and (eventually_gt_atTop 0)).exists
  obtain ⟨V, κ, b, κ0, t⟩ := S.V.exists_pad (a := fun _ => η * m) (ε := ε / 2 * m ^ 2) (s.image fun a => (Z a ^ m, Λ a * m ^ 2))
    (fun _ => mul_pos p (by positivity)) (by positivity)
  refine ⟨∏ i, V i, .prod fun i _ => b.over i, m, m0, m ^ 2 * κ, by positivity, fun a i => ?_⟩
  have t := t _ (mem_image_of_mem _ i) ((z a).isOver.pow m) (mul_nonneg (l0 a i) (sq_nonneg _))
  have h := h a i
  rw [Varieties.volume_eq_vol (.cls _), Varieties.vol, Fintype.card_fin, sq (Varieties.Cl.toChow _), ← dot_cls, min_eq_left (by simpa using l a i)] at h
  rw [← div_le_iff₀ (by positivity), ← abs_sq (m : ℝ), ← abs_div, abs_sq, sub_div, div_div, mul_comm κ, mul_assoc] at t
  simp only [Varieties.hullAt, Variety.family_unit, Variety.family_term, Pi.pow_apply, one_pow, mul_one, div_one, Varieties.lim_const] at h
  exact (abs_sub_le ..).trans ((add_le_add t h).trans_eq (add_halves ε))

theorem exists_mean [Fintype α] (x : S.Fixed X) (z : ∀ a, S.Fixed (Z a)) (e : 0 < ε) :
    ∃ P : Sys (Fun k), P.Over S.V.const S.V.field ∧ ∃ Λ ≥ 0, ∃ t > 0, ∀ a, ∀ θ ∈ ({1, 2} : Finset ℝ),
      |((P * Z a).hull S.V.const (θ * Λ) - P.hull S.V.const (θ * Λ)) / t - dot (S.cls X) (S.cls (Z a))| ≤ ε := by
  classical
  let W (g : α → ℕ) := ∏ a, Z a ^ g a
  let v (Y) := dot (S.cls Y) (S.cls Y) / 2
  have v0 (Y) : 0 ≤ v Y := div_nonneg ((nef_cls _).dot_nonneg (nef_cls _)) two_pos.le
  have w (g) : S.Fixed (W g) := .prod fun a _ => (z a).pow _
  have add (g g') : W (g + g') = W g * W g' := by simp [W, pow_add, prod_mul_distrib]
  obtain ⟨q, hq, q0⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (2 * (2 + ∑ a, dot (S.cls X) (S.cls (Z a))))).eventually_le_const e).and
    (eventually_gt_atTop 0)).exists
  let s : Finset (α → ℕ) := Iic fun _ => q + 1
  obtain ⟨L, hL, L0⟩ := ((s.eventually_all.2 fun g _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop (v (W g))).and (eventually_gt_atTop 0)).exists
  obtain ⟨Λ, hΛ, Λ0⟩ := ((s.eventually_all.2 fun g _ => eventually_ge_atTop (v (X ^ L * W g))).and (eventually_ge_atTop 0)).exists
  obtain ⟨T, t, m, m0, κ, κ0, h⟩ := exists_pad (s ×ˢ {1, 2}) (fun p => (x.pow L).mul (w p.1)) (Λ := fun p => p.2 * Λ)
    (fun p h => (hΛ _ (mem_product.1 h).1).trans (le_mul_of_one_le_left Λ0 (by grind))) (Nat.cast_pos.2 L0)
  have o (g) := (t.mul ((x.pow L).pow m).isOver).mul (w g).isOver
  have : NeZero (q * m) := .of_pos (by positivity)
  obtain ⟨P, mix⟩ := Sys.exists_isMix (p := fun _ => (Fintype.card (α → Fin (q * m)) : ℝ)⁻¹) S.V.packings (fun e : α → Fin (q * m) => (o (Fin.val ∘ e)).pos)
    (fun _ => by positivity) (by simp [q0.ne', m0.ne'])
  have p := mix.over S.V.le fun _ => o _
  refine ⟨P, p, Λ * κ, by positivity, κ * L / m, by positivity, fun a θ i => le_trans ?_ hq⟩
  have l : 0 ≤ θ * (Λ * κ) := mul_nonneg (by grind) (by positivity)
  convert abs_mean_sub_le (h := fun e => (T * (X ^ L) ^ m * W e).hull S.V.const (θ * (Λ * κ)) / κ / L) (c := L * v X) (B := 2) m0 q0 (fun g g' le => ?_)
    (fun a => (nef_cls (S := S) X).dot_nonneg (nef_cls (Z a))) (fun g le => ?_) a using 3
  · have : W (Pi.single a 1) = Z a := by simp [W, Pi.single_apply]
    rw [mix.hull_mul S.rich (fun _ => o _) (z a).isOver l, mix.hull S.rich (fun _ => (o _).source) p.pos l]
    simp only [Fintype.expect_eq_sum_div_card, add, this, ← mul_sum, sum_sub_distrib, ← sum_div, mul_assoc]
    field_simp
  · obtain ⟨d, rfl⟩ := exists_add_of_le le
    dsimp only
    grw [add, ← mul_assoc _ (W g), ← Sys.hull_le_mul S.rich (o g).source (w d).isOver l]
  · have h : |_ - v _| ≤ _ := h (g, θ) (mem_product.2 ⟨mem_Iic.2 le, i⟩)
    have e : v (X ^ L * W g) = L * (L * v X + ∑ a, g a * dot (S.cls X) (S.cls (Z a))) + v (W g) := by
      have : dot (S.cls X) (S.cls (W g)) = ∑ a, g a * dot (S.cls X) (S.cls (Z a)) := by simp [W, cls_prod fun a _ => (z a).pow _, cls_pow (z _)]
      simp [v, cls_mul (x.pow L) (w g), cls_pow x, ← this, dot_comm _ (S.cls X)]; ring
    have : W (m • g) = W g ^ m := by simp [W, ← prod_pow, pow_mul']
    rw [this, mul_assoc, ← mul_pow, ← mul_assoc θ, sub_sub, div_sub' (by positivity), abs_div, Nat.abs_cast, div_le_iff₀ (by positivity)]
    simp only [e, abs_le] at h ⊢
    constructor <;> linarith [v0 (W g), hL g (mem_Iic.2 le)]

theorem exists_curve (n : Nef ξ) (s : Finset (Sys (Fun k))) (e : 0 < ε) : ∃ P : Sys (Fun k), S.V.const P.source ∧ ∃ Λ ≥ 0, ∃ t > 0, ∃ c,
    ∀ Z ∈ s, S.Fixed Z → ∀ θ ∈ Set.Icc 1 2, |((P * Z).raw S.V.const (θ * Λ) / Z.rank - c) / t - dot ξ (S.cls Z)| ≤ ε := by
  classical
  obtain ⟨X, x, lim⟩ := n.exists_tendsto
  obtain ⟨j, near⟩ := (s.eventually_all.2 fun Z _ => (lim.dot (tendsto_const_nhds (x := S.cls Z))).eventually (eventually_abs_sub_lt _ (half_pos e))).exists
  obtain ⟨P, p, Λ, l, t, t0, h⟩ := exists_mean (x j) (fun Z : s.filter S.Fixed => (mem_filter.1 Z.2).2) (half_pos e)
  obtain ⟨N, A, rfl⟩ := P.exists_rep
  obtain ⟨n, -, r⟩ := Sys.over_sys.1 p
  obtain ⟨J, m⟩ : ∃ J, IsMinimiser S.V.const Λ N A J := ⟨_, isMinimiser n l A⟩
  refine ⟨sys N (A ⊔ J), by simpa, Λ, l, t * exc N A, by positivity, exc N J, fun Z i z θ ⟨lo, hi⟩ => ?_⟩
  have ⟨c, _, z0⟩ := z.isOver
  have l' : 0 ≤ 2 * Λ := by positivity
  have h (θ k) := h ⟨Z, mem_filter.2 ⟨i, z⟩⟩ θ k
  simp only [Sys.hull_eq_div, Sys.rank_mul, Sys.rank_sys, Sys.raw_sys_eq_unnormalisedHull, div_mul_eq_div_div_swap, ← sub_div] at h
  simp only [div_div _ _ t, mul_comm _ t] at h
  have a : (sys N A * Z).raw S.V.const (1 * Λ) / Z.rank - rawHull S.V.const (1 * Λ) N A ≤ (sys N (A ⊔ J) * Z).raw S.V.const (θ * Λ) / Z.rank - exc N J := by
    grw [← lo, one_mul, m.eq, Sys.mul_le_quot_add l n c A J]
    exact le_of_eq (by field_simp; ring)
  have b : (sys N (A ⊔ J) * Z).raw S.V.const (θ * Λ) / Z.rank - exc N J ≤ (sys N A * Z).raw S.V.const (2 * Λ) / Z.rank - rawHull S.V.const (2 * Λ) N A := by
    grw [hi, ← Sys.mul_add_quot m.mem l' m.le A Z, ← Sys.unnormalizedHull_le_mul (X := sys J A) S.rich (by simpa using m.mem) c l', rawHull_le_add_excess l' N J]
    exact le_of_eq (by rw [Sys.raw_sys_eq_unnormalisedHull]; field_simp; ring)
  rw [← div_le_div_iff_of_pos_right (mul_pos t0 r)] at a b
  have := abs_lt.1 (near Z i); have := abs_le.1 (h 1 (by simp)); have := abs_le.1 (h 2 (by simp))
  rw [abs_le]; constructor <;> linarith

end RankTwoForms.Exact
