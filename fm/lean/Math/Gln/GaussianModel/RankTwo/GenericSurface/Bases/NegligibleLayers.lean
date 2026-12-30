import Gln.GaussianModel.RankTwo.GenericSurface.Bases.SurfaceFamily

noncomputable section
namespace RankTwoForms.Bases
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Real Filter Topology Member Finset

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {X : Sys Ω} {q D θ : ℝ}

theorem Layers.exists_weight_bound₂ (L : Layers k F X q) {good} (sub : good ⊆ L.all) (most : 3 / 4 ≤ ∑ l ∈ good, L.w l) (lq : log q ≤ 1 / 4) (D0 : 0 < D)
    (dev : ∑ l ∈ L.all, L.w l * |log (q ^ l) - ent k X| ≤ D) :
    ∃ l ∈ good, 1 / (8 * (⌈8 * D / log q⌉₊ + 1)) ≤ L.w l ∧ L.piece l = layerOf k X (q ^ l) (q ^ (l + 1)) := by
  have p := log_pos L.ratio
  have near := L.markov (ε := 1 / 4) (b := 4 * D) (fun _ _ _ => abs_nonneg _) (by positivity) (dev.trans (by linarith))
  set W := {l ∈ L.all | 0 < L.w l ∧ |log (q ^ l) - ent k X| ≤ 4 * D}
  have w : 1 / 4 ≤ ∑ l ∈ (good ∩ W).erase L.n, L.w l := by
    have a := sum_le_sum_of_subset_of_nonneg (union_subset sub (filter_subset _ _ : W ⊆ _)) fun l _ _ => L.w_nonneg l
    have b := sum_le_sum_of_subset_of_nonneg (insert_erase_subset L.n (good ∩ W)) fun l _ _ => L.w_nonneg l
    rw [sum_insert (by simp)] at b
    linarith [L.sum_all, L.last, sum_union_inter (s₁ := good) (s₂ := W) (f := L.w)]
  have c : #((good ∩ W).erase L.n) ≤ ⌈8 * D / log q⌉₊ + 1 := by
    refine (card_le_card (t := Icc ⌈(ent k X - 4 * D) / log q⌉₊ (⌈(ent k X - 4 * D) / log q⌉₊ + ⌈8 * D / log q⌉₊)) fun l m => ?_).trans (by simp; omega)
    have b := abs_le.1 (mem_filter.1 (mem_inter.1 (mem_of_mem_erase m)).2).2.2
    rw [log_pow] at b
    grw [mem_Icc, Nat.ceil_le, ← Nat.cast_le (α := ℝ), Nat.cast_add, ← Nat.le_ceil, ← Nat.le_ceil, ← add_div, div_le_iff₀ p, le_div_iff₀ p]
    constructor <;> linarith
  by_contra! H
  have := sum_le_card_nsmul ((good ∩ W).erase L.n) L.w _ fun l m => le_of_not_ge fun h => H l (mem_inter.1 (mem_of_mem_erase m)).1 h <| by
    have : l < L.n := (mem_range_succ_iff.1 (sub (mem_inter.1 (mem_of_mem_erase m)).1)).lt_of_ne (ne_of_mem_erase m)
    simp [Chain.slice, Chain.step, layerOf, this, this.le]
  grw [← w, nsmul_eq_mul, c] at this
  push_cast at this; field_simp at this; linarith

omit [Tensor Ω] [Complete Ω] in
theorem exists_layer (C : ℕ) (t0 : 0 < θ) (t1 : θ ≤ 1 / 2) : ∃ c > 0, c ≤ θ ∧
    ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {h : Fin 2 → Height k F} (A : Spanning h C), ∀ u > 0, ∀ t : Set (Sys Ω), t.Finite →
      ∃ s ν ν' κ, (0 < ν ∧ ν < ν') ∧ ν' ≤ (1 + θ) * ν ∧ weight s * (A.prod s).rank ≤ θ * u * (layerOf k (A.prod s) ν ν').rank ∧
        A.Pad (layerOf k (A.prod s) ν ν') κ (fun _ => c * u) 0 (θ ^ 2) t ∧ ∀ X ∈ t, X.Over k F →
          ∃ V, ∃ D > 0, Height.IsBox h V (fun _ => D) (θ * u) θ ∧ Near k (layerOf k (A.prod s) ν ν' * X * ∏ i, V i) (κ * D ^ 2) (16 * θ) := by
  have t2 : θ ^ 2 ≤ 1 / 4 := by nlinarith
  obtain ⟨r, r0, r1, r2, r3⟩ : ∃ r > 0, r ≤ θ ∧ r ≤ θ ^ 2 ∧ r ≤ (θ ^ 2 / 16) ^ 3 := ⟨min θ (min (θ ^ 2) ((θ ^ 2 / 16) ^ 3)), by positivity, by simp⟩
  have lq : log (1 + r) ≤ r := by simpa using log_le_sub_one_of_pos (x := 1 + r) (by positivity)
  have q1 := lt_add_of_pos_right 1 r0
  obtain ⟨c, c0, c1⟩ := Degree.exists_small (b := 0) (fun c => max (c - θ) ((300 / θ ^ 2) ^ 3 * c - θ * (1 / (8 * (⌈8 * (2 * C + 10) / log (1 + r)⌉₊ + 1)))))
    (by simp [t0]; positivity)
  simp only [max_lt_iff, sub_neg] at c1
  refine ⟨c, c0, c1.1.le, fun {Ω _ _ k F h} A u u0 t f => ?_⟩
  choose! V W D D0 δ δ0 v near using fun X (x : Sys.Over X k F) => A.exists_large x t0 (by linarith) (mul_pos c0 u0) (lt_min (mul_pos t0 u0) t0) (c * u)
  obtain ⟨s, w, pow, -, H⟩ := A.exists_layers (pow_pos t0 2) (by linarith) (mul_pos c0 u0) (f.union (f.image W))
  obtain ⟨L⟩ := nonempty_layers (A.alg s).1 (h 0).le q1
  obtain ⟨good, sub, most, H⟩ := H _ (lq.trans r3) L
  obtain ⟨l, m, big, e⟩ := L.exists_weight_bound₂ (D := 2 * C + 10) sub (by linarith) (by linarith) (by positivity) (by linarith [L.deviation A.rich pow])
  have p := e ▸ H l m
  have := (A.alg s).1.pos
  refine ⟨s, _, _, _, ⟨by positivity, pow_lt_pow_right₀ q1 l.lt_succ_self⟩, by rw [pow_succ']; gcongr, ?_, p.mono le_rfl le_rfl (by simp), fun X m x =>
    ⟨_, _, D0 X x, (v X x).mono (by simp) (by simp), near X x _ _ _ (p.mono (δ0 X x).le le_rfl (by simpa using .inr ⟨X, m, rfl⟩)) (by simp)⟩⟩
  rw [← e, L.rank_piece]; linear_combination (A.prod s).rank * (w + u * (c1.2.le + θ * big))

end

variable {I α : Type} [Countable α] {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)]

structure LayerBase (𝓕 : Varieties Ω (Fin 2)) (prod : ∀ n, Multiset Member → Sys (Ω n)) (X : α → ∀ n, Sys (Ω n)) where
  s : I → Multiset Member
  (ν ν' κ : I → ℝ)
  O (n) : Sys (Ω n)
  eq (n) : O n = layerOf (𝓕.const n) (prod n (s n)) (ν n) (ν' n)
  prices (n) : 0 < ν n ∧ ν n < ν' n
  pos (n) : 0 < κ n
  small : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ν' n ≤ (1 + ε) * ν n ∧ weight (s n) * (prod n (s n)).rank ≤ ε * 𝓕.unit n * (O n).rank
  box : 𝓕.Box O 0
  absorbed (j) : 𝓕.Absorbed (O * X j) κ
  isPad {j a} : 𝓕.Box (X j) a → (∀ i, 0 < a i) → 𝓕.IsPad (O * X j) κ a

theorem nonempty_layerBase {𝓕 : Varieties Ω (Fin 2)} {C} (A : ∀ n, Spanning (𝓕.term n).height C) {X : α → ∀ n, Sys (Ω n)} (x : ∀ j, 𝓕.Over (X j)) :
    Nonempty (LayerBase 𝓕 (fun n => (A n).prod) X) := by
  obtain ⟨θ, -, t, lim⟩ := exists_seq_strictAnti_tendsto' (one_half_pos (α := ℝ))
  obtain ⟨f, inj⟩ := exists_injective_nat α
  choose c c0 ct H using fun m => exists_layer C (t m).1 (t m).2.le
  obtain ⟨k, top, fine⟩ := (slow_tendsto.and (eventually_countable_forall.2 fun j => eventually_imp_distrib_left.2 fun b : 𝓕.Box (X j) (𝓕.deg (X j)) =>
    slow_of_eventually (.of_forall fun m => b _ (mul_pos (t m).1 (c0 m))))).exists
  have u := 𝓕.unit_pos
  have d0 (n) := mul_pos (c0 (k n)) (u n)
  have small {ε : ℝ} (e : 0 < ε) := top.eventually (lim.eventually_le_const e)
  choose s ν ν' κ prices thin w pad ab using fun n => H (k n) (A n) _ (u n) _ (((Set.finite_Iic (k n)).preimage inj.injOn).image (X · n))
  obtain ⟨O, eq⟩ : ∃ O : ∀ n, _, ∀ n, O n = layerOf (𝓕.const n) ((A n).prod (s n)) (ν n) (ν' n) := ⟨_, fun _ => rfl⟩
  simp only [← eq] at w pad ab
  have o : 𝓕.Over O := .of_forall fun n => (pad n).alg.1
  have k0 (n) := mul_pos (pad n).unit_pos (pow_pos (u n) 2)
  have tilt (n i) {Λ} (z : 0 ≤ Λ) := ((pad n).alg.rat.tilt_le i z).trans ((pad n).deg_le i)
  replace ab (j) := absorbed_of_near (𝓕 := 𝓕) (X := O * X j) (κ := κ) fun ε e => by
    filter_upwards [x j, small (ε := ε / 16) (by positivity), top.eventually_ge_atTop (f j)] with n x l m
    obtain ⟨V, D, D0, v, near⟩ := ab n _ ⟨j, m, rfl⟩ x
    exact ⟨(pad n).unit_pos, V, D, D0, v.mono (by nlinarith only [u n, l, e]) (by linarith), near.mono (by linarith)⟩
  have r := o.rational (a := 0) fun i Λ => le_of_forall_gt_imp_ge_of_dense fun ε e => o.tilt_le Λ.cast_nonneg ((small e).mono fun n l =>
    (tilt n i (𝓕.mul_unit_nonneg_for_price Λ.cast_nonneg n)).trans (mul_le_mul_of_nonneg_right ((ct _).trans l) (u n).le))
  have box := (r.1.even_zero fun i => (r.2 i).antisymm (Varieties.deg_nonneg ..)).box (i := 0) (by simp)
  refine ⟨s, ν, ν', _, O, eq, prices, k0, fun ε e => (small e).mono fun n l => ?_, box, ab, fun {j a} b a0 => ?_⟩
  · have := u n; have := (prices n).1; have := (O n).rank_nonneg
    exact ⟨(thin n).trans (by gcongr), (w n).trans (by gcongr)⟩
  obtain ⟨V, v⟩ := Filter.skolem.1 (fine j (b.even.deg_eq ▸ b))
  have p := prod_pos (s := univ) fun i _ => a0 i
  have y : 1 ≤ 𝓕.hullIn _ _ _ := yomdin_at (𝓕 := { 𝓕 with unit := _, unit_pos := d0 }) (b := 1) (V := V) (t := fun n i => a i / c (k n)) univ o
    (fun n => one_pos.trans_le (pad n).one_le) one_pos ((𝓕.lim_congr (.of_forall fun n => by
      have z := zero_le_one.trans (pad n).one_le
      rw [one_mul]
      exact (div_le_one_of_le₀ ((pad n).alg.1.hull_le z) z).antisymm (by linarith [cap_le_log (pad n).alg.1.1 (pad n).one_le, (pad n).full]))).trans (𝓕.lim_const 1))
    (by simp) (fun i _ Λ => Over.tilt_le (by exact o) Λ.cast_nonneg (.of_forall fun n => by simpa using tilt n i (mul_nonneg Λ.cast_nonneg (d0 n).le)))
    (fun n i _ => div_pos (a0 i) (c0 _)) fun ε e => by
      filter_upwards [v, small e] with n v l
      simpa [← mul_assoc, (c0 _).ne', b.even.deg_eq] using v.1.mono (t' := ε * (c (k n) * 𝓕.unit n)) (η' := ε) (by nlinarith only [d0 n, l])
        (by nlinarith only [l, ct (k n), (t (k n)).1, (t (k n)).2])
  rw [hullIn_congr (X := fun n => O n * ∏ i, V n i) (Y := O * X j) (κ' := fun n => κ n * 𝓕.unit n ^ 2 * ∏ i, a i) (v.mono fun n v => congrArg _ v.2)
    (.of_forall fun n => by have := c0 (k n); simp; field), hullIn_unit (o.mul (x j)) k0 p (by positivity), one_le_div p,
    (ab j).even (a := a) k0 (by simpa using (box.mul b).even)
      (le_mul_of_one_le_left p.le (by simp))] at y
  exact ⟨a0, k0, by simpa using box.mul b, (hullIn_le (o.mul (x j)) k0 p.le).antisymm y, ab j⟩

theorem _root_.RankTwoForms.GenericSurface.nonempty_layerBase {Ω : Lin} [Tensor Ω] [Complete Ω] (S : GenericSurface Ω) {𝓕 : Varieties (fun _ : I => Ω) (Fin 2)}
    (e : ∀ n, 𝓕.term n = S.variety) {X : α → I → Sys Ω} (x : ∀ j, 𝓕.Over (X j)) : Nonempty (LayerBase 𝓕 (fun _ => S.prod) X) := by
  obtain ⟨𝒰, V, u, p⟩ := 𝓕
  obtain rfl : V = _ := funext e
  exact Bases.nonempty_layerBase (fun _ => S.spanning) x

end RankTwoForms.Bases
