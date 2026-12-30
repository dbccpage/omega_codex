import Gln.GaussianModel.SteinbergRankThree.Lamination.Ideals.Sums
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ideals.Transverse

noncomputable section

namespace SteinbergRankThree.Lam.Ideals

open GaussianFoundations Maass RankTwoForms Half Function Filter Topology Finset
open scoped NNReal

theorem sup_rpow_le {q r : ℝ≥0} {w : ℝ} (o : r ≤ 1) (p : 0 ≤ w) (m : ℕ) : (q ⊔ r) ^ (m * w) ≤ (q ^ m ⊔ r) ^ w := by
  rw [NNReal.rpow_natCast_mul]; gcongr ?_ ^ _
  obtain rfl | n := eq_or_ne m 0
  · simp
  · obtain l | l := le_total q r <;> simp [l, pow_le_of_le_one zero_le o n]

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ψ φ χ : Profile 𝔾} {t w : ℝ} {V O S : Set Gt}

theorem le_space {T : DisjointFramings K (Fin 4)} {X Y} (h) (a : X ≤ (frame T h 0).space ⊓ (frame T h 1).space)
    (b : Y ≤ (frame T h 2).space ⊓ (frame T h 3).space) : X ⊓ Y ≤ T.source.space := by
  grw [a, b, T.space_eq]; refine le_iInf fun a => ?_
  fin_cases a <;> simp [inf_le_of_left_le, inf_le_of_right_le]

variable (s : Sparse graphSpread V)
include s

variable (K) in
theorem exists_thin (v : V ∈ 𝓝 1) {p : Gt × Gt → Prop} (m : ∀ᶠ x in 𝓝 (1, 1), p x) (o : 0 ≤ t) (l : t < w) (n : ℕ) :
    ∃ (ε : Profile 𝔾) (W : ℝ), 0 < ε 1 ∧ tsupport ε ⊆ V ∧ ∀ {T : DisjointFramings K (Fin 4)} {h x y}, (∀ a, W < (T a).w) → IsNefAfterTwistsCost σ n y → (∀ g z, x g z ≤ 1) →
      (∀ g z v v' r, p (v, v') → Near h g z 0 2 v r → Near h g z 1 3 v' r → x g z ≤ (y g z ⊔ r) ^ w) →
        sec T x ≤ sec T (fun g z => y g z ^ t) ⊔ ((frame T h 0).D (frame T h 2) ε ⊔ (frame T h 1).D (frame T h 3) ε) := by
  rw [nhds_prod_eq, eventually_prod_self_iff'] at m
  obtain ⟨U, u, m⟩ := m
  obtain ⟨η, p, l⟩ : ∃ η > 0, t + η + η < w := ⟨(w - t) / 3, by linarith, by linarith⟩
  obtain ⟨ε, k, e, c⟩ := exists_bump (G := 𝔾) (isCompact_singleton (x := 1)) (nhdsSet_singleton.le (inter_mem u v)) p.le
  obtain ⟨k, kv⟩ := Set.subset_inter_iff.1 k
  have c := whole_steps (n := 1) s kv p (by rwa [Nat.cast_one, one_mul])
  refine ⟨ε, (n + 1 * graphCostWidth : ℕ) * w ⊔ graphCostWidth * ε.peak, p.trans_eq (e 1 rfl).symm, kv, fun {T h x y} W C one H => ?_⟩
  refine sec_le (y := ![y, near h 0 2 (steps η ε ·), near h 1 3 (steps η ε ·)]) (t := ![t, η, η]) (fun k => ?_)
    (by simp [Fin.forall_fin_succ, o, p.le]) (by simpa [Fin.sum_univ_three]) (fun a => le_sup_left.trans_lt (W a)) (fun g z => ?_) fun k => ?_
  · fin_cases k; exacts [C.mono le_self_add, (c.isNefAfterTwistsCost_near h (by decide)).mono le_add_self, (c.isNefAfterTwistsCost_near h (by decide)).mono le_add_self]
  · obtain ⟨v, r, a, e⟩ := exists_near s h 0 2 g z; obtain ⟨v', r', b, e'⟩ := exists_near s h 1 3 g z
    specialize e _ (steps_eq_zero (η := η) kv); specialize e' _ (steps_eq_zero (η := η) kv)
    obtain i | i := Nat.le_one_iff_eq_zero_or_eq_one.1 (c.le v)
    · exact ⟨1, by simp [e, i, one]⟩
    obtain j | j := Nat.le_one_iff_eq_zero_or_eq_one.1 (c.le v')
    · exact ⟨2, by simp [e', j, one]⟩
    have mem {v} (i : steps η ε v = 1) : v ∈ U := not_imp_comm.1 (steps_eq_zero k v) (i.trans_ne one_ne_zero)
    specialize H g z v v' (r ⊔ r') (m _ (mem i) _ (mem j)) (a.mono le_sup_left (sup_le a.1 b.1)) (b.mono le_sup_right (sup_le a.1 b.1))
    obtain f | f | f : y g z ⊔ (r ⊔ r') = y g z ∨ y g z ⊔ (r ⊔ r') = r ∨ y g z ⊔ (r ⊔ r') = r' :=
      (max_choice (y g z) _).imp_right fun e => by rw [e]; exact max_choice ..
    all_goals rw [f] at H
    exacts [⟨0, H⟩, ⟨1, by simpa [e, i]⟩, ⟨2, by simpa [e', j]⟩]
  · have f := fits s kv W; fin_cases k
    exacts [le_sup_left, le_sup_of_le_right (le_sup_of_le_left (sec_steps f p)), le_sup_of_le_right (le_sup_of_le_right (sec_steps f p))]

variable {h : Fin 4 → Gt} {g : Fin 4 → G} {z : Fin 4 → Hs} {v v' : Gt} {r : ℝ≥0} {m : Gt → ℕ}

theorem near_mul_le {ψ φ : Gt → ℝ} (a : ∀ u, 0 ≤ ψ u) (b : ∀ u, 0 ≤ φ u) (c : ∀ u ∉ V, m u = 0) (p : 0 ≤ w) (x : Near h g z 0 2 v r)
    (y : Near h g z 1 3 v' r) (H : ∀ u, m u ≠ 0 → m u * w ≤ ψ u + φ (v' * (u * v⁻¹))) :
    near h 0 1 ψ g z * near h 2 3 φ g z ≤ (near h 0 1 (m ·) g z ⊔ r) ^ w := by
  obtain ⟨u, q, n, e⟩ := exists_near s h 0 1 g z
  have k := ((x.symm.trans n).trans y).mono (s := q ⊔ r) (by simp [le_total]) (sup_le n.1 x.1)
  grw [e _ c, ← sup_rpow_le x.1 p, (n.mono le_sup_left k.1).le (a _) le_rfl, k.le (b _) le_rfl, ← NNReal.rpow_add_of_nonneg _ (a _) (b _)]
  refine Real.rpow_le_rpow_of_exponent_ge' (q ⊔ r).2 k.1 (by positivity) ?_
  by_cases i : m u = 0
  exacts [by simpa [i] using add_nonneg (a _) (b _), H u i]

theorem near_le_mul {χ : Gt → ℝ} (a : ∀ u, 0 ≤ χ u) (c : ∀ u ∉ V, m u = 0) (x : Near h g z 0 2 v r) (y : Near h g z 1 3 v' r)
    (H : ∀ u, m u ≠ 0 → m u * 4 ≤ χ u ⊓ χ (v'⁻¹ * (u * v))) : near h 0 1 χ g z ≤ (near h 0 1 (m ·) g z * near h 2 3 (m ·) g z ⊔ r) ^ (2 : ℝ) := by
  have key {u v q} (n : Near h g z 0 1 v (q ⊔ r)) (k : m u ≠ 0 → m u * 4 ≤ χ v) : near h 0 1 χ g z ≤ (q ^ m u ⊔ r) ^ (4 : ℝ) :=
    (n.le (by positivity) ((eq_or_ne (m u) 0).elim (fun e => by simp [e, a]) k)).trans (sup_rpow_le x.1 zero_le_four _)
  have sq {a b : ℝ≥0} (l : a ≤ b) : (a ⊔ r) ^ (4 : ℝ) ≤ (a * b ⊔ r) ^ (2 : ℝ) := by
    grw [← l, ← pow_two, ← sup_rpow_le x.1 zero_le_two]; norm_num
  obtain ⟨u, q, n, f⟩ := exists_near s h 0 1 g z; obtain ⟨u', q', n', f'⟩ := exists_near s h 2 3 g z
  rw [f _ c, f' _ c]
  obtain l | l := le_total (q ^ m u) (q' ^ m u')
  · exact (key (n.mono le_sup_left (sup_le n.1 x.1)) fun i => (H u i).trans inf_le_left).trans (sq l)
  · rw [mul_comm (q ^ _)]
    exact (key (((x.trans n').trans y.symm).mono (by simp [le_total]) (sup_le n'.1 x.1)) fun i => (H u' i).trans inf_le_right).trans (sq l)

theorem mul_le (v : V ∈ 𝓝 1) (a : tsupport ψ ⊆ V) (b : tsupport φ ⊆ V) (H : ∀ u ∈ tsupport χ, χ u < ψ u + φ u) :
    ∃ (ε : Profile 𝔾) (w : ℝ), 0 < ε 1 ∧ tsupport ε ⊆ V ∧ ∀ T₀ T₀' T₁ T₁', Frame.Apart (frames K) w [T₀, T₀', T₁, T₁'] →
      T₀.D T₀' ψ ⊓ T₁.D T₁' φ ≤ T₀.D T₀' χ ⊔ (T₀.D T₁ ε ⊔ T₀'.D T₁' ε) := by
  have c : tsupport χ ⊆ V := fun u m => by_contra fun n => (H u m).not_ge <| by
    rw [image_eq_zero_of_notMem_tsupport (mt (@a u) n), image_eq_zero_of_notMem_tsupport (mt (@b u) n), zero_add]; exact χ.nonneg u
  obtain ⟨η, p, H⟩ := margin_mul_le H
  obtain ⟨n, C⟩ := exists_nat_ge (χ.peak / η)
  obtain ⟨ε, w, o, l, k⟩ := exists_thin K s v H p.le (lt_mul_of_one_lt_right p (lt_add_of_pos_right 1 p)) (n * graphCostWidth)
  refine ⟨ε, rate * (w ⊔ (graphCostWidth * ψ.peak ⊔ graphCostWidth * φ.peak ⊔ graphCostWidth * χ.peak) + 1), o, l, fun T₀ T₁ T₂ T₃ A => ?_⟩
  obtain ⟨T, h, e, W⟩ := exists_framings_lt ![T₀, T₁, T₂, T₃] A
  obtain ⟨rfl, rfl, rfl, rfl⟩ : frame T h 0 = T₀ ∧ frame T h 1 = T₁ ∧ frame T h 2 = T₂ ∧ frame T h 3 = T₃ := ⟨e 0, e 1, e 2, e 3⟩
  refine le_trans (le_inf ?_ le_rfl) ((inf_le_sec (h := h) (fits s a W) (fits s b W) p).trans ?_)
  · exact le_space h (Frame.D_le ..) (Frame.D_le ..)
  refine le_trans ?_ (sup_le_sup_right (sec_steps (fits s c W) p zero_ne_one) _)
  refine k (fun a => le_sup_left.trans_lt (W a)) ((whole_steps s c p ((div_le_iff₀ p).1 C)).isNefAfterTwistsCost_near h zero_ne_one)
    (fun _ _ => mul_le_one' near_le_one near_le_one) fun g z v v' r H x y => ?_
  refine near_mul_le s (Divisor.nonneg _) (Divisor.nonneg _) (steps_eq_zero c) (by positivity) x y fun u i => ?_
  grw [← mul_assoc, steps_le p]; exact (H u (not_imp_comm.1 (steps_eq_zero le_rfl u) i)).le

theorem le_mul (v : V ∈ 𝓝 1) (o : IsOpen O) (a : tsupport ψ ⊆ O) (b : O ⊆ V) :
    ∃ (χ ε : Profile 𝔾) (w : ℝ), tsupport χ ⊆ O ∧ 0 < ε 1 ∧ tsupport ε ⊆ V ∧ ∀ T₀ T₀' T₁ T₁', Frame.Apart (frames K) w [T₀, T₀', T₁, T₁'] →
      T₀.D T₀' χ ⊓ (T₁.space ⊓ T₁'.space) ≤ T₀.D T₀' ψ ⊓ T₁.D T₁' ψ ⊔ (T₀.D T₁ ε ⊔ T₀'.D T₁' ε) := by
  obtain ⟨n, C⟩ := exists_nat_ge ψ.peak
  have l := a.trans b
  have C := whole_steps (n := n) s l one_pos (by rwa [mul_one])
  obtain ⟨χ, c, H⟩ := margin_le_mul (G := 𝔾) (t := n * 4) o a (by positivity)
  obtain ⟨ε, w, o, m, k⟩ := exists_thin K s v H zero_le_one one_lt_two (n * graphCostWidth + n * graphCostWidth)
  refine ⟨χ, ε, rate * (w ⊔ (graphCostWidth * ψ.peak ⊔ graphCostWidth * χ.peak) + 1), c, o, m, fun T₀ T₁ T₂ T₃ A => ?_⟩
  obtain ⟨T, h, e, W⟩ := exists_framings_lt ![T₀, T₁, T₂, T₃] A
  obtain ⟨rfl, rfl, rfl, rfl⟩ : frame T h 0 = T₀ ∧ frame T h 1 = T₁ ∧ frame T h 2 = T₂ ∧ frame T h 3 = T₃ := ⟨e 0, e 1, e 2, e 3⟩
  refine le_trans (le_inf ?_ inf_le_left) ((D_le_sec (h := h) (fits s (c.trans b) W) zero_ne_one one_pos).trans ?_)
  · exact le_space h (Frame.D_le ..) le_rfl
  refine (k (fun a => le_sup_left.trans_lt (W a)) ((C.isNefAfterTwistsCost_near h zero_ne_one).mul (C.isNefAfterTwistsCost_near h (a := 2) (b := 3) (by decide)))
    (fun _ _ => near_le_one) fun g z v v' r H x y => ?_).trans (sup_le_sup_right ?_ _)
  · refine near_le_mul s (Divisor.nonneg _) (steps_eq_zero l) x y fun u i => ?_
    grw [C.le u]; exact (H u (not_imp_comm.1 (steps_eq_zero le_rfl u) i)).le
  simp only [Pi.mul_apply, NNReal.mul_rpow]
  refine le_inf (le_trans (sec_mono fun _ _ => ?_) (sec_steps (fits s l W) one_pos)) (le_trans (sec_mono fun _ _ => ?_) (sec_steps (fits s l W) one_pos))
  exacts [mul_le_of_le_one_right' (NNReal.rpow_le_one near_le_one zero_le_one), mul_le_of_le_one_left' (NNReal.rpow_le_one near_le_one zero_le_one)]

end SteinbergRankThree.Lam.Ideals
