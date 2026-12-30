import Gln.GaussianModel.SteinbergForms.HodgeMetric.Flags.RemezMeans
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.MonomialDivisibility

noncomputable section
namespace SteinbergForms.Canonical.Map
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Filling.FilledFibreForms Cover.Flags Matrix
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Filling.Divisor (std deg)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo]

theorem exists_monomial (σ : Equiv.Perm (Fin n)) (e : Fin 2 → Fin n → ℤ) (z : ∑ j, e 0 j = 0) (neg : e 1 = -e 0) :
    ∃ b : SL(n, ℚ_[ℓ]), ∀ k j, ∃ c : ℚ_[ℓ], (b • Wall.coord k j).form = c • (Wall.coord k (σ j)).form ∧ c.valuation = e k j := by
  have ne : (ℓ : ℚ_[ℓ]) ≠ 0 := NeZero.ne _
  let s : Fin n → ℚ_[ℓ] := Pi.mulSingle 0 σ.sign
  have sq (j) : s j * s j = 1 := by by_cases h : j = 0 <;> simp [s, h]; norm_cast; simp
  have unit (j) := left_ne_zero_of_mul_eq_one (sq j)
  let d (j) := s j * (ℓ : ℚ_[ℓ]) ^ e 0 j
  have val (j) : (d j).valuation = e 0 j := by
    have := congr(Padic.valuation $(sq j))
    rw [Padic.valuation_mul (unit j) (unit j), Padic.valuation_one] at this
    rw [Padic.valuation_mul (unit j) (zpow_ne_zero _ ne)]; simp; omega
  have prod (t : Finset _) : ∏ j ∈ t, (ℓ : ℚ_[ℓ]) ^ e 0 j = (ℓ : ℚ_[ℓ]) ^ ∑ j ∈ t, e 0 j := by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons j t _ h => rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ ne, h]
  let b : SL(n, ℚ_[ℓ]) := ⟨(diagonal d).submatrix σ.symm id, by rw [det_permute]; simpa [d, Finset.prod_mul_distrib, prod, z, s] using sq 0⟩
  have inv : (b⁻¹).1ᵀ = (diagonal d⁻¹).submatrix σ.symm id := by
    have : ((diagonal d⁻¹).submatrix σ.symm id)ᵀ * b.1 = 1 := by
      simp only [b, transpose_submatrix, submatrix_mul_equiv, diagonal_transpose, diagonal_mul_diagonal, submatrix_id_id, ← diagonal_one]
      exact congrArg _ (funext fun j => inv_mul_cancel₀ (mul_ne_zero (unit j) (zpow_ne_zero _ ne)))
    rw [← left_inv_eq_right_inv (c := (b⁻¹).1) this congr(($(mul_inv_cancel b)).1), transpose_transpose]
  have key (d : Fin n → ℚ_[ℓ]) (j) : (diagonal d).submatrix σ.symm id *ᵥ Pi.single j 1 = d j • Pi.single (σ j) (1 : ℚ_[ℓ]) := funext fun i => by
    obtain ⟨i, rfl⟩ := σ.surjective i
    by_cases h : i = j <;> simp [h]
  exact ⟨b, Fin.forall_fin_two.2 ⟨fun j => ⟨_, key d j, val j⟩, fun j => ⟨_, (congrArg (· *ᵥ _) inv).trans (key _ j), by simp only [Pi.inv_apply, Padic.valuation_inv, val, neg]; rfl⟩⟩⟩

section
variable {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Γ : Type} [Group Γ] (T : Y.Toric Γ) {b β : SL(n, ℚ_[ℓ])} {r s : Fin 2 → Fin n → ℝ} {D : Filling.Divisor n}
  {a : Y.Pt → Bop K} {c c' : Fin 2 → ℝ} {t θ : ℝ}

theorem vanishes_at {v : Y.Vertex} (h : (T.vertex b r).Vanishes D t a) (nef : 0 ≤ deg D) (l : ∀ k i, r k i ≤ c k + ht v (b • .coord k i)) :
    v.Vanishes D (t - ∑ k, deg D k * c k) a := (v.vanishes_iff_ae h.mem).2 <| by
  filter_upwards [v.ae_le h.le, T.ae_weight b r v.toList D] with y k e
  refine (norm_le_iff_ball.1 k).trans (ball_le_ball ?_)
  have : ∑ k, deg D k * (⨆ i, r k i - v.height (.single (b • .coord k i) 1)) ≤ ∑ k, deg D k * c k :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ciSup_le fun i => sub_le_iff_le_add.2 (l k i)) (nef k)
  linarith

theorem depth_le_at (h : (T.vertex b r).Integral D a) (o : Off Y.sites a) (ample : D.Ample) (l : ∀ k i, r k i ≤ c k + ht (T.vertex β s) (b • .coord k i))
    (l' : ∀ k i, s k i ≤ c' k + ht (T.vertex b r) (β • .coord k i)) (le : t + 2 * ∑ k, deg D k * (c k + c' k) ≤ θ) :
    (T.vertex b r).depth D t a ≤ 2 ^ (2 * (n - 1)) * (T.vertex β s).depth D θ (pw (∑ k, deg D k * c k) * a) := by
  have int := ((vanishes_at T h.vanishes ample.nonneg l).vanishes_power_mul (∑ k, deg D k * c k)).mono (s := 0) (E := D + D - D) (by simp)
  have x := (T.vertex b r).le_len_act (D := D) (E := D + D) (by simpa) o t
  have y := (T.vertex β s).len_act_le int.integral (Off.pw.mul o) θ
  have acts : Y.Acts D (D + D) a := .of_mem h.mem o
  rw [show rk (Y.frame (D + D)) = 2 ^ (2 * (n - 1)) * rk (Y.frame D) by
    rw [Y.rk_frame, Y.rk_frame, ← two_smul ℝ D, Filling.Divisor.volume_smul two_pos.le]; ring] at y
  simp only [add_sub_cancel_right] at x y
  refine le_of_mul_le_mul_left (x.trans (le_trans ?_ (y.trans_eq (by ring)))) (Y.rk_frame_pos ample)
  have w := (T.vertex β s).act_within (acts.acts_power_mul (∑ k, deg D k * c k))
  rw [← len_twist (2 * ∑ k, deg D k * c k) _ _ (((T.vertex b r).act_within acts).trans (by within))]
  refine len_mono ?_ ?_ (w.trans (by within))
  · grw [lattice_le_twist T c l D, acts.act_power_mul, act_comp, act_scalarMap, act_twist, twist_twist]; exact twist_le_twist (by simp; linarith) le_rfl
  · grw [lattice_le_twist T c' l' (D + D), twist_twist, twist_twist]
    exact twist_le_twist (by simp at le ⊢; linarith) le_rfl

theorem depth_le_of_vanishes {v : Y.Vertex} {u} (h : v.Integral D u) (k : v.Vanishes D θ (a - u)) : v.depth D θ a ≤ v.depth D θ u := v.mean.mono_ae <| by
  filter_upwards [h.vanishes.ae, k.ae] with y x z
  rw [zero_sub] at x
  rw [lenIn_eq x, ← len_sup (u y).lattice]
  refine len_mono_left (inf_le_left.trans ?_) _
  grw [← z]; simpa [Bop.lattice] using act_add_le (Bop.val (u y)) (Bop.val ((a - u) y)) (ball 0)
end

variable (n) in
set_option maxHeartbeats 600000 in
theorem exists_corner {size : Fin 2 → ℝ} (pos : ∀ k, 0 < size k) (k : Fin 2) {W x η : ℝ} (px : 0 < x) (pη : η ∈ Set.Ioc 0 1) (big : n * η ≤ W) :
    ∃ δ > 0, ∃ Θ > 0, ∃ H : Set SL(n, ℚ_[ℓ]), IsCompact H ∧ ∀ {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Γ : Type} [Group Γ] {T : Y.Toric Γ} {w a} {ρ : ℝ}, 0 < ρ →
      T.size = ρ • size → T.Ergodic → w k = W → w (k + 1) ∈ Set.Ioc 0 δ → Y.gauss.Integral (std n w) a → Off Y.sites a → x ≤ share Y.gauss ρ a → ∀ i,
        ∃ h ∈ H, ∃ c u, Bop.On ∅ c ∧ letI D := (std n w).mapDomain (h • ·); letI E := D - .single (.coord k i) (W - n * η)
          Y.gauss.Integral E u ∧ Y.gauss.Vanishes D (ρ * Θ) ((fun _ => c) * a ∘ T.move (1, h) - u) ∧ x / 8 / 2 ^ (2 * (n - 1)) * (η * (ρ * Θ)) ≤ Y.gauss.depth E (η * (ρ * Θ)) u := by
  obtain ⟨pη, one⟩ := pη
  have pn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have pk := pos k; have pk' := pos (k + 1); have pW : 0 < W := big.trans_lt' (by positivity)
  obtain ⟨κ, rate⟩ := exists_rate (half_pos px)
  obtain ⟨C, pC, deep⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_mul_atTop rate.rate_pos).eventually_ge_atTop
    (4 * 1 + 2 * ((1 : ℕ) + 2 * (n - 1)) * (W * (size 0 + size 1))))).exists
  obtain ⟨R, pR, far⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const (show 0 < η * η * n * size k by positivity)).eventually_ge_atTop (4 * C))).exists
  have other (l) : l = k ∨ l = k + 1 := by omega
  have ne : k + 1 ≠ k := by omega
  have sum (f : Fin 2 → ℝ) : ∑ l, f l = f k + f (k + 1) := by fin_cases k <;> simp [add_comm]
  let e (l) (j : Fin n) : ℤ := (if l = k then 1 else -1) * (R - if j = 0 then n * R else 0)
  choose ν form using fun i : Fin n => exists_monomial (.swap 0 i) e (by simp only [e, ← Finset.mul_sum]; simp) (by ext; fin_cases k <;> simp [e])
  refine ⟨min W (η * η * size k / 4 / size (k + 1)), by positivity, η * n * R * size k, by positivity, ⋃ i, (ν i * ·⁻¹) '' near n 1,
    isCompact_iUnion fun _ => (isCompact_near 1).image (by fun_prop), ?_⟩
  rintro K _ _ Y Γ _ T w a ρ pρ same erg rfl ⟨pw', small⟩ int off large i
  rw [le_min_iff, le_div_iff₀ pk'] at small
  replace same (l) : T.size l = ρ * size l := congrFun same l
  replace small := small.imp_right fun h => show w (k + 1) * T.size (k + 1) ≤ η * η * T.size k / 4 by simp only [same]; linear_combination ρ * h
  replace deep : 4 * ρ + 2 * ((1 : ℕ) + 2 * (n - 1)) * (w k * (T.size 0 + T.size 1)) ≤ κ * (ρ * C) := by simp only [same, id] at deep ⊢; linear_combination ρ * deep
  replace far : 4 * (ρ * C) ≤ R * (η * η * n * T.size k) := by rw [same]; linear_combination ρ * far
  replace pC := mul_pos pρ pC
  rw [show ρ * (η * n * R * size k) = η * n * R * T.size k by rw [same]; ring]
  generalize ρ * C = C at deep far pC
  clear same
  replace pos := T.size_pos; replace pk := pos k; replace pk' := pos (k + 1)
  have ample : (std n w).Ample := fun l => by rcases other l with rfl | rfl <;> simpa
  have flat (w) : Y.gauss.height (std n w) = 0 := T.vertex_zero ▸ height_std T (one_mem _) le_rfl (fun _ => rfl) w
  obtain ⟨b, mb, remez⟩ := rate.remez (w := w k) erg (Fibre.integral_iff.1 (int.vanishes.change (s := 0) (Y.forms_mono (sub_nonneg.1 (by
    rw [← map_sub]; exact Filling.Divisor.std_nonneg fun l => by rcases other l with rfl | rfl <;> simp [small.1])) int.mem) (by simp [flat])).integral) pW pρ le_rfl deep
  obtain ⟨β, rfl⟩ : ∃ β, β * ν i = b := ⟨b * (ν i)⁻¹, by simp⟩
  have hts (v : Y.Vertex) (l j) : ht v ((β * ν i) • .coord l j) = e l j * T.size l + ht v (β • .coord l (Equiv.swap 0 i j)) := by
    obtain ⟨c, f, val⟩ := form i l j
    obtain ⟨y, p, q, s⟩ := (((T.ord_smul (l := β • .coord l (Equiv.swap 0 i j)) (l' := β • ν i • .coord l j) (c := c) rfl
      ((congrArg (Wall.mat l β *ᵥ ·) f).trans (mulVec_smul ..))).filter_mono v.ae_le).and ((ae_ord v (β • ν i • .coord l j)).and (ae_ord v (β • .coord l (Equiv.swap 0 i j))))).exists
    rw [mul_smul, ← q, ← s, p, val]; exact add_assoc ..
  let c (l) : ℝ := (if l = k then (n : ℝ) - 1 else 1) * R * T.size l
  let r (l) (j : Fin n) : ℝ := if l = k ∧ j ≠ 0 then n * R * T.size k else 0
  have n1 := (Nat.one_le_cast (α := ℝ)).2 (NeZero.pos n)
  have q (l) : 0 ≤ n * R * T.size l := by have := pos l; positivity
  have pr : 0 ≤ r := fun l j => by simp only [r]; split; exacts [q k, le_rfl]
  have int₁ {r} (p : 0 ≤ r) := (gauss_le T mb p).integral ample.nonneg (T.vertex_zero.symm ▸ int)
  have long := depth_le_at T (β := β) (s := 0) (c := c) (c' := fun l => (if l = k then -1 else 1) * (n - 1) * R * T.size l) (t := η * (η * n * R * T.size k) / 2)
    (θ := η * (η * n * R * T.size k)) (int₁ pr) off ample
    (fun l j => by rw [hts, ht_basis]; by_cases x : l = k <;> by_cases y : j = 0 <;> simp [r, c, e, x, y] <;> linarith [q l])
    (fun l j => by
      obtain ⟨j, rfl⟩ := (Equiv.swap 0 i).surjective j
      have := hts (T.vertex (β * ν i) r) l j
      rw [ht_basis] at this; generalize Cover.Flags.ht (T.vertex (β * ν i) r) _ = z at this ⊢
      by_cases x : l = k <;> by_cases y : j = 0 <;> simp [r, e, x, y] at this ⊢ <;> linarith [q l])
    (by simp only [sum, c, ne, Filling.Divisor.deg_std, ite_true, ite_false]; linear_combination 2 * (n : ℝ) * R * small.2)
  have low : x / 8 * (η * (η * n * R * T.size k)) ≤ (T.vertex (β * ν i) r).depth (std n w) (η * (η * n * R * T.size k) / 2) a := by
    rw [Frames.List.depth, height_std T mb pr (by simp [r]), neg_zero, sub_zero]
    refine le_trans ?_ ((le_length (T.vertex (β * ν i) r) a (s := C) (by linarith)).trans (length_anti _ a _ pC.le))
    refine le_of_eq_of_le (by ring) (mul_le_mul (a := η * (η * n * R * T.size k) / 4) (c := x / 2) (by linarith) ?_ (by positivity) (by linarith))
    exact le_of_add_le_add_right (((add_halves x).le.trans large).trans (remez r pr (by simp [r])))
  let s (l j) : ℝ := -(e l (Equiv.swap 0 i j) * T.size l)
  let m (j) := if j = i then w k - n * η else η
  have pm (j) : m j ∈ Set.Icc 0 (w k) := by simp only [m]; split <;> constructor <;> nlinarith
  obtain ⟨f, part, eq⟩ := (T.graded β s).exists_sum (k := k) (e := m) (fun _ => rfl) (pm · |>.1)
    ((Finset.sum_le_sum (g := fun j => (if j = i then w k - n * η else 0) + η) fun j _ => by simp only [m]; split <;> linarith).trans (by simp [Finset.sum_add_distrib])) Y.countable
    (ToricMetricLe.integral (T := T) (r' := s) (b' := β) (fun l j => by rw [hts, ht_basis]; simp [s]) ample.nonneg (int₁ le_rfl)) off
  replace part (j) : (T.vertex β 0).Vanishes (std n w - .single (β • .coord k j) (m j)) (if j = i then 0 else η * n * R * T.size k) (pw (∑ l, deg (std n w) l * c l) * f j) := by
    have side (j : Fin n) : (β • Wall.coord k j).side = k := rfl
    refine ((vanishes_at T (c := c) (part j).1 (fun l => by rcases other l with rfl | rfl <;> simp [side, ne, pw'.le, (pm j).2]) fun l j => ?_).vanishes_power_mul _).mono ?_
    · rw [ht_basis]; by_cases x : l = k <;> by_cases y : Equiv.swap 0 i j = 0 <;> simp [s, c, e, x, y] <;> linarith [q l, q k]
    · rw [Cover.Flags.height_single, ht_basis, sum, sum]
      by_cases x : j = i <;> simp [side, -Finsupp.single_mul, ne, s, e, c, m, x, Equiv.swap_apply_eq_iff] <;> linarith
  generalize ∑ l, deg (std n w) l * c l = t at part long
  have whole (j) := (part j).change (s := if j = i then 0 else η * n * R * T.size k) (Y.forms_mono (sub_le_self _ (Finsupp.single_nonneg.2 (pm j).1)) (part j).mem)
    (by simp [Cover.Flags.height_single])
  have main : (T.vertex β 0).Vanishes (std n w) 0 (pw t * f i) := by simpa using whole i
  have mem := sub_mem (int.vanishes.vanishes_power_mul t).mem main.mem
  have error : (T.vertex β 0).Vanishes (std n w) (η * n * R * T.size k) (pw t * a - pw t * f i) :=
    (Frames.List.Vanishes.sum (s := Finset.univ.erase i) fun j l => by simpa [Finset.ne_of_mem_erase l] using whole j).congr mem
      (eq.mono fun y e => by simp [e, Finset.mul_sum])
  replace long := (low.trans long).trans (mul_le_mul_of_nonneg_left (depth_le_of_vanishes main.integral (error.mono (mul_le_of_le_one_left (by positivity) one))) (by positivity))
  let D := (std n w).mapDomain (β⁻¹ • ·)
  let z := (T.vertex β 0).height (std n w) - Y.gauss.height D
  have same {u} (m : u ∈ Y.forms (std n w)) (s t) : Y.gauss.length s t (pw z * u ∘ T.move (1, β⁻¹)) = (T.vertex β 0).length (s - z) (t - z) u := by
    simpa [T.vertex_zero, Y.gauss.length_power_mul] using T.length_move (1, β⁻¹) β 0 (s - z) (t - z) m
  have moved {u t} (h : (T.vertex β 0).Vanishes (std n w) t u) : Y.gauss.Vanishes D t (pw z * u ∘ T.move (1, β⁻¹)) :=
    (Y.gauss.vanishes_iff_length (D := D) (a := pw z * u ∘ T.move (1, β⁻¹)) (Y.mul_mem' (Y.const_mem _) (T.move_mem (1, β⁻¹) h.mem) (zero_add _))).2 fun s => by
      rw [same h.mem]; simpa [z] using ((T.vertex β 0).vanishes_iff_length h.mem).1 h (s - z)
  have height : Y.gauss.height (D - .single (.coord k i) (w k - n * η)) = Y.gauss.height D := by rw [map_sub, Cover.Flags.height_single, Cover.Flags.ht, Y.gauss_height]; simp
  refine ⟨β⁻¹, Set.mem_iUnion_of_mem i ⟨_, mb, by simp⟩, (Bop.power K z).1 * (Bop.power K t).1, _, (Bop.on_power ..).mul (Bop.on_power ..), ((moved main).change (s := 0) (Y.mul_mem' (Y.const_mem _) (T.move_mem (1, β⁻¹) (part i).mem)
    (by rw [zero_add, Finsupp.mapDomain_sub, Finsupp.mapDomain_single]; simp only [m, inv_smul_smul, ite_true])) (height ▸ le_rfl)).integral, ?_, ?_⟩
  · convert moved error using 1; ext1; simp [mul_sub, mul_assoc]
  · rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity), Frames.List.depth, same main.mem, height]
    refine long.trans_eq ?_
    simp only [Frames.List.depth, z]; congr 2 <;> ring

end SteinbergForms.Canonical.Map
