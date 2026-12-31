import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.TranslateIdeal

namespace SteinbergForms.Canonical.Folding.Based
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Filling.FilledFibreForms Cover.Flags Matrix Canonical.Map
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Filling.Divisor (std deg)
open scoped MatrixGroups

noncomputable def keep (n : ℕ) (N : ℝ) : ℝ := (N / (N + 1)) ^ (2 * (n - 1))

theorem exists_keep (n) {ρ} (p : 0 < ρ) : ∃ N > 0, 1 - ρ ≤ keep n N := by
  obtain ⟨N, a, b⟩ := ((eventually_gt_atTop 0).and (((tendsto_natCast_div_add_atTop (1 : ℝ)).pow (2 * (n - 1))).eventually_const_le (u := 1 - ρ) (by simpa))).exists
  exact ⟨N, by positivity, b⟩

variable [SteinbergRankThree.Datum] {n m : ℕ} [n.AtLeastTwo] {b β : SL(n, ℚ_[ℓ])}

def Bound (m : ℕ) (b : SL(n, ℚ_[ℓ])) : Prop := ∀ k i j, ‖Wall.mat k b i j‖ ≤ (ℓ : ℝ) ^ m

omit [n.AtLeastTwo] in
theorem Bound.inv (h : Bound m b) : Bound m b⁻¹ := Fin.forall_fin_two.2 ⟨fun i j => h 1 j i, fun i j => by
  change ‖(b⁻¹⁻¹).1 j i‖ ≤ _; rw [inv_inv]; exact h 0 j i⟩

theorem eventually_bound {H : Set SL(n, ℚ_[ℓ])} (c : IsCompact H) : ∀ᶠ m in atTop, ∀ b ∈ H, Bound m b := by
  have this (k : Fin 2) (i j : Fin n) : ∀ᶠ m : ℕ in atTop, ∀ b ∈ H, ‖Wall.mat k b i j‖ ≤ (ℓ : ℝ) ^ m := by
    obtain ⟨C, l⟩ := c.exists_bound_of_continuousOn ((continuous_mat k).matrix_elem i j).continuousOn
    exact ((tendsto_pow_atTop_atTop_of_one_lt Bop.one_lt).eventually_ge_atTop C).mono fun _ h b m => (l b m).trans h
  exact (eventually_all.2 fun k => eventually_all.2 fun i => eventually_all.2 (this k i)).mono fun _ h b m k i j => h k i j b m

section
variable {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Γ : Type} [Group Γ] (T : Y.Toric Γ) {r s : Fin 2 → Fin n → ℝ} {D : Filling.Divisor n}
  {a : Y.Pt → Bop K} {c c' : Fin 2 → ℝ} {t θ N : ℝ}
set_option linter.unusedSectionVars false

theorem Bound.le (h : Bound m b) {β'} (e : β * b = β' := by simp) (k i) : (0 : Fin 2 → Fin n → ℝ) k i ≤ m * T.size k + ht (T.vertex β 0) (β' • .coord k i) := by
  have := le_of_entries T (r := fun k _ => -m * T.size k) (r' := 0) b e (fun k i j _ => ⟨-m, by simpa using h k j i, by simp⟩) k i
  simp at this ⊢; linarith

theorem keep_le (h : (T.vertex b r).Integral D a) (p : 0 < N) (ample : D.Ample) (l : ∀ k i, r k i ≤ c k + ht (T.vertex β s) (b • .coord k i))
    (l' : ∀ k i, s k i ≤ c' k + ht (T.vertex b r) (β • .coord k i)) (le : t + (N + 1) * ∑ k, deg D k * (c k + c' k) ≤ θ) :
    keep n N * (T.vertex b r).depth D t a ≤ (T.vertex β s).depth D θ (pw (∑ k, deg D k * c k) * a) := by
  wlog o : Off Y.sites a generalizing a
  · obtain ⟨g, o⟩ := Y.exists_off Y.countable h.mem
    simpa only [Frames.List.depth, Frames.List.length_power_mul, Frames.List.length_perm] using this (h.perm g) o
  have int := ((vanishes_at T h.vanishes ample.nonneg l).vanishes_power_mul (∑ k, deg D k * c k)).mono (s := 0) (E := N • D + D - N • D) (by simp)
  have x := (T.vertex b r).le_len_act (D := N • D) (E := N • D + D) (by simpa) o t
  have y := (T.vertex β s).len_act_le int.integral (Off.pw.mul o) θ
  have acts : Y.Acts (N • D) (N • D + D) a := .of_mem h.mem o
  rw [show rk (Y.frame (N • D)) = rk (Y.frame (N • D + D)) * keep n N by
    rw [Y.rk_frame, Y.rk_frame, show N • D + D = (N + 1) • D by module, Filling.Divisor.volume_smul p.le, Filling.Divisor.volume_smul (by positivity), keep, div_pow]
    field_simp, mul_assoc] at x
  simp only [add_sub_cancel_left] at x y
  refine le_of_mul_le_mul_left (x.trans (le_trans ?_ y)) (Y.rk_frame_pos (ample.add_left (ample.smul p).nonneg))
  have w := (T.vertex β s).act_within (acts.acts_power_mul (∑ k, deg D k * c k))
  rw [← len_twist ((N + 1) * ∑ k, deg D k * c k) _ _ (((T.vertex b r).act_within acts).trans (by within))]
  refine len_mono ?_ ?_ (w.trans (by within))
  · grw [lattice_le_twist T c l (N • D), acts.act_power_mul, act_comp, act_scalarMap, act_twist, twist_twist]; exact twist_le_twist (by simp; linarith) le_rfl
  · grw [lattice_le_twist T c' l' (N • D + D), twist_twist, twist_twist]
    exact twist_le_twist (by simp at le ⊢; linarith) le_rfl

theorem mul_depth_le {v : Y.Vertex} {x y z w} (a' : x ≤ y) (b : z ≤ v.depth D t a) (p : 0 ≤ x) (l : w ≤ x * z) : w ≤ y * v.depth D t a :=
  l.trans ((mul_le_mul_of_nonneg_left b p).trans (mul_le_mul_of_nonneg_right a' (v.length_nonneg ..)))

end

variable (n) {size : Fin 2 → ℝ} (pos : ∀ k, 0 < size k) (k : Fin 2) {W ρ η : ℝ} (pρ : 0 < ρ) (half : 2 * ρ ≤ 1) (pη : η ∈ Set.Ioc 0 1) (big : n * η ≤ W) (B : ℝ)
include pos pρ half pη big

set_option maxHeartbeats 600000 in
theorem exists_contraction :
    ∃ δ > 0, ∃ Θ > 0, B ≤ Θ ∧ ∃ H : Set SL(n, ℚ_[ℓ]), IsCompact H ∧ ∀ {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Γ : Type} [Group Γ] {T : Y.Toric Γ} {w a},
      T.size = size → T.Ergodic → w k = W → w (k + 1) ∈ Set.Ioc 0 δ → Y.gauss.Integral (std n w) a → Off Y.sites a → 1 - ρ ≤ share Y.gauss 1 a → ∀ i, ∃ β ∈ H, ∃ t u,
        (T.vertex β 0).Integral (std n w - .single (β • .coord k i) (W - n * η)) u ∧ (T.vertex β 0).Vanishes (std n w) Θ (pw t * a - u) ∧
          (1 - 5 * ρ) * (η * Θ) ≤ (T.vertex β 0).depth (std n w) (η * Θ) u := by
  obtain ⟨pη, one⟩ := pη
  have pn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have pk := pos k; have pk' := pos (k + 1); have pW : 0 < W := big.trans_lt' (by positivity)
  obtain ⟨κ, rate⟩ := exists_rate pρ
  obtain ⟨N, pN, sharp⟩ := exists_keep n pρ
  obtain ⟨C, pC, deep⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_mul_atTop rate.rate_pos).eventually_ge_atTop
    (4 * 1 + 2 * ((1 : ℕ) + 2 * (n - 1)) * (W * (size 0 + size 1))))).exists
  obtain ⟨R, pR, far⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const (show 0 < η * n * size k by positivity)).eventually_ge_atTop (max B (C / (ρ * η))))).exists
  rw [max_le_iff, div_le_iff₀ (by positivity)] at far
  have other (l) : l = k ∨ l = k + 1 := by omega
  have ne : k + 1 ≠ k := by omega
  have sum (f : Fin 2 → ℝ) : ∑ l, f l = f k + f (k + 1) := by fin_cases k <;> simp [add_comm]
  let e (l) (j : Fin n) : ℤ := (if l = k then 1 else -1) * (R - if j = 0 then n * R else 0)
  choose ν form using fun i : Fin n => exists_monomial (.swap 0 i) e (by simp only [e, ← Finset.mul_sum]; simp) (by ext; fin_cases k <;> simp [e])
  refine ⟨min W (ρ * η * η * size k / (N + 1) / size (k + 1)), by positivity, η * n * R * size k, by positivity, by linarith, ⋃ i, (· * (ν i)⁻¹) '' near n 1,
    isCompact_iUnion fun _ => (isCompact_near 1).image (by fun_prop), ?_⟩
  rintro K _ _ Y Γ _ T w a rfl erg rfl ⟨pw', small⟩ int off large i
  rw [le_min_iff, le_div_iff₀ pk', le_div_iff₀ (by positivity)] at small
  have ample : (std n w).Ample := fun l => by rcases other l with rfl | rfl <;> simpa
  have flat (w) : Y.gauss.height (std n w) = 0 := T.vertex_zero ▸ height_std T (one_mem _) le_rfl (fun _ => rfl) w
  obtain ⟨b, mb, remez⟩ := rate.remez (w := w k) erg (Fibre.integral_iff.1 (int.vanishes.change (s := 0) (Y.forms_mono (sub_nonneg.1 (by
    rw [← map_sub]; exact Filling.Divisor.std_nonneg fun l => by rcases other l with rfl | rfl <;> simp [small.1])) int.mem) (by simp [flat])).integral) pW one_pos le_rfl deep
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
  have long := keep_le T (β := β) (s := 0) (c := c) (c' := fun l => (if l = k then -1 else 1) * (n - 1) * R * T.size l) (t := (1 - ρ) * (η * (η * n * R * T.size k)))
    (θ := η * (η * n * R * T.size k)) (int₁ pr) pN ample
    (fun l j => by rw [hts, ht_basis]; by_cases x : l = k <;> by_cases y : j = 0 <;> simp [r, c, e, x, y] <;> linarith [q l])
    (fun l j => by
      obtain ⟨j, rfl⟩ := (Equiv.swap 0 i).surjective j
      have := hts (T.vertex (β * ν i) r) l j
      rw [ht_basis] at this; generalize Cover.Flags.ht (T.vertex (β * ν i) r) _ = z at this ⊢
      by_cases x : l = k <;> by_cases y : j = 0 <;> simp [r, e, x, y] at this ⊢ <;> linarith [q l])
    (by simp only [sum, c, ne, Filling.Divisor.deg_std, ite_true, ite_false]; linear_combination (n : ℝ) * R * small.2)
  have pΘ : 0 < η * (η * n * R * T.size k) := by positivity
  have low : (1 - 2 * ρ) * (η * (η * n * R * T.size k)) * (1 - 2 * ρ) ≤ (T.vertex (β * ν i) r).depth (std n w) ((1 - ρ) * (η * (η * n * R * T.size k))) a := by
    have := mul_le_mul_of_nonneg_right half pΘ.le
    rw [Frames.List.depth, height_std T mb pr (by simp [r]), neg_zero, sub_zero]
    refine le_trans ?_ ((le_length (T.vertex (β * ν i) r) a (s := C) (by linarith)).trans (length_anti _ a _ pC.le))
    exact mul_le_mul (by linarith) (by have := remez r pr (by simp [r]); rw [id] at this; linarith) (by linarith) (by linarith)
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
  refine ⟨β, Set.mem_iUnion_of_mem i ⟨_, mb, by simp⟩, t, _, ((part i).mono (by simp) (by simp only [m, ite_true])).integral, error,
    le_trans (mul_depth_le sharp low (by linarith) ?_) (long.trans (depth_le_of_vanishes main.integral (error.mono (mul_le_of_le_one_left (by positivity) one))))⟩
  linarith [mul_nonneg (mul_nonneg (sq_nonneg ρ) (show 0 ≤ 2 - ρ by linarith)) pΘ.le]

theorem exists_corner :
    ∃ δ > 0, ∃ Θ > 0, B ≤ Θ ∧ ∀ᶠ m in atTop, ∀ {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Γ : Type} [Group Γ] {T : Y.Toric Γ} {w a},
      T.size = size → T.Ergodic → w k = W → w (k + 1) ∈ Set.Ioc 0 δ → Y.gauss.Integral (std n w) a → Off Y.sites a → 1 - ρ ≤ share Y.gauss 1 a → ∀ γ : SL(n, ℚ_[ℓ]), Bound 0 γ →
        ∃ h : SL(n, ℚ_[ℓ]), Bound m h ∧ ∃ s t u, letI D := (std n w).mapDomain (h • ·); letI E := D - .single (γ • .coord k 0) (W - n * η)
          Y.gauss.Integral E u ∧ Y.gauss.Vanishes D Θ (pw s * (pw t * a ∘ T.move (1, h)) - u) ∧ (1 - 6 * ρ) * (η * Θ) ≤ Y.gauss.depth E (η * Θ) u := by
  obtain ⟨δ, pδ, Θ, pΘ, deep, H, compact, key⟩ := exists_contraction n pos k pρ half pη big B
  obtain ⟨N, pN, sharp⟩ := exists_keep n pρ
  refine ⟨δ, pδ, Θ, pΘ, deep, (eventually_bound ((isCompact_near 0).mul compact.inv)).mono fun m bound K _ _ Y Γ _ T w a e erg eW small int off large γ uni => ?_⟩
  obtain ⟨β, mem, t, u, main, error, long⟩ := key e erg eW small int off large 0
  have pn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have pη := pη.1
  have other (l) : l = k ∨ l = k + 1 := by omega
  have ne : k + 1 ≠ k := by omega
  let D : Filling.Divisor n := (std n w).mapDomain ((γ * β⁻¹) • ·)
  let E : Filling.Divisor n := D - .single (γ • .coord k 0) (W - n * η)
  have side : (γ • Wall.coord k (0 : Fin n)).side = k := rfl
  have ample : E.Ample := fun l => by rcases other l with rfl | rfl <;> simp [E, D, side, eW, small.1, ne, -Finsupp.single_sub]; positivity
  have nef : 0 ≤ deg D := ample.nonneg.trans (Filling.Divisor.deg_le (sub_le_self _ (Finsupp.single_nonneg.2 (by linarith))))
  let z := (T.vertex β 0).height (std n w) - (T.vertex γ 0).height D
  have same {u F} (m : u ∈ Y.forms F) (s t) : (T.vertex γ 0).length s t (pw z * u ∘ T.move (1, γ * β⁻¹)) = (T.vertex β 0).length (s - z) (t - z) u := by
    simpa [Frames.List.length_power_mul] using T.length_move (1, γ * β⁻¹) β 0 (s - z) (t - z) m
  have height (b D x) : (T.vertex b 0).height (D - .single (b • .coord k 0) x) = (T.vertex b 0).height D := by rw [map_sub, Cover.Flags.height_single, ht_basis]; simp
  have moved {u t F F'} (h : (T.vertex β 0).Vanishes F t u) (e : F.mapDomain ((γ * β⁻¹) • ·) = F') (l : (T.vertex β 0).height F = (T.vertex γ 0).height F' + z) :
      (T.vertex γ 0).Vanishes F' t (pw z * u ∘ T.move (1, γ * β⁻¹)) :=
    ((T.vertex γ 0).vanishes_iff_length (a := pw z * u ∘ T.move (1, γ * β⁻¹)) (Y.mul_mem' (Y.const_mem _) (T.move_mem _ h.mem) ((zero_add _).trans e))).2 fun s => by
      rw [same h.mem, sub_sub, ← l]; exact ((T.vertex β 0).vanishes_iff_length h.mem).1 h (s - z)
  have gauss {F t u} (h : (T.vertex γ 0).Vanishes F t u) (nef : 0 ≤ deg F) : Y.gauss.Vanishes F t u := by
    simpa [T.vertex_zero] using vanishes_at T h nef (uni.le T (β := 1) (β' := γ))
  have main' := moved (F' := E) main.vanishes (by rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, mul_smul, inv_smul_smul]) (by rw [height, height]; simp [z])
  refine ⟨γ * β⁻¹, bound _ (Set.mul_mem_mul (fun k i j => ?_) (Set.inv_mem_inv.2 mem)), z, t, _, (gauss main' ample.nonneg).integral, ?_, ?_⟩
  · rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simpa using uni k i j) (by by_cases h : i = j <;> simp [h]))
  · convert gauss (moved (F' := D) error rfl (by simp [z])) nef using 1; ext1; simp [mul_sub]
  have := keep_le T main'.integral pN ample (uni.le T (β := 1) (β' := γ)) (uni.inv.le T (β := γ) (β' := 1)) (t := η * Θ) (θ := η * Θ) (by simp)
  refine le_trans (mul_depth_le sharp (long.trans_eq ?_) (by linarith) (by nlinarith [mul_nonneg (sq_nonneg ρ) (mul_pos pη pΘ).le])) (this.trans_eq ?_)
  · rw [Frames.List.depth, Frames.List.depth, same main.mem, height]; congr 1 <;> simp only [z] <;> ring
  · rw [Frames.List.depth, Frames.List.length_power_mul, T.vertex_zero]; simp [Frames.List.depth, E, D]

end SteinbergForms.Canonical.Folding.Based
