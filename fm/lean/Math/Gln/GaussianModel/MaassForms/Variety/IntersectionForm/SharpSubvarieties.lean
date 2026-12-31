import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.Cycle

namespace Maass.Cycles
open Filter Topology
open Multiset (replicate replicate_succ cons_zero)
local notation:10000 n "!" => Nat.factorial n
noncomputable section

theorem eventually_multiple (t : ℚ≥0) : ∀ᶠ n : ℕ in atTop, ∃ j : ℕ, t = j • (n ! : ℚ≥0)⁻¹ := by
  filter_upwards [eventually_ge_atTop t.den] with n l
  obtain ⟨j, e⟩ := Nat.dvd_factorial t.den_pos l
  refine ⟨t.num * j, ?_⟩
  rw [nsmul_eq_mul, eq_mul_inv_iff_mul_eq₀ (by positivity), e]
  simp [← mul_assoc]

theorem pow_step {t h : ℝ} (p : 0 ≤ t) (q : 0 ≤ h) (l : ℕ) :
    h * (t ^ l / l !) ≤ (t + h) ^ (l + 1) / (l + 1)! - t ^ (l + 1) / (l + 1)! ∧ (t + h) ^ (l + 1) / (l + 1)! - t ^ (l + 1) / (l + 1)! ≤ h * ((t + h) ^ l / l !) := by
  have : (l + 1) * h * t ^ l ≤ (t + h) ^ (l + 1) - t ^ (l + 1) ∧ (t + h) ^ (l + 1) - t ^ (l + 1) ≤ (l + 1) * h * (t + h) ^ l := by
    induction l with
    | zero => simp
    | succ l ih =>
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p (le_add_of_nonneg_right q) (l + 1)) q
      simp only [pow_succ, Nat.cast_succ] at *
      constructor <;> linarith [mul_le_mul_of_nonneg_left ih.1 p, mul_le_mul_of_nonneg_left ih.2 (add_nonneg p q)]
  rw [← sub_div, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  constructor
  · grw [← this.1]; field_simp; rfl
  · grw [this.2]; field_simp; rfl

namespace Count.Cycle
variable {σ S : Type*} [AddCommMonoid S] {C : Count σ S} (φ : C.Cycle) {s s' : σ} {X : S} {v P δ : ℝ} {R α β : ℚ≥0 →+ S} {l : ℕ}

theorem res_nsmul (N s X) (j : ℕ) : j * φ.res N s X ≤ φ.res (j • N) s X := by
  induction j with
  | zero => simpa using nonneg ..
  | succ j h => grw [succ_nsmul, ← res_add, ← h]; simp [add_mul]

theorem exists_cut (R : ℚ≥0 →+ S) : ∃ ψ : C.Cycle, ∀ s X, (∀ t : ℚ≥0, t * ψ s X ≤ φ.res (R t) s X) ∧
    Tendsto (fun n : ℕ => n ! * φ.res (R (n !)⁻¹) s X) atTop (𝓝 (ψ s X)) := by
  let f (s X) (n : ℕ) := n ! * φ.res (R (n !)⁻¹) s X
  have l (s X n) : iInf (f s X) ≤ f s X n := ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => mul_nonneg (by positivity) (nonneg ..)⟩ n
  have e (s X) (t : ℚ≥0) : ∀ᶠ n in atTop, t * f s X n ≤ φ.res (R t) s X := (eventually_multiple t).mono <| by
    rintro n ⟨j, rfl⟩
    grw [R.map_nsmul, ← res_nsmul]
    simp [f, mul_assoc, Nat.factorial_ne_zero]
  have t (s X) : Tendsto (f s X) atTop (𝓝 (iInf (f s X))) := by
    refine tendsto_order.2 ⟨fun v h => .of_forall fun n => h.trans_le (l ..), fun v h => ?_⟩
    obtain ⟨m, h⟩ := exists_lt_of_ciInf_lt h
    exact (e s X (m !)⁻¹).mono fun n e => h.trans_le' ((inv_mul_le_iff₀ (by positivity)).1 (by simpa using e))
  exact ⟨⟨fun s X => iInf (f s X), mem_of_tendsto (fun n => φ.res (R (n !)⁻¹)) (fun n => n !) 0 (by simp) (fun n _ s X => by simpa using l s X n) (by simpa using t)⟩,
    fun s X => ⟨fun u => le_of_tendsto ((t s X).const_mul _) (e s X u), t s X⟩⟩

def cut (R : ℚ≥0 →+ S) (φ : C.Cycle) : C.Cycle := (φ.exists_cut R).choose

theorem cut_le (R s X) (t : ℚ≥0) : t * φ.cut R s X ≤ φ.res (R t) s X := ((φ.exists_cut R).choose_spec s X).1 t

theorem tendsto_cut (R : ℚ≥0 →+ S) (s X) : Tendsto (fun n : ℕ => n ! * φ.res (R (n !)⁻¹) s X) atTop (𝓝 (φ.cut R s X)) :=
  ((φ.exists_cut R).choose_spec s X).2

theorem cut_mono (h : ∀ t, C.IsCoveredInDimension s (α t) (β t)) (X) : φ.cut α s X ≤ φ.cut β s X :=
  le_of_tendsto_of_tendsto' (φ.tendsto_cut ..) (φ.tendsto_cut ..) fun n => by grw [φ.res_mono (h _)]

theorem cut_add (α β s X) : φ.cut α s X + φ.cut β s X ≤ φ.cut (α + β) s X :=
  le_of_tendsto_of_tendsto' ((φ.tendsto_cut ..).add (φ.tendsto_cut ..)) (φ.tendsto_cut ..) fun n => by grw [← mul_add, res_add]; rfl

theorem mul_le_cut (d : 0 ≤ δ) (h : ∀ (t : ℚ≥0) X Y, C.IsCoveredInDimension s X Y → t * δ * C.dim s' X ≤ C.dim s (Y + R t) - C.dim s Y) (X) : δ * φ s' X ≤ φ.cut R s X :=
  ge_of_tendsto' (φ.tendsto_cut ..) fun n => by grw [← φ.mul_le_res (by positivity) (h _)]; simp [mul_assoc, Nat.factorial_ne_zero]

theorem cut_comm (α β) (φ : C.Cycle) : (φ.cut β).cut α = (φ.cut α).cut β := by
  have le (φ : C.Cycle) (R s X) (t : ℚ≥0) (p : 0 < t) (m) (q : m > 0) : φ.cut R s X * t * m ≤ φ s (X + C.B (R t) m) := by
    grw [← le_div_iff₀ (by positivity), mul_comm, cut_le, res_le _ _ _ _ q]
  have ge (φ : C.Cycle) (R : ℚ≥0 →+ S) (s X) (v : ℝ) (h : ∀ t > (0 : ℚ≥0), ∀ m > (0 : ℕ), v * t * m ≤ φ s (X + C.B (R t) m)) : v ≤ φ.cut R s X :=
    ge_of_tendsto' (φ.tendsto_cut ..) fun n => (mul_inv_le_iff₀' (by positivity)).1 <| φ.le_res fun m p =>
      (le_div_iff₀ (by positivity)).2 (by simpa using h (n !)⁻¹ (by positivity) m p)
  have this (α β s X) : (φ.cut β).cut α s X ≤ (φ.cut α).cut β s X := ge _ _ _ _ _ fun t p m q => ge _ _ _ _ _ fun u p' n q' => by
    grw [add_right_comm, ← le _ _ _ _ t p m q, ← le _ _ _ _ u p' n q']; linarith
  exact DFunLike.ext _ _ fun s => funext fun X => (this ..).antisymm (this ..)

instance : LeftCommutative (cut (C := C)) := ⟨cut_comm⟩

def cuts (L : Multiset (ℚ≥0 →+ S)) : C.Cycle := L.foldr cut φ

@[simp] theorem cuts_zero : φ.cuts 0 = φ := rfl
@[simp] theorem cuts_cons (R L) : φ.cuts (R ::ₘ L) = (φ.cuts L).cut R := Multiset.foldr_cons ..
@[simp] theorem cuts_cut (R L) : (φ.cut R).cuts L = (φ.cuts L).cut R := by induction L using Multiset.induction <;> simp [*, cut_comm R]

theorem cuts_add (α β s X) (l : ℕ) :
    φ.cuts (replicate (l + 1) α) s X + (l + 1) * (φ.cuts (replicate l α)).cut β s X ≤ φ.cuts (replicate (l + 1) (α + β)) s X := by
  induction l generalizing φ with
  | zero => simpa [-cons_zero] using φ.cut_add α β s X
  | succ l h =>
    have a := h (φ.cut (α + β))
    have b := (φ.cuts (replicate (l + 1) α)).cut_add α β s X
    have c := ((φ.cuts (replicate l α)).cut β).cut_mono (α := α) (β := α + β) (fun _ => C.le_add s _ _) X
    simp only [replicate_succ, cuts_cons, cuts_cut, cut_comm (α + β) α, cut_comm (α + β) β, cut_comm α β, Nat.cast_succ] at a b c ⊢
    grw [← a, ← b, ← c]; linarith

theorem cuts_le {L : Multiset (ℚ≥0 →+ S)} (h : ∀ α ∈ L, ∀ t, C.IsCoveredInDimension s (α t) (β t)) (X) : φ.cuts L s X ≤ φ.cuts (replicate L.card β) s X := by
  induction L using Multiset.induction generalizing φ with
  | empty => simp
  | cons α L ih => rw [Multiset.forall_mem_cons] at h; grw [cuts_cons, cut_mono _ h.1, ← cuts_cut, ih _ h.2]; simp

theorem lagrange (R : ℚ≥0 →+ S) (s) (t h : ℚ≥0) : φ s (R t) + h * φ.cut R s (R t) ≤ φ s (R (t + h)) := by
  grw [cut_le, res_le_growth]; simp

theorem points_le (R : ℚ≥0 →+ S) (s l) (t : ℚ≥0) : φ.cuts (replicate l R) s 0 * ((t : ℝ) ^ l / l !) ≤ φ s (R t) := by
  induction l generalizing φ t with
  | zero => simpa using φ.le_add s 0 _
  | succ l ih =>
    replace ih := ih (φ.cut R)
    rw [cuts_cut, ← cuts_cons, ← replicate_succ] at ih
    have p := (φ.cuts (replicate (l + 1) R)).nonneg s 0
    generalize φ.cuts (replicate (l + 1) R) s 0 = P at *
    have (h : ℚ≥0) (j : ℕ) : P * ((j * h : ℝ) ^ (l + 1) / (l + 1)!) ≤ φ s (R (j * h + h)) := by
      induction j with
      | zero => simpa using nonneg ..
      | succ j a =>
        simp only [Nat.cast_succ, add_one_mul]
        grw [← lagrange, ← a, ← ih]
        push_cast
        linarith [mul_le_mul_of_nonneg_left (pow_step (t := j * h) (h := h) (by positivity) (by positivity) l).2 p]
    have u := ((((tendsto_natCast_div_add_atTop (1 : ℝ)).mul_const (t : ℝ)).pow (l + 1)).div_const ((l + 1)! : ℝ)).const_mul P
    rw [one_mul] at u
    refine le_of_tendsto' u fun j => ?_
    convert this (t / (j + 1)) j using 3 <;> push_cast <;> field_simp

def Sharp (s : σ) (l : ℕ) (R : ℚ≥0 →+ S) : Prop := ∀ t : ℚ≥0, φ s (R t) ≤ φ.cuts (replicate l R) s 0 * ((t : ℝ) ^ l / l !)

variable (C) in
def _root_.Maass.Cycles.Count.Small (s : σ) (R : ℚ≥0 →+ S) : Prop := ∀ X, ∀ ε > 0, ∃ t > 0, C.dim s (X + R t) ≤ C.dim s X + ε

theorem le_of_small (c : C.Small s R) {ψ : C.Cycle} (h : ∀ t > 0, v ≤ φ s (R t) + ψ s (R t)) : v ≤ φ s 0 + ψ s 0 := by
  refine le_of_forall_pos_le_add fun ε e => ?_
  have (φ : C.Cycle) : ∃ t > 0, ∀ u ≤ t, φ s (R u) ≤ φ s 0 + ε / 2 := by
    obtain ⟨b, p, Y, u, l⟩ := φ.exists_lt (lt_add_of_pos_right (φ s 0) (half_pos e))
    obtain ⟨δ, d, l⟩ := exists_pos_mul_lt (sub_pos.2 l) b
    obtain ⟨t, q, c⟩ := c Y δ d
    refine ⟨t, q, fun r o => ?_⟩
    obtain ⟨w, rfl⟩ := exists_add_of_le o
    grw [φ.le_add s _ (R w), ← R.map_add, u, add_comm, c]
    rw [zero_add] at l
    linarith
  obtain ⟨t, p, a⟩ := this φ
  obtain ⟨u, q, b⟩ := this ψ
  linarith [h _ (lt_min p q), a _ (min_le_left t u), b _ (min_le_right t u)]

variable {φ}

theorem Sharp.cut_self (h : φ.Sharp s (l + 1) R) : (φ.cut R).Sharp s l R := fun t => by
  rw [cuts_cut, ← cuts_cons, ← replicate_succ]
  have p := (φ.cuts (replicate (l + 1) R)).nonneg s 0
  have u := (((tendsto_inv_atTop_nhds_zero_nat.const_add (t : ℝ)).pow l).div_const (l ! : ℝ)).const_mul (φ.cuts (replicate (l + 1) R) s 0)
  rw [add_zero] at u
  refine ge_of_tendsto u ((eventually_gt_atTop 0).mono fun n q => le_of_mul_le_mul_left (a := (n : ℝ)⁻¹) ?_ (by positivity))
  have a := (φ.lagrange R s t (n : ℚ≥0)⁻¹).trans (h _)
  push_cast at a
  linarith [φ.points_le R s (l + 1) t, mul_le_mul_of_nonneg_left (pow_step (t := t) (h := (n : ℝ)⁻¹) (by positivity) (by positivity) l).2 p]

theorem le_res_add {N N' M : S} (e : N + N' = M) (h : ∀ j : ℕ, φ s (j • M) = j * P) (g : ∀ X, P ≤ φ.res M s X) : P ≤ φ.res N s M + φ.res N' s M := by
  have key {N N'} (e : N + N' = M) (v) (b : ∀ j : ℕ, φ.res N' s (j • M) ≤ v) : P ≤ φ.res N s M + v := by
    have one (j : ℕ) : φ s (j • M + N') ≤ φ.res N' s (j • M) + j * P := φ.gaps (N' := N) fun i _ => by
      grw [add_comm N', e, ← add_nsmul, h, ← g]; push_cast; linarith
    have two : φ s (N' + N) ≤ φ.res N s N' + v := φ.gaps (N' := N') fun j _ => by grw [e, add_comm, one, b, ← g, add_comm]
    grw [(φ.res N).le_add s N' N, add_comm N', e] at two
    have := h 1
    simp_all
  rw [add_comm]
  refine key ((add_comm ..).trans e) _ fun i => ?_
  suffices _ by linarith [key e (P - φ.res N s (i • M)) this]
  intro j
  have a := (φ.res_add N N' s ((i + j) • M)).trans (φ.res_le_growth ..)
  rw [e, ← succ_nsmul, h, h, Nat.cast_succ, add_nsmul] at a
  linarith [(φ.res N).le_add s (i • M) (j • M), add_comm (j • M) _ ▸ (φ.res N').le_add s (j • M) (i • M)]

theorem Sharp.cut_add (h : φ.Sharp s 1 (α + β)) (c : C.Small s (α + β)) : φ.cut (α + β) s 0 = φ.cut α s 0 + φ.cut β s 0 := by
  refine le_antisymm (le_of_small _ c fun t p => ge_of_tendsto ((φ.tendsto_cut ..).add (φ.tendsto_cut ..)) ((eventually_multiple t).mono ?_)) (φ.cut_add ..)
  rintro n ⟨_ | j, rfl⟩
  · simp at p
  grw [← mul_add, ← inv_mul_le_iff₀ (by positivity), succ_nsmul', (α + β).map_add, ← le_add, ← le_add]
  refine le_res_add rfl (fun j => ?_) fun X => ?_
  · rw [← (α + β).map_nsmul, (h _).antisymm (φ.points_le ..)]
    simp [-cons_zero]; ring
  · grw [← cut_le, (φ.cut _).le_add s 0 X]; simp

theorem Sharp.curve (h : φ.Sharp s (l + 1) R) : (φ.cuts (replicate l R)).Sharp s 1 R := by
  induction l generalizing φ with
  | zero => exact h
  | succ l ih => simpa using ih h.cut_self

theorem Sharp.cut (h : φ.Sharp s (l + 1) (α + β)) (c : C.Small s (α + β)) : (φ.cut α).Sharp s l (α + β) := fun t => by
  have a := (φ.cut_add ..).trans (h.cut_self t)
  have b := (φ.cut β).points_le (α + β) s l t
  simp only [cuts_cut, h.curve.cut_add c] at a b ⊢
  linarith

theorem Sharp.cuts {L : Multiset (ℚ≥0 →+ S)} (h : φ.Sharp s (l + L.card) R) (c : C.Small s R) (m : ∀ α ∈ L, ∃ β, R = α + β) : (φ.cuts L).Sharp s l R := by
  induction L using Multiset.induction generalizing l with
  | empty => exact h
  | cons α L ih =>
    obtain ⟨⟨β, rfl⟩, m⟩ := Multiset.forall_mem_cons.1 m
    rw [Multiset.card_cons, ← add_assoc, add_right_comm] at h
    simpa using (ih h m).cut c

end Count.Cycle
end
end Maass.Cycles
