import Gln.GaussianModel.SteinbergForms.HodgeMetric.Monomials.Basic

namespace SteinbergForms.Cover.Monomials
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Levels Frac
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Filling.Divisor (poles deg)
open Flags (share)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {Γ : Type} [Group Γ]
  (T : Y.Toric Γ) {x : Frac Y 𝒰} {s t δ Θ : ℝ} {D E : Filling.Divisor n} {a b : Y.Pt → Bop K} {v : Y.Vertex} {w : Width}

def Bound (v : Y.Vertex) (t : ℝ) (a : Y.Pt → Bop K) : Prop := ∀ᶠ y in v.mean.ae, Bop.Deep t (a y)

theorem bound_iff (m : a ∈ Y.forms D) : v.Vanishes D t a ↔ Bound v (t - v.height D) a := by simp only [v.vanishes_iff_ae m, Bound, Bop.deep_iff]

theorem bound_of_share (m : a ∈ Y.forms D) (h : share v t a ≤ 0) : Bound v t a := by
  obtain ⟨s, l⟩ := v.exists_ae_le m
  simpa using (bound_iff m).1 <| v.vanishes_of_length (s := min s t) (t := t + v.height D) m (l.mono fun _ l => Bop.deep_iff.1 ((Bop.deep_iff.2 l).mono inf_le_left)) <| by
    rw [add_sub_cancel_right]; exact (Flags.length_le v a inf_le_right).trans (mul_nonpos_of_nonneg_of_nonpos (by simp) h)

theorem Bound.bound_power_mul (h : Bound v t a) (r) (l : s ≤ r + t := by linarith) : Bound v s (pw r * a) := h.mono fun _ h => (Bop.Deep.power r).mul h l

theorem Bound.exists_sum {g r k} {e : Fin n → ℝ} (h : Bound (T.vertex g r) t a) (m : a ∈ Y.forms D) (p : ∀ i, 0 ≤ e i) (le : ∑ i, e i ≤ deg D k) :
    ∃ b : Fin n → _, (∀ i, b i ∈ Y.forms (D - .single (g • .coord k i) (e i)) ∧ Bound (T.vertex g r) t (b i)) ∧ a =ᶠ[Y.large] ∑ i, b i := by
  obtain ⟨c, eq⟩ : ∃ c, c = -t - (T.vertex g r).height D := ⟨_, rfl⟩
  obtain ⟨b, k, s⟩ := (T.graded g r).exists_sum (fun _ => rfl) p le Set.countable_empty
    ((bound_iff (Y.mul_mem' (Y.const_mem _) m (zero_add _))).2 (h.bound_power_mul c)).integral fun _ => by rw [Set.compl_empty]; exact on_univ _
  refine ⟨fun i => (fun _ => (Bop.power K c)⁻¹.1) * b i, fun i => ⟨Y.mul_mem' (Y.const_mem _) (k i).1.mem, ((bound_iff (k i).1.mem).1 (k i).1).mono fun _ d =>
    (Bop.Deep.power_inv c).mul d (by rw [map_sub]; linarith)⟩, s.mono fun y e => ?_⟩
  rw [← Finset.mul_sum, Pi.mul_apply, ← e]; exact (Units.inv_mul_cancel_left ..).symm

variable [n.AtLeastTwo]

include T in
theorem exists_form {C} (m : a ∈ Y.forms D) (h : ∀ᶠ y in Y.large, Y.weight y D ≤ C + Y.weight y E) : ∃ b ∈ Y.forms E, b =ᶠ[Y.large] a := by
  obtain ⟨B, b⟩ := Y.bounded m
  obtain ⟨x, hx, -, q⟩ := T.exists_integral (D := E) Set.countable_empty ⟨_, Y.mul_mem (Y.const_mem (Bop.power K (B + C))) m⟩
    (fun _ => by rw [Set.compl_empty]; exact on_univ _) (by
      filter_upwards [b, h] with y b h
      grw [Pi.mul_apply, norm_mul_le, b, Bop.norm_power, ← Real.rpow_add (one_pos.trans Bop.one_lt)]
      exact Real.rpow_le_rpow_of_exponent_le Bop.one_lt.le (by unfold Filling.Forms.weight at h ⊢; linarith))
  exact ⟨_, Y.mul_mem' (Y.const_mem (Bop.power K (B + C))⁻¹.1) hx.mem (zero_add _), q.mono fun y q => by simp [q]⟩

noncomputable abbrev polar (Θ : ℝ) : Y.Vertex := T.vertex 1 fun k => Pi.single (pole n k) Θ

theorem single_mem_Icc (p : 0 ≤ Θ) (k i) : (Pi.single (pole n k) Θ : Fin n → ℝ) i ∈ Set.Icc 0 Θ := by rw [Pi.single_apply]; split <;> simpa

theorem Bound.gauss (h : Bound (polar T Θ) t a) (m : a ∈ Y.forms D) (p : 0 ≤ Θ) (l : s + Y.gauss.height D + ∑ k, deg D k * Θ ≤ t + (polar T Θ).height D) :
    Bound Y.gauss s a := by
  filter_upwards [Y.gauss.ae_le ((bound_iff (v := polar T Θ) (t := t + (polar T Θ).height D) m).2 (by simpa)).le,
    T.ae_weight 1 (fun k => Pi.single (pole n k) Θ) Y.gauss.toList D] with y k e
  have (k : Fin 2) : ⨆ i, (Pi.single (pole n k) Θ : Fin n → ℝ) i = Θ :=
    (ciSup_le (single_mem_Icc p k · |>.2)).antisymm (le_ciSup_of_le (Finite.bddAbove_range _) (pole n k) (by simp))
  simp only [one_smul, Y.gauss_height, sub_zero, this] at e
  exact le_trans k (Real.rpow_le_rpow_of_exponent_le Bop.one_lt.le (by linarith))

theorem Bound.lower (h : Bound (polar T Θ) t a) (m : a ∈ Y.forms (poles n w)) (p : 0 ≤ Θ) (k) (d : 0 ≤ δ) (l : δ ≤ w k) :
    ∃ b ∈ Y.forms (poles n (Function.update w k δ)), Bound (polar T Θ) t b ∧ Bound Y.gauss (t + δ / n * Θ) (a - b) := by
  have nn : 0 ≤ δ / n := by positivity
  obtain ⟨b, k', s⟩ := h.exists_sum T (k := k) (e := fun i => δ / n + if i = pole n k then w k - δ else 0) m (fun _ => by split <;> linarith)
    (by simp [Finset.sum_add_distrib, mul_div_cancel₀, NeZero.ne])
  refine ⟨b (pole n k), Y.forms_mono ?_ (k' _).1, (k' _).2, ?_⟩
  · convert poles_mono (n := n) (Function.update_mono (f := w) (i := k) (sub_le_self δ nn)) using 1
    fin_cases k <;> simp [Divisor.poles_apply, Finsupp.single_sub] <;> abel
  have (i) (e : i ∈ Finset.univ.erase (pole n k)) : Bound Y.gauss (t + δ / n * Θ) (b i) := (k' i).2.gauss T (k' i).1 p <| by
    rw [map_sub, map_sub (polar T Θ).height, height_gauss, height_poles T (by simp), T.height_single, Flags.height_single, Flags.ht, one_smul, Y.gauss_height]
    simp only [Finset.ne_of_mem_erase e, ← Finset.sum_mul]
    simp [-Fin.sum_univ_two, Finset.ne_of_mem_erase e, ← Finset.sum_mul]; linarith
  filter_upwards [(eventually_all_finset _).2 this, Y.gauss.ae_le s] with y k (e : _ = _)
  simpa [e] using Bop.Deep.sum k

theorem Bound.narrow (h : Bound (polar T Θ) t a) (m : a ∈ Y.forms (poles n w)) (p : 0 ≤ Θ) (d : 0 ≤ δ) (l : ∀ k, δ ≤ w k) :
    ∃ b ∈ Y.forms (poles n (both δ)), Bound Y.gauss (t + δ / n * Θ) (a - b) := by
  obtain ⟨b, m, h, x⟩ := h.lower T m p 0 d (l 0)
  obtain ⟨c, m, -, y⟩ := h.lower T m p 1 d (by simpa using l 1)
  exact ⟨c, by simpa [Divisor.poles_apply] using m, (x.and y).mono fun _ h => by simpa using h.1.add h.2⟩

theorem of_narrow {δ : ℕ → ℝ} {c : ℕ → Y.ring} (z : Tendsto δ 𝒰 (𝓝 0)) (m : ∀ i, (c i).1 ∈ Y.forms (poles n (both (δ i)))) : of 𝒰 c ∈ S Y 𝒰 0 :=
  mem_of_near fun ε e => ⟨poles n (both ε), by simp, 1, exact_le (exact_mono one_exact (by simpa using poles_mono (n := n) (a := 0) fun _ => e.le)), of 𝒰 c,
    exact_le (of_mem_exact ((z.eventually_le_const e).mono fun i l => ⟨_, Y.forms_mono (by rw [zero_add]; exact poles_mono fun _ => l) (m i), .rfl⟩)), by simp [e.le]⟩

theorem exists_fraction (m : x ∈ S Y 𝒰 D) : ∃ (δ : ℕ → ℝ) (c f : ℕ → Y.ring), (∀ i, 0 < δ i) ∧ Tendsto δ 𝒰 (𝓝 0) ∧ (∀ i, (c i).1 ∈ Y.forms (poles n (both (δ i)))) ∧
    (∀ i, (f i).1 ∈ Y.forms (D + poles n (both (δ i)))) ∧ IsUnit (of 𝒰 c) ∧ x * of 𝒰 c = of 𝒰 f := by
  obtain ⟨δ, -, pos, z⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose y hc u hf using fun k => m (poles n (both (δ k))) (by simp [Divisor.Ample, pos])
  choose c mc ec using hc
  choose f mf ef using hf
  obtain ⟨κ, big, a, b, l, e⟩ := (slow_tendsto.and ((diag_of (𝒰 := 𝒰) c).and ((diag_of f).and ((diag_norm y).and (diag_const_mul x y))))).exists
  simp only [ec, ef] at a b
  exact ⟨_, fun i => c (κ i) i, fun i => f (κ i) i, fun _ => pos _, z.comp big, fun _ => mc .., fun _ => mf ..,
    a ▸ isUnit_iff_norm.2 (ge_of_tendsto' l fun _ => isUnit_iff_norm.1 (u _)), by rw [← a, ← b, e]⟩

variable {T}

theorem exists_limit (F : T.Flags) (m : x ∈ S Y 𝒰 (poles n w)) (u : IsUnit x) : ∃ g, (∀ Ψ, ∀ y ∈ S Y 𝒰 (poles n Ψ), move T g y ∈ S Y 𝒰 (poles n Ψ)) ∧
    ∃ z ∈ S Y 𝒰 0, Tiny ((move T g x)⁻¹ * z - 1) ∧ Tiny (z * (move T g x)⁻¹ - 1) := by
  obtain ⟨δ, c, f, pos, null, mc, mf, uc, eq⟩ := exists_fraction m
  have nn (k) : 0 ≤ w k := by simpa using deg_nonneg m u.ne_zero k
  obtain ⟨W, eW⟩ : ∃ W : ℕ → Width, ∀ i, W i = w + both (δ i) + both (δ i) := ⟨_, fun _ => rfl⟩
  have le (i k) : δ i ≤ W i k := by simpa [eW] using add_nonneg (nn k) (pos i).le
  have mc' (i) := Y.forms_mono (poles_mono (le i)) (mc i)
  have mf' (i) : (f i).1 ∈ Y.forms (poles n (W i)) := Y.forms_mono (by rw [← map_add]; exact poles_mono fun _ => by simp [eW, (pos i).le]) (mf i)
  choose h walls small bound using fun i => exists_flag T F (w := W i) (fun k => (pos i).le.trans (le i k))
    (Y.mul_mem' (mf i) (mc i) (by simp [eW])) (mul_pos (pos i) (pos i))
  choose s hs using fun i => bound i _ (mf' i)
  choose t ht using fun i => bound i _ (mc' i)
  obtain ⟨Θ, one, small, bs, bt, big⟩ := (fast_ge.and ((eventually_fast (𝒰 := 𝒰) small).and ((fast_lt fun i => -s i / δ i).and
    ((fast_lt fun i => -t i / δ i).and (fast_lt fun i => 1 / δ i))))).exists
  have p (i) := zero_le_one.trans (one i)
  simp only [div_lt_iff₀ (pos _), mul_assoc] at bs bt big
  obtain ⟨g, eg⟩ : ∃ g : ℕ → Γ × _, g = fun i => (1, h i (Θ i)) := ⟨_, rfl⟩
  have keeps (Ψ) (y) (m : y ∈ S Y 𝒰 (poles n Ψ)) : move T g y ∈ S Y 𝒰 (poles n Ψ) := eg ▸ move_S T m fun i => walls i _ _
  have zero (i) : ∀ k l, (0 : Fin 2 → Fin n → ℝ) k l ∈ Set.Icc 0 (Θ i) := fun _ _ => ⟨le_rfl, p i⟩
  let O := above 𝒰 (fun _ => Y.gauss) fun i => Θ i * δ i
  have int {a : ℕ → Y.ring} {s : ℕ → ℝ} (k : ∀ i, share (T.vertex 1 0) (s i) ((a i).1 ∘ T.move (1, h i (Θ i))) ≤ 0) (b : ∀ ε > 0, ∀ᶠ i in 𝒰, -s i < ε * (Θ i * δ i)) :
      move T g (of 𝒰 a) ∈ O 0 := fun r l => by
    rw [move_of, eg, ← T.vertex_zero]
    exact (count_mono (t := s) _ _ ((b _ (neg_pos.2 l)).mono fun _ _ => by linarith)).trans (le_of_tendsto' (tendsto_count ..) k)
  have A := int (fun i => hs i _ (one i) 0 (zero i)) bs
  have C := int (fun i => ht i _ (one i) 0 (zero i)) bt
  have uA := (eq ▸ u.mul uc).map (move T g)
  have uC := uc.map (move T g)
  have I : (move T g (of 𝒰 f) * move T g (of 𝒰 c))⁻¹ ∈ O 0 :=
    above_of_mul ((inv_mul (uA.mul uC)).symm ▸ one_above fun i => mul_pos (one_pos.trans_le (one i)) (pos i)) fun ε e => by
      rw [← map_mul, ← map_mul, move_of, eg, ← T.vertex_zero]
      exact le_trans (by simp [← eq, norm_unit ((u.mul uc).mul uc), e.le]) <|
        (le_of_tendsto_of_tendsto ((tendsto_rank 𝒰 (f * c)).sub (null.mul null)) (tendsto_count 𝒰 _ (fun i => δ i * δ i * Θ i) _)
          (small.mono fun i k => by exact k 0 (zero i))).trans (count_mono _ _ ((null.eventually_le_const e).mono fun i l => by nlinarith [mul_nonneg (p i) (pos i).le]))
  have (i : ℕ) : ∃ z ∈ Y.forms (poles n (both (δ i))), Bound Y.gauss (s i + δ i / n * Θ i) (z - (f i).1 ∘ T.move (g i)) := by
    have m := T.move_mem (1, h i (Θ i)) (mf' i)
    obtain ⟨a, ma, e⟩ := exists_form T m (walls i _ _).choose_spec
    obtain ⟨z, mz, k⟩ := Bound.narrow T (t := s i) (((bound_of_share m (hs i _ (one i) _ (single_mem_Icc (p i)))).and (e.filter_mono (polar T _).ae_le)).mono
      fun _ k => k.2 ▸ k.1) ma (p i) (pos i).le (le i)
    exact ⟨z, mz, (k.and (e.filter_mono Y.gauss.ae_le)).mono fun _ k => by simpa [k.2, eg] using k.1.neg⟩
  choose z mz near using this
  have Z : of 𝒰 (fun i => ⟨_, _, mz i⟩) - move T g (of 𝒰 f) ∈ O (1 / n) := fun r l => by
    rw [move_of, ← map_sub]
    simp only [Bound, Bop.deep_iff] at near
    exact ((Deep.of_lattice (t := fun i => s i + δ i / n * Θ i) (.of_forall fun i => by exact near i)).count_eq ((bs _ (sub_pos.2 l)).mono fun i k => by linear_combination k)).le
  have tiny {y} (m : y ∈ O (1 / n)) : Tiny y := .of_above m (by simp [NeZero.pos]) <| tendsto_atTop.2 fun B => (big (max B 1)⁻¹ (by simp)).mono fun i l => by
    rw [one_lt_inv_mul₀ (by simp)] at l; exact le_sup_left.trans l.le
  have inv : (move T g x)⁻¹ = move T g (of 𝒰 c) * (move T g (of 𝒰 f))⁻¹ := by rw [← eq, map_mul, inv_mul_rev (u.map _) uC, mul_inv_left uC]
  have A' : _ ∈ O 0 := mul_above C I
  have C' : _ ∈ O 0 := mul_above I A
  simp only [inv_mul_rev uA uC, mul_inv_left uC, mul_assoc, inv_mul uA, mul_one] at A' C'
  refine ⟨g, keeps, _, mul_S (of_narrow (c := fun i => ⟨_, _, mz i⟩) null mz) (inv_S (keeps 0 _ (by simpa using of_narrow null mc)) uC (by simp)) (by simp), tiny ?_, tiny ?_⟩
  · simpa only [inv, mul_sub, sub_mul, mul_assoc, inv_mul_left uA, mul_inv uC] using
      mul_above (r := 1 / n) (mul_above (r := 1 / n) (mul_above (r := 0) C A') Z) C'
  · simpa only [inv, sub_mul, mul_assoc, inv_mul_left uC, mul_inv uA] using mul_above (r := 1 / n) Z A'

theorem exists_tate (F : T.Flags) (m : x ∈ S Y 𝒰 (poles n w)) (u : IsUnit x) (b : SL(n, ℚ_[ℓ])) :
    ∃ g, (∀ Ψ, ∀ y ∈ S Y 𝒰 (poles n Ψ), move T g y ∈ S Y 𝒰 ((poles n Ψ).mapDomain (b • ·))) ∧
      ∃ z ∈ S Y 𝒰 0, IsUnit z ∧ Tiny (z⁻¹ * move T g x - 1) ∧ Tiny (move T g x * z⁻¹ - 1) := by
  obtain ⟨g, k, z, mz, l, r⟩ := exists_limit F m u
  have mv {D y} (m : y ∈ S Y 𝒰 D) : move T (fun _ => (1, b)) y ∈ S Y 𝒰 (D.mapDomain (b • ·)) := move_S T m fun _ => ⟨0, by simp⟩
  have one : 1 ∈ S Y 𝒰 (poles n w) := exact_le (exact_mono one_exact (by simpa using poles_mono (n := n) (deg_nonneg m u.ne_zero)))
  replace u := u.map (move T g)
  have uz := (isUnit_inv u).mul_left_iff.1 (l.hasVal .one).unit
  have mi := inv_S mz uz (by simp)
  replace l := l.inv
  replace r := r.inv
  simp only [inv_mul_rev, isUnit_inv, u, uz, inv_inv_of] at l r
  exact ⟨(fun _ => (1, b)) * g, fun Ψ y m => mul_move T _ g y ▸ mv (k Ψ y m), _, by simpa using mv mz, uz.map (move T fun _ => (1, b)),
    by simpa only [mul_move, map_sub, map_mul, map_one, map_inv_of _ uz] using l.move T (sub_mem (mul_S mi (k _ _ m)) one) (1, b),
    by simpa only [mul_move, map_sub, map_mul, map_one, map_inv_of _ uz] using r.move T (sub_mem (mul_S (k _ _ m) mi) one) (1, b)⟩

end SteinbergForms.Cover.Monomials
