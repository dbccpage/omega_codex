import Gln.GaussianModel.AllRanks.ModeratePlaces.Majorant

namespace FormsAsCovers.Graph
open Grand Grand.Place Grand.Toric Filter Topology Finset
open Chow (of)
variable {E : Type} [AddCommGroup E] {m d : ℕ} {Y : Numbers E m} {S S' : Set (Val E)} {D Q : Val E → ℝ} {T : ℕ → Val E → ℝ} {x : Chow E} {M : ℝ}
  {φ : ℕ → E} {N : ℕ → ℝ}

def LivesOn (Y : Numbers E m) (S : Set (Val E)) : Prop := ∀ ⦃D : ℕ → Val E → ℝ⦄, (∀ k, IsToric (D k)) → 0 ≤ D → Antitone D →
  (∀ G ∈ S, Tendsto (D · G) atTop (𝓝 0)) → ∀ ⦃x⦄, x ∈ nef E → Tendsto (fun k => Y.num (of (D k) * x)) atTop (𝓝 0)

structure IsMajorant (Y : Numbers E m) (d : ℕ) (Q : Val E → ℝ) (φ : ℕ → E) : Prop where
  polytope : IsPolytope Q
  out : ∃ N : ℕ → ℝ, Summable N ∧ ∀ i, Below Y d Q (fun G => |G (φ i)|) (N i)

theorem exists_prod_of_mem_closure {A B : Type*} [CommMonoid B] {f : A → B} {s : Set A} {x : B} (h : x ∈ Submonoid.closure (f '' s)) :
    ∃ (k : ℕ) (a : Fin k → A), (∀ i, a i ∈ s) ∧ ∏ i, f (a i) = x := by
  induction h using Submonoid.closure_induction_left with
  | one => exact ⟨0, Fin.elim0, by simp⟩
  | mul_left _ a _ _ b =>
    obtain ⟨Q, q, rfl⟩ := a
    obtain ⟨k, P, p, rfl⟩ := b
    exact ⟨_, Fin.cons Q P, Fin.cases q p, Fin.prod_univ_succ _⟩

theorem num_eq_zero_of_ne (Y : Numbers E m) {k : ℕ} (D) (P : Fin k → Val E → ℝ) (h : k + 1 ≠ m) : Y.num (of D * ∏ i, of (P i)) = 0 := by
  simpa [Fin.prod_univ_succ] using Y.graded (Fin.cons D P) h

theorem under_sum {Δ : Fin d → Val E → ℝ} (q : ∀ j, IsPolytope (Δ j)) : Place.Under (∏ j, of (Δ j)) (of (∑ j, Δ j) ^ d) := by
  simpa using Place.Under.prod (s := univ) fun j => show Place.Under (of (Δ j)) (of (∑ j, Δ j)) from ⟨of_mem_nef (q j), by
    rw [Chow.of_sum fun j _ => (q j).toric, ← sum_erase_eq_sub (mem_univ j)]; exact sum_mem fun j _ => of_mem_nef (q j)⟩

namespace LivesOn

theorem of_prod (dim : m = d + 1) (h : ∀ ⦃D : ℕ → Val E → ℝ⦄, (∀ k, IsToric (D k)) → 0 ≤ D → Antitone D → (∀ G ∈ S, Tendsto (D · G) atTop (𝓝 0)) →
    ∀ ⦃Δ : Fin d → Val E → ℝ⦄, (∀ j, IsPolytope (Δ j)) → Tendsto (fun k => Y.num (of (D k) * ∏ j, of (Δ j))) atTop (𝓝 0)) : LivesOn Y S := by
  intro D a b c e x n
  replace n := Subsemiring.mem_closure_iff.1 n
  induction n using AddSubmonoid.closure_induction with
  | zero => simp
  | add x y _ _ p q => simpa [mul_add] using p.add q
  | mem x n =>
    obtain ⟨k, Δ, p, rfl⟩ := exists_prod_of_mem_closure n
    obtain rfl | n := eq_or_ne k d
    · exact h a b c e p
    · simp [num_eq_zero_of_ne Y _ Δ (by omega)]

variable (h : LivesOn Y S)
include h

theorem mono (l : S ⊆ S') : LivesOn Y S' := fun _ a b c e => h a b c fun G m => e G (l m)

theorem eventually_lt {D : ℕ → Val E → ℝ} (a : ∀ k, IsToric (D k)) (anti : Antitone D) (t : ∀ k, IsToric (T k)) (pos : 0 ≤ T) (n : x ∈ nef E)
    (le : ∀ k, Y.num (of (T k) * x) ≤ N k) (s : HasSum N M) (l : ∀ G ∈ S, ∀ u, HasSum (T · G) u → ∀ v > u, ∃ k, D k G ≤ v) {M'} (lt : M < M') :
    ∀ᶠ k in atTop, Y.num (of (D k) * x) < M' := by
  have f (k) : IsToric (∑ j ∈ range k, T j) := .sum fun _ _ => t _
  have mono : Monotone fun k => ∑ j ∈ range k, T j := fun _ _ l => sum_le_sum_of_subset_of_nonneg (range_mono l) fun _ _ _ => pos _
  have z := h (D := fun k => (D k - ∑ j ∈ range k, T j)⁺) (fun k => ((a k).sub (f k)).posPart) (fun _ => posPart_nonneg _)
    (fun _ _ l => posPart_mono (sub_le_sub (anti l) (mono l))) (fun G m => tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le le_sup_right, fun ε e => by
      suffices ∀ᶠ k in atTop, D k G - ε < ∑ j ∈ range k, T j G from this.mono fun k l => max_lt (by simpa using sub_lt_comm.1 l) e
      by_cases s : Summable (T · G)
      · obtain ⟨i, b⟩ := l G m _ s.hasSum _ (lt_add_of_pos_right _ (half_pos e))
        filter_upwards [eventually_ge_atTop i, s.hasSum.tendsto_sum_nat.eventually_const_lt (sub_lt_self _ (half_pos e))] with k l c
        linarith [anti l G]
      · exact (((not_summable_iff_tendsto_nat_atTop_of_nonneg (pos · G)).1 s).eventually_ge_atTop (D 0 G)).mono fun k l => by
          linarith [anti k.zero_le G]⟩) n
  refine ((z.add s.tendsto_sum_nat).eventually_lt_const (u := M') (by simpa)).mono fun k => lt_of_le_of_lt ?_
  grw [← num_mono Y ((a k).sub (f k)) ((a k).sub (f k)).posPart (le_posPart _) n, ← sum_le_sum fun j _ => le j]
  simp [Chow.of_sub (a k) (f k), Chow.of_sum fun j _ => t j, sub_mul, sum_mul]

theorem summable (j : IsMajorant Y d Q φ) (dim : m = d + 1) : LivesOn Y {G ∈ S | G ≠ 0 ∧ Summable fun i => |G (φ i)|} := by
  obtain ⟨N, s, b⟩ := j.out
  refine of_prod dim fun D a p anti t Δ q => ?_
  have u := under_sum q
  have r : IsPolytope (∑ j, Δ j) := .sum fun j _ => q j
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun k => l.trans_le (num_nonneg Y (p k) u.1), fun ε e => ?_⟩
  obtain ⟨i, l⟩ := (((tendsto_sum_nat_add N).mul_const (Y.num (of Q * of (∑ j, Δ j) ^ d))).eventually_lt_const (u := ε) (by simpa)).exists
  have o (k) : (0 : Val E → ℝ) ≤ fun G => |G (φ k)| := fun _ => abs_nonneg _
  refine h.eventually_lt (T := fun k G => |G (φ (k + i))|) a anti (fun _ => (b _).1) (fun _ => o _) u.1
    (fun k => (u.le Y (o _)).trans (posPart_eq_self.2 (o _) ▸ (b _).le r)) (((summable_nat_add_iff i).2 s).hasSum.mul_right _) (fun G m w s v l => ?_) l
  replace l := (s.nonneg fun _ => abs_nonneg _).trans_lt l
  obtain rfl | n := eq_or_ne G 0
  · obtain ⟨_, _, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, e⟩ := a 0
    exact ⟨0, by simpa [e] using l.le⟩
  exact ((t G ⟨m, n, (summable_nat_add_iff i).1 s.summable⟩).eventually_le_const l).exists

theorem below [Module ℚ E] (j : IsMajorant Y d Q φ) : ∃ C ≥ 0, ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃D⦄, IsToric D →
    (∀ G ∈ S, ∀ u, HasSum (fun i => |G (φ i)|) u → D G ≤ ε * u) → Below Y d Q D (ε * C) := by
  obtain ⟨N, s, b⟩ := j.out
  refine ⟨2 * |∑' i, N i|, by positivity, fun ε e D a l => ?_⟩
  obtain ⟨q, lo, hi⟩ := exists_rat_btwn (lt_two_mul_self e)
  have q0 := e.trans lo
  refine Below.mono (M := q * ∑' i, N i) ⟨a, fun {H} p => le_of_forall_gt fun M lt => ?_⟩ j.polytope 
    (by nlinarith [le_abs_self (∑' i, N i), abs_nonneg (∑' i, N i)])
  have o (k) : (0 : Val E → ℝ) ≤ fun G => |G (φ k)| := fun _ => abs_nonneg _
  refine (h.eventually_lt (D := fun _ => D⁺) (T := fun k => (q : ℝ) • fun G => |G (φ k)|) (fun _ => a.posPart) antitone_const (fun _ => (b _).1.ratCast_smul q)
    (fun _ => smul_nonneg q0.le (o _)) (pow_mem (of_mem_nef p) d) (fun k => ?_) ((s.hasSum.mul_left _).mul_right _) (fun G m u s v lt => ⟨0, ?_⟩) lt).exists.choose_spec
  · rw [Chow.of_ratCast_smul (b _).1, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (posPart_eq_self.2 (o _) ▸ (b _).le p) q0.le
  have t := ((summable_mul_left_iff q0.ne').1 s.summable).hasSum
  obtain rfl := (t.mul_left (q : ℝ)).unique s
  have z := t.nonneg fun _ => abs_nonneg _
  exact (max_le ((l G m _ t).trans (by gcongr)) (mul_nonneg q0.le z)).trans lt.le

end LivesOn
end FormsAsCovers.Graph
