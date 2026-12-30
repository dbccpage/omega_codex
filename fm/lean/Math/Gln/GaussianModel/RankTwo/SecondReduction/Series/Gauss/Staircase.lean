import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.Matrices

noncomputable section
namespace RankTwoForms.Integers.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology ValuedField Orbits Lin.Sub
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q Q' : Width τ} {R : (τ → Qbar) → Prop} [RingClosed R] {L : Lin} {ℬ : Acts Q' R L} {t : ℝ}

theorem IsWeight.mul {w w'} (h : IsWeight R w) (h' : IsWeight R w') : IsWeight R fun i v => w i v * w' i v := fun v => RingClosed.mul (h v) (h' v)

theorem monotone_flag : Monotone (flag Q ℬ) := fun s t l => by
  have := proj_mul (ℬ := ℬ) (fun i v => Q i - v % Q i ≤ Q.len t i) fun i v => Q i - v % Q i ≤ Q.len s i
  simp only [and_iff_right_of_imp (le_trans · (Q.len_mono l _))] at this
  exact (congrArg Lin.Map.range this).ge.trans ((Lin.Map.image_comp ..).trans_le (Lin.Map.image_mono _ le_top))

theorem flag_eq_bot (h : t ≤ 0) : flag Q ℬ t = ⊥ := by
  have e (i v) : ¬Q i - v % Q i ≤ Q.len t i := by have := Q.len_zero i ▸ Q.len_mono h i; have := v.mod_lt (Q.pos i); omega
  simp only [flag, e]; simp

theorem flag_one : flag Q ℬ 1 = ⊤ := by simp [flag, Width.len, ℬ.act_one]

theorem flag_mem {P : Class L} (h : ∀ {a}, Entries R a → P.HasMap (ℬ.act a)) (t) : P (flag Q ℬ t) := (h (entries_indicator _)).image P.top

variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι]

variable (K ι) in
def integral : Subring (K.Map ι ι) where
  carrier := {f | f.act (ball 0) ≤ ball 0}
  mul_mem' {f _} a b := (act_mul ..).trans_le ((act_mono f b).trans a)
  one_mem' := by simp
  add_mem' a b := (act_add_le ..).trans (sup_le a b)
  zero_mem' := by simp
  neg_mem' := by simp

theorem act_le_of_integral {f : K.Map ι ι} (h : f ∈ integral K ι) (t) : f.act (ball t) ≤ ball t :=
  (act_ball f t).trans_le (by simpa using (twist t).mono h)

theorem weight_integral (ℬ : Ordinary Q' R K) {w} (h : IsWeight R w) : weight ℬ.toActs w ∈ integral K Unit := act_le_ball (ℬ.red_act h.entries) le_rfl

theorem staircase_le {C : ℚ → K.Sub ι} (m : Monotone C) (z : C 0 = ⊥) (o : C 1 = ⊤) {M N : K.Mod ι} (h : ∀ t : ℚ, M ≤ sub (C t) ⊔ ball t)
    (k : ∀ t : ℚ, sub (C t) ⊓ ball t ≤ N) : M ≤ N := by
  have b : M ≤ ball 0 := by simpa [z] using h 0
  have l (n : ℕ) : twist (1 / (n + 1)) M ≤ N := by
    suffices ∀ j : ℕ, ∀ x ∈ sub (C (j / (n + 1))), (∀ i < j, x ∈ sub (C (i / (n + 1))) ⊔ ball (i / (n + 1))) → x ∈ twist (-(1 / (n + 1))) N from
      twist_le_iff.2 fun x w => this (n + 1) x (by simp [n.cast_add_one_ne_zero, o]) fun i _ => by simpa using h (i / (n + 1)) w
    intro j; induction j with
    | zero => simp [z]
    | succ j e =>
      intro x a w
      obtain ⟨c, u, d, v, rfl⟩ := mem_sup.1 (w j j.lt_succ_self)
      refine add_mem (e c u fun i l => (add_mem_cancel_right (le_sup_right (α := K.Mod ι) (ball_le_ball (by gcongr) v))).1 (w i (by omega))) ?_
      refine (twist _).mono (k ((j + 1) / (n + 1))) ?_
      simpa [add_div] using And.intro ((add_mem_cancel_left (sub.mono (m (by gcongr; simp)) u)).1 a) v
  have w : M ≲ N := ⟨_, l 0⟩
  refine le_of_len w (ge_of_tendsto' (zero_mul (rk (span M)) ▸ tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _) fun n => ?_)
  rw [← len_twist_self M (by positivity)]; exact len_mono le_rfl (l n)

variable (Q ℬ) in
def stair (q : τ → Qbar) := weight ℬ fun i v => q i ^ (Q i - v % Q i)

variable (Q) in
structure IsUniformiser (𝒞 : Ordinary Q' R K) (q : τ → Qbar) : Prop where
  powers ⦃n : τ → ℕ⦄ : Short n → R fun i => q i ^ n i
  act : ∀ {t : ℝ}, 0 ≤ t → (weight 𝒞.toActs fun i _ => q i ^ Q.len t i).act (ball 0) = ball t

namespace IsUniformiser
variable {ℬ : Ordinary Q' R K} {q : τ → Qbar} (h : IsUniformiser Q ℬ q) [Q.Linear]
include h

omit [RingClosed R] in
theorem isWeight (t) {n : τ → ℕ → ℕ} (l : ∀ i v, n i v ≤ Q.len t i) : IsWeight R fun i v => q i ^ n i v :=
  fun _ => h.powers ((Q.short_len t).mono (.of_forall fun _ => l ..))

theorem isStaircase : IsStaircase (flag Q ℬ.toActs) ((stair Q ℬ.toActs q).act (ball 0)) := fun t => by
  have s := h.isWeight 1 (n := fun i v => Q i - v % Q i) (by simp [Width.len])
  obtain n | p := le_total t 0
  · simpa [flag_eq_bot n] using! le_trans (weight_integral ℬ s) (ball_le_ball n)
  have r := h.isWeight t fun _ _ => le_rfl
  have f := isWeight_ite (R := R) fun i v => Q i - v % Q i ≤ Q.len t i
  constructor
  · have w : IsWeight R fun i v => _ * q i ^ (Q.len t i - (Q i - v % Q i)) := f.mul (h.isWeight t fun _ _ => Nat.sub_le ..)
    refine le_trans (b := (proj ℬ.toActs fun i v => Q i - v % Q i ≤ Q.len t i).act (ball t)) (fun x ⟨a, b⟩ => ?_) ?_
    · obtain ⟨y, -, rfl⟩ := (mem_act _).1 ((act_sub ..).ge a)
      exact (mem_act _).2 ⟨_, b, (congrArg (· y) (Hom.onMap_mul sub).symm).trans (congrArg (sub.onMap · y) ((weight_mul f f).trans (by simp +contextual [weight])))⟩
    · refine le_trans (le_of_eq ?_) (act_mono _ (weight_integral ℬ w))
      rw [← h.act p, ← act_mul, ← act_mul, stair, weight_mul f r, weight_mul s w]; congr! 4
      split <;> simp [pow_mul_pow_sub, *, -tsub_le_iff_right]
  · have w : IsWeight R fun i v => _ * q i ^ (Q i - v % Q i - Q.len t i) :=
      (isWeight_ite fun i v => Q.len t i < Q i - v % Q i).mul (h.isWeight 1 (by simp [Width.len, add_assoc]))
    refine le_trans (le_of_eq ?_) <| (act_add_le ..).trans <| sup_le_sup
      ((act_mul (proj ℬ.toActs fun i v => Q i - v % Q i ≤ Q.len t i) (stair Q ℬ.toActs q) _).trans_le ((act_mono _ (by simp)).trans (act_sub _ ⊤).le))
      ((act_mul ..).trans_le ((act_mono _ (weight_integral ℬ w)).trans (h.act p).le))
    rw [stair, weight_mul f s, weight_mul r w, weight_add (f.mul s) (r.mul w)]; congr! 4
    split_ifs with a b b <;> first | omega | simp [pow_mul_pow_sub _ b.le] | simp

end IsUniformiser
end RankTwoForms.Integers.Gauss
