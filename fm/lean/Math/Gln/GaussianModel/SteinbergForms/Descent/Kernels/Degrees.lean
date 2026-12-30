import Gln.GaussianModel.SteinbergForms.Descent.Kernels.StablePolynomial
import Gln.GaussianModel.SteinbergForms.Descent.Kernels.NonvanishingWeights

noncomputable section
namespace SteinbergForms.Descent
open GaussianFoundations Maass Filter Function Topology Finset Real Kernel

variable (Ω : Lin) [Tensor Ω] [Complete Ω] [IsRich Ω] {Λ : Type} [DecidableEq Λ] [Fintype Λ] {w : Weight Λ} {J : Finset Λ} {θ x y : ℝ} {T : Table Λ}

namespace Kernel

theorem sin_sign (x : ℝ) : 0 ≤ (-1) ^ ⌊x / π⌋ * sin x := by
  rw [← sin_sub_int_mul_pi]; exact sin_nonneg_of_nonneg_of_le_pi (Int.sub_floor_div_mul_nonneg _ pi_pos) (Int.sub_floor_div_mul_lt _ pi_pos).le

theorem eventually_sin_ne (x : ℝ) : ∀ᶠ t in 𝓝[>] 0, sin (x + t) ≠ 0 := by
  by_cases e : sin x = 0
  · filter_upwards [Ioo_mem_nhdsGT pi_pos] with t m
    rcases sin_eq_zero_iff_cos_eq.1 e with c | c <;> simp [sin_add, e, c, (sin_pos_of_mem_Ioo m).ne']
  · exact nhdsWithin_le_nhds ((Continuous.tendsto (f := fun t => sin (x + t)) (by fun_prop) 0).eventually_ne (by simpa))

theorem eventually_floor (n : sin x ≠ 0) : ∀ᶠ y in 𝓝 x, ⌊y / π⌋ = ⌊x / π⌋ :=
  ((tendsto_id.div_const π).eventually (Ico_mem_nhds ((Int.floor_le _).lt_of_ne fun e => n (sin_eq_zero_iff.2 ⟨_, (eq_div_iff pi_ne_zero).1 e⟩))
    (Int.lt_floor_add_one _))).mono fun _ => Int.floor_eq_iff.2

theorem step (T : Table Λ) {u l s} (o : u l ≤ s) (m : x - y ∈ Set.Icc 0 π) (h : 0 < T.p u * T.p (update u l s) * (sin x * sin y)) :
    T.deg (update u l s) - ⌊y / π⌋ = T.deg u - ⌊x / π⌋ := by
  have a : ⌊y / π⌋ ≤ ⌊x / π⌋ := by gcongr; linarith [m.1]
  have b : ⌊x / π⌋ ≤ ⌊y / π⌋ + 1 := by rw [← Int.floor_add_one]; gcongr; field_simp; linarith [m.2]
  have c := mul_nonneg (sin_sign x) (sin_sign y)
  have d := Seq.sign_sign ⌊y / π⌋ (sin x * sin y)
  obtain e | e : ⌊x / π⌋ = ⌊y / π⌋ ∨ ⌊x / π⌋ = ⌊y / π⌋ + 1 := by omega
  · rw [e] at c ⊢; rw [T.same (pos_of_mul_pos_left h (by linarith))]
  · rw [e, zpow_add_one₀ (by simp)] at c; rw [T.falls o (neg_of_mul_pos_left h (by linarith))]; omega

variable (w J θ) in
def Fits (p : (Λ → ℝ) → ℝ) : Prop := ∀ S ⊆ J, p (vertex S) = (-1) ^ #(J \ S) * ((w S).1 * sin ((w S).2 - θ))

theorem natural_pencil (h : w.IsStable) (J : Finset Λ) (θ : ℝ) : ∃ p : (Option Λ → ℝ) → ℝ, Seq.Natural Ω p ∧ ∀ S ⊆ J, ∀ s,
    p (·.elim s (vertex S)) = (-1) ^ #(J \ S) * ((w S).1 * (sin ((w S).2 - θ) - s * cos ((w S).2 - θ))) := by
  obtain ⟨P, h, e⟩ := Seq.values Ω (h.turn (-θ) zero_le_one)
  refine ⟨_, Seq.Natural.smul (h.smul (-.I)) ((-1) ^ #J), fun S m s => ?_⟩
  simp only [Option.elim, e S S.subset_univ, ← card_sdiff_add_card_eq_card m, pow_add, Weight.val, Weight.turn, ← sub_eq_add_neg]
  generalize (w S).2 - θ = x
  rcases (#S).even_or_odd with o | o <;> simp [o.neg_one_pow, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring

theorem natural_fits (h : w.IsStable) (J : Finset Λ) (θ : ℝ) : ∃ p, Seq.Natural Ω p ∧ Fits w J θ p := by
  obtain ⟨p, h, e⟩ := natural_pencil Ω h J θ
  exact ⟨_, h.subst id 0 (by simp +contextual), fun S m => by simpa using e S m 0⟩

theorem Rising.deg_eq (h : Rising w) (f : Fits w J θ T.p) (n : ∀ S, sin ((w S).2 - θ) ≠ 0) :
    ∀ S ⊆ J, T.deg (vertex S) - ⌊((w S).2 - θ) / π⌋ - #(J \ S) = T.deg (vertex ∅) - ⌊((w ∅).2 - θ) / π⌋ - #J := by
  refine Finset.induction (by simp) fun k S m H s => ?_
  have s' := (subset_insert ..).trans s
  have c : #(J \ S) = #(J \ insert k S) + 1 := by rw [sdiff_insert, card_erase_add_one (by grind)]
  have e : update (vertex S) k 0 = vertex (insert k S) := by ext; grind [vertex]
  obtain ⟨a, b⟩ := h.edge S k m
  have := step T (u := vertex S) (l := k) (s := 0) (x := (w S).2 - θ + π) (y := (w (insert k S)).2 - θ) (by simp [vertex, m]) ⟨by linarith, by linarith⟩ <| by
    rw [e, f _ s, f _ s', c, sin_add_pi, pow_succ]
    linarith [mul_pos (mul_pos (h.pos S) (h.pos (insert k S)))
      (mul_self_pos.2 (mul_ne_zero (pow_ne_zero #(J \ insert k S) (neg_ne_zero.2 one_ne_zero)) (mul_ne_zero (n S) (n (insert k S)))))]
  rw [e, add_div, div_self pi_ne_zero, Int.floor_add_one] at this
  have := H s'; omega

theorem subst_piecewise {R : Type} [AddCommGroup R] (J : Finset Λ) (x u : Λ → R) :
    J.piecewise 0 u + subst (fun l => if l ∈ J then some l else none) x = J.piecewise x u := by ext l; by_cases m : l ∈ J <;> simp [m]

theorem piecewise_vertex {S} (m : S ⊆ J) : J.piecewise (vertex S) (-1) = vertex S := by ext l; by_cases n : l ∈ J <;> simp [n, vertex]; grind

end Kernel

def Table.restrict (T : Table Λ) (J : Finset Λ) (u : Λ → ℝ) : Table Λ := T.subst (fun l => if l ∈ J then some l else none) (by grind) (J.piecewise 0 u)

@[simp] theorem Table.restrict_p (u x) : (T.restrict J u).p x = T.p (J.piecewise x u) := congrArg T.p (subst_piecewise ..)

@[simp] theorem Table.restrict_deg (u x) : (T.restrict J u).deg x = T.deg (J.piecewise x u) := congrArg T.deg (subst_piecewise ..)

include Ω in
theorem Weight.IsStable.exists_shift (h : w.IsStable) (f : Fits w J θ T.p) :
    ∃ m : ℤ, ∀ S ⊆ J, T.p (vertex S) ≠ 0 → T.deg (vertex S) = ⌊((w S).2 - θ) / π⌋ + #(J \ S) + 2 * m := by
  by_cases! z : ∀ S ⊆ J, T.p (vertex S) = 0
  · exact ⟨0, fun S m n => absurd (z S m) n⟩
  obtain ⟨O, o, z⟩ := z
  obtain ⟨v, r, c⟩ := approached h
  choose t n b using fun m : ℕ => ((eventually_all.2 fun S => eventually_sin_ne ((v m S).2 - θ)).and (Ioo_mem_nhdsGT (m.one_div_pos_of_nat (α := ℝ)))).exists
  replace b := squeeze_zero (b · |>.1.le) (b · |>.2.le) tendsto_one_div_add_atTop_nhds_zero_nat
  choose U F using fun m => show ∃ U : Table Λ, Fits (v m) J (θ - t m) U.p from
    let ⟨_, ⟨_, _, t⟩, f⟩ := natural_fits Ω (r m).1 J (θ - t m); ⟨t.table, f⟩
  have a {S} (n : (w S).1 ≠ 0) : Tendsto (fun m => (v m S).2 - (θ - t m)) atTop (𝓝 ((w S).2 - θ)) := by simpa using ((c S).2 n).sub (b.const_sub θ)
  have l : ∀ u, Tendsto (fun m => ((U m).restrict J (-1)).p u) atTop (𝓝 ((T.restrict J (-1)).p u)) := by
    refine box_induction (-1) 0 (fun S => ?_) fun u l a b => ?_
    · have : J.piecewise (S.piecewise 0 (-1)) (-1) = vertex (J ∩ S) := by ext; simp [Finset.piecewise, vertex, ite_and]
      simp only [Table.restrict_p, this, f _ inter_subset_left, F _ _ inter_subset_left]; refine .const_mul _ ?_
      by_cases e : (w (J ∩ S)).1 = 0
      · rw [e, zero_mul]; exact (e ▸ (c _).1).zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨1, fun _ => abs_sin_le_one _⟩)
      · exact (c _).1.mul ((continuous_sin.tendsto _).comp (a e))
    · simp only [fun T : Table Λ => T.affine.interpolate u l (a := -1) (b := 0) (by simp)]; exact a.add ((b.sub a).const_smul _)
  have k {S} (m : S ⊆ J) (n : T.p (vertex S) ≠ 0) : (w S).1 ≠ 0 ∧ sin ((w S).2 - θ) ≠ 0 := by simpa [f S m] using n
  obtain ⟨m, e | e⟩ := (T.deg (vertex O) - (⌊((w O).2 - θ) / π⌋ + #(J \ O))).even_or_odd'
  · refine ⟨m, fun S s y => ?_⟩
    obtain ⟨i, p, q, d⟩ := (((a (k o z).1).eventually (eventually_floor (k o z).2)).and (((a (k s y).1).eventually (eventually_floor (k s y).2)).and
      (Table.eventually_deg (u := vertex O) (u' := vertex S) l (by simpa [piecewise_vertex o]) (by simpa [piecewise_vertex s])))).exists
    have g := (r i).deg_eq (F i) fun S => by rw [← sub_add]; exact n i S
    simp only [Table.restrict_deg, piecewise_vertex o, piecewise_vertex s] at d
    have := g O o; have := g S s; omega
  · have s := T.sign (vertex O)
    rw [sub_eq_iff_eq_add.1 e, zpow_add₀ (by simp), (odd_two_mul_add_one m).neg_one_zpow, zpow_add₀ (by simp), f O o, ← zpow_natCast, mul_assoc, mul_assoc,
      Seq.sign_sign] at s
    linarith [mul_pos ((ge_of_tendsto' (c O).1 fun m => ((r m).pos O).le).lt_of_ne' (k o z).1)
      ((sin_sign _).lt_of_ne' (mul_ne_zero (zpow_ne_zero _ (by simp)) (k o z).2))]

end SteinbergForms.Descent
