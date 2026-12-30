import Gln.GaussianModel.SteinbergForms.Descent.Kernels.Rolle
import Gln.GaussianModel.SteinbergForms.Descent.Weights

noncomputable section
namespace SteinbergForms.Descent.Kernel.Seq
open GaussianFoundations Maass Filter Function Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {Λ Λ' : Type} [DecidableEq Λ] [DecidableEq Λ'] [Fintype Λ] [Fintype Λ']
  {p : (Λ → ℝ) → ℝ} {F G : ℝ → ℝ → ℝ → (Λ → ℝ) → ℝ} {P Q : (Λ → ℝ) → ℂ} {w w' : Weight Λ} {J : Finset Λ}

variable (Ω F) in
def Natural₃ : Prop := Natural Ω fun u : Fin 3 ⊕ Λ → ℝ => F (u (.inl 0)) (u (.inl 1)) (u (.inl 2)) fun l => u (.inr l)

theorem Natural₃.rolle (h : Natural₃ Ω F) (c : ℝ) :
    Natural₃ Ω fun x y z u => F 1 y z u - F 0 y z u + (F x 1 z u - F x 0 z u) + (F x y 1 u - F x y 0 u) - c * F x y z u :=
  (Natural.rolle h (a := Sum.elim 1 0) (by simp [Pi.le_def]) c).congr fun u => by simp [Fin.sum_univ_three, -sum_sub_distrib]

theorem Natural.mobius (h : Natural Ω p) (k : Λ) {a b c d : ℝ} (e : b * c ≤ a * d) :
    Natural Ω fun u => (a + c * u k) * p (update u k 0) + (b + d * u k) * (p (update u k 1) - p (update u k 0)) := by
  wlog o : b * c < a * d ∧ c ≠ 0 generalizing a b c d
  · obtain ⟨s, n, z⟩ : ∃ s ≠ 0, 0 ≤ s * (a + d + b - c) := (le_total 0 (a + d + b - c)).elim (fun _ => ⟨1, by grind⟩) fun _ => ⟨-1, by grind⟩
    obtain ⟨t, l, m⟩ := exists_seq_forall_of_frequently (l := 𝓝[>] (0 : ℝ)) (Eventually.frequently (.and self_mem_nhdsWithin
      (nhdsGT_le_nhdsNE _ (nhdsNE_le_cofinite _ (eventually_cofinite_ne (c / s))))))
    replace l := (l.mono_right nhdsWithin_le_nhds).mul_const s
    refine .limit (fun i => @this (a + t i * s) (b + t i * s) (c - t i * s) (d + t i * s) (le_of_lt ?x) ⟨?x, fun e => (m i).2 (by field_simp; linarith)⟩) fun u => ?_
    case x => have : 0 < t i := (m i).1; linarith [mul_nonneg this.le z, show 0 < (t i * s) ^ 2 by positivity]
    simpa using (((l.const_add a).add ((l.const_sub c).mul_const _)).mul_const _).add (((l.const_add b).add ((l.const_add d).mul_const _)).mul_const _)
  have H : Natural₃ Ω fun x _ z u => p (update u k x) * z :=
    ((h.mul natural_line).subst (Sum.elim (fun l => some (if l = k then .inl 0 else .inr l)) fun _ => some (.inl 2)) 0
      (by rintro (_ | _) (_ | _) <;> grind)).congr fun u => by simp; left; congr 1; ext; grind
  obtain ⟨r, m⟩ : ∃ r : ℝ, r ^ 2 = 2 / (a * d - b * c) := ⟨_, Real.sq_sqrt (div_nonneg two_pos.le (sub_nonneg.2 e))⟩
  refine ((Natural.subst ((H.rolle (r * c)).rolle (-r * c)) (Sum.elim ![none, none, some k] fun l => if l = k then none else some l)
    (Sum.elim ![d / c, 0, a / c] 0) (by simp [Fin.forall_fin_succ]; grind)).smul (-(a * d - b * c) / (2 * c))).congr fun u => ?_
  have e (x) : update (fun l => (if l = k then none else some l).elim 0 u) k x = update u k x := by ext; grind
  obtain ⟨_, _, f⟩ := line h.affine u k
  simp [e, f]; grind

variable (Ω P) in
def Pencil : Prop := Natural Ω fun u : Option Λ → ℝ => (P fun l => u l).re + u none * (P fun l => u l).im

namespace Pencil

theorem congr (h : Pencil Ω P) (e : ∀ u, P u = Q u) : Pencil Ω Q := funext e ▸ h

theorem subst (h : Pencil Ω P) (f : Λ → Option Λ') (c : Λ → ℝ) (i : ∀ a b c, f a = some c → f b = some c → a = b) :
    Pencil Ω fun u => P fun l => c l + (f l).elim 0 u :=
  (Natural.subst h (·.elim (some none) fun l => (f l).map some) (·.elim 0 c) (by simp [Option.forall]; grind)).congr fun u => by simp [comp_def]

theorem update_some (u : Option Λ → ℝ) (k : Λ) (x) : (fun l : Λ => update u (some k) x l) = update (fun l : Λ => u l) k x := by ext; grind

theorem affine (h : Pencil Ω P) : MultiAffine P := fun u l s => by
  have a := Natural.affine h (·.elim 0 u) l s
  have b := Natural.affine h (·.elim 1 u) l s
  simp [update_some, Complex.ext_iff] at a b ⊢; grind

theorem mul {Q : (Λ' → ℝ) → ℂ} (h : Pencil Ω P) (k : Pencil Ω Q) : Pencil Ω fun u : Λ ⊕ Λ' → ℝ => P (fun l => u (.inl l)) * Q fun l => u (.inr l) := by
  have H : Natural₃ Ω fun x y z (u : Λ ⊕ Λ' → ℝ) =>
      ((P fun l => u (.inl l)).re + x * (P fun l => u (.inl l)).im) * ((Q fun l => u (.inr l)).re + y * (Q fun l => u (.inr l)).im) * z :=
    (((Natural.mul h k).mul natural_line).subst (some ∘ Sum.elim (Sum.elim (·.elim (.inl 0) (.inr ∘ .inl)) (·.elim (.inl 1) (.inr ∘ .inr))) fun _ => .inl 2) 0
      (by simp [Option.forall])).congr (by simp)
  exact ((Natural.subst (((H.rolle 0).rolle √6).rolle (-√6)) (Sum.elim ![none, none, some none] (some ∘ some)) 0
    (by simp +contextual [Fin.forall_fin_succ])).smul (-1 / 6)).congr fun u => by simp; grind

theorem stretch (h : Pencil Ω P) {a b : ℂ} (e : b.re * a.im ≤ a.re * b.im) : Pencil Ω fun u => a * (P u).re + b * (P u).im :=
  (Natural.mobius h none e).congr fun u => by simp; ring

theorem smul (h : Pencil Ω P) (c : ℂ) : Pencil Ω fun u => c * P u :=
  (h.stretch (a := c) (b := c * .I) (by simp; nlinarith)).congr fun u => by linear_combination c * (P u).re_add_im

theorem rolle (h : Pencil Ω P) {a : Λ → ℝ} (z : 0 ≤ a) : Pencil Ω fun u => ∑ l, a l * (P (update u l 1) - P (update u l 0)) :=
  (Natural.rolle h (a := (·.elim 0 a)) (by rintro (_ | l); exacts [le_rfl, z l]) 0).congr fun u => by
    simp [update_some, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

theorem linear {τ : ℂ} (z : 0 ≤ τ.im) : Pencil Ω fun u : Unit → ℝ => τ + u () :=
  (((natural_line.mul natural_line).rolle (a := Sum.elim (fun _ => τ.im) 1) (by simpa [Pi.le_def]) 0).subst
    (Sum.elim (some ∘ some) fun _ => some none) (Sum.elim (fun _ => τ.re) 0) (by simp)).congr fun u => by simp; ring

theorem prod {τ : Λ → ℂ} (z : ∀ k ∈ J, 0 ≤ (τ k).im) : Pencil Ω fun u : Λ → ℝ => ∏ k ∈ J, (τ k + u k) := by
  induction J using Finset.induction with
  | empty => exact (natural_const 1).congr (by simp)
  | insert k J m H =>
    refine (((linear (z k (by simp))).mul (H (by grind))).subst (Sum.elim (fun _ => some k) fun l => if l ∈ J then some l else none) 0
      (by rintro (_ | _) (_ | _) <;> grind)).congr fun u => ?_
    simp +contextual [m]

theorem heavy (h : Pencil Ω P) {ζ : ℂ} (i : 0 ≤ ζ.im) {a : Λ → ℝ} (z : ∀ l ∈ J, 0 ≤ a l) :
    Pencil Ω fun u => P u + ζ * ∑ l ∈ J, a l * (P (update u l 1) - P (update u l 0)) :=
  ((((linear i).mul h).rolle (a := Sum.elim 1 fun l => if l ∈ J then a l else 0) (by rintro (_ | _) <;> simp; grind)).subst
    (Sum.elim (fun _ => none) some) 0 (by simp +contextual)).congr fun u => by
      simp [apply_ite, ← mul_sub, mul_sum, mul_left_comm, comp_def, add_mul]

end Pencil

theorem tendsto_of_vertex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ → (Λ → ℝ) → E} (h : ∀ m, MultiAffine (q m))
    (t : ∀ S, ∃ x, Tendsto (q · (vertex S)) atTop (𝓝 x)) : ∀ u, ∃ x, Tendsto (q · u) atTop (𝓝 x) :=
  box_induction (-1) 0 t fun u l ⟨_, a⟩ ⟨_, b⟩ => ⟨_, (a.add ((b.sub a).const_smul _)).congr fun m => ((h m).interpolate u l (by simp)).symm⟩

variable (Ω w J) in
def Values : Prop := ∃ P, Pencil Ω P ∧ ∀ S ⊆ J, P (vertex S) = (-1) ^ #S * w.val S

theorem val_mul (S) : (w.mul w' J).val S = w.val (S ∩ J) * w'.val (S \ J) := by simp [Weight.val, Weight.mul, add_mul, Complex.exp_add]; ring

theorem Values.mul : Values Ω w J → Values Ω w' univ → Values Ω (w.mul w' J) univ := by
  rintro ⟨P, h, a⟩ ⟨Q, k, b⟩
  refine ⟨_, (h.mul k).subst (Sum.elim (fun l => if l ∈ J then some l else none) fun l => if l ∈ J then none else some l) (Sum.elim (vertex J) (vertex Jᶜ))
    (by rintro (_ | _) (_ | _) <;> grind), fun S _ => ?_⟩
  rw [val_mul, ← card_inter_add_card_sdiff S J, pow_add, mul_mul_mul_comm, ← a _ inter_subset_right, ← b _ (subset_univ _)]
  congr 2 <;> ext l <;> by_cases m : l ∈ J <;> simp [vertex, m]

theorem values_single (T : Finset Λ) : Values Ω (.single T) univ := by
  refine ⟨_, (Pencil.prod (J := univ) (τ := fun k => vertex T k + 1) (by simp)).smul ((-1) ^ #T / ∏ k, (vertex T k + 1 + vertex T k : ℂ)), fun S _ => ?_⟩
  obtain rfl | n := eq_or_ne S T
  · rw [div_mul_cancel₀ _ (prod_ne_zero_iff.2 fun k _ => by unfold vertex; split <;> simp)]; simp [Weight.val, Weight.single]
  · obtain ⟨k, m⟩ := not_forall.1 (mt Finset.ext n)
    rw [mul_eq_zero_of_right _ (prod_eq_zero (mem_univ k) (by unfold vertex; split <;> split <;> simp_all))]; simp [Weight.val, Weight.single, n]

variable (Ω) in
theorem values (h : w.IsStable) : Values Ω w univ := by
  induction h with
  | single => exact values_single _
  | mul J _ _ a b => exact .mul (a.imp fun _ h => ⟨h.1, fun S _ => h.2 S S.subset_univ⟩) b
  | @turn w r ψ _ _ h =>
    obtain ⟨P, h, e⟩ := h
    exact ⟨_, h.smul (r * .exp (ψ * .I)), fun S m => by simp [e S m, Weight.val, Weight.turn, add_mul, Complex.exp_add]; ring⟩
  | @stretch w ν _ z h =>
    obtain ⟨P, h, e⟩ := h
    refine ⟨_, h.stretch (a := 1) (b := ν) (by simpa using z.le), fun S m => ?_⟩
    simp only [e S m, Weight.val, Weight.stretch, Complex.ofReal_mul, Complex.ofReal_add, add_mul (_ : ℂ) _ .I, Complex.exp_add]
    rw [mul_mul_mul_comm, Complex.norm_mul_exp_arg_mul_I, show (-1 : ℂ) ^ #S = ((-1) ^ #S : ℝ) by simp]
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, neg_mul, Complex.exp_neg]
    push_cast; field
  | @scale w k r _ z h =>
    obtain ⟨P, h, e⟩ := h
    refine ⟨fun u => r true * (1 + u k) * P (update u k 0) - r false * u k * P (update u k (-1)),
      (Natural.mobius h k (a := r true) (b := 0) (c := r true - r false) (d := r false) (by simpa using mul_nonneg (z _) (z _))).congr fun u => ?_, fun S m => ?_⟩
    · simp [Pencil.update_some, h.affine _ k (-1)]; ring
    · have := e S m
      rw [← update_eq_self k (vertex S)] at this
      by_cases m : k ∈ S <;> simp only [vertex, m, ite_true, ite_false] at this <;> simp [this, vertex, m, Weight.val] <;> ring
  | @block J τ ζ a z i =>
    have : Values Ω (.block J τ ζ a) J := by
      refine ⟨_, ((Pencil.prod fun k m => (z k m).1).heavy i.le fun k m => (z k m).2.2.2).smul ((-1) ^ #J), fun S m => ?_⟩
      have e (k) : (if k ∈ S then τ k else τ k - 1) = τ k + vertex S k := by unfold vertex; split <;> simp [sub_eq_add_neg]
      have s : (-1) ^ #S * Complex.exp (-(∑ k ∈ J, if k ∈ S then 0 else Real.pi : ℝ) * .I) = (-1) ^ #J := by
        simp [sum_ite, ← sdiff_eq_filter, ← card_sdiff_add_card_eq_card m, pow_add, mul_assoc, Complex.exp_neg, Complex.exp_nat_mul, ← inv_pow, mul_comm ((-1 : ℂ) ^ #S)]
      have d : ∑ l ∈ J, a l * (∏ k ∈ J, (τ k + update (vertex S) l 1 k) - ∏ k ∈ J, (τ k + update (vertex S) l 0 k)) =
          (∑ l ∈ J, a l / (τ l + vertex S l)) * ∏ k ∈ J, (τ k + vertex S k) := by
        rw [sum_mul]; refine sum_congr rfl fun l m => ?_
        have n : τ l + vertex S l ≠ 0 := by rw [← e]; split <;> simp [sub_eq_zero, z l m]
        have c (x) : ∏ k ∈ J.erase l, (τ k + update (vertex S) l x k) = ∏ k ∈ J.erase l, (τ k + vertex S k) := prod_congr rfl (by simp +contextual)
        simp only [← mul_prod_erase _ _ m, c, update_self]; push_cast; field
      simp only [d, Weight.val, Weight.block, m, ite_true, e, ← s, sum_sub_distrib]
      rw [← mul_assoc ζ, ← one_add_mul]
      generalize 1 + ζ * _ = y
      generalize (∑ k ∈ J, if k ∈ S then 0 else Real.pi) = x
      conv_lhs => rw [← y.norm_mul_exp_arg_mul_I, ← prod_congr rfl fun k _ => Complex.norm_mul_exp_arg_mul_I (τ k + vertex S k)]
      rw [prod_mul_distrib, ← Complex.exp_sum, ← sum_mul]
      push_cast; simp only [sub_eq_add_neg, add_mul, Complex.exp_add]; ring
    obtain ⟨P, h, e⟩ := this.mul (values_single ∅)
    refine ⟨P, h, fun S m => ?_⟩
    rw [e S m, val_mul]
    by_cases m : S ⊆ J
    · simp [inter_eq_left.2 m, Weight.val, Weight.single, m]
    · simp [Weight.val, Weight.single, Weight.block, m]
  | @limit w v _ t h =>
    choose P h e using h
    have l (S) : Tendsto (P · (vertex S)) atTop (𝓝 ((-1) ^ #S * w.val S)) := by
      simp only [e _ S S.subset_univ]; refine .const_mul _ ?_
      by_cases z : (w S).1 = 0
      · rw [tendsto_iff_norm_sub_tendsto_zero]; simpa [Weight.val, z] using (t S).1.abs
      · exact (t S).1.ofReal.mul (((t S).2 z).ofReal.mul_const _).cexp
    choose Q t using tendsto_of_vertex (h · |>.affine) fun S => ⟨_, l S⟩
    exact ⟨Q, Natural.limit h fun u => (Continuous.tendsto (f := fun z : ℂ => z.re + u none * z.im) (by fun_prop) _).comp (t _),
      fun S _ => tendsto_nhds_unique (t _) (l S)⟩

end SteinbergForms.Descent.Kernel.Seq
