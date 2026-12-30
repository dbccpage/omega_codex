import Gln.GaussianModel.TensorProducts.FibreProductData
import Gln.GaussianModel.AllRanks.Limit.DivisorSizes

noncomputable section
namespace GaussianTensorProducts.Pos
open Grand.Limit Finset

variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {Q : (P → ℝ) → Prop} {x y : Cls P} {u v D H : P → ℝ} {a b M K ε : ℝ}

inductive Nef (Q : (P → ℝ) → Prop) : Cls P → Prop
  | one : Nef Q 1
  | cons {H : P → ℝ} {x : Cls P} : IsConvex H → Q H → Nef Q x → Nef Q (cl H * x)

namespace Nef

theorem prod {k : ℕ} {H : Fin k → P → ℝ} (c : ∀ a, IsConvex (H a)) (q : ∀ a, Q (H a)) : Nef Q (∏ a, cl (H a)) := by
  induction k with
  | zero => simpa using one
  | succ k ih => rw [Fin.prod_univ_succ]; exact cons (c 0) (q 0) (ih (fun _ => c _) fun _ => q _)

theorem out (h : Nef Q x) : ∃ (k : ℕ) (H : Fin k → P → ℝ), (∀ a, IsConvex (H a)) ∧ (∀ a, Q (H a)) ∧ ∏ a, cl (H a) = x := by
  induction h with
  | one => exact ⟨0, 0, by simp⟩
  | @cons K _ c q _ ih => obtain ⟨k, H, c', q', rfl⟩ := ih; exact ⟨k + 1, Fin.cons K H, Fin.cases c c', Fin.cases q q', by simp [Fin.prod_univ_succ]⟩

theorem any (h : Nef Q x) : Nef (fun _ => True) x := let ⟨_, _, c, _, e⟩ := h.out; e ▸ prod c fun _ => trivial
theorem star_eq (h : Nef Q x) : star x = x := by induction h <;> simp_all
theorem nonneg (h : Nef Q x) : 0 ≤ (deg x).re := let ⟨_, _, c, _, e⟩ := h.out; e ▸ Setting.nonneg_convex c

theorem mono (h : Nef Q x) (a : IsDivisor u) (b : IsDivisor v) (l : ∀ p, u p ≤ v p) : (deg (cl u * x)).re ≤ (deg (cl v * x)).re := by
  obtain ⟨_, _, c, _, rfl⟩ := h.out
  simpa [cl_sub, sub_mul] using Setting.nonneg (b.sub a) (fun p => sub_nonneg.2 (l p)) c

theorem pos (h : Nef Q x) (a : IsDivisor u) (l : ∀ p, 0 ≤ u p) : 0 ≤ (deg (cl u * x)).re := by simpa using h.mono .zero a l

theorem norm_eq (h : Nef Q x) (u : P → ℝ) : ‖deg (cl u * x)‖ = |(deg (cl u * x)).re| :=
  (Complex.abs_re_eq_norm.2 (Complex.conj_eq_iff_im.1 ((deg_star _).symm.trans (by simp [h.star_eq])))).symm

theorem norm_le (h : Nef Q x) (a : IsDivisor u) (b : IsDivisor v) (l : ∀ p, |u p| ≤ v p) : ‖deg (cl u * x)‖ ≤ (deg (cl v * x)).re :=
  (h.norm_eq u).trans_le (abs_le.2 ⟨by simpa [cl_neg] using h.mono b.neg a fun p => (abs_le.1 (l p)).1, h.mono a b fun p => (abs_le.1 (l p)).2⟩)

theorem le_pow (h : Nef (SizeLE · 1) x) (k : Nef (fun _ => True) y) : ∃ j, (deg (x * y)).re ≤ (deg (cl majorant ^ j * y)).re := by
  induction h generalizing y with
  | one => exact ⟨0, by simp⟩
  | @cons H x c s h ih =>
    obtain ⟨j, l⟩ := ih (k.cons isConvex_majorant trivial)
    have m : Nef (fun _ => True) (x * y) := by
      clear ih l; induction h with
      | one => simpa
      | cons c _ _ ih => rw [mul_assoc]; exact ih.cons c trivial
    refine ⟨j + 1, ?_⟩
    rw [pow_succ, mul_assoc, mul_assoc]
    exact (m.mono c.isDivisor .majorant fun p => by simpa using s.le p).trans (by rwa [mul_left_comm])

end Nef

variable (P) in
theorem exists_volume : ∃ C ≥ (0 : ℝ), ∀ x : Cls P, Nef (SizeLE · 1) x → (deg x).re ≤ C := by
  refine ⟨‖deg (cl (majorant : P → ℝ) ^ (2 * half n))‖, norm_nonneg _, fun x h => ?_⟩
  obtain ⟨j, l⟩ := h.le_pow .one
  rw [mul_one, mul_one] at l
  obtain rfl | ne := eq_or_ne j (2 * half n)
  · exact l.trans (Complex.re_le_norm _)
  rw [Setting.graded (x := _ ^ j) (by simpa using prod_mem_grade (s := range j) (u := fun _ => (majorant : P → ℝ)) fun _ _ => .majorant) ne] at l
  exact l.trans (norm_nonneg _)

variable (P) in
def top : ℝ := (exists_volume P).choose

variable (P) in
theorem top_nonneg : 0 ≤ top P := (exists_volume P).choose_spec.1

def ConvexProductsLe (y : Cls P) (b : ℝ) : Prop := ∀ x, Nef (SizeLE · 1) x → ‖deg (y * x)‖ ≤ b

theorem le_cl (d : IsDivisor D) (s : SizeLE D ε) : ConvexProductsLe (cl D) (top P * ε) := fun x h => (h.norm_le d (.const_mul .majorant ε) s).trans <| by
  rw [cl_mul]
  simpa [top, mul_comm ε] using mul_le_mul_of_nonneg_right ((exists_volume P).choose_spec.2 _ (h.cons isConvex_majorant sizeLE_majorant)) s.nonneg

theorem le_one : ConvexProductsLe (1 : Cls P) (top P) := fun x h => by
  rw [one_mul, ← Complex.abs_re_eq_norm.2 (Complex.conj_eq_iff_im.1 ((deg_star x).symm.trans (by rw [h.star_eq]))), abs_of_nonneg h.nonneg]
  exact (exists_volume P).choose_spec.2 x h

namespace ConvexProductsLe

protected theorem deg (h : ConvexProductsLe y b) : ‖deg y‖ ≤ b := by simpa using h 1 .one
theorem nonneg (h : ConvexProductsLe y b) : 0 ≤ b := (norm_nonneg _).trans h.deg
theorem mono (h : ConvexProductsLe y a) (l : a ≤ b) : ConvexProductsLe y b := fun x m => (h x m).trans l
theorem cast (h : ConvexProductsLe x a) (e : x = y) (l : a ≤ b) : ConvexProductsLe y b := e ▸ h.mono l
protected theorem zero : ConvexProductsLe (0 : Cls P) 0 := by simp [ConvexProductsLe]
protected theorem add (h : ConvexProductsLe x a) (k : ConvexProductsLe y b) : ConvexProductsLe (x + y) (a + b) := fun w m => by rw [add_mul, map_add]; exact norm_add_le_of_le (h w m) (k w m)
protected theorem sub (h : ConvexProductsLe x a) (k : ConvexProductsLe y b) : ConvexProductsLe (x - y) (a + b) := fun w m => by rw [sub_mul, map_sub]; exact norm_sub_le_of_le (h w m) (k w m)
protected theorem smul (h : ConvexProductsLe x a) (c : ℂ) : ConvexProductsLe (c • x) (‖c‖ * a) := fun w m => by simpa using mul_le_mul_of_nonneg_left (h w m) (norm_nonneg c)

protected theorem sum {A : Type*} {s : Finset A} {y : A → Cls P} (h : ∀ a ∈ s, ConvexProductsLe (y a) b) : ConvexProductsLe (∑ a ∈ s, y a) (#s * b) := fun w m => by
  simpa [sum_mul] using norm_sum_le_of_le s fun a k => h a k w m

theorem convex (h : ConvexProductsLe y b) (c : IsConvex H) (s : SizeLE H M) : ConvexProductsLe (y * cl H) (b * M) := by
  obtain rfl | z := s.nonneg.eq_or_lt
  · simpa [cl_congr (v := fun _ => 0) fun p => by simpa using s p] using ConvexProductsLe.zero
  refine (ConvexProductsLe.smul (x := y * cl fun p => M⁻¹ * H p) (a := b) (fun x m => ?_) M).cast (by simp [cl_mul, z.ne', -Complex.coe_smul]) (by simp [abs_of_pos z, mul_comm])
  rw [mul_assoc]
  exact h _ (m.cons (c.const_mul (by positivity)) ((s.const_mul (by positivity)).mono (inv_mul_cancel₀ z.ne').le))

theorem dom (h : ConvexProductsLe y b) : DominatedSizeLE u M → ConvexProductsLe (y * cl u) (b * (3 * M))
  | ⟨s, _, t, d⟩ => ((h.convex d.convex_add (t.add s)).sub (h.convex d.convex t)).cast (by rw [cl_add]; ring) (by linarith)

theorem prod {A : Type*} (h : ConvexProductsLe y b) (s : Finset A) {u : A → P → ℝ} {M : A → ℝ} (d : ∀ a, DominatedSizeLE (u a) (M a)) :
    ConvexProductsLe (y * ∏ a ∈ s, cl (u a)) (b * ∏ a ∈ s, 3 * M a) := by
  induction s using cons_induction with
  | empty => simpa
  | cons a s _ ih => exact (ih.dom (d a)).cast (by rw [prod_cons]; ring) (by rw [prod_cons]; linarith)

theorem grade (h : ConvexProductsLe y 0) {k} (m : x ∈ grade P k) : ConvexProductsLe (y * x) 0 := by
  refine Submodule.pow_induction_on_right _ (C := fun x => ConvexProductsLe (y * x) 0) (fun c => (h.smul c).cast (by rw [Algebra.smul_def, mul_comm]) (by simp))
    (fun _ _ a b => (a.add b).cast (by ring) (by simp)) (fun x h w m => ?_) m
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨u, ⟨H, d⟩, rfl⟩ := m
    obtain ⟨_, s⟩ := d.exists_size; obtain ⟨_, t⟩ := d.convex.exists_size
    exact (h.dom ⟨s.mono le_sup_left, H, t.mono le_sup_right, d⟩).cast (mul_assoc ..) (by simp)
  | zero => simpa using ConvexProductsLe.zero
  | add _ _ _ _ a b => exact (a.add b).cast (by ring) (by simp)
  | smul c _ _ a => exact (a.smul c).cast (by simp) (by simp)

end ConvexProductsLe

theorem le_iff (d : IsDivisor D) (z : ∀ p, 0 ≤ D p) (c : IsConvex u) : ConvexProductsLe (cl D * cl u) b ↔
    ∀ k (H : Fin k → P → ℝ), (∀ a, IsConvex (H a)) → (∀ a, SizeLE (H a) 1) → (deg (cl D * cl u * ∏ a, cl (H a))).re ≤ b := by
  refine ⟨fun h k H c s => (Complex.re_le_norm _).trans (h _ (.prod c s)), fun h x m => ?_⟩
  have k := m.any.cons c trivial
  rw [mul_assoc, k.norm_eq, abs_of_nonneg (k.pos d z), ← mul_assoc]
  obtain ⟨_, _, c, s, rfl⟩ := m.out
  exact h _ _ c s

theorem ConvexProductsLe.summand (d : IsDivisor D) (z : ∀ p, 0 ≤ D p) (c : IsConvex u) (c' : IsConvex v) (h : ConvexProductsLe (cl D * cl fun p => u p + v p) b) : ConvexProductsLe (cl D * cl u) b :=
  (le_iff d z c).2 fun k H e s => le_trans (by
    simpa [cl_add, mul_add, add_mul, mul_assoc] using ((Nef.prod (Q := (SizeLE · 1)) e s).any.cons c' trivial).pos d z) ((le_iff d z (c.add c')).1 h k H e s)

theorem divisor : DominatedSizeLE u M → IsDivisor u | ⟨_, H, _, d⟩ => ⟨H, d⟩

theorem dom_mono (l : M ≤ K) : DominatedSizeLE u M → DominatedSizeLE u K | ⟨s, H, t, d⟩ => ⟨s.mono l, H, t.mono l, d⟩

theorem dom_mul (z : 0 ≤ a) : DominatedSizeLE u M → DominatedSizeLE (fun p => a * u p) (a * M) | ⟨s, _, t, d⟩ => ⟨s.const_mul z, _, t.const_mul z, d.const_mul z⟩

theorem dom_neg : DominatedSizeLE u M → DominatedSizeLE (fun p => -u p) M | ⟨s, H, t, d⟩ => ⟨s.neg, H, t, d.neg⟩

theorem domLE_max_sub_mul_majorant (z : 0 ≤ ε) : DominatedSizeLE u M → DominatedSizeLE (fun p => max (u p - ε * majorant p) 0) (3 * (M + ε))
  | ⟨s, _, t, d⟩ =>
    have m := (sizeLE_majorant (P := P)).const_mul z
    have d := d.sub (isConvex_majorant.const_mul z).dominates
    have s' := (s.sub m).max (.zero (s.sub m).nonneg)
    ⟨s'.mono (by linarith [s.nonneg]), _, (s'.add ((t.add m).const_mul two_pos.le)).mono (by linarith), d.max d.convex.dominates_zero⟩

theorem ConvexProductsLe.le_of_truncate_le (d : IsDivisor D) (z : ∀ p, 0 ≤ D p) (e : 0 ≤ ε) (k : DominatedSizeLE u M) (h : ConvexProductsLe (cl (fun p => max (D p - ε * majorant p) 0) * cl u) b) :
    ConvexProductsLe (cl D * cl u) (b + top P * ε * (3 * M)) :=
  (h.add ((le_cl (D := fun p => D p - max (D p - ε * majorant p) 0) (ε := ε) (by fun_prop) fun p => by
    have := z p; have := mul_nonneg e (majorant_pos p).le; simp only [Real.norm_eq_abs]; grind).dom k)).cast (by rw [cl_sub]; ring) le_rfl

theorem le_of_apart (d : DominatedSizeLE D K) (z : ∀ p, 0 ≤ D p) (e : 0 ≤ ε) (k : DominatedSizeLE u M) (l : ∀ p, ε * majorant p < D p → |u p| ≤ ε * majorant p) :
    ConvexProductsLe (cl D * cl u) (top P * ε * (3 * (3 * (K + ε))) + top P * ε * (3 * M)) := by
  have x := divisor k
  have c : IsDivisor fun p => clip (ε * majorant p) (u p) := by fun_prop
  refine .le_of_truncate_le (divisor d) z e k (((le_cl c fun p => abs_clip_le (mul_nonneg e (majorant_pos p).le)).dom (domLE_max_sub_mul_majorant e d)).cast ?_ le_rfl)
  exact (mul_comm ..).trans (cl_mul_congr (divisor (domLE_max_sub_mul_majorant e d)) c x fun p m => clamp_eq_self_of_abs_le (l p (by simpa using m)))

variable {ι : Type} {R t : ι → ℝ} (h : Bounded R fun i => Real.exp |t i|)
include h

variable (P) in
theorem exists_flow : ∃ Q : ι → ℝ, Bounded R Q ∧ (∀ i, 1 ≤ Q i) ∧ ∀ i (p : P), majorant (flow (t i) p) ≤ Q i * majorant p := by
  obtain ⟨C, l⟩ := majorant_flow P
  refine ⟨fun i => max 1 (|C| * Real.exp |t i| ^ ⌈C⌉₊), by bounded, fun _ => le_sup_left, fun i p => (l ..).trans ?_⟩
  have := majorant_pos p
  beta_reduce; grw [← le_max_right, ← Real.exp_nat_mul]
  gcongr; exacts [le_abs_self C, Nat.le_ceil C]

omit h in
theorem size_comp {f : P → P} (l : ∀ p, majorant (f p) ≤ K * majorant p) (s : SizeLE u M) : SizeLE (fun p => u (f p)) (M * K) := fun p =>
  (s _).trans (mul_assoc M .. ▸ mul_le_mul_of_nonneg_left (l p) s.nonneg)

omit h in
theorem dom_comp {f : P → P} (m : IsMap f) (l : ∀ p, majorant (f p) ≤ K * majorant p) : DominatedSizeLE u M → DominatedSizeLE (fun p => u (f p)) (M * K)
  | ⟨s, _, t, d⟩ => ⟨size_comp l s, _, size_comp l t, m.dominates d⟩

theorem size_flow {u : ι → P → ℝ} : BoundedSize R u → BoundedSize R fun i p => u i (flow (t i) p)
  | ⟨_, b, s⟩ => let ⟨_, q, _, l⟩ := exists_flow P h; ⟨_, b.mul q, fun i => size_comp (l i) (s i)⟩

theorem negligible_flow {u : ι → P → ℝ} {G : ι → Set P} (k : NegligibleOn R G u) : NegligibleOn R (fun i => flow (t i) ⁻¹' G i) fun i p => u i (flow (t i) p) :=
  let ⟨δ, b, z, s⟩ := k.exists_pos; let ⟨_, q, _, l⟩ := exists_flow P h
  ⟨_, b.mul_bounded q, fun i p m => (s i _ m).trans (mul_assoc (δ i) .. ▸ mul_le_mul_of_nonneg_left (l i p) (z i).le)⟩

variable (P) in
theorem exists_le_flow : ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ i {u v : P → ℝ} {b}, IsDivisor u → IsDivisor v → ConvexProductsLe (cl u * cl v) b →
    ConvexProductsLe (cl (fun p => u (flow (t i) p)) * cl fun p => v (flow (t i) p)) (Q i * b) := by
  obtain ⟨Q, q, one, l⟩ := exists_flow P (R := R) (t := (-t ·)) (by simpa)
  refine ⟨fun i => Real.exp |t i| ^ half n * (3 * Q i) ^ (2 * half n), by bounded, fun i u v b x y le _ m => ?_⟩
  obtain ⟨k, H, c, s, rfl⟩ := m.out
  have d (a) := dom_comp (isMap_flow P _) (l i) ⟨s a, _, s a, (c a).dominates⟩
  have g := mul_mem_grade (mul_mem_grade (cl_mem_grade x) (cl_mem_grade y)) (prod_mem_grade (s := univ) fun a _ => divisor (d a))
  have e := deg_flow (t i) g
  have := le.nonneg; have := one i
  simp only [map_mul, map_prod, IsMap.pull_cl, flow_flow, neg_add_cancel, flow_zero] at e
  rw [e]
  by_cases ne : 1 + 1 + #(univ : Finset (Fin k)) = 2 * half n; swap
  · rw [Setting.graded g ne, mul_zero, norm_zero]; positivity
  grw [norm_mul, (le.prod univ d).deg, Complex.norm_of_nonneg (Real.exp_nonneg _), prod_const, one_mul, mul_comm b, ← mul_assoc]
  beta_reduce; rw [← Real.exp_nat_mul, ← mul_neg]
  gcongr; exacts [neg_le_abs _, by linarith, by omega]

end GaussianTensorProducts.Pos
