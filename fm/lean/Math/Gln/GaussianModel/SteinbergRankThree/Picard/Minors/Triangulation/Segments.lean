import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Triangulation.PiecewiseLinear

noncomputable section

namespace SteinbergRankThree.Picard.Minors.Mesh

open Half Vertex Function Set

def Broken (p : ℝ → ℝ) : Prop := Continuous p ∧ ∃ S : Set (ℝ × ℝ), S.Finite ∧ ∀ t, ∃ s ∈ S, p t = s.1 + s.2 * t

namespace Broken

variable {p q : ℝ → ℝ}

theorem line (a b : ℝ) : Broken fun t => a + b * t := ⟨by fun_prop, {(a, b)}, by simp⟩

protected theorem mul (c) : Broken p → Broken fun t => c * p t
  | ⟨a, _, b, e⟩ => ⟨by fun_prop, _, b.image (c • ·), fun t => let ⟨_, m, e⟩ := e t; ⟨_, mem_image_of_mem _ m, by simp [e]; ring⟩⟩

protected theorem add : Broken p → Broken q → Broken fun t => p t + q t
  | ⟨a, _, b, e⟩, ⟨c, _, d, f⟩ => ⟨a.add c, _, b.image2 (· + ·) d, fun t =>
    let ⟨_, m, e⟩ := e t; let ⟨_, n, f⟩ := f t; ⟨_, mem_image2_of_mem m n, by simp [e, f]; ring⟩⟩

protected theorem sup : Broken p → Broken q → Broken fun t => p t ⊔ q t
  | ⟨a, _, b, e⟩, ⟨c, _, d, f⟩ => ⟨a.max c, _, b.union d, fun t =>
    max_rec' (fun r => ∃ s ∈ _, r = Prod.fst s + s.2 * t) ((e t).imp fun _ => .imp_left .inl) ((f t).imp fun _ => .imp_left .inr)⟩

theorem ends (h : Broken p) (k : Broken q) (e : ∀ t : ℚ, (t : ℝ) ∈ Ioo 0 1 → (1 - t) * p t + t * q t = 0) : p 0 = 0 ∧ p 1 + q 0 = 0 := by
  have e : Icc 0 1 ⊆ {t | (1 - t) * p t + t * q t = 0} := by
    have c : IsClosed {t | (1 - t) * p t + t * q t = 0} := isClosed_eq (by have := h.1; have := k.1; fun_prop) continuous_const
    rw [← closure_Ioo zero_ne_one]
    exact closure_minimal ((Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo).trans (closure_minimal (by rintro _ ⟨m, t, rfl⟩; exact e t m) c)) c
  obtain ⟨c, S, s, a⟩ := h.add (k.mul (-1))
  obtain ⟨-, R, r, b⟩ := h
  have n (a b d : ℝ) : {c | (c - a) * (c - b) = d}.Finite := by
    by_contra n
    obtain ⟨c, m⟩ := Set.Infinite.nonempty n
    exact n ((toFinite {c, a + b - c}).subset fun x (l : _ = d) => by
      simpa [sub_eq_zero] using (by linear_combination l - m.out : (x - c) * (x - (a + b - c)) = 0))
  have n := (s.biUnion fun s _ => r.biUnion fun r _ => n s.1 r.2 (s.2 * r.1)).countable.isTotallyDisconnected _ (image_subset_iff.2 fun t m => by
    obtain ⟨s, i, a⟩ := a t
    obtain ⟨r, j, b⟩ := b t
    refine mem_biUnion i (mem_biUnion j (?_ : _ = _))
    linear_combination (p t - q t - r.2) * a + s.2 * b - s.2 * (e m).out) ((isPreconnected_Icc (a := 0) (b := 1)).image _ c.continuousOn)
  have := n ⟨0, by simp, rfl⟩ ⟨1, by simp, rfl⟩
  constructor <;> linarith [(e (left_mem_Icc.2 zero_le_one)).out, (e (right_mem_Icc.2 zero_le_one)).out]

end Broken

variable [Datum] {ι : Type} {M : Mesh ι} {f : Pt ι → ℝ} {x y z o : Pt ι}

def Face (x z : Pt ι) : Prop := ∀ i u, x i u ≠ 0 → z i u ≠ 0

def Between (t : ℝ) (x y z : Pt ι) : Prop := ∀ i u, z i u = (1 - t) * x i u + t * y i u

theorem Between.affine {t} (b : Between t x y z) (h : f ∈ affines ι) : f z = (1 - t) * f x + t * f y := by
  simpa using affine_combination h (S := .univ) (c := ![1 - t, t]) (x := ![x, y]) (z := z) (by simpa)

theorem exists_between (a : Face x o) (b : Face y o) {t : ℚ} (m : (t : ℝ) ∈ Ioo 0 1) : ∃ z, Between t x y z ∧ Face z o := by
  have l i u (n : (1 - t) * x i u + t * y i u ≠ 0) : o i u ≠ 0 := fun e => n (by simp [not_imp_not.1 (a i u) e, not_imp_not.1 (b i u) e])
  choose z e using fun i => Pos.exists_eq (c := fun u => (1 - t) * x i u + t * y i u)
    (fun u => add_nonneg (mul_nonneg (sub_pos.2 m.2).le (Pos.nonneg ..)) (mul_nonneg m.1.le (Pos.nonneg ..)))
    (fun u => let ⟨p, a⟩ := (x i).exists_rat u; let ⟨q, b⟩ := (y i).exists_rat u; ⟨(1 - t) * p + t * q, by simp [a, b]⟩) ((o i).isSimplex.mono (l i)) (by
      rw [finsum_add_distrib]
      · simp [← mul_finsum, Pos.sum]
      all_goals exact (Pos.finite _).subset fun _ => right_ne_zero_of_mul)
  exact ⟨z, e, fun i u => e i u ▸ l i u⟩

theorem exists_broken (h : IsPiecewiseLinear f) (x y) : ∃ p, Broken p ∧ ∀ t z, Between t x y z → f z = p t := by
  induction h with
  | one => exact ⟨_, .line 1 0, by simp⟩
  | coord i u => exact ⟨_, .line (x i u) (y i u - x i u), fun t z b => (b i u).trans (by ring)⟩
  | smul c _ h => obtain ⟨p, h, e⟩ := h; exact ⟨_, h.mul c, fun t z b => congr(c * $(e t z b))⟩
  | add _ _ h k => obtain ⟨p, h, e⟩ := h; obtain ⟨q, k, f⟩ := k; exact ⟨_, h.add k, fun t z b => congr($(e t z b) + $(f t z b))⟩
  | sup _ _ h k => obtain ⟨p, h, e⟩ := h; obtain ⟨q, k, f⟩ := k; exact ⟨_, h.sup k, fun t z b => congr($(e t z b) ⊔ $(f t z b))⟩

theorem Linear.exists_broken (h : M.Linear f) (x y) : ∃ p, Broken p ∧ ∀ t ∈ Icc 0 1, ∀ z, Between t x y z → f z = p t := by
  choose p k e using fun a => Mesh.exists_broken (M.isPiecewiseLinear₂ a) x y
  let S := ((M.finite (lead x)).union (M.finite (lead y))).toFinset
  refine ⟨_, Finset.sum_induction (s := S) _ Broken (fun _ _ => .add) (by simpa [Pi.zero_def] using Broken.line 0 0) fun a _ => (k a).mul (f a), fun t m z b => ?_⟩
  rw [h z, M.finsum_eq (S := S) fun a n => (Finite.mem_toFinset _).2 ?_]
  · simp [e _ t z b, mul_comm]
  refine m.1.eq_or_lt.imp (fun l => ⟨z, fun i => ?_, n⟩) fun l => ⟨z, fun i => ?_, n⟩ <;> rw [b]
  · simpa [← l] using Minors.sees_lead x i
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 m.2) (Pos.nonneg ..)) (mul_pos l (Minors.sees_lead y i))

variable (M) in
theorem exists_mix (a : ∀ v, M.hat v z = 0 → M.hat v x = 0) (b : ∀ v, M.hat v z = 0 → M.hat v y = 0) (t : ℚ) (m : t ∈ Ioo 0 1) :
    ∃ w, ∀ f, M.Linear f → f w = (1 - t) * f x + t * f y := by
  choose q e using fun v => (M.isPiecewiseLinear₂ v).exists_rat
  have p v z : 0 ≤ q v z := by simpa [e] using M.nonneg v z
  have k {f} (h : M.Linear f) : ∑ᶠ v, ((1 - t) * M.hat v x + t * M.hat v y) * f v = (1 - t) * f x + t * f y := by
    rw [h x, h y, mul_finsum, mul_finsum, ← finsum_add_distrib]
    · simp only [add_mul, mul_assoc]
    all_goals exact (M.finite_support _).subset fun _ n => left_ne_zero_of_mul (right_ne_zero_of_mul n)
  obtain ⟨w, h⟩ := M.fills z (fun v => (1 - t) * q v x + t * q v y) (fun v => add_nonneg (mul_nonneg (sub_pos.2 m.2).le (p ..)) (mul_nonneg m.1.le (p ..)))
    (fun v n o => n (Rat.cast_injective (α := ℝ) (by simp [← e, a v o, b v o])))
    (Rat.cast_injective (((Rat.castHom ℝ).toAddMonoidHom.map_finsum_of_injective Rat.cast_injective _).trans (by simpa [← e] using k (.const 1))))
  exact ⟨w, fun f l => by rw [← k l, l w]; simp [h, ← e]⟩

end SteinbergRankThree.Picard.Minors.Mesh
