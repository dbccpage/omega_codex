import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Filtration.TightIntervals
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SaturatedChains.StepEmbedding

noncomputable section
namespace FormsAsCovers.Summit.Products.Lat.Flight
open Grand.Limit Stage Finset

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W} {Δ : Deform F} {g t : Point}
  {I J K A B : W.Part} {e M l κ ζ C μ : ℝ} {Y : ℕ → W.Part} {N k : ℕ}
local notation "𝐞" => Dir.by Dir.one 1
local notation "𝐟" => Dir.by Dir.two 1

def joint (s : Finset (W.Scalar t)) (J I : W.Part) : W.Part := J ⊓ s.inf (·.endo.comap I)

omit [NeZero d] in
theorem joint_insert [DecidableEq (W.Scalar t)] (z : W.Scalar t) (s : Finset (W.Scalar t)) (J I) : joint (insert z s) J I = joint s J I ⊓ z.endo.comap I := by
  rw [joint, inf_insert, joint, inf_assoc, inf_comm (z.endo.comap I)]

theorem le_joint (l : I ≤ J) (s : Finset (W.Scalar t)) : I ≤ joint s J (𝒟.span t I) :=
  le_inf l (Finset.le_inf fun z _ => z.endo.gc.le_u ((map_le_span z I).trans le_sup_left))

theorem map_joint {o} (y : W.Scalar o) (a : y.endo.map I ≤ A) (b : y.endo.map J ≤ B) (s : Finset (W.Scalar t)) : y.endo.map (joint s J I) ≤ joint s B A :=
  le_inf ((y.endo.gc.monotone_l inf_le_left).trans b) <| Finset.le_inf fun z m => z.endo.gc.le_u <|
    (y.map_comm z.endo _).trans_le ((y.endo.gc.monotone_l (z.endo.gc.l_le (inf_le_right.trans (inf_le (f := (·.endo.comap I)) m)))).trans a)

theorem joint_def (fine : 𝒟.IsFine) (z : t .slow = 0) (a : 𝒟.Def (g + t) I) (b : 𝒟.Def g J) (s : Finset (W.Scalar t)) : 𝒟.Def g (joint s J I) :=
  b.inf (inf_induction (.top b.has) (fun _ h _ k => h.inf k) fun y _ => .comap z (fine.scalar y) b.has a)

theorem exists_joint {I J : ℕ → W.Part} (l : ∀ n, I n ≤ J n) (size : ∑ n ∈ range N, exc g (J n) (I n) < k * ζ) (t) : ∃ s : Finset (W.Scalar t), #s ≤ k ∧
    ∑ n ∈ range N, exc (g + t) (𝒟.span t (joint s (J n) (𝒟.span t (I n)))) (𝒟.span t (I n)) ≤ ζ := by
  classical
  by_contra! bad
  suffices ∀ i ≤ k, ∃ s : Finset (W.Scalar t), #s ≤ i ∧ ∑ n ∈ range N, exc g (joint s (J n) (𝒟.span t (I n))) (I n) + i * ζ ≤ ∑ n ∈ range N, exc g (J n) (I n) by
    obtain ⟨s, -, h⟩ := this k le_rfl
    exact size.not_ge ((le_add_of_nonneg_left (sum_nonneg fun _ _ => excess_nonneg₃ ..)).trans h)
  intro i
  induction i with
  | zero => exact fun _ => ⟨∅, le_rfl, by simp [joint]⟩
  | succ i ih =>
    intro lt
    obtain ⟨s, few, h⟩ := ih (by omega)
    obtain ⟨z, gen⟩ := exists_general t (fun _ : Fin N => g) (fun n => joint s (J n) (𝒟.span t (I n))) fun n => 𝒟.span t (I n)
    have more := (card_insert_le z s).trans (Nat.succ_le_succ few)
    have step := (bad _ (more.trans lt)).le.trans <| sum_le_sum (g := fun n => exc g (joint s (J n) (𝒟.span t (I n))) (I n) - exc g (joint (insert z s) (J n) (𝒟.span t (I n))) (I n))
      fun n m => by
        have a := le_joint (𝒟 := 𝒟) (l n) (insert z s)
        rw [joint_insert] at a ⊢
        rw [← excess_eq_sub_of_le a inf_le_left, ← excess_map_sup_eq_excess_inf_comap]
        exact (Sits.sup_le (gen ⟨n, mem_range.1 m⟩).le (.of_le (le_sup_right.trans le_sup_right))).excess_le_excess₂ (.of_le le_rfl)
    rw [sum_sub_distrib] at step
    exact ⟨_, more, by push_cast; linarith⟩

variable [fits : Δ.Fits 𝒟] {one : 1 ≤ M}

theorem strict (z : W.Scalar t) (flat : t .slow = 0) (k : 𝒟.Def g K) (a : 𝒟.Def (g + t) A) : letI v := value Δ 𝒟 (θ one l)
    exc (g + 𝐞) (𝒟.span 𝐞 K ⊓ z.endo.comap (𝒟.span 𝐞 A)) (𝒟.span 𝐞 (K ⊓ z.endo.comap A)) ≤
      2 * (v g K - v g (K ⊓ z.endo.comap A) - (v (g + t) (z.endo.map K ⊔ A) - v (g + t) A)) := by
  have op := fits.fine.scalar z
  have le : 𝒟.span 𝐞 (K ⊓ z.endo.comap A) ≤ 𝒟.span 𝐞 K ⊓ z.endo.comap (𝒟.span 𝐞 A) :=
    le_inf (𝒟.span_mono _ inf_le_left) (z.endo.gc.le_u (fits.fine.map_span_le op (z.endo.gc.l_le inf_le_right) _))
  have eq := excess_eq_sub_of_le le inf_le_left (g + 𝐞)
  rw [← excess_map_sup_eq_excess_inf_comap, ← fits.fine.span_map_sup op, add_right_comm, ← 𝒟.grow_sub le_sup_right, ← 𝒟.grow_sub inf_le_left] at eq
  have p := excess_nonneg₃ (g + 𝐞) (𝒟.span 𝐞 K ⊓ z.endo.comap (𝒟.span 𝐞 A)) (𝒟.span 𝐞 (K ⊓ z.endo.comap A))
  generalize exc (g + 𝐞) (𝒟.span 𝐞 K ⊓ z.endo.comap (𝒟.span 𝐞 A)) (𝒟.span 𝐞 (K ⊓ z.endo.comap A)) = x at *
  have h : x ≤ 2 * (Δ.φ 𝒟 g K - Δ.φ 𝒟 g (K ⊓ z.endo.comap A) - (Δ.φ 𝒟 (g + t) (z.endo.map K ⊔ A) - Δ.φ 𝒟 (g + t) A)) := by
    simp only [Deform.φ]
    linarith [mul_le_mul_of_nonneg_left (Δ.rank_map op flat k a) Δ.pos, congrArg (Δ.C₁ * Δ.ε * ·) eq, mul_le_mul_of_nonneg_right Δ.small p]
  rw [value_sub (k.inf (.comap flat op k.has a)) inf_le_left, value_sub a le_sup_right, excess_map_sup_eq_excess_inf_comap]
  linarith [mul_le_mul_of_nonneg_right one (p.trans h)]

theorem joint_le (sum : ∀ ⦃K⦄, 𝒟.Def g K → I ≤ K → K ≤ J → value Δ 𝒟 ((θ one l).both κ) g I ≤ value Δ 𝒟 ((θ one l).both κ) g K + e)
    (first : Taut Δ 𝒟 (θ one l) g I J e) (last : Taut Δ 𝒟 (θ one l) (g + 𝐟) (𝒟.span 𝐟 I) (𝒟.span 𝐟 J) e)
    (s : Finset (W.Scalar 𝐟)) : letI K := joint s J (𝒟.span 𝐟 I); κ * exc g K I ≤ exc (g + 𝐟) (𝒟.span 𝐟 K) (𝒟.span 𝐟 I) + (#s + 2) * e ∧
      exc (g + 𝐞) (joint s (𝒟.span 𝐞 J) (𝒟.span 𝐞 (𝒟.span 𝐟 I))) (𝒟.span 𝐞 I) ≤ 2 * (l * exc g K I + (#s + 2) * e) := by
  classical
  have isDef := joint_def (t := 𝐟) fits.fine rfl last.left first.right
  have key : exc (g + 𝐞) (joint s (𝒟.span 𝐞 J) (𝒟.span 𝐞 (𝒟.span 𝐟 I))) (𝒟.span 𝐞 (joint s J (𝒟.span 𝐟 I))) +
      2 * (value Δ 𝒟 (θ one l) g (joint s J (𝒟.span 𝐟 I)) - value Δ 𝒟 (θ one l) g I) ≤ 2 * ((#s + 1) * e) := by
    induction s using Finset.induction with
    | empty => simp only [joint, inf_empty, inf_top_eq, excess_self₂, card_empty, Nat.cast_zero]; linarith [first.top]
    | insert z s new ih =>
      rw [joint_insert, joint_insert, card_insert_of_notMem new]
      have a := last.least ((isDef s).map_sup fits.fine rfl (fits.fine.scalar z) last.left) le_sup_right
        (sup_le ((map_le_span z _).trans (le_sup_left.trans (𝒟.span_mono 𝐟 inf_le_left))) last.le)
      have b := strict (Δ := Δ) (one := one) (l := l) z rfl (isDef s) last.left
      generalize joint s (𝒟.span 𝐞 J) _ = Q at *
      generalize joint s J _ = K at *
      generalize z.endo.comap (𝒟.span 𝐞 _) = Z at *
      push_cast; linarith [excess_triangle₃ (g + 𝐞) (Q ⊓ Z) (𝒟.span 𝐞 K ⊓ Z) (𝒟.span 𝐞 (K ⊓ z.endo.comap (𝒟.span 𝐟 I))), excess_inf_inf_le₂ (g + 𝐞) Q Z (𝒟.span 𝐞 K) Z, excess_self₂ (g + 𝐞) Z]
  have a := le_joint (𝒟 := 𝒟) first.le s
  have b := first.least (isDef s) a inf_le_left
  have c := sum (isDef s) a inf_le_left
  have k := Δ.le_φ_sub first.left (isDef s) a
  generalize joint s (𝒟.span 𝐞 J) _ = Q at *
  generalize joint s J _ = K at *
  have v := value_sub (Δ := Δ) (one := one) (l := l) first.left a
  have small : Δ.φ 𝒟 g K - Δ.φ 𝒟 g I - l * exc g K I ≤ value Δ 𝒟 (θ one l) g K - value Δ 𝒟 (θ one l) g I + e :=
    le_of_mul_le_mul_left (a := M) (by linarith [mul_le_mul_of_nonneg_right one (sub_nonneg.2 b), first.nonneg]) (by linarith)
  exact ⟨by linarith [both_sub (Δ := Δ) (w := θ one l) (κ := κ) first.left a, excess_nonneg₃ (g + 𝐞) Q (𝒟.span 𝐞 K)], by linarith [excess_triangle₃ (g + 𝐞) Q (𝒟.span 𝐞 K) (𝒟.span 𝐞 I)]⟩

theorem sum_kernel_le {t : ℚ≥0} {j : ℕ} {u : ℕ → ℝ} (embeds : 𝒟.Embeds .one μ t j) (le : t ≤ 1) (Cp : 0 ≤ C) (ratio : l ≤ C * κ) (mono : Monotone Y) (y : ∀ n, 𝒟.Def g (Y n))
    (top : Y (N + 1) = ⊤) (lasts : ∀ n < N + 1, 𝒟.Lasts .one μ g (Y n) (Y (n + 1)) (u n)) (sum : ∑ n ∈ range (N + 1), u n ≤ e) (size : exc g (Y N) (Y 0) < k * ζ)
    (taut : ∀ n < N, (∀ ⦃K⦄, 𝒟.Def g K → Y n ≤ K → K ≤ Y (n + 1) → value Δ 𝒟 ((θ one l).both κ) g (Y n) ≤ value Δ 𝒟 ((θ one l).both κ) g K + u n) ∧
      Taut Δ 𝒟 (θ one l) g (Y n) (Y (n + 1)) (u n) ∧ Taut Δ 𝒟 (θ one l) (g + 𝐟) (𝒟.span 𝐟 (Y n)) (𝒟.span 𝐟 (Y (n + 1))) (u n)) :
    ∑ n ∈ range N, 𝒟.kernel (g + Dir.one.by t) 𝐟 (𝒟.span (Dir.one.by t) (Y n)) (𝒟.span (Dir.one.by t) (Y (n + 1))) ≤ j * (2 * C * ζ + (2 * (C + 1) * (k + 2) + 1) * e) := by
  obtain ⟨s, few, thin⟩ := exists_joint (𝒟 := 𝒟) (fun n => mono (Nat.le_add_right n 1)) ((sum_excess_succ mono g N).trans_lt size) 𝐟
  obtain ⟨r, ⟨card, -⟩, h⟩ := embeds g
  replace h := (h (N + 1) mono y top lasts).trans (mul_le_mul_of_nonneg_left sum j.cast_nonneg)
  rw [sum_range_succ] at h sum
  replace h := (le_add_of_nonneg_right (excess_nonneg₃ ..)).trans h
  replace sum := (le_add_of_nonneg_right ((lasts N N.lt_succ_self).nonneg (y N) (mono N.le_succ))).trans sum
  have eq : Dir.one.by t + Dir.one.by (1 - t) = 𝐞 := by rw [Slices.by_add, add_tsub_cancel_of_le le]
  have last : ∑ n ∈ range N, exc (g + 𝐞) (joint s (𝒟.span 𝐞 (Y (n + 1))) (𝒟.span 𝐞 (𝒟.span 𝐟 (Y n)))) (𝒟.span 𝐞 (Y n)) ≤ 2 * C * ζ + 2 * (C + 1) * (k + 2) * e := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left thin (by positivity)) (mul_le_mul_of_nonneg_left sum (by positivity)))
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun n m => ?_
    obtain ⟨a, b, c⟩ := taut n (mem_range.1 m)
    obtain ⟨x, z⟩ := joint_le a b c s
    have f := mul_le_mul_of_nonneg_right (Nat.cast_le.2 few : (#s : ℝ) ≤ k) b.nonneg
    linarith [mul_le_mul_of_nonneg_left x Cp, mul_le_mul_of_nonneg_left f Cp, mul_le_mul_of_nonneg_right ratio (excess_nonneg₃ g (joint s (Y (n + 1)) (𝒟.span 𝐟 (Y n))) (Y n))]
  refine le_trans ?_ ((add_le_add (mul_le_mul_of_nonneg_left last j.cast_nonneg) h).trans_eq (by ring))
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun n _ => (𝒟.kernel_le _ _ _ s).trans ((excess_mono₂ le_rfl (inf_le_right (a := r.inf (·.endo.comap (𝒟.span 𝐞 (Y n))))) _).trans ?_)
  rw [excess_inf_right₂, spans_comm]
  refine add_le_add ((excess_inf_comap_le (fun z _ => map_joint z (map_spans z eq _) (map_spans z eq _) s) _ _).trans ?_) (excess_mono₂ (inf_le_inf_right _ inf_le_left) le_rfl _)
  rw [add_assoc, eq]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 card) (excess_nonneg₃ ..)

end FormsAsCovers.Summit.Products.Lat.Flight
