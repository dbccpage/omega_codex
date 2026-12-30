import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Height
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian
open Filter Curves Theta MeasureTheory NumberField

namespace Curves
variable {ι : Type} [Fintype ι]

theorem localHeight_nonneg (x : ι → Qbar) (v : AlgebraicPrime) : 0 ≤ localHeight x v :=
  Finset.sum_nonneg fun _ _ => Real.log_nonneg (le_max_left _ _)

theorem simple_of {f : AlgebraicPrime → ℝ} (l : AlgebraicPrime.LocConst f) (h : ∀ᶠ p in atTop, ∀ v : AlgebraicPrime, v.p = p → f v = 0) : AlgebraicPrime.Simple f := by
  obtain ⟨n, h⟩ := eventually_atTop.1 h
  exact ⟨l, .range n, fun v hv => h _ (by simpa using hv) v rfl⟩

theorem simple_localHeight (x : ι → Qbar) : AlgebraicPrime.Simple (localHeight x) := by
  refine simple_of (exists_openSubgroup <| (eventually_fixed x).mono fun σ h v => ?_)
    ((eventually_all.2 fun i => eventually_integral (x i)).mono fun p h v e => ?_)
  · have (i : ι) : σ.symm (x i) = x i := σ.symm_apply_eq.2 (congrFun h i).symm
    simp [localHeight, this]
  · simp [localHeight, h _ v e]

def rate (C n : ℕ) (x : ι → Qbar) (v : AlgebraicPrime) : ℝ := C * (n + 1) * (localHeight x v + if v.p ≤ C then 1 else 0)

theorem rate_mono {C C' : ℕ} (h : C ≤ C') (n) (x : ι → Qbar) (v) : rate C n x v ≤ rate C' n x v := by
  have := localHeight_nonneg x v
  refine mul_le_mul (by gcongr) (add_le_add le_rfl ?_) (by positivity) (by positivity)
  split_ifs <;> first | omega | norm_num

theorem rate_nonneg (C n) (x : ι → Qbar) (v) : 0 ≤ rate C n x v := by
  simpa [rate] using rate_mono (Nat.zero_le C) n x v

theorem simple_low (C : ℕ) : AlgebraicPrime.Simple fun v : AlgebraicPrime => if v.p ≤ C then (1 : ℝ) else 0 :=
  simple_of ⟨⊤, fun _ _ _ => rfl⟩ ((eventually_gt_atTop C).mono fun p h v e => by simp [e, h])

theorem simple_rate (C n) (x : ι → Qbar) : AlgebraicPrime.Simple (rate C n x) := by
  obtain ⟨l, S, h⟩ := simple_localHeight x
  obtain ⟨l', S', h'⟩ := simple_low C
  refine ⟨l.map₂ l' fun a b => C * (n + 1) * (a + b), S ∪ S', fun v hv => ?_⟩
  rw [Finset.notMem_union] at hv
  rw [rate, h v hv.1, h' v hv.2, add_zero, mul_zero]

omit [Fintype ι] in
theorem eventually_aeval (f : MvPolynomial ι ℚ) : ∀ᶠ q in atTop, ∀ v : AlgebraicPrime, v.p.Prime → q ≤ v.p → ∀ x : ι → Qbar,
    (∀ i, v.abs (x i) ≤ 1) → v.abs (MvPolynomial.aeval x f) ≤ 1 ∧
      ∀ y, Near v.abs y x → v.abs (MvPolynomial.aeval y f - MvPolynomial.aeval x f) < 1 := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [eventually_forall_ge_atTop.2 (eventually_integral (a : Qbar))] with q h v _ l x _
    simpa using h _ l v rfl
  | add f f' h h' =>
    filter_upwards [h, h'] with q h h' v p l x hx
    have u := AlgebraicPrime.isNonarchimedean p
    simp only [map_add, add_sub_add_comm]
    exact ⟨(u _ _).trans (max_le (h v p l x hx).1 (h' v p l x hx).1),
      fun y n => (u _ _).trans_lt (max_lt ((h v p l x hx).2 y n) ((h' v p l x hx).2 y n))⟩
  | mul_X f i h =>
    filter_upwards [h] with q h v p l x hx
    obtain ⟨a, b⟩ := h v p l x hx
    simp only [map_mul, MvPolynomial.aeval_X]
    refine ⟨(mul_le_of_le_one_left (v.abs.nonneg _) a).trans (hx i), fun y n =>
      ?_⟩
    rw [← sub_add_sub_cancel _ (MvPolynomial.aeval x f * y i)]
    refine (AlgebraicPrime.isNonarchimedean p _ _).trans_lt (max_lt ?_ ?_)
    · rw [← sub_mul, map_mul]; exact (mul_le_of_le_one_right (v.abs.nonneg _) (n i).1).trans_lt (b y n)
    · rw [← mul_sub, map_mul]; exact (mul_le_of_le_one_left (v.abs.nonneg _) a).trans_lt (n i).2

end Curves

namespace Patch
variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {X : Family ℓ g} {P : Patch X}

theorem Standard.exists_germs (S : P.Standard) (fin : P.FiniteRadius) (inf : P.InfiniteRadius) :
    ∀ᶠ C in atTop, ∀ x, P.In x → ∀ n, ∃ G : Germs (Tors ℓ (HomologyBasisIndex g) n),
      Nonempty ((P.tower x).Frame P.d G) ∧ G.b = rate C n (P.coord x) := by
  classical
  obtain ⟨C₁, fin⟩ := fin
  obtain ⟨C₂, inf⟩ := inf
  filter_upwards [eventually_ge_atTop C₁, eventually_ge_atTop C₂] with C l₁ l₂ x hx n
  have G := S.generic hx
  obtain ⟨f, e, basis, pole⟩ := G.split n
  let u (i) (a : Tors ℓ (HomologyBasisIndex g) n) := (P.tower x).deck (fun k => (a k).val) (f i)
  choose K fd mem using fun j : _ × _ => (G.defined (u j.1 j.2)).1
  have mem' (i a m) : ((P.tower x).taylor (u i a)).coeff m ∈ ⨆ j, K j := le_iSup K (i, a) (mem (i, a) m)
  let Q (v : AlgebraicPrime) (M : ℝ) : Prop :=
    ∀ i a (m : ℕ), v.abs (((P.tower x).taylor (u i a)).coeff m) ≤ Real.exp (M + m * rate C n (P.coord x) v)
  have ex (v : AlgebraicPrime) : ∃ M, Q v M := by
    refine Eventually.exists (f := atTop) (eventually_all.2 fun i => eventually_all.2 fun a => ?_)
    obtain ⟨b, le, M, h⟩ : ∃ b ≤ rate C n (P.coord x) v, ∃ M : ℝ, ∀ m : ℕ,
        v.abs (((P.tower x).taylor (u i a)).coeff m) ≤ M * Real.exp (m * b) := by
      rcases v.zero_or_prime with z | p
      · refine ⟨_, le_trans ?_ (rate_mono l₂ ..), inf x hx v z _⟩
        have := localHeight_nonneg (P.coord x) v
        simp only [rate, z, Nat.zero_le, ite_true]
        gcongr
        exact le_mul_of_one_le_right (by positivity) (by simp)
      · exact ⟨_, rate_mono l₁ .., fin x hx n v p _ (G.deck_mem _ (f i).2)⟩
    filter_upwards [Real.tendsto_exp_atTop.eventually_ge_atTop M] with M' hM m
    grw [Real.exp_add, h, hM, le]
  have loc : AlgebraicPrime.LocConst Q := by
    obtain ⟨H, h⟩ := (simple_rate C n (P.coord x)).loc
    refine ⟨H ⊓ ⟨_, (⨆ j, K j).fixingSubgroup_isOpen⟩, fun σ hσ v => ?_⟩
    have e : ∀ i a m, σ.symm (((P.tower x).taylor (u i a)).coeff m) = ((P.tower x).taylor (u i a)).coeff m :=
      fun i a m => σ.symm_apply_eq.2 (hσ.2 ⟨_, mem' i a m⟩).symm
    simp only [Q, h σ hσ.1, AlgebraicPrime.smul_abs, e]
  refine ⟨⟨_, fun i a => (P.tower x).taylor (u i a), ⟨_, inferInstance, mem'⟩, _, rate_nonneg C n _, simple_rate C n _,
    fun v => if Q v 0 then 0 else Classical.epsilon (Q v), 
    simple_of (by convert loc.map fun R => if R 0 then 0 else Classical.epsilon R) ?_,
    fun v => ?_⟩, ⟨fun i => f i, e, rfl, fun i => (f i).2, basis, pole,
      fun i a => congrArg _ (G.deck_congr (f i).2 fun k => ?_)⟩, rfl⟩
  · filter_upwards [eventually_gt_atTop 0, eventually_all.2 fun j : _ × _ => (G.defined (u j.1 j.2)).2] with p pos h v e
    subst e
    have : Q v 0 := fun i a m => (h (i, a) _ m (v.isPrimeOver (v.zero_or_prime.resolve_left pos.ne'))).trans
      (Real.one_le_exp (by have := rate_nonneg C n (P.coord x) v; positivity))
    simp [this]
  · change Q v (if Q v 0 then 0 else Classical.epsilon (Q v))
    split_ifs with h
    exacts [h, Classical.epsilon_spec (ex v)]
  · rw [map_natCast, ZMod.natCast_zmod_val]

theorem good_of {x} {v : AlgebraicPrime} (p : v.p.Prime) (l : P.p₁ ≤ v.p) (hx : X.IsPointOfBase x) (int : ∀ i, v.abs (x i) ≤ 1)
    (h : 1 ≤ v.abs (MvPolynomial.aeval x P.f)) : P.Good v.p v.abs x := by
  refine ⟨v.isPrimeOver p, l, ⟨hx, fun e => by norm_num [e] at h⟩, ?_⟩
  rintro (_ | i)
  exacts [by simpa [coord] using inv_le_one_of_one_le₀ h, int i]

theorem Good.one_le {x p v} (h : P.Good p v x) : 1 ≤ v (MvPolynomial.aeval x P.f) :=
  (inv_le_one₀ (v.pos h.mem.2)).1 (by simpa [coord] using h.integral none)

variable (P) in
theorem integral_localHeight (H : ∀ a : Qbar, ∫ v : AlgebraicPrime, Real.log (max 1 (v.abs a)) ≤ absLogHeight₁ a) :
    ∀ᶠ C : ℕ in atTop, ∀ x, ∫ v, localHeight (P.coord x) v ≤ C * height x := by
  obtain ⟨C₀, h⟩ := absLogHeight_aeval P.f
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (C₀ + 1)] with C le x
  have := one_le_height x
  unfold localHeight
  rw [integral_finsetSum _ fun i _ => by
    simpa [localHeight] using (simple_localHeight fun _ : Unit => P.coord x i).integrable.congr (.of_forall fun v =>
      (by simp [localHeight] : localHeight (fun _ : Unit => P.coord x i) v = Real.log (max 1 (v.abs (P.coord x i)))))]
  refine (Finset.sum_le_sum fun i _ => H _).trans ?_
  simp only [Fintype.sum_option, coord, Option.elim, absLogHeight_inv]
  grw [h, ← le]
  unfold height
  linarith

end Patch
end ShtukaTheory.Abelian
