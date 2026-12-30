import Gln.GaussianModel.MaassForms.Variety.Classes
import Gln.GaussianModel.MaassForms.Variety.Order.FormalSums
import Gln.GaussianModel.MaassForms.Variety.Hull.Mixture
import Gln.GaussianModel.MaassForms.Variety.Hull.Main
import Gln.GaussianModel.MaassForms.Variety.Degree.Main

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X Y : ∀ n, Sys (Ω n)} {N A C : ∀ n, (Ω n).Sub Unit} {σ : ℝ} {ξ η : 𝓕.Cl}

theorem Nef.nonneg (h : Nef ξ) : 0 ≤ ξ := by
  induction h with
  | cls X =>
    by_cases r : 𝓕.Rational X
    · exact cls_one.ge.trans (Covers.cls_le (by simpa using covers_mul .one r.over) r .one)
    · exact (cls_of_not r).ge
  | add _ _ a b => exact add_nonneg a b
  | smul t _ a => exact smul_nonneg t a

theorem cls_pow (x : 𝓕.Rational X) (m : ℕ) : 𝓕.cls (X ^ m) = (m : ℝ) • 𝓕.cls X := by
  induction m with
  | zero => simp
  | succ m e => rw [pow_succ, cls_mul (x.pow m) x, e, Nat.cast_succ, add_smul, one_smul]

theorem Rational.of_eventuallyEq (x : 𝓕.Rational X) (h : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : 𝓕.Rational Y :=
  ⟨(h.and x.over).mono fun _ h => h.1 ▸ h.2, fun i => by
    convert x.bdd i using 3; exact 𝓕.lim_congr (h.mono fun _ h => by rw [h])⟩
theorem cls_congr (h : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : 𝓕.cls X = 𝓕.cls Y := by
  by_cases x : 𝓕.Rational X
  · have y := x.of_eventuallyEq h
    apply le_antisymm <;> exact Covers.cls_le (fun ε e => h.mono fun _ h _ _ _ _ => by rw [h]; exact le_add_of_nonneg_right (by positivity)) ‹_› ‹_›
  · rw [cls_of_not x, cls_of_not fun y => x (y.of_eventuallyEq (h.mono fun _ => .symm))]
theorem Incl.cls_le (h : 𝓕.Incl X Y) (x : 𝓕.Over X) (y : 𝓕.Rational Y) : 𝓕.cls X ≤ 𝓕.cls Y := (h.covers x y.over).cls_le y (h.rational x y)

theorem sum_cls_nonneg {α : Type} [Fintype α] {X : α → ∀ n, Sys (Ω n)} {p : α → I → ℝ} {q : α → ℝ} (z : ∑ j, q j = 0)
    (r : ∀ j, q j ≠ 0 → 𝓕.Rational (X j)) (t : ∀ j, Tendsto (p j) 𝓕.𝒰 (𝓝 (q j)))
    (h : ∀ᶠ n in 𝓕.𝒰, ∀ M : Sys (Ω n), M.Over (𝓕.const n) ⊤ → ∀ Λ, 0 ≤ Λ → 0 ≤ ∑ j, p j n * (X j n * M).hull (𝓕.const n) Λ)
    (o : ∀ᶠ n in 𝓕.𝒰, ∀ j, 𝓕.const n (X j n).source) : 0 ≤ ∑ j, q j • 𝓕.cls (X j) := by
  have : 𝓕.PositivePartCoversNegativePart {j | q j ≠ 0} q X := ⟨by rwa [Finset.sum_filter_ne_zero], fun ε e => by
    have := tendsto_finsetSum .univ fun j _ => ((t j).sub_const (q j)).abs
    filter_upwards [h, o, this.eventually_le_const (u := ε) (by simpa)] with n h o s M m Λ l
    rw [Finset.sum_filter_of_ne fun _ _ => left_ne_zero_of_mul]
    have := Finset.sum_le_sum (s := .univ) fun j _ => mul_le_mul (le_abs_self (p j n - q j))
      (Sys.hull_le (Sys.source_mem_mul (o j) m.source) l) (Sys.hull_nonneg l) (abs_nonneg _)
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul] at this
    nlinarith [h M m Λ l]⟩
  have := this.nonneg (by simpa)
  rwa [Finset.sum_filter_of_ne fun _ _ => left_ne_zero_of_smul] at this

set_option simprocs false in
theorem cls_pieces (x : 𝓕.Rational fun n => sys (N n) (A n)) (c : ∀ᶠ n in 𝓕.𝒰, 𝓕.const n (C n) ∧ C n ≤ N n)
    (share : Tendsto (fun n => exc (C n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 σ)) :
    σ • 𝓕.cls (fun n => sys (C n) (A n)) + (1 - σ) • 𝓕.cls (fun n => sys (N n) (A n ⊔ C n)) ≤ 𝓕.cls fun n => sys (N n) (A n) := by
  obtain ⟨a, b, -⟩ := x.pieces c share
  have o := Eventually.mono x.over fun _ => Sys.over_sys.1
  have s : σ ∈ Set.Icc 0 1 := isClosed_Icc.mem_of_tendsto share (c.mono fun n c =>
    ⟨div_nonneg (exc_nonneg ..) (exc_nonneg ..), div_le_one_of_le₀ (excess_mono₃ c.2 le_rfl) (exc_nonneg ..)⟩)
  have := sum_cls_nonneg (𝓕 := 𝓕) (X := ![fun n => sys (N n) (A n), fun n => sys (C n) (A n), fun n => sys (N n) (A n ⊔ C n)]) (q := ![1, -σ, -(1 - σ)])
    (p := ![fun _ => 1, fun n => -(exc (C n) (A n) / exc (N n) (A n)), fun n => -(1 - exc (C n) (A n) / exc (N n) (A n))])
    (by rw [Fin.sum_univ_three]; change 1 + -σ + -(1 - σ) = 0; ring)
    (fun j h => by fin_cases j; exacts [x, a (s.1.lt_of_ne' (by simpa using h)), b (s.2.lt_of_ne (by simpa [sub_eq_zero] using h))])
    (fun j => by fin_cases j; exacts [tendsto_const_nhds, share.neg, (share.const_sub 1).neg]) (by
    filter_upwards [o, c] with n o c M m Λ l
    have h := Sys.hull_mul_add_quot c.1 o.1 m l c.2 (A n)
    have e : exc (N n) (A n ⊔ C n) = exc (N n) (A n) - exc (C n) (A n) := by
      simp only [exc]; rw [sup_comm (A n), ← sup_assoc, sup_eq_left.2 c.2]; ring
    have p := o.2.2
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    convert div_nonneg (sub_nonneg.2 h) p.le using 1
    rw [e]; field_simp; ring) (by
    filter_upwards [o, c] with n o c j
    fin_cases j; exacts [Sys.source_mem_sys.2 o.1, Sys.source_mem_sys.2 c.1, Sys.source_mem_sys.2 o.1])
  simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_smul, neg_smul, ← sub_eq_add_neg, sub_sub, sub_nonneg] using this

theorem cls_mix {α : Type} [Fintype α] {Y : α → ∀ n, Sys (Ω n)} {p : I → α → ℝ} {q : α → ℝ} (y : ∀ j, 𝓕.Rational (Y j))
    (h : ∀ᶠ n in 𝓕.𝒰, (X n).IsMix (𝓕.const n) (p n) (Y · n)) (t : Tendsto p 𝓕.𝒰 (𝓝 q)) : 𝓕.cls X = ∑ j, q j • 𝓕.cls (Y j) := by
  have (c : ℝ) := sum_cls_nonneg (𝓕 := 𝓕) (X := fun j : Option α => j.elim X Y) (q := fun j => c * j.elim (-1) q) (p := fun j n => c * j.elim (-1) (p n))
    (by
      have : ∑ j, q j = 1 := tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun j _ => tendsto_pi_nhds.1 t j) tendsto_const_nhds
        ((h.and (Rational.mix y h t).1.over).mono fun _ h => h.1.sum_eq h.2.pos)
      simp [← Finset.mul_sum, this])
    (by rintro (_ | j) -; exacts [(Rational.mix y h t).1, y j])
    (by rintro (_ | j); exacts [tendsto_const_nhds, (tendsto_pi_nhds.1 t j).const_mul c]) (by
      filter_upwards [h, eventually_all.2 fun j => (y j).over] with n h o M m Λ l
      simp [mul_assoc, ← Finset.mul_sum, h.hull_mul (𝓕.term n).rich o m l]) (by
      filter_upwards [(Rational.mix y h t).1.over, eventually_all.2 fun j => (y j).over] with n h o
      rintro (_ | j); exacts [h.source, (o j).source])
  simp only [mul_smul, ← Finset.smul_sum] at this
  exact le_antisymm (by simpa using this 1) (by simpa using this (-1))

theorem Nef.exists_cls (h : Nef ξ) : ∃ X, 𝓕.Rational X ∧ 𝓕.cls X = ξ := by
  induction h with
  | cls X => by_cases r : 𝓕.Rational X; exacts [⟨X, r, rfl⟩, ⟨1, .one, by simp [cls_of_not r]⟩]
  | add _ _ a b =>
    obtain ⟨X, x, rfl⟩ := a
    obtain ⟨Y, y, rfl⟩ := b
    exact ⟨_, x.mul y, cls_mul x y⟩
  | @smul t _ p _ a =>
    obtain ⟨X, x, rfl⟩ := a
    obtain ⟨m, lt⟩ := exists_nat_gt t
    have m0 := p.trans_lt lt
    have y (j) : 𝓕.Rational (![X ^ m, 1] j) := by fin_cases j; exacts [x.pow m, .one]
    obtain ⟨Z, z⟩ := Filter.skolem.1 ((eventually_all.2 fun j => (y j).over).mono fun n o => Sys.exists_isMix (p := ![t / m, 1 - t / m]) (𝓕.term n).packings (fun j => (o j).pos)
      (by simp [div_nonneg p m0.le, div_le_one m0, lt.le]) (by simp))
    exact ⟨Z, (Rational.mix y z tendsto_const_nhds).1, by simp [cls_mix y z tendsto_const_nhds, cls_pow x, smul_smul, div_mul_cancel₀ _ m0.ne']⟩

theorem covers_of_cls_le (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (h : 𝓕.cls X ≤ 𝓕.cls Y) :
    ∀ᶠ k in 𝓕.slow, ∃ Z, (𝓕.scale k).Even Z 0 ∧ 𝓕.Covers ((fun n => Y n ^ k n) * Z) fun n => X n ^ k n := 
  (Order.le_of_cls_le x y h).slow

namespace Order
open Classical Finsupp

variable (𝓕) in
def lift (k : I → ℕ) : ((∀ n, Sys (Ω n)) →₀ ℝ) →ₗ[ℝ] (𝓕.scale k).Cl :=
  linearCombination ℝ fun X => if 𝓕.Rational X then (𝓕.scale k).cls fun n => X n ^ k n else 0

theorem exists_lift (s : Finset (∀ n, Sys (Ω n))) (e : (∀ n, Sys (Ω n)) → ℕ) : ∃ P, 𝓕.Rational P ∧ 𝓕.cls P = ∑ X ∈ s, (e X : ℝ) • 𝓕.cls X ∧
    ∀ᶠ k in 𝓕.slow, (𝓕.scale k).cls (fun n => P n ^ k n) = ∑ X ∈ s, (e X : ℝ) • lift 𝓕 k (single X 1) := by
  let S : AddSubmonoid ((∀ n, Sys (Ω n)) →₀ ℝ) :=
    { carrier := {ξ | ∃ P, 𝓕.Rational P ∧ 𝓕.cls P = 𝓕.clsOf ξ ∧ ∀ᶠ k in 𝓕.slow, (𝓕.scale k).cls (fun n => P n ^ k n) = lift 𝓕 k ξ}
      zero_mem' := ⟨1, .one, by simp, .of_forall fun _ => by simp only [Pi.one_apply, one_pow, map_zero]; exact cls_one⟩
      add_mem' := fun ⟨P, p, a, b⟩ ⟨Q, q, c, d⟩ => ⟨_, p.mul q, by rw [cls_mul p q, a, c, map_add], by
        filter_upwards [b, d, p.slow, q.slow] with k b d p q
        simp only [map_add, ← b, ← d, Pi.mul_apply, mul_pow]
        exact cls_mul p.rational q.rational⟩ }
  obtain ⟨P, h⟩ : ∑ X ∈ s, e X • single X 1 ∈ S := sum_mem fun X _ => nsmul_mem (by
    by_cases x : 𝓕.Rational X
    · exact ⟨X, x, rfl, by simp [lift, x]⟩
    · obtain ⟨P, h⟩ := S.zero_mem
      exact ⟨P, by simpa [lift, x, cls_of_not x] using h⟩) _
  exact ⟨P, by simpa only [map_sum, map_nsmul, Nat.cast_smul_eq_nsmul, cls] using h⟩

theorem lift_nonneg {ξ} (h : 0 ≤ 𝓕.clsOf ξ) : ∀ᶠ k in 𝓕.slow, 0 ≤ lift 𝓕 k ξ := by
  have e : ξ = ∑ X ∈ ξ.support, ξ X • single X 1 := by simp only [smul_single_one]; exact ξ.sum_single.symm
  have near (t : ℝ) : ∃ p q : ℕ, t ≤ p - q ∧ p - q ≤ t + 1 := ⟨⌈t⌉.toNat, (-⌈t⌉).toNat, by
    rw [show (⌈t⌉.toNat - (-⌈t⌉).toNat : ℝ) = ⌈t⌉ from mod_cast Int.toNat_sub_toNat_neg _]
    exact ⟨Int.le_ceil t, (Int.ceil_lt_add_one t).le⟩⟩
  choose p q lo hi using near
  have (m : ℕ) : ∀ᶠ k in 𝓕.slow, 0 ≤ (m + 1 : ℝ) • lift 𝓕 k ξ + ∑ X ∈ ξ.support, lift 𝓕 k (single X 1) := by
    obtain ⟨P, a, b, c⟩ := exists_lift (𝓕 := 𝓕) ξ.support fun X => p ((m + 1) * ξ X)
    obtain ⟨Q, a', b', c'⟩ := exists_lift (𝓕 := 𝓕) ξ.support fun X => q ((m + 1) * ξ X)
    have l : 𝓕.cls Q ≤ 𝓕.cls P := by
      rw [← sub_nonneg, b, b', ← Finset.sum_sub_distrib]
      refine (smul_nonneg (by positivity : (0 : ℝ) ≤ m + 1) (e ▸ h)).trans ?_
      simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, ← sub_smul]
      exact Finset.sum_le_sum fun X _ => smul_le_smul_of_nonneg_right (lo _) (Nef.cls X).nonneg
    filter_upwards [c, c', a.slow, a'.slow, covers_of_cls_le a' a l] with k c c' a a' ⟨Z, z, h⟩
    have h := Covers.cls_le (𝓕 := 𝓕.scale k) h (a.rational.mul z.rational) a'.rational
    rw [cls_mul a.rational z.rational, cls_eq_zero (congrFun z.deg_eq), add_zero, ← sub_nonneg, c, c', ← Finset.sum_sub_distrib] at h
    refine h.trans ?_
    rw [congrArg (lift 𝓕 k) e]
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, ← sub_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun X _ => (smul_le_smul_of_nonneg_right (hi _) ?_).trans (by rw [add_smul, one_smul])
    simp only [lift, linearCombination_single, one_smul]; split; exacts [(Nef.cls _).nonneg, le_rfl]
  filter_upwards [eventually_countable_forall.2 this] with k h
  have n : 0 ≤ ∑ X ∈ ξ.support, lift 𝓕 k (single X 1) := Finset.sum_nonneg fun X _ => by
    simp only [lift, linearCombination_single, one_smul]; split; exacts [(Nef.cls _).nonneg, le_rfl]
  refine le_of_forall_le_add (∑ X ∈ ξ.support, lift 𝓕 k (single X 1)) fun ε e => ?_
  obtain ⟨m, lt⟩ := exists_nat_one_div_lt e
  refine (smul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (m + 1)) (h m)).trans ?_
  rw [smul_add, smul_smul, one_div_mul_cancel (by positivity), one_smul]
  exact add_le_add le_rfl (smul_le_smul_of_nonneg_right lt.le n)

theorem up_clsOf (ξ) : ∀ᶠ k in 𝓕.slow, 𝓕.up k (𝓕.clsOf ξ) = lift 𝓕 k ξ := by
  obtain ⟨η, e, h⟩ : ∃ η, 𝓕.clsOf η = 𝓕.clsOf ξ ∧ ∀ k, 𝓕.up k (𝓕.clsOf ξ) = lift 𝓕 k η :=
    ⟨_, LinearMap.congr_fun (𝓕.clsOf.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 𝓕.clsOf_surjective)).choose_spec _, fun _ => rfl⟩
  filter_upwards [lift_nonneg (𝓕 := 𝓕) (ξ := ξ - η) (by simp [e]), lift_nonneg (𝓕 := 𝓕) (ξ := η - ξ) (by simp [e])] with k a b
  rw [map_sub, sub_nonneg] at a b
  exact (h k).trans (a.antisymm b)

end Order

theorem up_cls (x : 𝓕.Rational X) : ∀ᶠ k in 𝓕.slow, 𝓕.up k (𝓕.cls X) = (𝓕.scale k).cls fun n => X n ^ k n := 
  (Order.up_clsOf (𝓕 := 𝓕) (.single X 1)).mono fun _ h => h.trans (by simp [Order.lift, x])
theorem up_mono (h : ξ ≤ η) : ∀ᶠ k in 𝓕.slow, 𝓕.up k ξ ≤ 𝓕.up k η := by
  obtain ⟨ρ, e⟩ := 𝓕.clsOf_surjective (η - ξ)
  filter_upwards [Order.up_clsOf ρ, Order.lift_nonneg (e ▸ sub_nonneg.2 h)] with k a b
  rwa [← a, e, map_sub, sub_nonneg] at b
theorem Nef.up (h : Nef ξ) : ∀ᶠ k in 𝓕.slow, Nef (𝓕.up k ξ) := by
  obtain ⟨X, x, rfl⟩ := h.exists_cls
  exact (up_cls x).mono fun _ h => h ▸ .cls _

end
end Maass.Varieties
