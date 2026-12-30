import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.TestFunctionals.RowsAboveInterval

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union Tests.Filtration
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E : Stage F} {w g o : Point} {η : ℝ} {x : ℕ × ι}

namespace Frame

variable (F)

theorem eventually_𝒱 {p : ℕ × ι → Prop} (h : ∀ᶠ k in atTop, ∀ᶠ n in F.𝒰, p (k, n)) : ∀ᶠ x in F.𝒱, p x := Nat.hyperfilter_le_atTop h

theorem tendsto_𝒱 : Tendsto Prod.snd (F.𝒱 : Filter (ℕ × ι)) F.𝒰 := fun _ h => F.eventually_𝒱 (.of_forall fun _ => h)

abbrev step (w : Point) (x : ℕ × ι) : Deg H := F.deg (w + reciprocalStep x.1) x.2

def Slight (x : ℕ × ι) (s : Deg H) : Prop := IsConvex (F.deg (reciprocalStep x.1) x.2 + s).1 ∧ IsConvex (F.deg (reciprocalStep x.1) x.2 - s).1

theorem slight_zero (x) : F.Slight x 0 := by simpa [Slight] using F.convex_deg ..

theorem deg_eq_inv_smul_deg_one (k n) : F.deg (reciprocalStep k) n = (k + 1 : ℝ)⁻¹ • F.deg 1 n := by simp [deg, reciprocalStep, Finset.smul_sum]

theorem deg_nsmul (j : ℕ) (g n) : F.deg (j • g) n = j • F.deg g n := by
  rw [← Nat.cast_smul_eq_nsmul ℚ≥0, F.deg_smul, NNRat.cast_natCast, Nat.cast_smul_eq_nsmul]

theorem axis_le {j} (n : w (F.axis j).i ≠ 0) : (F.axis j).r + 1 ≤ F.span w := by
  have h : j = 1 → F.others w = F.r₂ := by rintro rfl; exact ite_eq_right n
  clear n; fin_cases j <;> simp [axis, span] at h ⊢ <;> omega

theorem axis_injective : Function.Injective (F.axis · |>.i) := fun i j => by fin_cases i <;> fin_cases j <;> simp [axis]

variable [NeZero d]

def width (w : Point) (x : ℕ × ι) : ℚ≥0 × ι := ((2 * F.centre w + 1) / (x.1 + 1), x.2)

theorem tendsto_width (w) : Tendsto (F.width w) F.𝒱 F.narrow := fun _ h => F.eventually_𝒱 <| by
  obtain ⟨c, p, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (eventually_curry_iff.1 h)
  obtain ⟨m, l⟩ := exists_nat_ge ((2 * F.centre w + 1) / c)
  exact (eventually_ge_atTop m).mono fun k q => h (a := (2 * F.centre w + 1) / (k + 1)) ⟨by positivity, (div_le_comm₀ (by positivity) p).2 (l.trans (mod_cast q.trans k.le_succ))⟩

variable {F}

theorem Slight.within {s} (h : F.Slight x s) {j : ℕ} (p : 1 ≤ j) (l : j ≤ 2 * F.centre w) : F.Within (F.width w x) (j • F.deg (reciprocalStep x.1) x.2 + s) :=
  ⟨conv (Divisors.add_mem h.1 (Divisors.smul_mem (c := j - 1) (by simpa) (F.convex_deg (reciprocalStep x.1) x.2))) (by push_cast; module),
    conv (Divisors.add_mem h.2 (Divisors.smul_mem (c := 2 * F.centre w - j) (sub_nonneg.2 (mod_cast l)) (F.convex_deg (reciprocalStep x.1) x.2))) (by
      simp only [width, F.deg_eq_inv_smul_deg_one]; push_cast; module)⟩

omit [NeZero d] in
theorem mem_grid {m : ℕ} : (o ∈ Fintype.piFinset fun i => (Finset.range (m + 1)).image fun j : ℕ => j * w i) ↔ ∀ i, ∃ j ≤ m, j * w i = o i := by simp

theorem add_mem_wideBox (h : o ∈ F.box w) (i : Dir) {k : ℕ} (l : k ≤ F.span w) : o + k • i.by (w i) ∈ F.wideBox w := mem_grid.2 fun i' =>
  let ⟨j, a, e⟩ := mem_grid.1 h i'
  if n : i' = i then ⟨j + k, by omega, by simp [← e, ← n, add_mul]⟩ else ⟨j, by omega, by simp [e, n]⟩

theorem box_subset (h : o ∈ F.box w) : o ∈ F.wideBox w := by simpa using add_mem_wideBox h .one (Nat.zero_le _)

theorem of_mem_ray {a} (h : a ∈ Rough.ray (F.step w x) (F.centre w • F.step w x) (half d)) :
    ∃ o ∈ F.wideBox w, ∃ j : Fin (2 * F.centre w + 1), letI e := F.deg (j.1 • reciprocalStep x.1) x.2; F.Within (F.width w x) e ∧ ∀ g, a + F.deg g x.2 = F.deg (g + o) x.2 + e := by
  obtain ⟨i, l, rfl⟩ := h
  rw [abs_le] at l
  have := centre.eq_1 F w
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, j - F.centre w = i := ⟨(F.centre w + i).toNat, by omega⟩
  exact ⟨j • w, mem_grid.2 fun _ => ⟨j, by omega, by simp⟩, ⟨j, by omega⟩, by simpa only [add_zero, F.deg_nsmul] using (F.slight_zero x).within (w := w) (j := j) (by omega) (by omega),
    fun g => by simp only [step, F.deg_add, F.deg_nsmul]; module⟩

variable (F) in
def nearCostConst₂ (w : Point) : ℕ := F.margin w * (5 * 2 ^ F.span w + 6) + 8

variable (F) in
def irregularityLipschitzConstantCost (w : Point) : ℕ := (2 * F.centre w + 1) ^ Fintype.card Dir * (4 * (2 ^ F.span w * 2))

theorem le_nearCostConst₂ (w) : (8 : ℝ) ≤ F.nearCostConst₂ w := mod_cast Nat.le_add_left ..

end Frame

namespace Stage

variable [NeZero d] {Z Z' : E.Sub}

theorem sum_jump_le_defect : ∑ o ∈ F.wideBox w, jump (g + o) Z ≤ quotientIrregularity w g Z := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => fault_nonneg ..)

theorem jump_le_jumps (m : o ∈ F.wideBox w) : jump (g + o) Z ≤ ∑ o ∈ F.wideBox w, jump (g + o) Z := Finset.single_le_sum (fun o _ => jump_nonneg (g + o) Z) m

theorem quotientIrregularity_nonneg : 0 ≤ quotientIrregularity w g Z := (Finset.sum_nonneg fun _ _ => jump_nonneg ..).trans sum_jump_le_defect

theorem jump_le_defect (m : o ∈ F.wideBox w) : jump (g + o) Z ≤ quotientIrregularity w g Z := (jump_le_jumps m).trans sum_jump_le_defect

theorem fault_le_defect (m : o ∈ F.box w) {j} (n : w (F.axis j).i ≠ 0) : fault (E.vertex (F.axis j) (w (F.axis j).i)) (g + o) Z ⊤ ≤ quotientIrregularity w g Z :=
  le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => jump_nonneg ..) <| le_trans (by
    exact Finset.single_le_sum (fun j _ => fault_nonneg (g + o) Z (F.axis j) (w (F.axis j).i)) (by simpa))
      (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => fault_nonneg ..) m)

theorem apart_nonneg : 0 ≤ apart w g Z Z' := Finset.sum_nonneg fun _ _ => gap_nonneg ..

theorem apart_comm (w g) (Z Z' : E.Sub) : apart w g Z Z' = apart w g Z' Z := Finset.sum_congr rfl fun _ _ => gap_comm ..

theorem gap_le_apart (m : o ∈ F.wideBox w) : gap (g + o) (.principal Z) (.principal Z') ≤ apart w g Z Z' := Finset.single_le_sum (fun o _ => gap_nonneg (g + o) ..) m

theorem excess_principal_le_apart (m : o ∈ F.wideBox w) : exc (g + o) (.principal Z') (.principal Z) ≤ apart w g Z Z' := (le_add_of_nonneg_left (excess_nonneg₃ ..)).trans (gap_le_apart m)

omit [NeZero d] in
theorem card_le_span {j} (n : w (F.axis j).i ≠ 0) (T : Finset (Fin ((F.axis j).r + 1))) : T.card ≤ F.span w := T.card_le_univ.trans (by simpa using F.axis_le n)

omit [NeZero d] in
theorem sum_le_span {j} (n : w (F.axis j).i ≠ 0) {f : Finset (Fin ((F.axis j).r + 1)) → ℝ} {r} (z : 0 ≤ r) (h : ∀ T, f T ≤ r) : ∑ T, f T ≤ 2 ^ F.span w * r :=
  (Finset.sum_le_card_nsmul _ _ _ fun T _ => h T).trans (by simp; gcongr; exacts [one_le_two, F.axis_le n])

theorem irregularity_le_add_apart (w g) (Z Z' : E.Sub) : quotientIrregularity w g Z' ≤ quotientIrregularity w g Z + F.irregularityLipschitzConstantCost w * apart w g Z Z' + ∑ o ∈ F.wideBox w, jump (g + o) Z' := by
  have z := apart_nonneg (w := w) (g := g) (Z := Z) (Z' := Z')
  have := Finset.sum_le_sum fun o (m : o ∈ F.box w) => Finset.sum_le_sum (s := {j | w (F.axis j).i ≠ 0}) fun j n => (fault_le (g + o) Z Z' (F.axis j) (w (F.axis j).i)).trans
    (add_le_add le_rfl (sum_le_span (r := 2 * apart w g Z Z') (Finset.mem_filter.1 n).2 (by positivity) fun T => by rw [add_assoc]; gcongr; exact gap_le_apart (F.add_mem_wideBox m _ (card_le_span (Finset.mem_filter.1 n).2 T))))
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at this
  have c : ((F.box w).card * (Finset.card {j | w (F.axis j).i ≠ 0} * (2 ^ F.span w * 2)) : ℝ) ≤ F.irregularityLipschitzConstantCost w := mod_cast
    Nat.mul_le_mul ((Fintype.card_piFinset _).trans_le (Finset.prod_le_pow_card _ _ _ fun _ _ => Finset.card_image_le.trans (by simp)))
      (Nat.mul_le_mul_right _ (Finset.card_le_univ _))
  simp only [quotientIrregularity]; linarith [mul_le_mul_of_nonneg_right c z, Finset.sum_nonneg fun o (_ : o ∈ F.wideBox w) => jump_nonneg (g + o) Z]

theorem eventually_isNear (plain : w .round = 0 ∧ w .rest = 0) (g) (Z : E.Sub) (p : 0 < η) : ∀ᶠ x in F.𝒱, ∀ ⦃s r⦄, F.Slight x s → quotientIrregularity w g Z + η ≤ r →
    Rough.IsNear (GradedSubmodules.mod (GradedSubmodules.twist (Z x.2) (F.deg g x.2))) (F.step w x) (Rough.ray (F.step w x) (F.centre w • F.step w x + s) (half d)) (F.nearCostConst₂ w * r * E.unit x.2) := by
  refine ((F.tendsto_width w).eventually ((F.box w).eventually_all.2 fun o _ => (narrow_single (g + o) Z p).and
    (eventually_all.2 fun j => narrow_fault (g + o) Z (F.axis j) (w (F.axis j).i) p))).mono ?_
  rintro x h s r slight le 𝔸 _ deg _ ⟨i, l, rfl⟩
  obtain ⟨z, mem, inv⟩ := (E.Y x.2).exists_central (F.convex_deg (reciprocalStep x.1) x.2)
  let J := {j // w (F.axis j).i ≠ 0}
  let v (j : J) := (F.axis j).i.by (w (F.axis j).i)
  let e (l : Option J) := F.deg (l.elim (reciprocalStep x.1) v) x.2
  have coord (q : J → ℕ) i : (w i = 0 ∧ (∑ j, q j • v j) i = 0) ∨ ∃ j, (∑ j, q j • v j) i = q j * w i := by
    by_cases n : w i = 0
    · exact .inl ⟨n, (Finset.sum_apply ..).trans (Finset.sum_eq_zero fun j _ => by simp [v, Pi.single_eq_of_ne fun e : i = (F.axis j).i => j.2 (e ▸ n)])⟩
    obtain ⟨j, rfl⟩ : ∃ j, (F.axis j).i = i := by cases i; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, (n plain.1).elim, (n plain.2).elim]
    exact .inr ⟨⟨j, n⟩, (Finset.sum_apply ..).trans ((Fintype.sum_eq_single (⟨j, n⟩ : J) fun k h => by
      simp [v, Pi.single_eq_of_ne' fun e => h (Subtype.ext (F.axis_injective e))]).trans (by simp [v]))⟩
  have sum (q : Option J → ℕ) : ∑ l, q l • e l = q none • F.deg (reciprocalStep x.1) x.2 + F.deg (∑ j, q (some j) • v j) x.2 :=
    (Fintype.sum_option _).trans (congrArg _ ((Finset.sum_congr rfl fun _ _ => (F.deg_nsmul ..).symm).trans (map_sum (AddMonoidHom.mk' (F.deg · x.2) (F.deg_add · · _)) ..).symm))
  have whole : ∑ l, e l = F.step w x := by
    have := sum 1
    rw [show ∑ j, (1 : Option J → ℕ) (some j) • v j = w from funext fun i => by obtain k | ⟨_, k⟩ := coord 1 i; exacts [k.2.trans k.1.symm, k.trans (by simp)]] at this
    simpa [F.deg_add, add_comm] using this
  have u := E.pos x.2
  have f := quotientIrregularity_nonneg (w := w) (g := g) (Z := Z)
  have pos : 0 < r := by linarith
  refine ((Rough.eventually_isNear d (F.span w)).exists.choose_spec (M := GradedSubmodules.mod (GradedSubmodules.twist (Z x.2) (F.deg g x.2))) (e := e) (k := fun l => l.elim 1 fun j => (F.axis j).r + 1)
    (δ := (5 * 2 ^ F.span w + 6) * r * E.unit x.2) (fun | none, _ => (E.Y x.2).all.cen (e none) z | some j, k => (E.Y x.2).all.cen (e j) ((E.vertex (F.axis j) (w (F.axis j).i) k).1 x.2))
    (fun _ => (Rk.top_bot_subtype _).trans_ne (Rk_finite _ _)) (by have := Fintype.card_subtype_le fun j => w (F.axis j).i ≠ 0; simp [Frame.span, J] at this ⊢; omega)
    (fun | none => by simp [Frame.span] | some j => F.axis_le j.2) (fun | none, _ | some _, _ => of_mem ..) (F.convex_deg ..)
    (conv (Divisors.smul_mem (c := F.r₁ + F.others w + 4) (by positivity) (F.convex_deg (w + reciprocalStep x.1) x.2)) (by rw [whole, Frame.span]; push_cast; module))
    (by positivity) ?_ 𝔸 deg _ rfl).trans (by rw [← Frame.margin, Frame.nearCostConst₂]; push_cast; linarith [mul_pos pos u])
  rintro _ ⟨i', l', rfl⟩ n small k
  change |i'| ≤ (F.margin w : ℤ) at l'
  change ∀ k, |n k| ≤ (F.margin w : ℤ) at small
  simp only [abs_le] at l l' small
  have := Frame.centre.eq_1 F w
  choose q low high eq using fun k => show ∃ q : ℕ, 1 ≤ q ∧ q < 2 * F.centre w ∧ n k = q - (F.centre w + i + i') from
    ⟨(F.centre w + i + i' + n k).toNat, by have := small k; omega⟩
  have box : ∑ j, q (some j) • v j ∈ F.box w := Frame.mem_grid.2 fun i => by
    obtain k | ⟨j, k⟩ := coord (q <| some ·) i; exacts [⟨0, by omega, by rw [k.2]; simp⟩, ⟨_, (high j).le, k.symm⟩]
  have row : F.centre w • F.step w x + s + i • F.step w x + i' • F.step w x + ∑ l, n l • e l + F.deg g x.2 =
      F.deg (g + ∑ j, q (some j) • v j) x.2 + (q none • F.deg (reciprocalStep x.1) x.2 + s) := by
    simp only [eq, sub_smul, natCast_zsmul, Finset.sum_sub_distrib, ← Finset.smul_sum, whole, sum, F.deg_add g]; module
  have one : (1 : ℝ) ≤ 2 ^ F.span w := one_le_pow₀ one_le_two
  cases k with
  | none =>
    refine ((h _ box).1 (slight.within (low _) (high _).le) (by simpa only [one_nsmul, add_zero] using (F.slight_zero x).within (w := w) le_rfl (by omega))
      (by rw [add_right_comm, ← succ_nsmul]; exact slight.within (by omega) (high _)) mem inv row).trans (mul_le_mul_of_nonneg_right ?_ u.le)
    nlinarith [jump_le_defect (g := g) (Z := Z) (F.box_subset box)]
  | some j =>
    refine ((h _ box).2 j (slight.within (low _) (high _).le) row).trans (mul_le_mul_of_nonneg_right ((add_le_add le_rfl (sum_le_span (r := 5 * r) j.2 (by positivity) fun T => ?_)).trans ?_) u.le)
    · rw [add_assoc]; linarith [jump_le_defect (g := g) (Z := Z) (F.add_mem_wideBox box (F.axis j).i (card_le_span j.2 T))]
    · linarith [fault_le_defect (g := g) (Z := Z) box j.2]

end Stage

end FormsAsCovers.Summit.Products.Lat
