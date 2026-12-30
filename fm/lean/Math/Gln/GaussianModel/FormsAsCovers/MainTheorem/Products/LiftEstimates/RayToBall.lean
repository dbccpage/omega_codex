import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.RegularOnBall
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.PencilExactness

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Tests.Filtration
open Transport (Same IsAmple)
open Rough (IsFlat HasLengths)

variable {P ι : Type} [Divisors P] {d k : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E : Stage F} {g e : Point} {a δ : ι → Deg H} {Z : E.Sub} {η : ℝ}

namespace Frame

theorem deg_times (j : ℕ) (g n) : F.deg (j • g) n = j • F.deg g n := (AddMonoidHom.mk ⟨(F.deg · n), F.deg_zero n⟩ (F.deg_add · · n)).map_nsmul ..

theorem ample_of_rest (p : 0 < g .rest) (Y : X.Over) (n) : IsAmple (Y.all.rich H) (F.deg g n) := by
  obtain ⟨c, q, l⟩ := F.ample n
  refine ⟨g .rest * c, by positivity, conv (Divisors.add_mem (Divisors.smul_mem (g .rest).cast_nonneg l)
    (F.convex_sub (s := 1) (t := 1) (g := Dir.rest.by (g .rest)) (e := g) (fun i => by cases i <;> simp [NNRat.cast_nonneg]) n)) ?_⟩
  rw [F.deg_by]; change (F.deg g n).1 - _ • H.1 = _; simp only [dir]; push_cast; module

theorem eventually_eventually_of_forall_tendsto {p : ℕ → ι → Prop} (h : ∀ k : ι → ℕ, Tendsto k F.𝒰 atTop → ∀ᶠ n in F.𝒰, p (k n) n) : ∀ᶠ k in atTop, ∀ᶠ n in F.𝒰, p k n := by
  by_contra no
  choose k le bad using frequently_atTop.1 (not_eventually.1 no)
  obtain ⟨f, lim, bad⟩ := F.exists_diagonal fun m => Ultrafilter.eventually_not.2 (bad m)
  obtain ⟨_, x, y⟩ := (bad.and (h _ (tendsto_atTop_mono (le <| f ·) lim))).exists
  exact x y

theorem tiny_smul {t : ι → ℝ} (h : F.Null t) : F.Tiny fun n => t n • F.deg 1 n := fun θ p => (h.eventually (Icc_mem_nhds (neg_neg_of_pos p) p)).mono fun n m =>
  ⟨Rough.convex_of (Rough.convex_smul (F.convex_deg 1 n) (t := θ + t n) (by linarith only [m.1])), Rough.convex_of (Rough.convex_smul (F.convex_deg 1 n) (sub_nonneg.2 m.2))⟩

end Frame

namespace Stage

instance hasLengths (n) : HasLengths (E.M n) := fun a => ⟨Rk_finite (V := (E.M n).obj a) ⊤ ⊥⟩

variable (E) in
theorem isSheaf (n) : Rough.IsSheaf (E.M n) := ⟨E.isTame.plain n, E.isTame.regular n, E.isTame.thick n⟩

theorem le_unit {f : ι → ℝ} {x y} (h : Tendsto (fun n => f n / E.unit n) F.𝒰 (𝓝 x)) (l : x < y) : ∀ᶠ n in F.𝒰, f n ≤ y * E.unit n :=
  (h.eventually_le_const l).mono fun n => (div_le_iff₀ (E.pos n)).1

theorem le_of_unit {f : ι → ℝ} {x y} (h : Tendsto (fun n => f n / E.unit n) F.𝒰 (𝓝 x)) (l : ∀ᶠ n in F.𝒰, f n ≤ y * E.unit n) : x ≤ y :=
  le_of_tendsto h (l.mono fun n => (div_le_iff₀ (E.pos n)).2)

abbrev centralScalars (z : Fin k → E.Scalar e) (n : ι) (j : Fin k) := (E.Y n).all.cen (F.deg e n) ((z j).1 n)

theorem scalarFamily_mem_deg (z : Fin k → E.Scalar e) (n j) : (centralScalars z n j).1 ∈ (E.Y n).all.deg H (F.deg e n) := of_mem ..

theorem tendsto_step (z : Fin k → E.Scalar e) (g) (A N : E.Sub) :
    Tendsto (fun n => Rough.fault (centralScalars z n) (F.deg e n) (GradedSubmodules.step (A n) (N n)) (F.deg g n) / E.unit n) F.𝒰 (𝓝 (fault z g A N)) := by
  have rows (n) : (fun T : Finset (Fin k) => F.deg (g + #T • e) n) = fun T => F.deg g n + #T • F.deg e n := funext fun _ => by rw [F.deg_add, F.deg_times]
  have same {Y : X.Over} (M : Y.Mod H) (z : Fin k → _) {e a b} (h : b = fun T : Finset (Fin k) => a + #T • e) :
      ∑ T, Model.dim M (b T) - 2 * Model.blockRank M b b (fun U T => (Koszul.coef z U T).1) = Rough.fault z e M a := h ▸ rfl
  rw [fault, funext fun n => congrArg (· / E.unit n) (same (GradedSubmodules.step (A n) (N n)) (centralScalars z n) (rows n))]
  have lim {f : ι → ℝ} {C} (h : ∀ᶠ n in F.𝒰, f n ∈ Set.Icc 0 C) : Tendsto f F.𝒰 (𝓝 (limUnder F.𝒰 f)) :=
    tendsto_nhds_limUnder ((isCompact_Icc.ultrafilter_le_nhds' (F.𝒰.map f) (show Set.Icc 0 C ∈ _ from h)).imp fun _ => And.right)
  refine lim (((tendsto_finsetSum univ fun (T : Finset (Fin k)) _ => tendsto_excess₂ (g + #T • e) N A).eventually_le_const (lt_add_one _)).mono fun n l => ⟨?_, le_trans ?_ l⟩)
  · rw [Rough.fault_eq]; exact div_nonneg (Rough.submoduleKoszulLength_nonneg (scalarFamily_mem_deg z n) ..) (E.pos n).le
  have := E.pos n
  grw [Rough.fault_eq, Rough.koszulDefect_le_sum_length, sum_div]
  exact sum_le_sum fun T _ => by rw [term_eq, congrFun (rows n) T, ← dim_step]; rfl

theorem null_shiftDefect_of_isTame (t : F.Tiny δ) (c : ∀ n, IsConvex (δ n).1) : ∃ x : ∀ n, Subring.center ((E.Y n).all.Alg H), (∀ n, (x n).1 ∈ (E.Y n).all.deg H (δ n)) ∧
    ∀ ⦃Z : E.Sub⦄ ⦃g a⦄, Z.IsTame g → g.Pos → F.Near g a → F.Null fun n => Rough.scalarDefect (x n) (δ n) (Z n) (a n) / E.unit n := by
  obtain ⟨x, inv⟩ := E.exists_central c
  refine ⟨fun n => (E.Y n).all.cen (δ n) (x.z n), fun _ => of_mem .., fun Z g a tame p near => ?_⟩
  have := ((tame (a := a + δ) (near.add t).congr).sub (tame near)).add ((x.null_ker t c inv (near.above p) (near.near_below p)).const_mul 2)
  rw [sub_self, mul_zero, add_zero] at this
  exact this.congr fun n => by rw [Rough.scalarDefect, add_div, sub_div, mul_div_assoc]; rfl

theorem eventually_irregularity_le_add {z : ∀ n, Fin k → Subring.center ((E.Y n).all.Alg H)} (deg : ∀ n j, (z n j).1 ∈ (E.Y n).all.deg H (F.deg e n)) (tame : ∀ t, Z.IsTame (g + t)) (p : g.Pos)
    (near : F.Near g a) (pos : 0 < η) : ∀ᶠ n in F.𝒰, Rough.submoduleKoszulLength (z n) (F.deg e n) (Z n) (a n) ≤ Rough.submoduleKoszulLength (z n) (F.deg e n) (Z n) (F.deg g n) + 2 * (η * E.unit n) := by
  have key {a δ} (near : F.Near g a) (t : F.Tiny δ) (c : ∀ n, IsConvex (δ n).1) :
      ∀ᶠ n in F.𝒰, |Rough.submoduleKoszulLength (z n) (F.deg e n) (Z n) (a n + δ n) - Rough.submoduleKoszulLength (z n) (F.deg e n) (Z n) (a n)| ≤ η * E.unit n := by
    obtain ⟨x, -, null⟩ := null_shiftDefect_of_isTame (E := E) t c
    have := tendsto_finsetSum univ fun (T : Finset (Fin k)) _ => null (tame (#T • e)) (p.add _) (near.near_add (F.near_deg _))
    simp only [← sum_div, sum_const_zero, Pi.add_apply, F.deg_times] at this
    exact (le_unit this pos).mono fun n => (Rough.abs_koszulDefect_sub_le_sum_shiftDefect (deg n) ..).trans
  obtain ⟨δ, t, c⟩ := near.exists_convex
  filter_upwards [key near t (c · |>.1), key (F.near_deg g) (t.add near) (c · |>.2)] with n x y
  rw [show F.deg g n + (δ + (a - F.deg g)) n = a n + δ n by simp only [Pi.add_apply, Pi.sub_apply]; abel] at y
  linarith only [abs_le.1 x, abs_le.1 y]

variable [NeZero d]

variable (d) in
theorem exists_along : ∃ C : ℕ, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Frame ι X H} {E : Stage F} {A S : E.Sub} {p e k} (x : Fin k → E.Scalar e) {ξ}, k ≤ d + 1 → 0 ≤ ξ → A ≤ S →
    (∀ i ≤ 4 * C, fault x (p + i • e) A S < ξ) → ∀ᶠ n in F.𝒰, ∀ (𝔸) [Same ((E.Y n).all.axes H) 𝔸], 𝔸.h = F.deg e n →
      Rough.submoduleKoszulLength 𝔸.cen (F.deg e n) (A n) (F.deg (p + (2 * C) • e) n) ≤ Rough.submoduleKoszulLength 𝔸.cen (F.deg e n) (S n) (F.deg (p + (2 * C) • e) n) + C * (ξ * E.unit n) := by
  obtain ⟨C, pass⟩ := (Rough.eventually_isNear d (d + 1)).exists
  refine ⟨C, fun {P ι _ X H F E A S p e k} x ξ few ξ0 le small => ?_⟩
  filter_upwards [(Set.finite_le_nat _).eventually_all.2 fun i l => le_unit (tendsto_step x _ A S) (small i l)] with n small 𝔸 _ eq
  have deg (j) : (𝔸.cen j).1 ∈ (E.Y n).all.deg H (F.deg e n) := eq ▸ 𝔸.mem j
  rw [← Rough.fault_mod deg, ← Rough.fault_mod deg]
  refine (Rough.fault_step (fun a => (hasLengths n a).1) deg (le n) _).2.trans (add_le_add le_rfl (pass (e := fun _ => F.deg e n) (fun _ : Unit => centralScalars x n)
    (fun a => (inferInstance : Rough.Finite' _ ((GradedSubmodules.step (A n) (S n)).obj a)).1) (by simp) (fun _ => few) (fun _ => scalarFamily_mem_deg x n) (F.convex_deg e n)
    (Rough.convex_of (Rough.convex_nsmul (F.convex_deg e n) d) (by rw [Fintype.sum_unique]; module)) (mul_nonneg ξ0 (E.pos n).le) ?_ 𝔸 eq _ rfl))
  rintro _ ⟨j, l, rfl⟩ i m _
  replace m := abs_le.1 (m ()); rw [abs_le] at l
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (a := 2 * C + j + i ()) (by omega)
  refine le_trans (le_of_eq (congrArg _ ?_)) (small t (show t ≤ _ by omega))
  simp only [F.deg_add, F.deg_times, Fintype.sum_unique]; rw [← natCast_zsmul _ t, ← ht]; module

variable (d) in
theorem exists_ball (J R : ℕ) : ∃ Λ : ℕ, ∃ C ≥ (0 : ℝ), ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Frame ι X H} {E : Stage F} {A : E.Sub} {p e s : Point} {ξ ε c}
    {x : ∀ n, Fin (d + 1) → Subring.center ((E.Y n).all.Alg H)} (y : Fin 2 → E.Scalar s), (∀ n j, (x n j).1 ∈ (E.Y n).all.deg H (F.deg e n)) → 0 < ξ → p.Pos → 0 < (J • e + s) .rest →
    (∀ t, A.IsTame (p + t) ∧ fault y (p + t) ⊥ A = 0) → (∀ i ≤ 2 * Λ, ∀ j ≤ 2 * Λ, ∀ᶠ n in F.𝒰, Rough.submoduleKoszulLength (x n) (F.deg e n) (A n) (F.deg (p + (i • e + j • s)) n) ≤ ξ * E.unit n) →
    F.Tiny ε → (∀ n, IsConvex (ε n).1) → F.Near (p + Λ • (e + s)) c → ∀ᶠ n in F.𝒰, IsFlat (A n) (F.deg (J • e + s) n + ε n) (c n) R (C * (ξ * E.unit n)) := by
  obtain ⟨C, pass⟩ := (Rough.eventually_isNear d (J + d + 3)).exists
  obtain ⟨N, D, one, flat⟩ := Rough.exists_flat d R
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = (N + C) * (J + 1) + C := ⟨_, rfl⟩
  refine ⟨Λ, D * C * 3, by positivity, fun {P ι _ X H F E A p e s ξ ε c x} y deg ξ0 pos rest tame small tiny cv near => ?_⟩
  obtain ⟨u, mem, null⟩ := null_shiftDefect_of_isTame (E := E) tiny cv
  let f (n) : Fin 3 → Rough.Family ((E.Y n).all.deg H) := ![⟨x n, _, deg n⟩, ⟨_, _, scalarFamily_mem_deg y n⟩, ⟨fun _ : Fin 1 => u n, _, fun _ => mem n⟩]
  have key (i : Fin 3 → ℤ) (m : i ∈ Fintype.piFinset fun _ => Icc (-Λ : ℤ) Λ) : ∀ᶠ n in F.𝒰, ∀ ⦃a⦄, c n + i 0 • F.deg e n + i 1 • F.deg s n + i 2 • ε n = a →
      IsConvex a.1 ∧ ∀ l, Rough.submoduleKoszulLength (f n l).z (f n l).e (A n) a ≤ 3 * (ξ * E.unit n) := by
    simp only [Fintype.mem_piFinset, mem_Icc] at m
    choose t ht using fun l => Int.eq_ofNat_of_zero_le (a := i l + Λ) (by linarith only [(m l).1])
    have le (l) : t l ≤ 2 * Λ := by have := ht l; have := m l; omega
    have row : F.Near (p + (t 0 • e + t 1 • s)) fun n => c n + i 0 • F.deg e n + i 1 • F.deg s n + i 2 • ε n := (near.add ((tiny.nsmul (t 2)).add (tiny.nsmul Λ).neg)).congr fun n => by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, F.deg_add, F.deg_times, fun l => eq_sub_of_add_eq (ht l)]; module
    have later (o) : A.IsTame (p + (t 0 • e + t 1 • s) + o) := (add_assoc p _ o).symm ▸ (tame _).1
    filter_upwards [(row.above (pos.add _)).isConvex, small _ (le 0) _ (le 1), eventually_irregularity_le_add deg later (pos.add _) row ξ0, eventually_irregularity_le_add (scalarFamily_mem_deg y) later (pos.add _) row ξ0,
      le_unit (tendsto_step y _ ⊥ A) ((tame (t 0 • e + t 1 • s)).2.trans_lt ξ0), le_unit (null (tame _).1 (pos.add _) row) (mul_pos three_pos ξ0)] with n convex h₀ h₁ h₂ h₃ h₄
    rintro _ rfl
    have step := le_of_abs_le (Rough.fault_step (fun a => (hasLengths n a).1) (scalarFamily_mem_deg y n) (bot_le (a := A n)) (F.deg (p + (t 0 • e + t 1 • s)) n)).1
    rw [Rough.fault_mod (scalarFamily_mem_deg y n), Rough.fault_mod (Z := (⊥ : GradedSubmodules (E.M n))) (scalarFamily_mem_deg y n), Rough.submoduleKoszulLength_bot, sub_nonpos] at step
    refine ⟨convex, fun l => ?_⟩
    fin_cases l
    exacts [h₁.trans (by linarith only [h₀]), h₂.trans (by linarith only [step.trans h₃]), (Rough.koszulDefect_single_le_shiftDefect ..).trans (h₄.trans (mul_assoc ..).le)]
  filter_upwards [(eventually_all_finset _).2 key] with n key
  have am : IsAmple ((E.Y n).all.rich H) (F.deg (J • e + s) n + ε n) := (F.ample_of_rest rest _ n).add (show ε n ∈ _ from cv n)
  have row {j : ℤ} {i : Fin 3 → ℤ} {a} (l : |j| ≤ N + C) (m : ∀ l, |i l| ≤ C) (eq : a = c n + j • (F.deg (J • e + s) n + ε n) + ∑ l, i l • (f n l).e) :=
    key (fun l => j * ![(J : ℤ), 1, 1] l + i l) (Fintype.mem_piFinset.2 fun t => mem_Icc.2 (abs_le.1 (by
      grw [abs_add_le, abs_mul, l, m, hΛ, show |![(J : ℤ), 1, 1] t| ≤ J + 1 by fin_cases t <;> simp]; simp))) (a := a) (by
      rw [eq, Fin.sum_univ_three]; simp only [F.deg_add, F.deg_times, f, Matrix.cons_val]; module)
  have := E.pos n
  refine (flat am.axes (E.isSheaf n) am (row (j := -N) (i := 0) (by simp) (by simp) (by simp only [Pi.zero_apply, zero_smul, sum_const_zero, IsAmple.axes_h]; module)).1 (δ := C * (3 * (ξ * E.unit n))) ?_).mono (le_of_eq (by ring))
  rintro _ ⟨j, l, rfl⟩
  refine Rough.isNear_iff.1 (pass (M := GradedSubmodules.mod (A n)) (e := (f n · |>.e)) (f n · |>.z) (fun a => (inferInstance : Rough.Finite' _ ((GradedSubmodules.mod (A n)).obj a)).1) (by simp)
    (fun l => by fin_cases l <;> simp [f] <;> omega) (f n · |>.deg) am.cv (Rough.convex_add (Rough.convex_nsmul (F.convex_deg e n) (d + 3))
      (Rough.convex_nsmul (Rough.convex_add (F.convex_deg s n) (cv n) rfl) (J + d + 2)) (by rw [Fin.sum_univ_three]; simp only [F.deg_add, F.deg_times, f, Matrix.cons_val]; module))
    (by positivity) ?_) am.axes rfl _ rfl
  rintro _ ⟨j', l', rfl⟩ i m t
  rw [Rough.fault_mod (f n t).deg]
  exact (row (j := j + j') (by grw [abs_add_le, l, l']) m (by rw [IsAmple.axes_h]; module)).2 t

variable (d) in
theorem exists_source (J R : ℕ) : ∃ Λ : ℕ, ∃ C ≥ (0 : ℝ), ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Frame ι X H} {E : Stage F} {A S : E.Sub} {p e s : Point} {k ξ}
    (x : Fin k → E.Scalar e) (y : Fin 2 → E.Scalar s), k ≤ d + 1 → 0 < ξ → p.Pos → 0 < e .rest → 0 < J → A ≤ S → (∀ n g, Rough.IsNear (GradedSubmodules.mod (S n)) (F.deg e n) {F.deg g n} 0) →
    (∀ t, A.IsTame (p + t) ∧ fault y (p + t) ⊥ A = 0) → (∀ i ≤ 2 * Λ, ∀ j ≤ 2 * Λ, fault x (p + (i • e + j • s)) A S ≤ ξ) → ∀ j : ℕ, ∀ᶠ k : ℕ in atTop, ∀ᶠ n in F.𝒰,
      letI ε := (k + 1 : ℝ)⁻¹ • F.deg 1 n; IsFlat (A n) (F.deg (J • e + s) n + ε) (F.deg (p + Λ • (e + s)) n + j • ε) R (C * ξ * E.unit n) := by
  obtain ⟨C, along⟩ := exists_along d
  obtain ⟨Λ, D, D0, ball⟩ := exists_ball d J R
  refine ⟨Λ + 2 * C, D * (2 * (C + 1)), by positivity, fun {P ι _ X H F E A S p e s k ξ} x y few ξ0 pos rest J0 le reg tame small j => F.eventually_eventually_of_forall_tendsto fun k lim => ?_⟩
  have tiny := F.tiny_smul (t := fun n => (k n + 1 : ℝ)⁻¹) (by simpa [Function.comp_def] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp lim)
  have am (n) := F.ample_of_rest rest (E.Y n) n
  refine (ball (A := A) (e := e) (p := p + (2 * C) • (e + s)) (ξ := 2 * (C + 1) * ξ) (x := fun n => (am n).axes.cen) (c := fun n => F.deg (p + (Λ + 2 * C) • (e + s)) n + j • _) y
    (fun n => (am n).axes.mem) (by positivity) (pos.add _) (add_pos_of_left (nsmul_pos rest J0.ne') _) (fun t => (add_assoc p _ t).symm ▸ tame _) (fun i l j m => ?_) tiny
    (fun n => Rough.convex_smul (F.convex_deg 1 n) (by positivity)) ((tiny.nsmul j).congr fun n => ?_)).mono fun n h => h.mono (le_of_eq (by ring))
  · filter_upwards [along (p := p + (i • e + (j + 2 * C) • s)) (ξ := 2 * ξ) x few (by positivity) le fun t u =>
      (congrArg (fault x · A S) (by module)).trans_lt ((small (i + t) (by omega) (j + 2 * C) (by omega)).trans_lt (by linarith only [ξ0]))] with n h
    rw [show p + (2 * C) • (e + s) + (i • e + j • s) = p + (i • e + (j + 2 * C) • s) + (2 * C) • e by module]
    exact (h (am n).axes rfl).trans ((add_le_add (Rough.isNear_iff.1 (reg n _) (am n).axes rfl _ rfl) le_rfl).trans (by linarith only [mul_pos ξ0 (E.pos n)]))
  · simp only [Pi.sub_apply, Pi.smul_apply, F.deg_add, F.deg_times]; module

end Stage

end FormsAsCovers.Summit.Products.Lat
