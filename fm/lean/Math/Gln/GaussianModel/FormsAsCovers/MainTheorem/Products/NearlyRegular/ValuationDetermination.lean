import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ComplexValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.FixedStepRegularity

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Finset Transport GenericFibreTheory.Rational Filter
open Transport.Frame (rowModuleFunctor rowsOf irreg)
open Robustness.Ranks (side hasSum_side)
open Language.Thick (coh)
open Hall.Angles.Ordinary (Datum action)
open scoped NNReal

section

variable {G B S K V : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {r c c' n : ℕ} {𝔸 𝔹 : Axes 𝒜 r}
  {M N : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {β : Budget G} {ν : ℝ≥0} [AddCommGroup V] [Module ℝ V] {p : G → V} {X Y Z : 𝔹.Mod Kᵐᵒᵖ} {Γ : Set G} {δ x : ℝ}

theorem len_le_side {J : Set ℤ} {j} (m : j ∈ J) (X : 𝔹.Mod Kᵐᵒᵖ) (a) : RamanujanBound.len ((coh j X).obj a) ≤ side J X a :=
  (Set.indicator_of_mem m fun j => RamanujanBound.len ((coh j X).obj a)).ge.trans (le_hasSum (hasSum_side J X a) j fun _ _ => Set.indicator_nonneg (by simp) _)

theorem side_le (t : IsExt X Y Z) (o m : ℤ) (a) : max (side {o}ᶜ X a) (side {o}ᶜ Z a) ≤ side {o}ᶜ Y a + side {m}ᶜ X a + side {m}ᶜ Z a := by
  have pos J (X : 𝔹.Mod Kᵐᵒᵖ) : 0 ≤ side J X a := Robustness.Ranks.side_nonneg
  rcases eq_or_ne m o with rfl | n
  · exact max_le (by linarith [pos {m}ᶜ Y, pos {m}ᶜ Z]) (by linarith [pos {m}ᶜ Y, pos {m}ᶜ X])
  have le (X : 𝔹.Mod Kᵐᵒᵖ) : side {o}ᶜ X a ≤ side {m}ᶜ X a + RamanujanBound.len ((coh m X).obj a) := hasSum_le (fun j =>
    (Set.indicator_le_self' (by simp) j).trans (by by_cases e : j = m <;> simp [e])) (hasSum_side ..) ((hasSum_side {m}ᶜ X a).add (hasSum_ite_eq m _))
  have u := len_coh_le t.inv m a; have w := len_coh_le t.rot m a
  rw [len_coh_shift] at u w
  have := len_le_side (J := {o}ᶜ) n Y a
  exact max_le (by linarith [le X, len_le_side (J := {m}ᶜ) (j := m + -1) (by simp) Z a]) (by linarith [le Z, len_le_side (J := {m}ᶜ) (j := m + 1) (by simp) X a])

theorem isExt_apply (U : Ordinary 𝒜) (t : IsExt X Y Z) : IsExt (U.apply X) (U.apply Y) (U.apply Z) := by
  induction U generalizing X Y Z with
  | nil => exact t
  | cons x _ ih => exact ih (onMod_nine x.hom t)

theorem Balls.sum (b : Balls V) {ι : Type} {s : Finset ι} {x : ι → ℝ} {v : ι → V} (h : ∀ i ∈ s, b.Has (x i) (v i)) : b.Has (∑ i ∈ s, x i) (∑ i ∈ s, v i) := by
  induction s using cons_induction with
  | empty => exact b.zero
  | cons i s _ ih => rw [forall_mem_cons] at h; simpa only [sum_cons] using b.add h.1 (ih h.2)

theorem twisting_eq {P : Polynomial ℝ} (l : P.natDegree < n) (h o : G) : twisting V h P p o = ∑ j ∈ range n, P.coeff j • p (o + j • h) := by
  conv_lhs => rw [P.as_sum_range' n l]
  simp [-map_pow, ← Polynomial.smul_X_eq_monomial, twisting_pow]

theorem Balls.twisting (b : Balls V) {P : Polynomial ℝ} {h : G} (l : P.natDegree < n) (k : ∀ j < n, b.Has x (p (j • h))) :
    b.Has ((∑ j ∈ range n, |P.coeff j|) * x) (twisting V h P p 0) := by
  rw [twisting_eq l, sum_mul]; exact b.sum fun j m => b.smul _ (by simpa using k j (mem_range.1 m))

def Valuation.valued (v : Valuation 𝔸 M Γ β.δ c V) (sub : β.Γ 0 ⊆ Γ) (l : c ≤ c') (ok : β.Allows 𝔸.h) (big : 2 * r + 5 ≤ c')
    (exact : ∀ a ∈ β.Γ 0, submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : GradedSubmodules M) a = 0) : Valued 𝔸 M β c' V :=
  have s {o} : around 𝔸.h o c ⊆ around 𝔸.h o c' := fun _ ⟨j, _, e⟩ => ⟨j, by omega, e⟩
  ⟨⟨v.toBalls, v.u, fun d m n p q h => v.compare d (sub m) (sub n) p q ⟨h.le, h.maps, (h.src · <| s ·), (h.tgt · <| s ·), (h.coker · <| s ·), (h.size · <| s ·)⟩,
    fun n _ _ _ m p h => v.pow n (sub m) p (h · <| s ·)⟩, ok, big, exact⟩

def Valuation.trivial : Valuation 𝔸 M Γ δ c ℝ := ⟨⟨fun _ _ => True, by simp, by simp, by simp, by simp⟩, fun _ => 0, by simp, by simp⟩

def Valuation.prod (v w : Valuation 𝔸 M Γ δ c V) : Valuation 𝔸 M Γ δ c (V × V) :=
  ⟨⟨fun x p => v.Has x p.1 ∧ w.Has x p.2, fun h l => ⟨v.mono h.1 l, w.mono h.2 l⟩, ⟨v.zero, w.zero⟩, fun h k => ⟨v.add h.1 k.1, w.add h.2 k.2⟩,
    fun t h => ⟨v.smul t h.1, w.smul t h.2⟩⟩, fun Z o => (v.u Z o, w.u Z o), fun d m n p q h => ⟨v.compare d m n p q h, w.compare d m n p q h⟩,
    fun n _ _ _ m p h => ⟨v.pow n m p h, w.pow n m p h⟩⟩

abbrev Span.of [HasLengths M] (f : M ⟶ N) : Span M N := ⟨tuple fun _ : Unit => 𝟙 M, f⟩

variable [Module ℝ G] (A : Language.Rich 𝔹)

variable {A} in
theorem twisting_chi {h : G} (nef : h ∈ A.nef) (X : 𝔹.Mod Kᵐᵒᵖ) : twisting ℝ h ((.X - .C 1) ^ (r + 1)) X.obj.chi = 0 := by
  refine .trans ?_ (Transport.Frame.op_chi nef X)
  generalize r + 1 = n, X.obj.chi = p
  induction n generalizing p with
  | zero => simp
  | succ n ih => rw [pow_succ, map_mul, map_mul, Module.End.mul_apply, ih]; exact congrArg _ (by simp [twisting, Transport.Frame.op]; rfl)

structure IsTiny (𝔸 : Axes 𝒜 r) {O : 𝔹.Mod Kᵐᵒᵖ} (s : Span M (rowsOf O)) (Q : 𝔹.Mod Kᵐᵒᵖ) (W : ℕ) (C μ η : ℝ) (q : ℕ → ℝ) : Prop where
  pos : 0 < μ
  card : Fintype.card s.κ ≤ C * μ
  coeff : ∑ j ∈ range (r + 1), |q j| ≤ C
  chi (a) : ∑ j ∈ range (r + 1), q j * O.obj.chi (a + j • 𝔸.h) = μ * Q.obj.chi a
  near ⦃a⦄ : Dom A ((W : ℝ) • 𝔸.h) a → ∀ x ∈ [submoduleKoszulLength 𝔸.cen 𝔸.h s.top a, submoduleKoszulLength 𝔸.cen 𝔸.h s.bot a, kerLen s.i a, cokerLen s.φ a, irreg O a], x ≤ C * μ * η

end

set_option maxHeartbeats 1600000 in
open scoped Pointwise in
theorem exists_tiny (r : ℕ) [NeZero r] {c₀ : ℕ} (big : 2 * r + 5 ≤ c₀) (W : ℕ) : ∃ L > (0 : ℕ), ∃ N : ℕ, ∃ C ≥ (0 : ℝ), ∃ C' ≥ (0 : ℝ),
    ∀ {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G]
    [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] [Algebra ℚ Kᵐᵒᵖ] {𝔸 𝔹 : Axes 𝒜 r} (A : Language.Rich 𝔹) [Same 𝔹 𝔸] {M} [HasLengths M]
    {P E Q : 𝔹.Mod Kᵐᵒᵖ} (e : M ⟶ rowsOf E) (π : M ⟶ rowsOf Q) {δ}, 𝔹.h = L • 𝔸.h → IsExt P E Q → (∀ a, Dom A ((N : ℝ) • 𝔸.h) a →
      irreg E a = 0 ∧ cokerLen e a = 0 ∧ submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : GradedSubmodules M) a = 0 ∧ (irreg P a ≤ δ ∧ irreg Q a ≤ δ) ∧ cokerLen π a ≤ δ) →
    ∃ Q', (∃ P' w, 1 ≤ (w * L : ℝ) ∧ IsExt P' E Q' ∧ Moved ⟨A, ⟨Kᵐᵒᵖ⟩⟩ (w • 𝔹.h) P E Q P') ∧
      ‖Q'‖ ≤ ‖Q‖ + C' * δ ∧ (∀ T, IsSolid ⟨A, ⟨Kᵐᵒᵖ⟩⟩ T → T P → T Q → T Q') ∧ ∀ η ∈ Set.Ioc 0 δ, ∃ (O : Ordinary 𝒜) (o : ℤ) (s : Span M (rowsOf ((O.apply Q')⟦o⟧))) (μ q : _),
      IsTiny A 𝔸 s Q' W C μ η q ∧ ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (v : Valuation 𝔸 M (around 𝔸.h 0 N) δ c₀ V), letI t := Span.of π
        v.Has (C * μ) (μ • (v.u t.top 0 - v.u t.bot 0) - ∑ j ∈ range (r + 1), q j • (v.u s.top (j • 𝔸.h) - v.u s.bot (j • 𝔸.h))) := by
  obtain ⟨steps, ne, w, w0, C₁, C0, N₁, carry⟩ := exists_carry r
  obtain ⟨R, hR⟩ : ∃ R, R = 5 * c₀ + r + (3 * (r + 1) + 1) := ⟨_, rfl⟩
  obtain ⟨L, L0, wide, t, ht⟩ : ∃ L > (0 : ℕ), (W + R : ℝ) ≤ w * L ∧ ∃ t : Datum → ℕ, ∀ d ∈ steps, d.η * L = t d := by
    obtain ⟨n, a, b⟩ := ((((tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop).const_mul_atTop w0).eventually_ge_atTop (W + R : ℝ)).and
      (steps.finite_toSet.eventually_all.2 fun d _ => eventually_ge_atTop d.η.den)).exists
    refine ⟨_, n.factorial_pos, a, fun d => d.η.num.toNat * (n.factorial / d.η.den), fun d m => ?_⟩
    conv_lhs => rw [← Nat.mul_div_cancel' (Nat.dvd_factorial d.η.pos (b d m)), Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num, ← Int.toNat_of_nonneg (Rat.num_pos.2 d.pos.1).le]
    simp only [Int.cast_natCast, Nat.cast_mul]
  obtain ⟨c, fit, l₀, l₁⟩ : ∃ c, (∀ d ∈ steps, Fits r c L d (t d)) ∧ c₀ ≤ c ∧ 2 ^ (r + 1) ≤ c :=
    have g := eventually_ge_atTop (α := ℕ)
    ((steps.finite_toSet.eventually_all.2 fun d m => ((g _).and ((g _).and ((g _).and ((g _).and ((g _).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)))))).mono fun _ h => Fits.mk (r := r) (ht d m) h).and ((g _).and (g _))).exists
  have value (l) : ∀ P ∈ ((fun d => stepPoly d (t d)) '' {d | d ∈ steps}) ^ (l : ℕ), P.eval 1 ≠ 0 := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ]; rintro _ ⟨P, m, _, ⟨d, n, rfl⟩, rfl⟩
      simp only [stepPoly]; split <;> simp [ih P m, sub_eq_zero, ne d n, (ne d n).symm]
  have finite (l : ℕ) : (((fun d => stepPoly d (t d)) '' {d | d ∈ steps}) ^ l).Finite := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ]; exact ih.mul (steps.finite_toSet.image _)
  choose! q deg z inv using fun P m => Transport.Frame.exists_quot r (value steps.length P m) 1
  obtain ⟨D, bound⟩ := ((finite steps.length).eventually_all.2 fun P _ => (eventually_gt_atTop (z P).natDegree).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (∑ j ∈ range (r + 1), |(q P).coeff j|)).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (∑ j ∈ range ((z P).natDegree + 1), |(z P).coeff j|)))).exists
  obtain ⟨n, hn⟩ : ∃ n, n = 40 * c + 15 * c + steps.length * (c * (21 * c) + 115 * c) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 40 * c + (r + 2) * (35 * c) + 55 * c := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = n + R + k + D + N₁ * L + 2 := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ := exists_nat_gt (2 * (cost r N * C₁) + 1)
  have bound_nonneg₂_cost := cost_twist_constant_pos r N
  have γ1 : (1 : ℝ) ≤ γ := by nlinarith only [hγ, bound_nonneg₂_cost, C0]
  refine ⟨L, L0, W + N, (D + 1) * ((2 ^ (n + 2 + R) + 2 ^ k) * γ), by positivity, 2 * C₁, by positivity, ?_⟩
  intro G B S K _ _ _ _ _ _ 𝒜 _ _ _ 𝔸 𝔹 A _ M _ P E Q e π δ hL tri near
  have nef : 𝔸.h ∈ A.nef := by convert A.nef.smul_mem (r := (L : ℝ)⁻¹) (by positivity) A.mem; rw [hL, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity)]
  have dom {N : ℕ} {x : ℝ} {δ p m a} (h : a ∈ (Budget.rays {a | Dom A ((W : ℝ) • 𝔸.h) a} 𝔸.h N (δ := δ) p).Γ m) (l : W + N ≤ x) : Dom A (x • 𝔸.h) a := by
    obtain ⟨a, d, j, _, rfl⟩ := h
    exact ((d.add (.of_abs (x := j) (y := N) nef (by norm_cast; rw [abs_le]; omega))).congr (add_smul ..).symm (by module)).of_le nef l
  have centre {N N' : ℕ} {δ δ' p p' m m'} (l : N + m' ≤ N' + m) :
      (Budget.rays {0} 𝔸.h N (δ := δ) p).Γ m ⊆ (Budget.rays {a | Dom A ((W : ℝ) • 𝔸.h) a} 𝔸.h N' (δ := δ') p').Γ m' :=
    fun _ ⟨_, z, j, _, e⟩ => ⟨_, z ▸ Dom.zero (A.nef.smul_mem W.cast_nonneg nef), j, by omega, e⟩
  have coarse {a} (d : Dom A ((N₁ : ℝ) • 𝔹.h) a) := near a ((show Dom A ((N₁ * L : ℝ) • 𝔸.h) a from d.congr (by rw [hL]; module) rfl).of_le nef (by norm_cast; omega))
  obtain ⟨P', Q', O, S₁, S₂, t₀, t₁, t₂, s₁, s₂, smooth, moved, solid⟩ := carry ⟨A, ⟨Kᵐᵒᵖ⟩⟩ (δ := δ) tri (fun _ d _ => Robustness.Ranks.homologyLength_eq_zero_of_irreg_eq_zero (coarse d).1)
    fun j l => (coarse ((Dom.of_abs (x := j) A.mem (mod_cast l)).congr rfl)).2.2.2.1
  refine ⟨Q', ⟨P', w, le_trans (by norm_cast; omega) wide, t₀, moved⟩,
    by linarith only [s₁, s₂, FinPart.isNorm.le₃ t₁, FinPart.isNorm.le_add t₂], fun T s p q => (solid T s p q).2.2, fun η ⟨η0, le⟩ => ?_⟩
  have δ0 := η0.le.trans le; have c0 : 0 < c := by omega
  obtain ⟨U, T, T0, made, tiny⟩ := smooth (seeds K A steps) (fun d m => ⟨m, ne d m⟩) (η / c ^ steps.length) (by positivity)
  obtain ⟨μ, -, Tle, F, mem, o, chain⟩ := Valued.Rates.steps (M := M) made hL fit
  have μ0 : (0 : ℝ) < μ := pos_of_mul_pos_right (T0.trans_le Tle) (by positivity)
  have start {β : Budget G} (ok : β.Allows 𝔸.h) (s : ∀ {m}, ∀ a ∈ β.Γ m, Dom A (((W + N : ℕ) : ℝ) • 𝔸.h) a) :
      (β.scale γ).BoundedOnLevel 0 (irreg E) ∧ (Span.of e).Good 𝔸 β (0 + 3 * (r + 1)) γ :=
    have l : (β.scale γ).BoundedOnLevel 0 (irreg E) := .zero fun a m => (near a (s a m)).1.le
    ⟨l, by simpa using one_le_mul (one_le_pow₀ one_le_two) (show (1 : ℝ≥0) ≤ γ from mod_cast γ1), .zero fun a m => (near a (s a m)).2.2.1.le, l.rows ok, le_ker fun _ _ _ h => congrFun h (),
      .zero fun a m => (near a (s a m)).2.1.le⟩
  let β₁ := Budget.rays {a | Dom A ((W : ℝ) • 𝔸.h) a} 𝔸.h N η0.le
  let β₂ := Budget.rays {a | Dom A ((W : ℝ) • 𝔸.h) a} 𝔸.h R η0.le
  obtain ⟨exact, good⟩ := start (β := β₁) Budget.allows_rays fun a m => dom m (by simp)
  obtain ⟨⟨exact, s, good, -⟩, -⟩ := chain (n := 40 * c) (v := Valuation.trivial.valued (β := β₁) le_rfl le_rfl Budget.allows_rays (by omega) fun a m => (near a (dom m (by simp))).2.2.1)
    ⟨exact.mono, _, good.mono, .zero (sub_self _)⟩
  rw [← hn] at exact good
  have ext : IsExt (Ordinary.apply (𝔸 := 𝔹) U P') (Ordinary.apply U E) (Ordinary.apply U Q') := isExt_apply U t₀
  have sub : β₂.Γ 0 ⊆ β₁.Γ (n + 2) := fun _ ⟨a, d, j, _, e⟩ => ⟨a, d, j, by omega, e⟩
  have both : (β₂.scale (2 ^ (n + 2) * (μ * γ))).BoundedOnLevel 0 fun a => max (irreg ((Ordinary.apply (𝔸 := 𝔹) U P')⟦o⟧) a) (irreg ((Ordinary.apply (𝔸 := 𝔹) U Q')⟦o⟧) a) := fun a m => by
    have d : Dom A (w • 𝔹.h) a := (dom m wide).congr (by rw [hL]; module) rfl
    have l : T * (η / c ^ steps.length) ≤ 2 ^ n * (μ * γ * η) := by grw [Tle, ← γ1, ← one_le_pow₀ (one_le_two (α := ℝ))]; exact le_of_eq (by field_simp)
    have x : irreg _ a ≤ 2 ^ n * (μ * γ * η) := exact a (β₁.anti (by omega) (sub m))
    simp only [irreg_shift] at x ⊢
    refine (side_le ext o _ a).trans ((add_le_add_three x ((tiny _ (.inl rfl) a d).trans l) ((tiny _ (.inr rfl) a d).trans l)).trans ?_)
    simp only [Budget.scale, β₂, Budget.rays]; push_cast; rw [← sub_nonneg]; ring_nf; positivity
  obtain ⟨_, g, last⟩ := ext.shift o
  have small := both.of_le fun _ => le_max_right ..
  replace good := ((good.mono (m := n + 2)).restrict sub le_rfl).mono.push (g := (rows K 𝔹).map g)
    (both.of_le fun a => (rows_tri last a).2.2.2.trans (le_max_left ..)).mono (small.rows (𝔸' := 𝔸) Budget.allows_rays)
  let β := Budget.rays {0} 𝔸.h N δ0
  have on {m} (a) (h : a ∈ β.Γ m) : Dom A (((W + N : ℕ) : ℝ) • 𝔸.h) a := dom (centre (p' := δ0) le_rfl h) (by simp)
  have rates {V : Type} [AddCommGroup V] [Module ℝ V] (v : Valued 𝔸 M β c V) : v.Rates (𝔹 := 𝔹) (40 * c) γ Q' (v.val (.of π)) := by
    have all : (β.scale γ).BoundedOnLevel 0 fun a => δ + Tests.Mods.row (𝔸 := 𝔹) S₁ a + Tests.Mods.row (𝔸 := 𝔹) S₂ a := by
      rintro _ ⟨_, rfl, j, _, rfl⟩
      have d : Dom A ((N : ℝ) • 𝔹.h) (0 + j • 𝔸.h) := (Dom.of_abs (x := j) (y := N * L) nef
        (by norm_cast; have := Nat.le_mul_of_pos_right N L0; rw [abs_le]; omega)).congr (by rw [hL]; module) (by module)
      simp only [Budget.scale, β, Budget.rays]
      grw [row_le A.mem d, row_le A.mem d, size_polar, size_polar, s₁, s₂]; push_cast; nlinarith only [hγ, δ0]
    have pos (X : 𝔹.Mod Kᵐᵒᵖ) (a) : 0 ≤ Tests.Mods.row X a := Tests.Mods.row_nonneg
    have le {m} {f : G → ℝ} (l : ∀ a, cokerLen π a ≤ δ → irreg Q a ≤ δ → 0 ≤ Tests.Mods.row (𝔸 := 𝔹) S₁ a → 0 ≤ Tests.Mods.row (𝔸 := 𝔹) S₂ a →
        f a ≤ δ + Tests.Mods.row (𝔸 := 𝔹) S₁ a + Tests.Mods.row (𝔸 := 𝔹) S₂ a) : (β.scale γ).BoundedOnLevel m f :=
      Budget.BoundedOnLevel.mono (n := 0) fun a m => have h := (near a (on a m)).2.2.2; (l a h.2 h.1.2 (pos ..) (pos ..)).trans (all a m)
    have u a := (Robustness.Ranks.irreg_near (𝔸 := 𝔹) t₁.rot a).1; have u' a := Robustness.Ranks.irreg_ext (𝔸 := 𝔹) t₂ a
    simp only [(isSize_row _).shift] at u
    have first : v.Rates (2 * c + c) γ Q _ := ⟨le fun _ _ _ _ _ => by linarith, .of π, have g := (start v.ok on).2.mono (m := 2 * c + c)
      ⟨g.card, g.src, ((le (m := 0) (f := irreg Q) fun _ _ _ _ _ => by linarith).rows v.ok).mono, g.ker, le fun _ _ _ _ _ => by linarith⟩, .zero (sub_self _)⟩
    have second := first.quot (X := S₁) ⟨le fun a _ _ _ _ => by linarith [Robustness.Ranks.irreg_le_row (𝔸 := 𝔹) S₁ a],
      .small (le fun a _ _ _ _ => by linarith [length_top_rowModule (coh (𝔸 := 𝔹) 0 S₁) a, len_le_row (𝔸 := 𝔹) 0 a S₁])⟩ (le fun a _ _ _ _ => by linarith [u a]) t₁
    obtain ⟨f, g, t⟩ := t₂
    refine ⟨le fun a _ _ _ _ => by linarith [u a, u' a, Robustness.Ranks.irreg_le_row (𝔸 := 𝔹) S₂ a], (second.2.pull ((rows K 𝔹).map g) (le fun a _ _ _ _ => ?_)
      (le fun a _ _ _ _ => by linarith [(rows_tri (𝔸 := 𝔹) t a).2.2.2, Robustness.Ranks.irreg_le_row (𝔸 := 𝔹) S₂ a])).cast (sub_zero _)⟩
    linarith [(rows_tri (𝔸 := 𝔹) t a).2.2.1, ex_triangle (((rows K 𝔹).map g).app a).hom.ker (((rows K 𝔹).map f).app a).hom.range ⊥, dim_range_eq_sub_dim_ker (((rows K 𝔹).map f).app a).hom,
      ex_nonneg (((rows K 𝔹).map f).app a).hom.ker ⊥, length_top_rowModule (coh (𝔸 := 𝔹) 0 S₂) a, len_le_row (𝔸 := 𝔹) 0 a S₂]
  have one {V : Type} [AddCommGroup V] [Module ℝ V] (p : G → V) :
      p = twisting V 𝔸.h (q F) (twisting V 𝔸.h F p) - twisting V 𝔸.h (z F) (twisting V 𝔸.h ((.X - .C 1) ^ (r + 1)) p) := by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_comm (z F), ← inv F mem]; simp
  have large : (2 : ℝ) ^ (n + 2 + R) * γ ≤ (D + 1) * ((2 ^ (n + 2 + R) + 2 ^ k) * γ) := by rw [← sub_nonneg]; ring_nf; positivity
  refine ⟨U, o, s.push ((rows K 𝔹).map g), μ, (q F).coeff, ⟨μ0, ?_, (bound F mem).2.1.trans ?_, fun a => ?_, fun a d => ?_⟩, fun {V} _ _ v => ?_⟩
  · refine (NNReal.coe_le_coe.2 (good.mono (m := R)).card).trans ?_
    grw [← large]; exact le_of_eq (by push_cast; ring)
  · grw [← γ1, ← one_le_pow₀ (n := k) (one_le_two (α := ℝ))]; rw [← sub_nonneg]; ring_nf; positivity
  · have := (chain (rates (Valuation.trivial.valued le_rfl le_rfl Budget.allows_rays (by omega) fun a m => (near a (on a m)).2.2.1))).2
    refine (twisting_eq (V := ℝ) (deg F mem) 𝔸.h a).symm.trans ?_
    conv_rhs => rw [one (Large.chi (𝔸 := 𝔹) Q'.obj), show twisting ℝ 𝔸.h ((.X - .C 1) ^ (r + 1)) (Large.chi (𝔸 := 𝔹) Q'.obj) = 0 from twisting_chi nef Q']
    rw [this]; simp
  · have k {m f} (h : (β₂.scale (2 ^ (n + 2) * (μ * γ))).BoundedOnLevel m f) (l : m ≤ R) : f a ≤ (D + 1) * ((2 ^ (n + 2 + R) + 2 ^ k) * γ) * μ * η :=
      (h.mono l a ⟨a, d, 0, by simp, by simp⟩).trans (by grw [← large]; exact le_of_eq (by simp only [Budget.scale, β₂, Budget.rays]; push_cast; ring))
    simp only [List.forall_mem_cons]
    exact ⟨k (good.pair Budget.allows_rays).1 (by omega), k (good.pair Budget.allows_rays).2 (by omega), k good.ker (by omega), k good.coker (by omega), k small (by omega), nofun⟩
  let β' := Budget.rays {0} 𝔸.h (5 * c₀ + r) δ0
  have short : β'.Γ 0 ⊆ β.Γ (0 + 3 * (r + 1) + 1 + (n + 2)) := fun _ ⟨a, d, j, _, e⟩ => ⟨a, d, j, by omega, e⟩
  have inside {m} : β.Γ m ⊆ around 𝔸.h 0 (W + N) := fun _ ⟨_, z, j, _, e⟩ => ⟨j, by rw [abs_le]; omega, z ▸ e⟩
  have rate := rates (v.valued (β := β) inside l₀ Budget.allows_rays (by omega) fun a m => (near a (on a m)).2.2.1)
  let v' := v.valued (β := β') (short.trans inside) le_rfl Budget.allows_rays big fun a m => (near a (on a (short m))).2.2.1
  obtain ⟨s', good', nil⟩ := (chain rate).1.2.mono (m := 0 + 3 * (r + 1) + 1 + (n + 2))
  replace good := good.restrict (β' := β') (centre (by omega)) le
  rw [← mul_assoc, ← pow_add] at good
  have same := Valued.Gives.unique (v := v') ⟨s', good'.restrict short le_rfl, fun a m => v.mono (nil a (short m)) (by simp)⟩ ⟨_, good, .zero (sub_self _)⟩
  have koszul := rate.2.koszul l₁
  have main := v.add (v.twisting (h := 𝔸.h) (deg F mem) fun j _ => same _ ⟨0, rfl, j, by omega, by simp⟩) (v.smul (-μ * (-1) ^ (r + 1))
    (v.twisting (h := 𝔸.h) (z F).natDegree.lt_succ_self fun j _ => koszul _ ⟨0, rfl, j, by have := (bound F mem).1; omega, by simp⟩))
  refine (congrArg _ ?_).mp (v.mono main ?_)
  · set p := v.u (Span.of π).top - v.u (Span.of π).bot
    change twisting V 𝔸.h (q F) ((μ : ℝ) • twisting V 𝔸.h F p - _) 0 + _ • twisting V 𝔸.h (z F) (twisting V 𝔸.h _ p) 0 = (μ : ℝ) • p 0 - _
    conv_rhs => rw [one p, show (.X - .C 1 : Polynomial ℝ) ^ (r + 1) = (-1 : ℝ) ^ (r + 1) • (1 - .X) ^ (r + 1) by rw [← smul_pow]; simp]
    rw [map_sub, Pi.sub_apply, twisting_eq (p := v'.val _) (deg F mem)]
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, Pi.sub_apply, zero_add, Valued.val, v', Valuation.valued]; module
  · have : (2 : ℝ) ^ (0 + 5 * c₀) * 2 ^ (0 + 3 * (r + 1) + 1 + (n + 2)) ≤ 2 ^ (n + 2 + R) := by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)
    simp only [abs_mul, abs_neg, abs_pow, abs_one, one_pow, NNReal.abs_eq]; push_cast
    have last : ∑ j ∈ range (z F).natDegree.succ, |(z F).coeff j| ≤ D := (bound F mem).2.2
    grw [(bound F mem).2.1, last, ← this, ← hk]; rw [← sub_nonneg]; ring_nf; positivity

end FormsAsCovers.Summit.Products.Rough
