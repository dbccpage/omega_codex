import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Defect.ChainValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Defect.NarrowBand

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Strong.Defect

open Products (GradedSubmodules power Shifted)
open Products.Rough hiding Valuation Valued exists_carry exists_tiny
open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Finset Transport GenericFibreTheory.Rational Filter
open Transport.Frame (rowModuleFunctor rowsOf irreg)
open Robustness.Ranks (side hasSum_side)
open Language.Thick (coh)
open Hall.Angles.Ordinary (Datum action)
open scoped NNReal

section
variable {G B S K V : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {r c n : ℕ} {𝔸 : Axes 𝒜 r}
  {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {β : Budget G} [AddCommGroup V] [Module ℝ V] {Γ : Set G} {δ : ℝ}

def Valuation.valued (v : Valuation 𝔸 M Γ β.δ c V) (sub : β.Γ 0 ⊆ Γ) (l : c ≤ n) (ok : β.Allows 𝔸.h) (big : 2 * r + 5 ≤ n)
    (exact : ∀ a ∈ β.Γ 0, submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : GradedSubmodules M) a = 0) : Valued 𝔸 M β n V :=
  have s {o} : around 𝔸.h o c ⊆ around 𝔸.h o n := fun _ ⟨j, _, e⟩ => ⟨j, by omega, e⟩
  ⟨⟨v.toBalls, v.ε, v.mem, v.u, v.self, fun m n p q h => v.compare (sub m) (sub n) p q (h · <| s ·), fun m p q h k => v.chain (sub m) p q (h · <| s ·) (k · <| s ·),
    fun n _ _ _ _ m p h => v.pow n (sub m) p (h · <| s ·)⟩, ok, big, exact⟩

protected def Valuation.trivial : Valuation 𝔸 M Γ δ c ℝ := ⟨⟨fun _ _ => True, by simp, by simp, by simp, by simp⟩, 0, by simp, fun _ _ => 0, by simp, by simp, by simp, by simp⟩

def Valuation.Ignores (v : Valuation 𝔸 M Γ δ c V) (η : ℝ) : Prop := ∀ {κ : Type} [Fintype κ] {A Z : GradedSubmodules (power M κ)} {o x}, o ∈ Γ → A ≤ Z →
  IsSound 𝔸 v.ε (around 𝔸.h o c) (x * δ) Z A → IsSound 𝔸 0 (around 𝔸.h o c) (x * η) Z A → v.Has x (v.u Z A o)

theorem has_twisting (b : Balls V) {P : Polynomial ℝ} {p : G → V} {h o x} (l : P.natDegree < n) (k : ∀ j < n, b.Has x (p (o + j • h))) :
    b.Has ((∑ j ∈ range n, |P.coeff j|) * x) (twisting V h P p o) := by
  rw [twisting_eq l, sum_mul]; exact b.sum fun j m => b.smul _ (k j (mem_range.1 m))
end

open scoped Pointwise in
set_option maxHeartbeats 2400000 in
theorem exists_tiny (r : ℕ) [NeZero r] {c₀ : ℕ} (big : 2 * r + 5 ≤ c₀) : ∃ L > (0 : ℕ), ∃ N : ℕ, ∃ C : ℝ,
    ∀ {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] [Algebra ℚ Kᵐᵒᵖ]
    {𝔸 𝔹 : Axes 𝒜 r} (A : Language.Rich 𝔹) [Same 𝔹 𝔸] {M} [HasLengths M] {X Y E Z Q : 𝔹.Mod Kᵐᵒᵖ} (e : M ⟶ rowsOf E) (π : Span M (rowsOf Q)) {δ η}
    (v : Valuation 𝔸 M (around 𝔸.h 0 N) δ c₀ (ℕ → ℝ)), 𝔹.h = L • 𝔸.h → IsExt Y E Z → IsExt X Y Q → Fintype.card π.κ = 1 → η ∈ Set.Ioc 0 δ → v.Ignores η →
    (∀ a, Dom A ((N : ℝ) • 𝔸.h) a → irreg E a = 0 ∧ cokerLen e a ≤ 0 ∧ submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : GradedSubmodules M) a = 0) →
    (∀ a ∈ around 𝔸.h 0 N, (∀ T ∈ [X, Y, Z, Q], irreg T a ≤ δ) ∧ submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : GradedSubmodules π.X) a ≤ δ ∧ kerLen π.i a ≤ δ ∧ cokerLen π.φ a ≤ δ ∧ v.ε * rowLen (rowsOf Q) a ≤ δ) →
    ∀ j ≤ r + 1, v.Has C (v.u π.top π.bot (j • 𝔸.h)) := by
  obtain ⟨steps, ne, w, w0, C₁, C0, N₁, carry⟩ := exists_carry r
  obtain ⟨R, hR⟩ : ∃ R, R = 5 * c₀ + 7 * r + 11 := ⟨_, rfl⟩
  obtain ⟨L, L0, wide, t, ht⟩ : ∃ L > (0 : ℕ), (R : ℝ) ≤ w * L ∧ ∃ t : Datum → ℕ, ∀ d ∈ steps, d.η * L = t d := by
    obtain ⟨n, a, b⟩ := ((((tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop).const_mul_atTop w0).eventually_ge_atTop (R : ℝ)).and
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
  obtain ⟨N, hN⟩ : ∃ N, N = n + R + k + D + N₁ * L + 3 := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ := exists_nat_gt (2 * (cost r N * C₁) + 1)
  have bound_nonneg₂_cost := cost_twist_constant_pos r N
  have γ1 : (1 : ℝ) ≤ γ := by nlinarith only [hγ, bound_nonneg₂_cost, C0]
  obtain ⟨m, hm⟩ : ∃ m, m = 5 * r + 9 + (n + 3) := ⟨_, rfl⟩
  refine ⟨L, L0, N, D * (2 ^ (5 * c₀ + 1) * (2 ^ m * γ)) + D * (2 ^ k * γ), ?_⟩
  intro G B S K _ _ _ _ _ _ 𝒜 _ _ _ 𝔸 𝔹 A _ M _ X Y E Z Q e π δ η v hL outer inner card ⟨η0, le⟩ ignores reg near j early
  have nef : 𝔸.h ∈ A.nef := by convert A.nef.smul_mem (r := (L : ℝ)⁻¹) (by positivity) A.mem; rw [hL, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity)]
  have dom {N : ℕ} {δ p m a} (h : a ∈ (Budget.rays {0} 𝔸.h N (δ := δ) p).Γ m) : Dom A ((N : ℝ) • 𝔸.h) a := by
    obtain ⟨_, rfl, j, _, rfl⟩ := h
    exact (Dom.of_abs (x := j) (y := N) nef (by norm_cast; rw [abs_le]; omega)).congr rfl (by module)
  have within {N N' : ℕ} {δ δ' p p' m m'} (l : N + m' ≤ N' + m) : (Budget.rays {0} 𝔸.h N (δ := δ) p).Γ m ⊆ (Budget.rays {0} 𝔸.h N' (δ := δ') p').Γ m' :=
    fun _ ⟨_, z, j, _, e⟩ => ⟨_, z, j, by omega, e⟩
  obtain ⟨X', Y', Z', Q', outer, inner, ⟨O, S₁, S₂, t₁, t₂, s₁, s₂⟩, smooth⟩ := carry ⟨A, ⟨Kᵐᵒᵖ⟩⟩ (δ := δ) outer inner
    (fun a d _ => Robustness.Ranks.homologyLength_eq_zero_of_irreg_eq_zero (reg a ((show Dom A ((N₁ * L : ℝ) • 𝔸.h) a from
      (show Dom A ((N₁ : ℝ) • 𝔹.h) a from d).congr (by rw [hL]; module) rfl).of_le nef (by norm_cast; omega))).1)
    fun j l => (near (j • 𝔹.h) ⟨j * L, by grw [abs_mul, l]; norm_cast; omega, by rw [hL]; module⟩).1
  have δ0 := η0.le.trans le; have c0 : 0 < c := by omega
  obtain ⟨U, T, T0, made, tiny⟩ := smooth (seeds K A steps) (fun d m => ⟨m, ne d m⟩) (η / c ^ steps.length) (by positivity)
  obtain ⟨μ, -, Tle, F, mem, o, chain⟩ := Valued.Rates.steps (M := M) made hL fit
  have μ0 : (0 : ℝ) < μ := pos_of_mul_pos_right (T0.trans_le Tle) (by positivity)
  have first : (1 : ℝ≥0) ≤ γ := mod_cast γ1
  let β₁ := Budget.rays {0} 𝔸.h N η0.le; let β₂ := Budget.rays {0} 𝔸.h R η0.le
  have exact : (β₁.scale γ).BoundedOnLevel 0 (irreg E) := .zero fun a m => (reg a (dom m)).1.le
  obtain ⟨⟨exact, -, s, good, -⟩, -⟩ := chain (n := 40 * c) (v := Valuation.trivial.valued (β := β₁) le_rfl le_rfl Budget.allows_rays (by omega) fun a m => (reg a (dom m)).2.2)
    ⟨exact.mono, .zero fun _ _ => (zero_mul _).le, .of e, ⟨by simpa using one_le_mul (one_le_pow₀ one_le_two) first, .zero fun a m => (reg a (dom m)).2.2.le,
      (exact.rows (𝔸' := 𝔸) Budget.allows_rays).mono, le_ker fun _ _ _ h => congrFun h (), .zero fun a m => (reg a (dom m)).2.1⟩, .zero (sub_self _)⟩
  rw [← hn] at exact good
  obtain ⟨V, hV⟩ : ∃ V : 𝔹.Mod Kᵐᵒᵖ → 𝔹.Mod Kᵐᵒᵖ, V = fun T => (Ordinary.apply (𝔸 := 𝔹) U T)⟦o⟧ := ⟨_, rfl⟩
  have sub : β₂.Γ 0 ⊆ β₁.Γ (n + 3) := within (by omega)
  replace outer := isExt_apply (𝔹 := 𝔹) U outer; replace inner := isExt_apply (𝔹 := 𝔹) U inner
  have all : (β₂.scale (2 ^ (n + 3) * (μ * γ))).BoundedOnLevel 0 fun a => (irreg (V X') a ⊔ irreg (V Q') a) ⊔ (irreg (V Y') a ⊔ irreg (V Z') a) := fun a m => by
    have d : Dom A (w • 𝔹.h) a := ((dom m).of_le nef wide).congr (by rw [hL]; module) rfl
    have l : T * (η / c ^ steps.length) ≤ 2 ^ n * (μ * γ * η) := by grw [Tle, ← γ1, ← one_le_pow₀ (one_le_two (α := ℝ))]; exact le_of_eq (by field_simp)
    have x : irreg _ a ≤ 2 ^ n * (μ * γ * η) := exact a (β₁.anti (by omega) (sub m))
    have each T m := (tiny T m a d).trans l
    simp only [hV, irreg_shift] at x ⊢
    have y := (side_le outer o _ a).trans (add_le_add_three x (each Y' (by simp)) (each Z' (by simp)))
    refine max_le ((side_le inner o _ a).trans ((add_le_add_three (le_of_max_le_left y) (each X' (by simp)) (each Q' (by simp))).trans ?_)) (y.trans ?_) <;>
      (simp only [Budget.scale, β₂, Budget.rays]; push_cast; rw [← sub_nonneg]; ring_nf; positivity)
  subst hV
  obtain ⟨⟨f, _, left⟩, _, g, right⟩ := And.intro (outer.shift o) (inner.shift o)
  obtain ⟨P, good⟩ := (((good.mono (m := n + 3)).restrict sub le_rfl).mono (m := 0 + 3 * (r + 1))).pull Budget.allows_rays (f := (rows K 𝔹).map f)
    (all.of_le fun a => (rows_tri left a).2.1.trans (le_max_of_le_right (le_max_right ..))).mono ((all.of_le fun _ => le_max_of_le_right (le_max_left ..)).rows (𝔸' := 𝔸) Budget.allows_rays)
  replace good := (good.push (g := (rows K 𝔹).map g) (all.of_le fun a => (rows_tri right a).2.2.2.trans (le_max_of_le_left (le_max_left ..))).mono
    ((all.of_le fun _ => le_max_of_le_left (le_max_right ..)).rows (𝔸' := 𝔸) Budget.allows_rays).mono).mono (m := 5 * r + 9)
  generalize (s.pull P).push ((rows K 𝔹).map g) = s at good
  let β := Budget.rays {0} 𝔸.h N δ0
  have inside {m} : β.Γ m ⊆ around 𝔸.h 0 N := fun _ ⟨_, z, j, _, e⟩ => ⟨j, by rw [abs_le]; omega, z ▸ e⟩
  let v₁ := v.valued (β := β) inside l₀ Budget.allows_rays (by omega) fun a m => (reg a (dom m)).2.2
  have rate : v₁.Rates (𝔹 := 𝔹) (40 * c) γ Q' (v₁.val π) := by
    have all : (β.scale γ).BoundedOnLevel 0 fun a => δ + Tests.Mods.row (𝔸 := 𝔹) S₁ a + Tests.Mods.row (𝔸 := 𝔹) S₂ a := by
      rintro _ ⟨_, rfl, j, _, rfl⟩
      have d : Dom A ((N : ℝ) • 𝔹.h) (0 + j • 𝔸.h) := (Dom.of_abs (x := j) (y := N * L) nef
        (by norm_cast; have := Nat.le_mul_of_pos_right N L0; rw [abs_le]; omega)).congr (by rw [hL]; module) (by module)
      simp only [Budget.scale, β, Budget.rays]
      grw [row_le A.mem d, row_le A.mem d, size_polar, size_polar, s₁, s₂]; push_cast; nlinarith only [hγ, δ0]
    have pos (X : 𝔹.Mod Kᵐᵒᵖ) (a) : 0 ≤ Tests.Mods.row X a := Tests.Mods.row_nonneg
    have le {m} {f : G → ℝ} (l : ∀ a ∈ around 𝔸.h 0 N, irreg Q a ≤ δ → 0 ≤ Tests.Mods.row (𝔸 := 𝔹) S₁ a → 0 ≤ Tests.Mods.row (𝔸 := 𝔹) S₂ a →
        f a ≤ δ + Tests.Mods.row (𝔸 := 𝔹) S₁ a + Tests.Mods.row (𝔸 := 𝔹) S₂ a) : (β.scale γ).BoundedOnLevel m f :=
      Budget.BoundedOnLevel.mono (n := 0) fun a m => (l a (inside m) ((near a (inside m)).1 Q (by simp)) (pos ..) (pos ..)).trans (all a m)
    have u a := (Robustness.Ranks.irreg_near (𝔸 := 𝔹) t₁.rot a).1; have u' a := Robustness.Ranks.irreg_ext (𝔸 := 𝔹) t₂ a
    simp only [(isSize_row _).shift] at u
    have low {m} {f : G → ℝ} (l : ∀ a ∈ around 𝔸.h 0 N, f a ≤ δ) : (β.scale γ).BoundedOnLevel m f := le fun a m _ x y => by linarith only [l a m, x, y]
    have q := low (m := 0) fun a m => (near a m).1 Q (by simp)
    replace first : v₁.Rates (2 * c + c) γ Q _ := ⟨q.mono, low (near · · |>.2.2.2.2), π, ⟨by simpa [card] using one_le_mul (one_le_pow₀ one_le_two) first,
      low (near · · |>.2.1), (q.rows v₁.ok).mono, low (near · · |>.2.2.1), low (near · · |>.2.2.2.1)⟩, .zero (sub_self _)⟩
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
  let β₃ := Budget.rays {0} 𝔸.h (5 * c₀ + 2 * r + 2) δ0; let β₄ := Budget.rays {0} 𝔸.h (5 * c₀ + 2 * r + 2) η0.le
  have short : β₃.Γ 0 ⊆ β.Γ m := within (by omega)
  let v' := v.valued (β := β₃) (short.trans inside) le_rfl Budget.allows_rays big fun a m => (reg a (dom (short m))).2.2
  let v₀ := Valuation.trivial.valued (𝔸 := 𝔸) (M := M) (β := β₄) (c := c₀) le_rfl le_rfl Budget.allows_rays big v'.exact
  obtain ⟨light, s', good', nil⟩ := (chain rate).1.2.mono (m := m)
  have fine := good.restrict (β' := β₄) (within (by omega)) le_rfl
  replace good := good.restrict (β' := β₃) (within (by omega)) le
  rw [← mul_assoc, ← pow_add, ← hm] at good fine
  have gives : v'.Gives 0 (2 ^ m * (μ * γ)) _ ((μ : ℝ) • twisting _ 𝔸.h F (v₁.val π)) := ⟨fun a m => (light a (short m)).trans (by simp [Budget.scale, β₃, β, Budget.rays, mul_assoc]),
    s', good'.restrict short le_rfl, fun a m => v.mono (nil a (short m)) (by simp)⟩
  have dead : v'.Nil (2 * c₀ + c₀) (2 ^ m * (μ * γ)) (v'.val s) := fun o mem => v.mono (ignores (inside (short (β₃.anti (Nat.zero_le _) mem))) s.bot_le
    (v'.sound good gives.1 (by omega) mem) (v₀.sound (m := 2 * c₀) fine (.zero fun _ _ => (zero_mul _).le) (by omega) mem))
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two le_self_add) NNReal.zero_le_coe)
  replace dead := (gives.unique ⟨gives.1, s, good, .zero (sub_self _)⟩).add (n := 5 * c₀ + 1) dead (sub_add_cancel ..).symm
  have koszul := rate.2.koszul l₁
  have main := v.add (v.smul (μ : ℝ)⁻¹ (has_twisting v.toBalls (h := 𝔸.h) (o := j • 𝔸.h) (deg F mem) fun i _ => dead _ ⟨0, rfl, j + i, by omega, by module⟩)) (v.smul (-(-1) ^ (r + 1))
    (has_twisting v.toBalls (h := 𝔸.h) (o := j • 𝔸.h) (z F).natDegree.lt_succ_self fun i _ => koszul _ ⟨0, rfl, j + i, by have := (bound F mem).1; omega, by module⟩))
  refine (congrArg _ ?_).mp (v.mono main ?_)
  · change _ = v₁.val π (j • 𝔸.h)
    generalize v₁.val π = p
    conv_rhs => rw [one p, show (.X - .C 1 : Polynomial ℝ) ^ (r + 1) = (-1 : ℝ) ^ (r + 1) • (1 - .X) ^ (r + 1) by rw [← smul_pow]; simp]
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, Pi.sub_apply, inv_smul_smul₀ μ0.ne']; module
  · simp only [abs_inv, abs_neg, abs_pow, abs_one, one_pow, NNReal.abs_eq]; push_cast
    have last : ∑ j ∈ range (z F).natDegree.succ, |(z F).coeff j| ≤ D := (bound F mem).2.2
    grw [(bound F mem).2.1, last, ← hk]; exact le_of_eq (by field_simp)

end FormsAsCovers.Summit.Strong.Defect
