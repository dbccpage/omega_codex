import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.LargestOrder
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.FiniteApproximation

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Degrees
open Filter Set Compare
open Transport (IsAmple)
open Covers (Cvx)

section
variable {P κ : Type} [Grand.Limit.Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {v k E a : Deg H} {B L y : ℝ}

variable (v E a B) in
def Between : Prop := ∃ c, ∃ x ∈ Icc 1 B, c + x • E = a ∧ Cvx (c - v) ∧ Cvx (B • v - c)

theorem Between.add (eq : k = v + E) (cv : Cvx v) (z : 0 ≤ y) (le : B + y ≤ L) : Between v E a B → Between v E (a + y • k) L
  | ⟨c, x, m, e, p, q⟩ => ⟨c + y • v, x + y, ⟨le_add_of_le_of_nonneg m.1 z, by linarith only [m.2, le]⟩, by rw [eq, ← e]; module, (p.add (cv.smul z)).congr,
    (q.add (cv.smul (sub_nonneg.2 le))).congr⟩

theorem Between.smul (eq : k = v + E) (cv : Cvx v) (m : y ∈ Icc 1 L) : Between v E (y • k) L :=
  ⟨y • v, y, m, by rw [eq, smul_add], (cv.smul (sub_nonneg.2 m.1)).congr, (cv.smul (sub_nonneg.2 m.2)).congr⟩

theorem Between.bounds (eq : k = v + E) (cv : Cvx E) : Between v E a B → Cvx (a - k) ∧ Cvx (B • k - a)
  | ⟨c, x, m, e, p, q⟩ => by rw [eq, ← e]; exact ⟨(p.add (cv.smul (sub_nonneg.2 m.1))).congr, (q.add (cv.smul (sub_nonneg.2 m.2))).congr⟩

set_option maxHeartbeats 800000 in
theorem Plot.row_between (Γ : Plot κ X H) {x : ℝ × ℝ × ℝ} (eq : k = Γ.w + E + Γ.u) (cv : Cvx Γ.q ∧ Cvx (Γ.w - Γ.q) ∧ Cvx Γ.u ∧ Cvx E)
    (box : x.1 ∈ Icc 2 B ∧ x.2.1 ∈ Icc 0 1 ∧ x.2.2 ∈ Icc 2 B) (unit : y ∈ Icc 0 1) : Between (Γ.w + Γ.u) E (Γ.row k x + y • (k - Γ.w - Γ.u)) (B + 1) := by
  obtain ⟨⟨cq, rest, cu, -⟩, ⟨p, q⟩, ⟨r, s⟩, v, w⟩ := And.intro cv box
  have cw : Cvx Γ.w := (rest.add cq).congr
  exact ⟨x.1 • Γ.w + x.2.1 • Γ.q + x.2.2 • Γ.u, x.2.2 + y, ⟨by linarith only [v, unit.1], add_le_add w unit.2⟩, by rw [Plot.row, eq]; module,
    (((cw.smul (sub_nonneg.2 (one_le_two.trans p))).add (cq.smul r)).add (cu.smul (sub_nonneg.2 (one_le_two.trans v)))).congr,
    (((cw.smul (sub_nonneg.2 q)).add (rest.add (cq.smul (sub_nonneg.2 s)))).add ((cu.smul (sub_nonneg.2 w)).add cu)).congr⟩
end

set_option maxHeartbeats 800000 in
theorem exists_longer (d N₁ N₂ n : ℕ) [NeZero d] : ∃ (𝒳 : Finset (ℝ × ℝ × ℝ)) (t L : ℝ), (∀ y ≥ (0 : ℝ), ∀ᶠ K : ℕ in atTop, ∀ x ∈ 𝒳, x.1 ∈ Icc (2 : ℝ) K ∧ x.2.1 ∈ Icc 0 1 ∧ x.2.2 ∈ Icc 2 (K - y)) ∧
    ∀ {P κ : Type} [Grand.Limit.Divisors P] {X : Summit.Model P d} {H} {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {W} (Γ : Plot κ X H) {k E : Deg H} (am : IsAmple (X.self.all.rich H) k) (z Y) {ε},
      k = Γ.w + E + Γ.u ∧ 1 ≤ Γ.R → Cvx Γ.q ∧ Cvx (Γ.w - Γ.q) ∧ Cvx Γ.u ∧ Cvx E → (∀ j a, Cvx a → Products.Rough.Finite' 𝕋.base.C ((W j : RamanujanBound.GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)).obj a)) →
      (∀ j a b, Between (Γ.w + Γ.u) E a L → Cvx (b - a) → Cvx (L • k - b) → Prime.Rays.Clear (W j) a b ε) → IsClear (𝕋 := 𝕋) (Γ.order 𝒳 am z Y) W (Γ.order (coords d N₁ N₂) am z Y).first n (t • k) ε := by
  classical
  obtain ⟨B, large⟩ := exists_nat_ge (((N₂ + Values.margin d + 3 : ℕ) + N₁ + 4 + 0 : ℝ))
  have box := coords_box le_rfl large
  have one : (1 : ℝ) ≤ finitenessThreshold d := Nat.one_le_cast.2 (finitenessThreshold_def d ▸ (Sums.exists_finite d).choose_spec.1)
  have d0 := d.cast_nonneg (α := ℝ)
  obtain ⟨t, two, high, long⟩ := ((eventually_ge_atTop (2 : ℝ)).and ((eventually_ge_atTop (B + 2 * d + 2 : ℝ)).and (eventually_ge_atTop (n : ℝ)))).exists
  have far : t ≤ finitenessThreshold d * t := le_mul_of_one_le_left (by positivity) one
  refine ⟨insert (finitenessThreshold d * t, 0, finitenessThreshold d * t) ((coords d N₁ N₂).image (· + ((d : ℝ), 0, (d : ℝ)))), t, finitenessThreshold d * t, fun y y0 => ?_, ?_⟩
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (finitenessThreshold d * t + y)] with K le
    refine (Finset.forall_mem_insert ..).2 ⟨⟨⟨?_, ?_⟩, by simp, ?_, ?_⟩, Finset.forall_mem_image.2 fun x m => ?_⟩
    any_goals dsimp only; linarith only [two, far, le, y0]
    obtain ⟨⟨_, _⟩, mid, _, _⟩ := box x m
    refine ⟨⟨?_, ?_⟩, by simpa using mid, ?_, ?_⟩ <;> dsimp <;> linarith
  rintro P κ _ X H 𝕋 W Γ k E am z Y ε ⟨eq, R1⟩ cv finite clear
  have ck : Cvx k := am.nef
  have split := eq.trans (add_right_comm ..)
  have fibre : Cvx (Γ.w + Γ.u) := ((cv.2.1.add cv.1).add cv.2.2.1).congr
  have last := Between.smul split fibre ⟨one_le_two.trans two, far⟩
  have bounds {a} (m : a ∈ (Γ.order (coords d N₁ N₂) am z Y).rows) : Between (Γ.w + Γ.u) E a (B + 1) := by
    obtain ⟨_, i, b, ⟨b0, b1⟩, rfl⟩ := m
    obtain ⟨x, m, rfl⟩ := Finset.mem_image.1 i
    simpa only [mul_smul] using Γ.row_between eq cv (B := B) (x := x) (by simpa only [sub_zero] using box x m)
      (y := b * Γ.R⁻¹) ⟨by positivity, (mul_le_of_le_one_right b0 (inv_le_one_of_one_le₀ R1)).trans b1⟩
  refine ⟨finite, ⟨am, (last.bounds split cv.2.2.2).1⟩, ⟨am.smul (by positivity), ⟨_, Finset.mem_image_of_mem _ (Finset.mem_insert_self ..), 0, by simp, by dsimp only [Plot.row]; module⟩,
    fun j => clear j _ _ last (ck.smul (sub_nonneg.2 far)).congr Cvx.zero.congr⟩, fun a m => ⟨?_, ((bounds m).bounds split cv.2.2.2).1⟩, fun a m => ?_⟩
  · obtain ⟨_, i, b, unit, rfl⟩ := m
    obtain ⟨x, m, rfl⟩ := Finset.mem_image.1 i
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ m)), b, unit, by simp only [Plot.row, Prod.fst_add, Prod.snd_add]; module⟩
  have key : Between (Γ.w + Γ.u) E a t := by
    obtain ⟨i, m, rfl⟩ | ⟨a, m, i, le, rfl⟩ := m
    · simpa only [Nat.cast_smul_eq_nsmul] using Between.smul split fibre ⟨Nat.one_le_cast.2 m.1, (Nat.cast_le.2 m.2).trans long⟩
    replace le : (i : ℝ) ≤ d + 1 := mod_cast le
    simpa only [add_smul, Nat.cast_smul_eq_nsmul, add_assoc] using (bounds m).add (L := t) split fibre (add_nonneg d0 i.cast_nonneg) (by linarith only [high, le])
  obtain ⟨low, up⟩ := key.bounds split cv.2.2.2
  exact ⟨⟨add_sub_cancel _ a ▸ (Weak.ample H).add am low, up⟩, fun j => clear j _ _
    (by simpa only [zero_smul, add_zero] using key.add split fibre le_rfl ((add_zero t).trans_le far)) up (ck.smul (sub_nonneg.2 far)).congr⟩

end FormsAsCovers.Summit.Robustness.Degrees
