import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.Quotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.AlmostRegularProduct
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Rays

open CategoryTheory QuaternionForms RamanujanBound Filter Topology Robustness Robustness.Link Robustness.Values Finset
open Grand.Limit (Divisors IsConvex)
open Products.Rough (HasLengths ex_mono)
open Transport (IsAmple AreSmall)
open Transport.Frame (rowModuleFunctor)
open Summit.Near (EvenSiteBaseChange)
open Ranks (IsRank)
open Prime.StrongRankDescent hiding exists_true
open Products.Rough (convex_of convex_add convex_smul shift)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {N : ℕ} {ε : ℝ}

variable {ι : Type} {H : ι → (convex P).Convex} {H' : ι → (convex (P × ℝ)).Convex} {𝕋 : ι → EvenSiteBaseChange Y} [∀ i, Fact (X.IsBig (H i))] [∀ i, Fact (X.line.IsBig (H' i))] [NeZero d]

theorem final_congr {𝒰 : Ultrafilter ι} {n k} {g : ∀ i, Deg (H i)} {am D t σ m} (f : IsFinal (𝕋 := 𝕋) (g := g) 𝒰 n k am D t σ) {M M' : Ground H 𝕋} (iso : ∀ᶠ i in 𝒰, Nonempty (M i ≅ M' i))
    (size : ∀ᶠ i in 𝒰, ∀ j ∈ Icc 1 N, len ((M i).obj (j • g i)) ≤ m) (le : last d n + (3 * n ^ 2 + 4 * reward d n) + 1 + (d + 1) + k ≤ N) : σ M = σ M' := by
  have each i : ∃ u : M i ⟶ M' i, Nonempty (M i ≅ M' i) → ∀ a, IsIso (u.app a) :=
    (em (Nonempty (M i ≅ M' i))).elim (fun ⟨e⟩ => ⟨e.hom, fun _ a => ((GrMod.eval _ _ a).mapIso e).isIso_hom⟩) fun n => ⟨0, (n · |>.elim)⟩
  choose u e using each
  exact Values.rank_congr (f.isRank am (fun _ => kind _ _ ∅) le) u ⟨m, size.mono fun _ k j l => ⟨k j l, nofun⟩⟩
    ⟨m, (iso.and size).mono fun i k j l => have := e i k.1 (j • g i); ⟨(len_congr (asIso ((u i).app (j • g i)))).ge.trans (k.2 j l), nofun⟩⟩ (iso.mono fun i k j _ => have := e i k (j • g i); (isoError_of_isIso ((u i).app (j • g i))).le)

variable (d) in
irreducible_def delay : ℕ := (exists_line (d + 1)).choose

variable (d) in
irreducible_def lag : ℕ := (exists_line (d + 1)).choose_spec.choose

def IsMeter (𝒰 : Ultrafilter ι) (n J : ℕ) (T : ∀ i, PolarisedCircleProduct (𝕋 i).base.flat (H i) (H' i)) (h : ∀ i, Deg (H i)) (p : ∀ i, Deg (H' i)) (D : ι → Set (P × ℝ → ℝ))
    (t : ∀ i, Transport.Test (H' i)) (ρ : Ground H 𝕋 → ℝ) : Prop := ∃ am' σ, IsFinal (𝕋 := lines 𝕋) (g := p) 𝒰 n (delay d) am' D t σ ∧ ∃ K ≤ J, Follows 𝒰 T h K σ ρ

set_option maxHeartbeats 1000000 in
theorem exists_rays (d n J : ℕ) [NeZero d] : ∀ᶠ N : ℕ in atTop, ∀ ⦃P ι : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃Y : X.Over⦄ ⦃𝒰 : Ultrafilter ι⦄ ⦃H H' : ι → _⦄ ⦃𝕋 : ι → EvenSiteBaseChange Y⦄
    ⦃h e : ∀ i, Deg (H i)⦄ ⦃p c W : ∀ i, Deg (H' i)⦄ ⦃ε x η m : ℝ⦄ (s : ∀ i, SmallSlopeLinePolarisation (h i) (p i) N ε) (T : ∀ i, ShiftRepresentation (𝕋 i).base.flat) [∀ i, Fact (X.IsBig (H i))] [∀ i, Fact (X.line.IsBig (H' i))]
    ⦃t ρ ρ' Γ⦄ ⦃M : Ground H 𝕋⦄, letI R i := (s i).toCircleProduct (T i); 0 ≤ ε → x ∈ Set.Icc 0 1 → 0 < η → (∀ i, (IsConvex (c i).1 ∧ slopes (c i) = 0) ∧ ∀ y, (c i).1 y = (e i).1 y.1) →
    Normed X.line 𝒰 N W t p 1 → Normed X.line 𝒰 N W t (p + c) 1 → IsMeter 𝒰 n J R h p (fun i => {(W i).1}) t ρ →
    IsMeter 𝒰 n J R (h + e) (p + c) (fun i => {(W i).1}) (fun i => x • t i ∘ₗ shift (lag d • c i)) ρ' → IsUniform 𝒰 (h + e) N Γ →
    (∀ᶠ i in 𝒰, (∃ δ > (0 : ℝ), δ • (H' i).1 ≤ (p i + c i).1) ∧ IsWide (h i) (e i) ((R i).mid (W i)) N η m (M i) (lag d) ∧ Values.Covers (Γ i) {((R i).mid (W i)).1} (h i + e i) N η (M i)) →
    |x * ρ (fun i => (M i).twist ((lag d + (2 * d + 3)) • e i)) - ρ' M| ≤ N * (η + ε * m) := by
  obtain ⟨⟨far, -⟩, line⟩ := (exists_line (d + 1)).choose_spec.choose_spec
  rw [← lag_def] at far line; rw [← delay_def] at line
  obtain ⟨A, line, A0⟩ := ((line n n 0 zero_le_one).and (eventually_gt_atTop 0)).exists
  rw [show lag d + 0 = lag d from rfl] at line
  obtain ⟨a, fork⟩ := exists_fork d
  obtain ⟨L, hL⟩ : ∃ L, 2 * (A + lag d) + a + 3 * J + (last (d + 1) n + (3 * n ^ 2 + 4 * reward (d + 1) n) + 1 + (d + 1 + 1) + delay d) = L := ⟨_, rfl⟩
  obtain ⟨C, C1, level⟩ := exists_serves d (lag d) L
  have trade : 0 ≤ conversionConstantCost d := by unfold conversionConstantCost; positivity
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  filter_upwards [level, eventually_ge_atTop (last d L + lag d + (2 * d + 3)), large (A * ((a) * (2 * C))),
    large (2 * (J * C) + A * ((a) * (conversionConstantCost d * C) + 1))]
    with N level l₀ l₁ l₂ P ι _ X Y 𝒰 H H' 𝕋 h e p c W ε x η m s T _ _ t ρ ρ' Γ M ε0 unit pos pull np nq ⟨_, σ, final, I, le, down⟩ ⟨_, σ', final', I', le', down'⟩ ⟨B, uniform⟩ cover
  unfold last at l₀
  let s' i := more (s i) (pull i).1.1 (pull i).2 (pull i).1.2
  obtain ⟨ω, ω0, level⟩ := level B η pos
  obtain ⟨θ, ⟨r, level⟩, uniform⟩ := (level.and (halves.eventually (uniform ω ω0))).exists
  have weak {g} (norm : Normed X.line 𝒰 N W t g 1) : Normed X.line 𝒰 A W t g 1 := ⟨norm.1, norm.le (inv_pos.2 (Nat.cast_pos.2 A0)) (by rw [inv_inv]; norm_cast; omega), norm.3⟩
  obtain ⟨U, good : ∀ᶠ i in 𝒰, i ∈ U, each⟩ := (uniform.and ((weak nq).small.and cover)).exists_mem
  choose hall small rest using each
  have wide i u := (rest i u).2.1
  have m0 : 0 ≤ m := let ⟨i, u⟩ := good.exists; (add_nonneg (len_nonneg _) pos.le).trans ((wide i u).len_le 1 (by omega) (.inl rfl))
  have all i : ∃ (E E' : (𝕋 i).base.flat.Sheaf (H i)) (S : Products.GradedSubmodules E.M) (S' : Products.GradedSubmodules E'.M), ((∀ a, tame E.M a = ⊤) ∧ ∀ a, tame E'.M a = ⊤) ∧ (i ∈ U →
      letI Q := (Products.GradedSubmodules.quot S).twist ((d + 1) • (h i + e i)); letI V := ((s i).toCircleProduct (T i)).mid (W i)
      Serves (h i + e i) V L (C * η) (2 * C * m) (M i) S ∧ Serves (h i) V L (C * η) (2 * C * m) ((M i).twist ((lag d + (2 * d + 3)) • e i)) S' ∧
        (Products.GradedSubmodules.quot S').twist ((d + 1) • h i) = Q.twist (lag d • e i) ∧ IsReady Q (h i + e i) {V.1} L (conversionConstantCost d * (C * η)) (2 * C * m) r) := by
    by_cases u : i ∈ U; swap; exact ⟨Free.sheaf _ one_pos _, Free.sheaf _ one_pos _, ⊥, ⊥, ⟨tame_free _, tame_free _⟩, (u · |>.elim)⟩
    obtain ⟨E, E', S, S', k⟩ := level (wide i u) ((rest i u).1.imp fun δ => .imp_right fun k => by rw [← (s i).polar, ← (s' i).mid]; exact fun _ => k _) (rest i u).2.2 (hall i u)
    exact ⟨E, E', S, S', ⟨k.1.tame, k.2.1.tame⟩, fun _ => k⟩
  choose E E' S S' plain long short same ready using all
  clear level
  have _ i : Nonempty (Bed (H' i) (lines 𝕋 i)) := nonempty_freeCoverSubspace _ _
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = a * (conversionConstantCost d * (C * η) + ε * (2 * C * m)) + η := ⟨_, rfl⟩
  choose! Γ' has bed regularRays size iso light using fun i u => fork (δ := δ) (L := L) (s i) (T i) (S i) (S' i) A (lag d) (by omega) (show 0 ≤ conversionConstantCost d * (C * η) by positivity)
    (show 0 ≤ ε * (2 * C * m) by positivity) (by linarith only [hδ, pos]) (np.ample i) (small i u) (pull i) (ready i u) ⟨(long i u).rows, (long i u).kills⟩
    ⟨(short i u).rows, (short i u).kills⟩ (same i u)
  have main := line (𝕋 := lines 𝕋) (g := p + c) (h := p) (W := W) (Γ := Γ') (η := δ) (m := 2 * C * m) (M := fun i => twistedQuotientProduct ((s i).toCircleProduct (T i)) (S i) ((d + 1) • (h i + e i)))
    ⟨by rw [hδ]; positivity, ⟨_, fun ω z => eventually_nhdsWithin_of_forall fun θ y => good.mono fun i u x m => (bed i u x m).imp_right (· θ (le_of_lt y) ω z.le)⟩,
      good.mono fun i u => ⟨convex_of (pull i).1.1 (add_sub_cancel_left ..), (rest i u).1⟩, good.mono has, good.mono regularRays, good.mono size⟩ unit (weak np) (weak nq) final
    (by simpa only [Pi.add_apply, add_sub_cancel_left] using final')
  have first := (down (M := fun i => (M i).twist ((lag d + (2 * d + 3)) • e i)) (m := m) (E := E') (S := S') (η := C * η) (by positivity) (plain · |>.2)
    (good.mono fun i u => ⟨(short i u).link.mono (by unfold last; omega), fun j ⟨_, _⟩ =>
      (le_add_of_nonneg_right pos.le).trans ((wide i u).len_le j (by omega) (.inr rfl))⟩)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) (by positivity))
  have second := (down' (M := M) (m := m) (E := E) (S := S) (η := C * η) (by positivity) (plain · |>.1) (good.mono fun i u => ⟨(long i u).link.mono (by unfold last; omega), fun j ⟨_, _⟩ =>
    (le_add_of_nonneg_right pos.le).trans ((wide i u).len_le j (by omega) (.inl rfl))⟩)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le') (by positivity))
  have eq := final_congr (𝕋 := lines 𝕋) final (M := fun i => twistedQuotientProduct ((s i).toCircleProduct (T i)) (S' i) ((d + 1) • h i))
    (M' := fun i => (twistedQuotientProduct ((s i).toCircleProduct (T i)) (S i) ((d + 1) • (h i + e i))).twist (lag d • (p i + c i - p i))) (good.mono iso) (good.mono light) (by omega)
  refine (three unit ((congrArg (|_ - ·|) eq).ge.trans first) main second).trans ?_
  rw [hδ]; linarith only [mul_le_mul_of_nonneg_right l₂ pos.le, mul_le_mul_of_nonneg_right l₁ (mul_nonneg ε0 m0)]

end FormsAsCovers.Summit.Prime.Rays
