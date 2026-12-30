import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Finset Filter Topology Transport
open Transport.Frame (rowModuleFunctor tiny tiny_spec chi_shift IsSharp Case)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw twAdd)
open Language.Thick (coh)
open Summit.Near (EvenSiteBaseChange)
open Products.Rough (HasLengths ex dm ex_mono constants isSharp_sharp submoduleKoszulLength)
open Ranks (IsRank IsFit)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {N K : ℕ} {η : ℝ}

set_option maxHeartbeats 1600000 in
theorem exists_true [NeZero d] {C : ℝ} {z : Fin (d + 1) → ℂ} (one : 1 ≤ C) (sum : ∑ n, z n = 1)
    (all : ∀ (i : Case d) (h : i.G), IsAmple i.A h → ∃ σ : Stability (i.𝔸.Mod i.c.R), IsSharp i.A h C z σ) (w : Framing d C) (n K : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange Y} {h : ∀ i, Deg (H i)}
    [∀ i, Fact (X.IsBig (H i))] {σ : ∀ i, Stability ((𝕋 i).base.flat.Cx (H i))} (f : ∀ i, IsSharp ((𝕋 i).base.flat.all.rich (H i)) (h i) C z (σ i)) {M : Ground H 𝕋}
    {Γ : ∀ i, Bed (H i) (𝕋 i)} {D' : ι → Set (P → ℝ)} {η m}, (∀ᶠ i in 𝒰, ∃ δ > (0 : ℝ), δ • (H i).1 ≤ (h i).1) → 0 < η → IsUniform 𝒰 h N Γ →
    (∀ᶠ i in 𝒰, Covers (Γ i) (D' i) (h i) N η (M i) ∧ ∀ n ∈ Set.Icc 1 N, len ((M i).obj (n • h i)) + η ≤ m) →
    ∃ Q, IsTrue 𝒰 (𝕋 := 𝕋) h D' N m Q ∧ (∀ {D : ι → Set (P → ℝ)} {t ρ} rank, letI μ : ModuleRankFunction 𝒰 (fun i => (𝕋 i).base.flat) H := ⟨(f · |>.ample), fun i => kind _ (H i) (D i), n, ρ, rank, fun _ => rfl⟩
      (∀ᶠ i in 𝒰, D i ⊆ D' i) → μ.Reads C w.o σ t → ∀ᶠ i in 𝒰, |μ.final M - value (t i) (Q i)| ≤ N * η) ∧ (∀ᶠ i in 𝒰, IsConverted (Γ i) (h i) (D' i) K (N * η) (M i) (Q i)) ∧
      ∃ x, ∀ᶠ i in 𝒰, Products.Rough.IsTame (h i) 1 x (Q i) ∧ ∃ Q₀, Q i = (tw _ _ (-((2 * d + 3) • h i))).obj Q₀ ∧ (kind _ (H i) (D' i)).Has (h i) Q₀ ∧
        IsTestObject C (h i) (σ i) ((tw _ _ (w.o • h i)).obj Q₀) := by
  obtain ⟨c, c0, bound⟩ := exists_bound one sum all w.o (2 * d + 3)
  obtain ⟨C₁, p₁, C₂, p₂, level⟩ := exists_level w (K + n + (d + 1))
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  filter_upwards [level, eventually_ge_atTop (last d (K + n + (d + 1)) + (d + 2)), large C₁, large C₂, large (tiny d C)⁻¹, large (c * cost d (2 * d + 3 : ℕ)),
    large (cost d (2 * d + 4 : ℕ) * ((d + 1) * (1 + (2 * C₁ + 3 * C₂)))), large ((10 * n ^ 2 + 2 * reward d n) * C₁ + 2 * n ^ 2 * C₂ + n * C₂ + 1)]
    with N level l₀ l₁ l₂ l₃ l₄ l₅ l₆ P ι _ X Y 𝒰 H 𝕋 h big σ f M Γ D' η m small pos ⟨B, uniform⟩ cover
  have am' i := (f i).ample
  obtain ⟨ω, ω0, level⟩ := level B η pos
  obtain ⟨θ, ⟨x, level⟩, uniform⟩ := (level.and (uniform ω ω0)).exists
  obtain ⟨U, good, each⟩ := (small.and (uniform.and cover)).exists_mem
  have _ i : Nonempty ((𝕋 i).base.flat.Sheaf (H i)) := ⟨Free.sheaf _ one_pos _⟩
  choose! E S Q has tame probe link free close full using fun i (u : i ∈ U) => level (f i) (each i u).1 (each i u).2.1 (each i u).2.2.1
  change ∀ᶠ i in 𝒰, i ∈ U at good
  have deeply y ε (p : ε > 0) : ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ i in 𝒰, 0 ≤ θ ∧ y * gauge (h i) θ (Q i) ≤ ε := by
    filter_upwards [((Products.Rough.tendsto_rpow (κ := 1) (by simp) (|y| * x)).mono_left nhdsWithin_le_nhds).eventually_le_const p, Ioc_mem_nhdsGT one_pos] with θ l m
    exact good.mono fun i u => ⟨m.1.le, (mul_le_mul (le_abs_self y) (tame i u θ m) (Ranks.Kind.gauge_nonneg (κ := kind _ (H i) ∅) m.1.le) (abs_nonneg _)).trans ((mul_assoc ..).ge.trans l)⟩
  have deep {D : ι → Set (P → ℝ)} (sub : ∀ᶠ i in 𝒰, D i ⊆ D' i) : Ranks.IsDeep 𝒰 (L := fun i => own (am' i) (kind _ (H i) (D i))) Q :=
    fun ε p => (deeply 1 ε p).mono fun _ l => (l.and (good.and sub)).mono fun i ⟨l, u, s⟩ => ⟨⟨(has i u).1, fun y m => (has i u).2 y ⟨s m.1, m.2⟩, nofun⟩, (one_mul _).ge.trans l.2⟩
  have old i (u : i ∈ U) j (l : j ≤ last d (K + n + (d + 1))) : len ((M i).obj (j • h i + 1 • h i + (d + 1) • h i)) + η ≤ m := by
    rw [← add_smul, ← add_smul]; exact (each i u).2.2.2 _ ⟨by omega, by omega⟩
  have new i (u : i ∈ U) j (l : j ≤ K + n + (d + 1)) : ex ⊤ ((S i).1 (j • h i + (d + 1) • h i)) + η ≤ m + 2 * (C₁ * η) := by
    have := ((link i u).linked _ le_rfl).ex_le (E i) (n := j + (d + 1)) ⟨by omega, by unfold last; omega⟩
    rw [← add_smul]; linarith only [this, old i u (j + (d + 1)) (by unfold last; omega)]
  refine ⟨fun i => (tw _ _ (-((2 * d + 3) • h i))).obj (Q i), ⟨fun ε p => (deeply _ ε p).mono fun _ l => l.mono fun i l => (gauge_tw (am' i).nef (dom_nsmul (am' i).nef _).2 l.1 _).trans l.2,
    good.mono fun i u => ?_, fun t a ε k a0 p => ?_⟩, fun {D t ρ} rank sub rows => ?_, good.mono fun i u => ⟨E i, S i, Q i, rfl, (isThick_iff (am' i)).2 (has i u).1, has i u,
      ⟨_, by gcongr, (link i u).mono (by unfold last; omega), (free i u · |>.mono (by unfold last; omega))⟩, _, by gcongr, (close i u).mono (by omega), fun j m => full i u j (Icc_subset_Icc_right (by omega) m)⟩,
    _, good.mono fun i u => ⟨tame_tw (tame i u) (am' i).nef (dom_nsmul (am' i).nef _).2, _, rfl, has i u, probe i u⟩⟩
  · have low : η ≤ m := (le_add_of_nonneg_left (len_nonneg _)).trans (old i u 0 zero_le)
    have := pos.trans_le low; have := cost_twist_constant_pos d (2 * d + 4 : ℕ)
    grw [size_twists (am' i).nef (dom_nsmul (am' i).nef (2 * d + 4)).2 (v := h i) (by module), ← l₅, mul_assoc, size_eq_sum, mul_assoc]
    gcongr
    refine (sum_le_card_nsmul _ _ ((1 + (2 * C₁ + 3 * C₂)) * m) fun j l => ?_).trans_eq (by simp)
    rw [mem_range] at l
    rw [Tests.Mods.row_tw, ← succ_nsmul]
    refine ((close i u).row_le (mem_Icc.2 (by omega))).trans ((add_le_add_left (congrArg ENNReal.toReal (QuaternionForms.Rk.top_bot_quotient _)).le _).trans ?_)
    change ex ⊤ ((S i).1 ((j + 1) • h i + (d + 1) • h i)) + _ ≤ _
    linarith only [new i u (j + 1) (by omega), pos, mul_le_mul_of_nonneg_left low p₁, mul_le_mul_of_nonneg_left low p₂]
  · filter_upwards [good, bound k a0 (deep (.of_forall fun _ => le_rfl)).modulus p] with i u l
    have f := f i
    have := size_nonneg (h i) ((tw _ _ (-((2 * d + 3) • h i))).obj (Q i))
    grw [l (big i).out f (small_of_le (Y := (𝕋 i).base.flat) (each i u).2.2.1.small (am' i).nef (inv_le_of_inv_le₀ (tiny_spec f.one_le).1 l₃)) (.zero_id (isZero_zero _) (Q i))
      (List.forall_mem_cons.2 ⟨⟨.zero (isZero_zero _), (isClass f _).zero⟩, List.forall_mem_singleton.2 ⟨has i u, probe i u⟩⟩) fun _ _ => le_rfl,
      size_back (am' i).nef (2 * d + 3) (Q i), ← l₄]
    linarith only
  refine (ModuleRankFunction.final_near _ rows (S := S) (m := m - η) (deep sub) pos (good.mono fun i u => ⟨(link i u).linked (last d n) (by unfold last; omega), (close i u).mono (show n ≤ _ by omega), probe i u,
    fun j (l : j ≤ last d n) => le_sub_iff_add_le.2 (old i u j (by unfold last at l ⊢; omega))⟩)).mono fun i l => l.trans ?_
  dsimp only; grw [← l₆]; linarith only

set_option maxHeartbeats 800000 in
theorem exists_ranks (d K : ℕ) [NeZero d] : ∀ᶠ N : ℕ in atTop, ∀ ⦃P ι : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃Y : X.Over⦄ (𝒰 : Ultrafilter ι) ⦃H : ι → (convex P).Convex⦄ (𝕋 : ι → EvenSiteBaseChange Y)
    ⦃h : ∀ i, Deg (H i)⦄ (am : ∀ i, IsAmple (Y.all.rich (H i)) (h i)) (κ : ∀ i, Ranks.Kind (Y.all.deg (H i))) ⦃D : ι → Set (P → ℝ)⦄ [∀ i, Fact (X.IsBig (H i))],
    (∀ᶠ i in 𝒰, (∃ δ > (0 : ℝ), δ • (H i).1 ≤ (h i).1) ∧ AreSmall Y (D i) ((N : ℝ)⁻¹ • h i)) →
    ∃ σ : (∀ i, Test (H i)) → (∀ i, (stage (𝕋 i) (am i) (κ i)).Mod) → ℝ, (∀ t, Deep X 𝒰 t D h 1 → IsRank 𝒰 N (σ t)) ∧
      ∀ ⦃M : ∀ i, (stage (𝕋 i) (am i) (κ i)).Mod⦄ ⦃Γ D' η m⦄, 0 < η → IsUniform 𝒰 h N Γ →
      (∀ᶠ i in 𝒰, D i ⊆ D' i ∧ Covers (Γ i) (D' i) (h i) N η (M i) ∧ ∀ n ∈ Set.Icc 1 N, len ((M i).obj (n • h i)) + η ≤ m) →
      ∃ Q, IsTrue 𝒰 (𝕋 := 𝕋) h D' N m Q ∧ (∀ t, Deep X 𝒰 t D h 1 → ∀ᶠ i in 𝒰, |σ t M - value (t i) (Q i)| ≤ N * η) ∧ ∀ᶠ i in 𝒰, IsConverted (Γ i) (h i) (D' i) K (N * η) (M i) (Q i) := by
  obtain ⟨C, z, one, sum, all⟩ := Transport.Frame.exists_sharp d
  obtain ⟨w⟩ := nonempty_framing d C
  obtain ⟨n, meter, n0⟩ := ((exists_meter one sum all w.o (2 * d + 3) (one_le_two.trans w.two) (3 * d + 2 + 2) w.b w.N w.C).and (eventually_gt_atTop 0)).exists
  filter_upwards [exists_true one sum all w n K, eventually_ge_atTop n, eventually_ge_atTop (last d n + (3 * n ^ 2 + 4 * reward d n) + 1 + (d + 1))]
    with N main l₀ l₁ P ι _ X Y 𝒰 H 𝕋 h am κ D big small
  choose τ f using fun i => (all ⟨(𝕋 i).base.flat.all.rich (H i), ⟨(𝕋 i).base.flat.Cᵐᵒᵖ⟩⟩ (h i) (am i) :
    ∃ σ : Stability ((𝕋 i).base.flat.Cx (H i)), IsSharp ((𝕋 i).base.flat.all.rich (H i)) (h i) C z σ)
  choose ρ rank rows using fun t => meter (𝒰 := 𝒰) (Y := fun i => (𝕋 i).base.flat) (t := t) (D := D) (σ := τ) f (fun i => w.window (Y := (𝕋 i).base.flat) (f i))
    (small.mono fun i s => ⟨(big i).out, small_of_le (Y := (𝕋 i).base.flat) s.2 (am i).nef (inv_anti₀ (Nat.cast_pos.2 n0) (Nat.cast_le.2 l₀))⟩)
  let μ t deep : ModuleRankFunction 𝒰 (fun i => (𝕋 i).base.flat) H := ⟨(f · |>.ample), fun i => kind _ (H i) (D i), n, ρ t deep, rank t deep, fun _ => rfl⟩
  choose! σ eq using fun t deep => exists_eq (a' := (μ t deep).final)
  refine ⟨σ, fun t deep => eq t deep ▸ (μ t deep).isRank_final am κ l₁, fun M Γ D' η m pos uniform cover => ?_⟩
  exact (main (𝕋 := 𝕋) (σ := τ) f (M := M) (small.mono fun _ => And.left) pos uniform (cover.mono fun _ => And.right)).imp fun Q => .imp_right <| .imp (fun k t deep =>
    eq t deep ▸ k (rank t deep) (cover.mono fun _ => And.left) (rows t deep)) And.left

theorem hasRanks (d : ℕ) [NeZero d] : ∀ᶠ N in atTop, HasRanks d N := (exists_ranks d 0).mono fun _ main _ _ _ _ _ 𝒰 _ 𝕋 _ am κ _ big small =>
  have _ i := Fact.mk (big i)
  (main 𝒰 𝕋 am κ small).imp fun _ => .imp_right fun k _ _ _ _ _ p u c => (k p u c).imp fun _ => .imp_right And.left

end FormsAsCovers.Summit.Robustness.Values
