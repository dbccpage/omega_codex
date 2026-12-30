import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.CoveredModuleConversion

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory QuaternionForms RamanujanBound Filter Topology Robustness Robustness.Link Robustness.Values Finset
open Grand.Limit (Divisors IsConvex)
open Products.Rough (HasLengths ex_mono)
open Transport (IsAmple AreSmall)
open Transport.Frame (rowModuleFunctor)
open Summit.Near (EvenSiteBaseChange)
open Ranks (IsRank)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h : Deg H}

variable {ι : Type}

theorem IsReady.mono {M : Y.Mod H} {D K J η m m' B} (r : IsReady M h D K η m B) (l : J ≤ K) (le : m ≤ m') : IsReady M h D J η m' B :=
  ⟨r.cover, r.rows.imp fun _ => .imp_right fun k i o => (k i (Icc_subset_Icc_right l o)).imp_right le.trans', fun _ g i o => r.kills g i (Icc_subset_Icc_right l o)⟩

noncomputable def twistedQuotientProduct {H'} (T : PolarisedCircleProduct Y H H') {E : Y.Sheaf H} (S : Products.GradedSubmodules E.M) (g : Deg H) : GrMod (X.line.self.all.deg H') (GenericFibreTheory.Rational.Spaces Y.line.Cᵐᵒᵖ) :=
  Rate.Fast.toSpaces.obj ⟨(lined T).obj ((Products.GradedSubmodules.quot S).twist g), fun a => (@hasLengths_lined _ _ _ _ _ _ _ T ((Products.GradedSubmodules.quot S).twist g) (fun a => hasLengths_quot (M := E.M) (a + g)) a).1⟩

theorem len_twistedQuotientProduct {H'} (T : PolarisedCircleProduct Y H H') {E : Y.Sheaf H} (S : Products.GradedSubmodules E.M) (g a) : letI M := (Products.GradedSubmodules.quot S).twist g
    Summit.Model.Over.IsOver M (T.mid a) ∧ tame M (T.mid a) = ⊤ → len ((twistedQuotientProduct T S g).obj a) ≤ Summit.Model.dim M (T.mid a) := fun k =>
  (Rate.Fast.len_toSpaces ..).trans_le (((dim_turn (M := T.long _) (a := a)).trans (T.dim_long k.1 k.2)).trans_le (mul_le_of_le_one_left Summit.Model.dim_nonneg width_mem.2))

noncomputable abbrev lines (𝕋 : ι → EvenSiteBaseChange Y) (i : ι) : EvenSiteBaseChange X.line.self := rooted (𝕋 i).base.flat.line

def IsProduct {H H'} {𝕋 : EvenSiteBaseChange Y} [Fact (X.IsBig H.1)] (T : PolarisedCircleProduct 𝕋.base.flat H H') (h : Deg H) (K : ℕ) (η m : ℝ) (M : GrMod (Y.all.deg H) (GenericFibreTheory.Rational.Spaces 𝕋.base.Cᵐᵒᵖ))
    (M' : GrMod (X.line.self.all.deg H') (GenericFibreTheory.Rational.Spaces 𝕋.base.flat.line.Cᵐᵒᵖ)) : Prop :=
  ∃ (E : 𝕋.base.flat.Sheaf H) (S : Products.GradedSubmodules E.M), M' = twistedQuotientProduct T S ((d + 1) • h) ∧ (∃ D B, ∃ ε ≤ η, IsReady ((Products.GradedSubmodules.quot S).twist ((d + 1) • h)) h D K ε m B) ∧
    ∃ ε ≤ η, Converts h K ε ((((rowModuleFunctor _ _).obj M).twist ((d + 1) • h)).twist (1 • h)) S

def Follows (𝒰 : Ultrafilter ι) {H H' : ι → _} {𝕋 : ι → EvenSiteBaseChange Y} [∀ i, Fact (X.IsBig (H i).1)] (T : ∀ i, PolarisedCircleProduct (𝕋 i).base.flat (H i) (H' i)) (h : ∀ i, Deg (H i)) (N : ℕ)
    (σ : Ground H' (lines 𝕋) → ℝ) (τ : Ground H 𝕋 → ℝ) : Prop := ∀ ⦃M : Ground H 𝕋⦄ ⦃E : ∀ i, (𝕋 i).base.flat.Sheaf (H i)⦄ ⦃S : ∀ i, Products.GradedSubmodules (E i).M⦄ ⦃η m⦄, 0 ≤ η →
  (∀ i a, tame (E i).M a = ⊤) → (∀ᶠ i in 𝒰, Converts (h i) N η ((((rowModuleFunctor _ _).obj (M i)).twist ((d + 1) • h i)).twist (1 • h i)) (S i) ∧ ∀ n ∈ Set.Icc 1 N, len ((M i).obj (n • h i)) ≤ m) →
    |τ M - σ fun i => twistedQuotientProduct (T i) (S i) ((d + 1) • h i)| ≤ N * η

set_option maxHeartbeats 1000000 in
theorem exists_follows (d J : ℕ) [NeZero d] : ∀ᶠ N : ℕ in atTop, ∀ ⦃P ι : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃Y : X.Over⦄ (𝒰 : Ultrafilter ι) ⦃H H' : ι → _⦄ (𝕋 : ι → EvenSiteBaseChange Y)
    ⦃h : ∀ i, Deg (H i)⦄ ⦃p : ∀ i, Deg (H' i)⦄ (T : ∀ i, PolarisedCircleProduct (𝕋 i).base.flat (H i) (H' i)) (am : ∀ i, IsAmple (Y.all.rich (H i)) (h i)) (am' : ∀ i, IsAmple (X.line.self.all.rich (H' i)) (p i))
    [∀ i, Fact (X.IsBig (H i))], (∀ i, (T i).mid (p i) = h i) → ∀ σ, IsRank 𝒰 (L := fun i => stage (lines 𝕋 i) (am' i) (kind _ _ ∅)) J σ →
    ∃ τ : Ground H 𝕋 → ℝ, (∀ κ : ∀ i, _, ∀ K ≥ N, IsRank 𝒰 (L := fun i => stage (𝕋 i) (am i) (κ i)) K τ) ∧ Follows 𝒰 T h N σ τ := by
  filter_upwards [eventually_ge_atTop (3 * J + 2 * d + 4), eventually_ge_atTop (last d (3 * J) + (3 * (3 * J) ^ 2 + 4 * reward d (3 * J)) + 1 + (d + 1)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (10 * (3 * J : ℕ) ^ 2 + 2 * reward d (3 * J) : ℝ)] with N l₀ l₁ l₂ P ι _ X Y 𝒰 H H' 𝕋 h p T am am' _ mid σ r
  obtain ⟨τ, rank, same⟩ := StrongRankDescent.exists_true (Y := fun i => (𝕋 i).base.flat) T mid am r
  let μ : Values.ModuleRankFunction 𝒰 (fun i => (𝕋 i).base.flat) H := ⟨am, fun i => kind _ _ ∅, 3 * J, τ, rank, fun _ => rfl⟩
  refine ⟨μ.final, fun κ _ l => μ.isRank_final am κ (l₁.trans l), fun M E S η m pos t k => ?_⟩
  clear l₁
  have fits : ∀ᶠ i in 𝒰, ∀ j ≤ 3 * J + (d + 2), len ((M i).obj (j • h i + 1 • h i + (d + 1) • h i)) ≤ m := k.mono fun i k j l => by
    rw [← add_smul, ← add_smul]; exact k.2 _ ⟨by omega, by omega⟩
  have small : ∀ᶠ i in 𝒰, ∀ j ∈ Icc 1 (3 * J), Summit.Model.dim (Products.GradedSubmodules.quot (S i)) (j • h i + (d + 1) • h i) ≤ m + 2 * η := (k.and fits).mono fun i k j l => by
    rw [mem_Icc] at l; rw [← add_smul]
    exact (congrArg ENNReal.toReal (Rk.top_bot_quotient _)).trans_le (((k.1.1.linked _ le_rfl).ex_le (E i) ⟨by omega, by omega⟩).trans (add_le_add (k.2 _ (by omega)) le_rfl))
  let F : μ.Mod := @Values.ModuleRankFunction.Mod.mk _ _ _ _ _ _ _ _ μ (fun i => Products.GradedSubmodules.quot (S i)) (fun i => hasLengths_quot (M := (E i).M)) ⟨_, small⟩
  have fin i : HasLengths ((Products.GradedSubmodules.quot (S i)).twist ((d + 1) • h i)) := fun _ => hasLengths_quot (M := (E i).M) _
  let G i : GrMod ((𝕋 i).base.flat.all.deg (H i)) (GenericFibreTheory.Rational.Spaces (𝕋 i).base.flat.Cᵐᵒᵖ) :=
    Rate.Fast.toSpaces.obj ⟨(Products.GradedSubmodules.quot (S i)).twist ((d + 1) • h i), fun a => (fin i a).1⟩
  have size i a : len ((G i).obj a) = Summit.Model.dim (Products.GradedSubmodules.quot (S i)) (a + (d + 1) • h i) := Rate.Fast.len_toSpaces ..
  have eq := rank_congr rank (M' := G) (fun i => (GrMod.twistF _ _ ((d + 1) • h i)).map (ofWhole (F.M i)))
    (Values.ModuleRankFunction.Mod.isFit (E := F) ⊤ ⊥) ⟨m + 2 * η, small.mono fun i k j l => ⟨(size i (j • h i)).trans_le (k j l), nofun⟩⟩
    (.of_forall fun i j _ => have := isIso_ofWhole (M := F.M i) (j • h i + (d + 1) • h i); (isoError_of_isIso ((ofWhole (F.M i)).app _)).le)
  replace eq := eq.trans (@same _ fin (fun i => tame_twist (fun a => tame_of_onto (Products.GradedSubmodules.proj (S i)) (t i a) (Submodule.mkQ_surjective _)) _)
    ⟨m + 2 * η, small.mono fun _ k j l => k j (Icc_subset_Icc_right (by omega) l)⟩)
  replace eq : _ = σ fun i => twistedQuotientProduct (T i) (S i) ((d + 1) • h i) := eq.trans (congrArg σ (funext fun i => by unfold twistedQuotientProduct; rfl))
  rw [← eq]
  have := Values.ModuleRankFunction.ground_linked (μ := μ) (E := F) (S := ⊥) (M := fun i => ((M i).twist ((d + 1) • h i)).twist (1 • h i)) (η := η)
    ⟨m, fits.mono fun i k j l => k j (mem_Icc.1 l).2⟩ (k.mono fun i k => by rw [gradedPoints_obj_twist, gradedPoints_obj_twist]; exact (k.1.linked (last d (3 * J)) (by unfold last; omega)).quot)
  exact le_trans (le_of_eq (congrArg abs (congrArg₂ (· - ·) rfl rfl))) (this.trans (mul_le_mul_of_nonneg_right l₂ pos))

noncomputable def followed (d J : ℕ) [NeZero d] : ℕ := (exists_follows d J).exists.choose

set_option maxHeartbeats 1000000 in
theorem exists_descent (d J : ℕ) [NeZero d] : ∀ᶠ N : ℕ in atTop, ∀ ⦃P ι : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃Y : X.Over⦄ (𝒰 : Ultrafilter ι) ⦃H H' : ι → _⦄ (𝕋 : ι → EvenSiteBaseChange Y)
    ⦃h : ∀ i, Deg (H i)⦄ ⦃p : ∀ i, Deg (H' i)⦄ ⦃ε⦄ (s : ∀ i, SmallSlopeLinePolarisation (h i) (p i) N ε) (T : ∀ i, ShiftRepresentation (𝕋 i).base.flat) (am : ∀ i, IsAmple (Y.all.rich (H i)) (h i))
    (am' : ∀ i, IsAmple (X.line.self.all.rich (H' i)) (p i)) (κ : ∀ i, Ranks.Kind (Y.all.deg (H i))) [∀ i, Fact (X.IsBig (H i))], 0 ≤ ε → (∀ᶠ i in 𝒰, ∃ δ > (0 : ℝ), δ • (H i).1 ≤ (h i).1) →
    letI R := IsRank 𝒰 (L := fun i => stage (lines 𝕋 i) (am' i) (kind _ _ ∅)) J
    ∃ down : (Ground H' (lines 𝕋) → ℝ) → Ground H 𝕋 → ℝ, (∀ σ, R σ → IsRank 𝒰 (L := fun i => stage (𝕋 i) (am i) (κ i)) N (down σ) ∧
      ∃ K ≤ followed d J, Follows 𝒰 (fun i => (s i).toCircleProduct (T i)) h K σ (down σ)) ∧
      ∀ ⦃M : Ground H 𝕋⦄ ⦃Γ⦄ ⦃D : ι → _⦄ ⦃η m⦄, 0 < η → IsUniform 𝒰 h N Γ → (∀ᶠ i in 𝒰, AreSmall X.line.self (D i) ((J : ℝ)⁻¹ • p i) ∧
        Values.Covers (Γ i) (zeroSlices (D i)) (h i) N η (M i) ∧ ∀ n ∈ Set.Icc 1 N, len ((M i).obj (n • h i)) + η ≤ m) →
      ∃ (M' : Ground H' (lines 𝕋)) (Γ' : _), IsUniform 𝒰 p J Γ' ∧ (∀ σ, R σ → |down σ M - σ M'| ≤ N * η) ∧ ∀ᶠ i in 𝒰, Values.Covers (Γ' i) (D i) (p i) J (N * (η + ε * m)) (M' i) ∧
        (∀ n ∈ Set.Icc 1 J, len ((M' i).obj (n • p i)) ≤ N * m) ∧ IsProduct ((s i).toCircleProduct (T i)) (h i) J (N * η) (N * m) (M i) (M' i) := by
  obtain ⟨n, covers⟩ := exists_covers d
  obtain ⟨I, (_ : I = followed d J), follows⟩ := (fun {p : ℕ → Prop} (k : ∃ n, p n) => (⟨_, rfl, k.choose_spec⟩ : ∃ n, n = k.choose ∧ p n)) (exists_follows d J).exists
  obtain ⟨K, eq⟩ : ∃ K, 3 * J + n + I + 1 = K := ⟨_, rfl⟩
  obtain ⟨C, C1, level⟩ := exists_ready d K
  have trade : 0 ≤ conversionConstantCost d := by unfold conversionConstantCost; positivity
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  filter_upwards [level, eventually_ge_atTop K, large (2 * C), large (n * (conversionConstantCost d * C)), large (I * C), large (n * (2 * C)), large (conversionConstantCost d * C)]
    with N level l₀ l₂ l₃ l₄ l₅ l₆ P ι _ X Y 𝒰 H H' 𝕋 h p ε s T am am' κ _ ε0 eff
  choose! down rank near using follows 𝒰 𝕋 (fun i => (s i).toCircleProduct (T i)) am am' fun i => ((s i).mid_eq _).1
  refine ⟨down, fun σ r => ⟨rank σ r κ N (by omega), I, by omega, near σ r⟩, fun M Γ D η m pos ⟨B, uniform⟩ cover => ?_⟩
  obtain ⟨ω, ω0, level⟩ := level B η pos
  obtain ⟨θ, ⟨ρ, level⟩, uniform⟩ := (level.and (uniform ω ω0)).exists
  obtain ⟨U, good, each⟩ := (eff.and (uniform.and cover)).exists_mem
  change ∀ᶠ i in 𝒰, i ∈ U at good
  have m0 : 0 ≤ m := let ⟨_, k⟩ := cover.exists; (add_nonneg (len_nonneg _) pos.le).trans (k.2.2 1 ⟨le_rfl, by omega⟩)
  have room : 2 * J + n < K := by omega
  have p₀ : 0 ≤ C * η := by positivity
  have p₁ := mul_nonneg trade p₀
  have p₂ : 0 ≤ ε * (2 * C * m) := by positivity
  have p₃ : C * η ≤ N * η := by gcongr; linarith only [l₂, C1]
  have _ i : Nonempty {E : (𝕋 i).base.flat.Sheaf (H i) // ∀ a, tame E.M a = ⊤} := ⟨Free.sheaf _ one_pos _, tame_free _⟩
  choose! E S ready link using fun i (u : i ∈ U) => level (am i) (each i u).1 (each i u).2.1 (each i u).2.2.2.1 (each i u).2.2.2.2
  have _ i : Nonempty (Bed (H' i) (lines 𝕋 i)) := nonempty_freeCoverSubspace _ _
  have _ i : HasLengths ((Products.GradedSubmodules.quot (S i)).twist ((d + 1) • h i)) := fun _ => hasLengths_quot (M := (E i).1.M) _
  choose! Γ' has hall using fun i (u : i ∈ U) => covers (M := (Products.GradedSubmodules.quot (S i)).twist ((d + 1) • h i)) (s i) (T i) room l₀ p₁ p₂ (am' i) (each i u).2.2.1 (ready i u)
  have small i u j (l : j ∈ Icc 1 (3 * J)) := ((ready i u).rows.choose_spec.2 j (Icc_subset_Icc_right (by omega) l)).2
  refine ⟨fun i => twistedQuotientProduct ((s i).toCircleProduct (T i)) (S i) ((d + 1) • h i), Γ',
    ⟨(J + (d + 2)) ^ d * ρ, fun ω z => eventually_nhdsWithin_of_forall fun θ y => good.mono fun i u x m => (hall i u x m).imp_right (· θ (le_of_lt y) ω z.le)⟩, fun σ r => ?_,
    good.mono fun i u => ⟨covers_mono (has i u) ?_, fun j l => ?_, (E i).1, S i, rfl,
      ⟨_, _, _, (mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right l₆ pos.le), (ready i u).mono (by omega) (mul_le_mul_of_nonneg_right l₂ m0)⟩, _, p₃, (link i u).mono (by unfold last; omega)⟩⟩
  · exact (near σ r (M := M) (S := S) (m := m) (E := (E · |>.1)) (η := C * η) p₀ (E · |>.2) (good.mono fun i u => ⟨(link i u).mono (by unfold last; omega), fun j l =>
      (le_add_of_nonneg_right pos.le).trans ((each i u).2.2.2.2 j ⟨l.1, l.2.trans (by omega)⟩)⟩)).trans ((mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right l₄ pos.le))
  · linarith only [mul_le_mul_of_nonneg_right l₃ pos.le, mul_le_mul_of_nonneg_right l₅ (mul_nonneg ε0 m0)]
  refine (len_twistedQuotientProduct _ _ _ _ ((ready i u).plain _)).trans ?_
  rw [map_nsmul ((s i).toCircleProduct (T i)).mid, ((s i).mid_eq _).1]
  exact (small i u j (mem_Icc.2 ⟨l.1, l.2.trans (Nat.le_mul_of_pos_left _ three_pos)⟩)).trans (mul_le_mul_of_nonneg_right l₂ m0)

theorem exists_meter (d K : ℕ) [NeZero d] : ∀ᶠ N : ℕ in atTop, ∀ ⦃P ι : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃Y : X.Over⦄ (𝒰 : Ultrafilter ι) ⦃H H' : ι → _⦄ (𝕋 : ι → EvenSiteBaseChange Y)
    ⦃h : ∀ i, Deg (H i)⦄ ⦃p : ∀ i, Deg (H' i)⦄ ⦃ε⦄ ⦃D : ι → _⦄ (s : ∀ i, SmallSlopeLinePolarisation (h i) (p i) N ε) (T : ∀ i, ShiftRepresentation (𝕋 i).base.flat) (am : ∀ i, IsAmple (Y.all.rich (H i)) (h i))
    (κ : ∀ i, Ranks.Kind (Y.all.deg (H i))) [∀ i, Fact (X.IsBig (H i))] [∀ i, Fact (X.line.IsBig (H' i))], ε ∈ Set.Icc 0 1 → (∀ i, IsAmple (X.line.self.all.rich (H' i)) (p i)) →
    (∀ᶠ i in 𝒰, (∃ δ > (0 : ℝ), δ • (H' i).1 ≤ (p i).1) ∧ AreSmall X.line.self (D i) ((N : ℝ)⁻¹ • p i)) →
    ∃ σ : (∀ i, Transport.Test (H' i)) → Ground H 𝕋 → ℝ, (∀ t, Transport.Deep X.line 𝒰 t D p 1 → IsRank 𝒰 (L := fun i => stage (𝕋 i) (am i) (κ i)) N (σ t)) ∧
      ∀ ⦃M : Ground H 𝕋⦄ ⦃Γ η m⦄, 0 < η → IsUniform 𝒰 h N Γ → (∀ᶠ i in 𝒰, Values.Covers (Γ i) (zeroSlices (D i)) (h i) N η (M i) ∧ ∀ n ∈ Set.Icc 1 N, len ((M i).obj (n • h i)) + η ≤ m) →
      ∃ Q, (∀ t, Transport.Deep X.line 𝒰 t D p 1 → ∀ᶠ i in 𝒰, |σ t M - Transport.value (t i) (Q i)| ≤ N ^ 2 * (η + ε * m)) ∧ ∃ J ∈ Set.Icc K N, IsTrue 𝒰 (𝕋 := lines 𝕋) p D J (3 * N * m) Q ∧
        ∀ᶠ i in 𝒰, ∃ M' Γ', IsProduct ((s i).toCircleProduct (T i)) (h i) J (N * η) (N * m) (M i) M' ∧ IsConverted Γ' (p i) (D i) K (J * (N * (η + ε * m))) M' (Q i) := by
  obtain ⟨J, ranks, J0⟩ := ((exists_ranks (d + 1) K).and (eventually_gt_atTop K)).exists
  filter_upwards [exists_descent d J, eventually_ge_atTop (J + 1)] with N main l P ι _ X Y 𝒰 H H' 𝕋 h p ε D s T am κ _ _ ⟨ε0, ε1⟩ am' small
  replace small := small.mono fun i => And.imp_right (small_of_le · (am' i).nef (inv_anti₀ (Nat.cast_pos.2 J0.pos) (Nat.cast_le.2 (Nat.le_of_succ_le l))))
  obtain ⟨σ, rank, true⟩ := ranks 𝒰 (lines 𝕋) am' (fun _ => kind _ _ ∅) small
  obtain ⟨down, low, near⟩ := main 𝒰 𝕋 s T am am' κ ε0 (small.mono fun i k => k.1.imp fun δ => .imp_right fun k => by rw [← (s i).polar, ← (s i).mid]; exact fun _ => k _)
  refine ⟨down ∘ σ, fun t k => (low _ (rank t k)).1, fun M Γ η m pos u cover => ?_⟩
  obtain ⟨M', Γ', u, near, has⟩ := near pos u ((small.mono fun _ => And.right).and cover)
  have le : η ≤ m := let ⟨_, k⟩ := cover.exists; (le_add_of_nonneg_left (len_nonneg _)).trans (k.2 1 ⟨le_rfl, by omega⟩)
  have := pos.trans_le le; have : 0 < N := by omega
  obtain ⟨Q, x, y, z⟩ := true (m := 3 * N * m) (by positivity) u (has.mono fun i k => ⟨le_rfl, k.1, fun n l => by grw [k.2.1 n l, le, ε1]; linarith⟩)
  refine ⟨Q, fun t k => (y t k).mono fun i e => (abs_sub_le ..).trans ((add_le_add (near _ (rank t k)) e).trans ?_), J, ⟨J0.le, by omega⟩, x, (has.and z).mono fun i k => ⟨_, _, k.1.2.2, k.2⟩⟩
  rw [sq, mul_assoc]
  exact le_trans (by push_cast; nlinarith only [show 0 ≤ N * (ε * m) by positivity]) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (by positivity))

end FormsAsCovers.Summit.Prime.StrongRankDescent
