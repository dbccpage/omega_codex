import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RayComparison.Arcs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Rays
open CategoryTheory QuaternionForms RamanujanBound Ram Filter Topology Robustness Robustness.Link Robustness.Values Finset
open Grand.Limit (Divisors IsConvex)
open Products.Rough (HasLengths convex_of convex_add convex_smul shift)
open Transport (IsAmple AreSmall)
open Transport.Frame (rowModuleFunctor)
open Summit.Near (EvenSiteBaseChange)
open Ranks (IsRank)
open Prime.StrongRankDescent hiding exists_true

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {N : ℕ} {ε : ℝ}

set_option maxHeartbeats 600000 in
theorem exists_doubling_rank_comparison (d : ℕ) : ∃ n : ℕ, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H H'} {h : Deg H} {p W b : Deg H'} {N L : ℕ} {ε η m δ B} (s : SmallSlopeLinePolarisation h p N ε) (T : ShiftRepresentation Y)
    {E : Y.Sheaf H} {S : Products.GradedSubmodules E.M} (A j k : ℕ), A + j + k + n ≤ L ∧ L ≤ N → 0 ≤ η → 0 ≤ ε * m → n * (η + ε * m) ≤ δ → IsAmple (X.line.self.all.rich H') p →
    AreSmall X.line.self {W.1} ((2 : ℝ)⁻¹ • p) → IsReady ((Products.GradedSubmodules.quot S).twist ((d + 1) • h)) h {((s.toCircleProduct T).mid W).1} L η m B → IsConvex b.1 → (s.toCircleProduct T).mid b = j • h →
    IsConvex (k • p - b).1 → letI F := twistedQuotientProduct (s.toCircleProduct T) S ((d + 1) • h); IsRegularRay (𝕋 := rooted Y.line) A δ ((rowModuleFunctor _ _).obj F) p b W ∧ ∀ i ∈ Set.Icc 1 A, len (F.obj (i • p + b)) ≤ m := by
  refine (exists_long_axes d).imp fun n axes P _ X Y H H' h p W b N L ε η m δ B s T E S A j k ⟨low, high⟩ η0 ε0 le am small ready cv mid short => ?_
  have _ : HasLengths ((Products.GradedSubmodules.quot S).twist ((d + 1) • h)) := fun a => hasLengths_quot (M := E.M) _
  obtain ⟨𝔸, deg, reg⟩ := axes (J := A + j + k) s T low high η0 ε0 am ready.plain ready.rows
  have row (i : ℕ) : (s.toCircleProduct T).mid (i • p + b) = (i + j) • h := by rw [map_add, map_nsmul, mid, (s.mid_eq T).1, add_smul]
  have down {a : Deg H'} (c : IsConvex a.1) : IsConvex ((s.toCircleProduct T).mid a).1 := Summit.Line.isConvex_middle c
  have ah : IsAmple (Y.all.rich H) h := am.imp fun x => .imp_right fun c =>
    show Covers.Cvx (h - x • Tests.Space.polar H) from Covers.Cvx.congr (down (a := p - x • Tests.Space.polar H') c) (by rw [map_sub, map_smul, (s.mid_eq T).1]; exact congrArg (h - x • ·) (s.toCircleProduct T).mid_polar)
  refine ⟨⟨am, ⟨𝔸, deg, fun i ⟨_, l⟩ => (deg ▸ Products.Rough.koszulDefect_top_rowModule (𝔸 := 𝔸)).trans_le ((reg _ ⟨by omega, by omega⟩ _ (convex_add (convex_nsmul s.nef i) cv rfl) (row i) ?_).trans le)⟩,
    fun i ⟨_, _⟩ a c y z => lined_null _ (small _ rfl).1 z ?_⟩,
    fun i ⟨_, _⟩ => (len_lined (s.toCircleProduct T) ready.plain (row i)).trans (ready.rows.choose_spec.2 _ (mem_Icc.2 (by omega))).2⟩
  swap
  · have := breadth_nonneg (convex_add short (convex_nsmul s.nef (A + j - i)) (show (A + j + k) • p - (i • p + b) = _ by rw [sub_nsmul _ (by omega)]; module))
    rwa [map_sub, map_nsmul, nsmul_eq_mul, sub_nonneg] at this
  obtain ⟨l, eq⟩ : ∃ l, i + j = l + 1 := ⟨i + j - 1, by omega⟩
  have zero := (Summit.Model.Over.Sheaf.mul_twist ..).symm.trans (ready.kills (g := (s.toCircleProduct T).mid W) rfl l (mem_Icc.2 (by omega)))
  have move {a b c : Deg H} (e : b = c) (z : Summit.Model.Over.mul (Products.GradedSubmodules.quot S) a b 1 = 0) : Summit.Model.Over.mul (Products.GradedSubmodules.quot S) a c 1 = 0 := e ▸ z
  change (Rk (Summit.Model.Over.mul ((Products.GradedSubmodules.quot S).twist ((d + 1) • h)) ((s.toCircleProduct T).mid a) ((s.toCircleProduct T).mid c) 1).hom.range ⊥).toReal = 0
  rw [Summit.Model.Over.Sheaf.mul_twist]
  refine (congrArg (Summit.Model.reach (Products.GradedSubmodules.quot S) ((s.toCircleProduct T).mid a + (d + 1) • h) · 1) (show (s.toCircleProduct T).mid c + (d + 1) • h = (s.toCircleProduct T).mid a + (d + 1) • h + (s.toCircleProduct T).mid W by
    rw [← z, map_add]; module)).trans (reach_eq_zero_of_mul_eq_zero (W := (s.toCircleProduct T).mid W) (Products.Rough.isSheaf_of E) (Products.GradedSubmodules.proj S) (fun _ => Submodule.mkQ_surjective _)
    (add_smul l (d + 1) h ▸ ample_nsmul ah (by omega)) ?_ (move (add_right_comm ..) zero))
  convert (ah.smul (inv_pos.2 two_pos)).add (show (s.toCircleProduct T).mid ((2 : ℝ)⁻¹ • p - W) ∈ (Y.all.rich H).nef from down (a := (2 : ℝ)⁻¹ • p - W) (small.dom rfl).2) using 1
  rw [eq_sub_of_add_eq z, map_sub, ← y, row, eq, map_sub, map_smul, (s.mid_eq T).1]; module

set_option maxHeartbeats 600000 in
theorem exists_twistedQuotientProduct (d : ℕ) : ∃ n : ℕ, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H H'} {h : Deg H} {p W : Deg H'} {N K J : ℕ} {ε η m B δ} (s : SmallSlopeLinePolarisation h p N ε) (T : ShiftRepresentation Y)
    {E : Y.Sheaf H} {S : Products.GradedSubmodules E.M}, 2 * J + n < K → K ≤ N → 0 ≤ η → 0 ≤ ε * m → n * (η + ε * m) ≤ δ → IsAmple (X.line.self.all.rich H') p → AreSmall X.line.self {W.1} ((J : ℝ)⁻¹ • p) →
    IsReady ((Products.GradedSubmodules.quot S).twist ((d + 1) • h)) h {((s.toCircleProduct T).mid W).1} K η m B → ∃ Γ : Bed H' (rooted Y.line), Values.Covers Γ {W.1} p J δ (twistedQuotientProduct (s.toCircleProduct T) S ((d + 1) • h)) ∧
      ∀ x ∈ Set.Icc (1 : ℝ) J, Γ.R.dim (x • p) ≤ (J + (d + 2)) ^ d * B ∧ ∀ θ ≥ (0 : ℝ), ∀ ω ≥ 0, Hall Γ.R (x • p) (θ • p) ω := by
  refine (exists_covers d).imp fun n covers P _ X Y H H' h p W N K J ε η m B δ s T E S low high η0 ε0 le am small ready => ?_
  have _ : HasLengths ((Products.GradedSubmodules.quot S).twist ((d + 1) • h)) := fun a => hasLengths_quot (M := E.M) _
  obtain ⟨Γ, has, bed⟩ := covers (M := (Products.GradedSubmodules.quot S).twist ((d + 1) • h)) (B := B) s T low high η0 ε0 am small (by rw [zeroSlices, Set.image_singleton]; exact ready)
  exact ⟨Γ, covers_mono has le, bed⟩

section
variable {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} (T : PolarisedCircleProduct Y H H') {E : Y.Sheaf H} {S : Products.GradedSubmodules E.M} {o : Deg H}
  (plain : ∀ a, Summit.Model.Over.IsOver ((Products.GradedSubmodules.quot S).twist o) a ∧ tame ((Products.GradedSubmodules.quot S).twist o) a = ⊤)
include plain

set_option maxHeartbeats 600000 in
theorem ex_twistedQuotientProduct {t : ℚ} {g a b : Deg H'} (p : 0 ≤ (t : ℝ)) (e : ∀ x, g.1 x = t * |x.2|) (cg : IsConvex g.1) (c : IsConvex (a - g).1) (n : ℕ) (eq : a + n • g = b) (high : breadth b ≤ T.L)
    {δ} (pos : 0 ≤ δ) : Spreads (𝕋 := rooted Y.line) (twistedQuotientProduct T S o) a b δ (2 ^ n) :=
  have _ : HasLengths ((Products.GradedSubmodules.quot S).twist o) := fun _ => hasLengths_quot (M := E.M) _
  fun I => le_add_of_nonneg_of_le pos (ex_ends (M := (Products.GradedSubmodules.quot S).twist o) T p e (plain · |>.2) cg c I n eq high)

theorem len_twistedQuotientProduct {a b} (e : T.mid a = b) : len ((twistedQuotientProduct T S o).obj a) ≤ Summit.Model.dim ((Products.GradedSubmodules.quot S).twist o) b :=
  have _ : HasLengths ((Products.GradedSubmodules.quot S).twist o) := fun _ => hasLengths_quot (M := E.M) _
  len_lined T plain e

set_option maxHeartbeats 600000 in
theorem halves_twistedQuotientProduct (R : PolarisedCircleProduct Y H H') (same : R.toShiftRepresentation = T.toShiftRepresentation) (e : (R.L : ℕ) = 2 * T.L) : letI F := twistedQuotientProduct R S o
    ∃ u : F ⊞ F ⟶ twistedQuotientProduct T S o, ∀ a, breadth a ∈ Set.Icc (0 : ℝ) T.L → len ((F ⊞ F).obj a) = len ((twistedQuotientProduct T S o).obj a) ∧ isoError (u.app a) = 0 := by
  have _ : HasLengths ((Products.GradedSubmodules.quot S).twist o) := fun _ => hasLengths_quot (M := E.M) _
  obtain ⟨_, L, _⟩ := R
  subst same
  exact exists_halves (M := (Products.GradedSubmodules.quot S).twist o) T e plain

end

theorem chain_double {r q u v w z a c e : ℝ} (h₀ : |r - (u + u)| ≤ a) (h₁ : |2⁻¹ * v - 1 * u| ≤ c) (h₂ : |1 * v - w| ≤ c) (h₃ : |q - z| ≤ a) (eq : z = w) (le : 2 * a + 3 * c ≤ e) : |r - q| ≤ e := by
  rw [abs_le] at *; constructor <;> linarith

def RanksNearlyAgree {ι : Type} (𝒰 : Ultrafilter ι) {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange Y} (N : ℕ) (h W : ∀ i, Deg (H i)) (C ε : ℝ) (ρ ρ' : Ground H 𝕋 → ℝ) : Prop := ∀ ⦃M : Ground H 𝕋⦄ ⦃Γ η m⦄, 0 < η →
  IsUniform 𝒰 h N Γ → (∀ᶠ i in 𝒰, Values.Covers (Γ i) {(W i).1} (h i) N η (M i) ∧ ∀ n ∈ Set.Icc 1 N, len ((M i).obj (n • h i)) + η ≤ m) → |ρ M - ρ' M| ≤ C * η + ε * m

set_option maxHeartbeats 2400000 in
theorem exists_doubled (d n J : ℕ) [NeZero d] : ∀ᶠ N : ℕ in atTop, ∀ ⦃P ι : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃Y : X.Over⦄ ⦃𝒰 : Ultrafilter ι⦄ ⦃H H' : ι → _⦄ ⦃𝕋 : ι → EvenSiteBaseChange Y⦄
    ⦃h : ∀ i, Deg (H i)⦄ ⦃p c W : ∀ i, Deg (H' i)⦄ ⦃ε : ℝ⦄ (s : ∀ i, SmallSlopeLinePolarisation (h i) (p i) N ε) (s' : ∀ i, SmallSlopeLinePolarisation (h i) (p i + c i) N ε) (T : ∀ i, ShiftRepresentation (𝕋 i).base.flat)
    [∀ i, Fact (X.IsBig (H i))] [∀ i, Fact (X.line.IsBig (H' i))] ⦃t⦄ ⦃ρ ρ' : Ground H 𝕋 → ℝ⦄, letI u i := (2 : ℝ) • t i ∘ₗ shift (-(lag d • c i)); 0 ≤ ε →
    (∀ i, ((s' i).L : ℕ) = 2 * (s i).L ∧ (∃ x : ℚ, 0 ≤ (x : ℝ) ∧ ∀ y, (c i).1 y = x * |y.2|) ∧ IsConvex (c i).1 ∧ IsConvex (p i - c i).1) →
    Normed X.line 𝒰 N W u p 1 → Normed X.line 𝒰 N W u (p + c) 1 → Transport.Deep X.line 𝒰 t (fun i => {(W i).1}) p 1 →
    IsMeter 𝒰 n J (fun i => (s i).toCircleProduct (T i)) h p (fun i => {(W i).1}) t ρ → IsMeter 𝒰 n J (fun i => (s' i).toCircleProduct (T i)) h (p + c) (fun i => {(W i).1}) ((2 : ℝ) • t) ρ' →
    (∀ i, IsAmple (Y.all.rich (H i)) (h i) ∧ ∃ δ > (0 : ℝ), δ • (H' i).1 ≤ (p i).1) → RanksNearlyAgree 𝒰 N h (fun i => ((s i).toCircleProduct (T i)).mid (W i)) N (N * ε) ρ ρ' := by
  obtain ⟨⟨far, late⟩, line⟩ := (exists_line (d + 1)).choose_spec.choose_spec
  rw [← lag_def] at far line; rw [← delay_def] at line late
  obtain ⟨n', aux, n0⟩ := ((Values.exists_final (d + 1) (delay d)).and (eventually_gt_atTop 0)).exists
  obtain ⟨A, line, twist, A0⟩ := ((line n' n 0 zero_le_one).and ((exists_twist (d + 1) _ n' n (lag d) late).and (eventually_gt_atTop n'))).exists
  rw [show lag d + 0 = lag d from rfl] at line
  obtain ⟨⟨a₁, covers⟩, a₂, isRegularRay_of_isWide⟩ := And.intro (exists_twistedQuotientProduct d) (exists_doubling_rank_comparison d)
  obtain ⟨k, hk⟩ : ∃ k, last (d + 1) n + (3 * n ^ 2 + 4 * reward (d + 1) n) + 1 + (d + 1 + 1) + delay d ≤ k := ⟨_, le_rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, 2 * A + 3 * lag d + (a₁ + a₂ + 1) + 3 * J + k = L := ⟨_, rfl⟩
  obtain ⟨C, C1, level⟩ := exists_ready d L
  have trade : 0 ≤ conversionConstantCost d := by unfold conversionConstantCost; positivity
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  filter_upwards [level, eventually_ge_atTop L, large (3 * (A * (a₁ + a₂ : ℕ) * (2 * C))), large (2 * (J * C) + 3 * (A * ((a₁ + a₂ : ℕ) * (conversionConstantCost d * C) + 1)))]
    with N level l₀ l₁ l₂ P ι _ X Y 𝒰 H H' 𝕋 h p c W ε s s' T _ _ t ρ ρ' ε0 ends np nq deep ⟨ap, σ, final, I, le, down⟩ ⟨ag, σ', final', I', le', down'⟩ eff M Γ η m pos ⟨B, uniform⟩ cover
  clear late
  obtain ⟨ω, ω0, level⟩ := level B η pos
  obtain ⟨θ, ⟨r, level⟩, uniform⟩ := (level.and (uniform ω ω0)).exists
  have weak {t g} (norm : Normed X.line 𝒰 N W t g 1) {A} (pos : 0 < A) (le : A ≤ N) : Normed X.line 𝒰 A W t g 1 := ⟨norm.1, norm.le (inv_pos.2 (Nat.cast_pos.2 pos)) (by simpa), norm.3⟩
  obtain ⟨τ, middle⟩ := aux (𝕋 := lines 𝕋) ap (weak np n0 (by omega)).2 np.deep
  obtain ⟨U, good : ∀ᶠ i in 𝒰, i ∈ U, each⟩ := (uniform.and cover).exists_mem
  choose hall covered size using each
  have m0 : 0 ≤ m := let ⟨i, u⟩ := good.exists; (add_nonneg (len_nonneg _) pos.le).trans (size i u 1 ⟨le_rfl, by omega⟩)
  have _ i : Nonempty {E : (𝕋 i).base.flat.Sheaf (H i) // ∀ a, tame E.M a = ⊤} := ⟨Free.sheaf _ one_pos _, tame_free _⟩
  choose! E S ready link using fun i u => level (eff i).1 ((eff i).2.imp fun δ => .imp_right fun k => by rw [← (s i).polar, ← (s i).mid]; exact fun _ => k _) (hall i u) (covered i u) (size i u)
  clear level aux
  have _ i : Nonempty (Bed (H' i) (lines 𝕋 i)) := nonempty_freeCoverSubspace _ _
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (a₁ + a₂ : ℕ) * (conversionConstantCost d * (C * η) + ε * (2 * C * m)) + η := ⟨_, rfl⟩
  have η0 : 0 ≤ conversionConstantCost d * (C * η) := by positivity
  have z : 0 ≤ ε * (2 * C * m) := by positivity
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have within {a : ℕ} (l : a ≤ a₁ + a₂) : a * (conversionConstantCost d * (C * η) + ε * (2 * C * m)) ≤ δ := by grw [l, hδ]; exact le_add_of_nonneg_right pos.le
  have more i : ((s i).L : ℝ) ≤ (s' i).L := Nat.cast_le.2 (by have := (ends i).1; omega)
  let slow i : SmallSlopeLinePolarisation (h i) (p i) N ε := { s i with L := (s' i).L, slight := (s i).slight.trans (mul_le_mul_of_nonneg_left (more i) ε0), short := (s i).short.trans (more i) }
  let F i := twistedQuotientProduct ((s' i).toCircleProduct (T i)) (S i) ((d + 1) • h i)
  have mid i : ((s' i).toCircleProduct (T i)).mid (p i) = h i ∧ ((s' i).toCircleProduct (T i)).mid (c i) = 0 :=
    ⟨((slow i).mid_eq (T i)).1, Subtype.ext (funext fun _ => ((ends i).2.1.choose_spec.2 _).trans (by simp))⟩
  have cone i (x y v : ℝ) {a : Deg (H' i)} (e : a = x • p i + y • c i + v • (p i - c i) := by module) (x0 : 0 ≤ x := by positivity) (y0 : 0 ≤ y := by positivity) (v0 : 0 ≤ v := by positivity) :
    IsConvex a.1 := convex_add (convex_add (convex_smul (s i).nef x0) (convex_smul (ends i).2.2.1 y0) rfl) (convex_smul (ends i).2.2.2 v0) e
  have beds {t g} (s : ∀ i, SmallSlopeLinePolarisation (h i) (g i) N ε) (norm : Normed X.line 𝒰 N W t g 1) : ∃ Γ : ∀ i, Bed (H' i) (lines 𝕋 i), IsUniform 𝒰 g A Γ ∧
      ∀ᶠ i in 𝒰, Values.Covers (Γ i) {(W i).1} (g i) A δ (twistedQuotientProduct ((s i).toCircleProduct (T i)) (S i) ((d + 1) • h i)) := by
    obtain ⟨Γ, k⟩ := Filter.skolem (α := fun i => Bed (H' i) (lines 𝕋 i)) |>.1 ((good.and (weak norm A0.pos (by omega)).2).mono fun i u =>
      covers (K := L) (B := r) (s i) (T i) (by omega) l₀ η0 z (within le_self_add) (norm.ample i) u.2 (ready i u.1))
    exact ⟨Γ, ⟨_, fun ω z => eventually_nhdsWithin_of_forall fun θ y => k.mono fun i k x m => (k.2 x m).imp_right (· θ (le_of_lt y) ω z.le)⟩, k.mono fun _ => And.left⟩
  obtain ⟨⟨Γ₁, u₁, c₁⟩, Γ₂, u₂, c₂⟩ := And.intro (beds slow np) (beds s' nq)
  have half := good.and ((np.le (x := 2⁻¹) (by simp) (by rw [inv_inv]; norm_cast; omega)).and (nq.le (x := 2⁻¹) (by simp) (by rw [inv_inv]; norm_cast; omega)))
  have low i u small {b} (j k) (l : j + k ≤ 3 * lag d) := isRegularRay_of_isWide (W := W i) (b := b) (slow i) (T i) A j k ⟨by omega, l₀⟩ η0 z (within le_add_self) (np.ample i) small (ready i u)
  have high i u small := isRegularRay_of_isWide (W := W i) (b := 0) (s' i) (T i) A 0 0 ⟨by omega, l₀⟩ η0 z (within le_add_self) (nq.ample i) small (ready i u) (cone i 0 0 0) (by simp) (cone i 0 0 0)
  have room : (0 : ℝ) ≤ lag d - (d + 1 + 1 : ℕ) := sub_nonneg.2 (Nat.cast_le.2 far)
  have side i u small : IsRegularRay (𝕋 := lines 𝕋 i) A δ ((rowModuleFunctor _ _).obj (F i)) (p i) (lag d • (p i + c i) - (d + 1 + 1) • p i) (W i) :=
    (low i u small (b := lag d • (p i + c i) - (d + 1 + 1) • p i) (lag d - (d + 1 + 1)) (2 * lag d) (by omega) (cone i (lag d - (d + 1 + 1 : ℕ)) (lag d) 0)
      (show ((s' i).toCircleProduct (T i)).mid _ = _ by simp only [map_sub, map_nsmul, map_add, mid, sub_nsmul _ far]; module) (cone i (d + 2) 0 (lag d))).1
  have short i u small (j : ℕ) l : len ((F i).obj (j • p i + lag d • (p i + c i))) ≤ 2 * C * m := (low i u small (b := lag d • (p i + c i)) (lag d) (2 * lag d) (by omega) (cone i (lag d) (lag d) 0)
    (show ((s' i).toCircleProduct (T i)).mid _ = _ by simp only [map_nsmul, map_add, mid, add_zero]) (cone i 0 0 (lag d))).2 j l
  have long i u small (j : ℕ) l : len ((F i).obj (j • (p i + c i))) ≤ 2 * C * m := (congrArg (len <| (F i).obj ·) (add_zero _).symm).trans_le ((high i u small).2 j l)
  have c0 i : 0 ≤ (c i).1 := fun _ => let ⟨_, z, e⟩ := (ends i).2.1; (mul_nonneg z (abs_nonneg _)).trans (e _).ge
  have fork : IsFork (𝕋 := lines 𝕋) A (lag d) δ 𝒰 (p + c) p W (2 * C * m) Γ₂ F :=
    ⟨δ0, u₂, .of_forall fun i => ⟨cone i 0 1 0 (a := p i + c i - p i), (eff i).2.imp fun _ => .imp_right (le_add_of_le_of_nonneg · (c0 i))⟩, c₂,
      half.mono fun i u => ⟨(high i u.1 u.2.2).1, side i u.1 u.2.1⟩, half.mono fun i u j l => ⟨long i u.1 u.2.2 j l, short i u.1 u.2.1 j l⟩⟩
  have test : (2 : ℝ) • t = fun i => (1 : ℝ) • ((2 : ℝ) • t i ∘ₗ shift (-(lag d • c i))) ∘ₗ shift (lag d • ((p + c) i - p i)) := funext fun i => .symm <|
    (one_smul ..).trans (LinearMap.ext fun q => congrArg (2 * t i ·) (funext fun a => congrArg q (show a + -(lag d • c i) + lag d • (p i + c i - p i) = a by module)))
  rw [test] at final'
  have main := line fork (c := 1) (by simp) (weak np A0.pos (by omega)) (weak nq A0.pos (by omega)) middle final'
  simp only [Pi.add_apply, add_sub_cancel_left] at main
  have bent : IsCoveredAndNearlyGenerated (𝕋 := lines 𝕋) A δ 𝒰 (lag d) p (lag d • c ·) W (2 * C * m) Γ₁ F := ⟨δ0, u₁, .of_forall (eff · |>.2), c₁, half.mono fun i u => by
    rintro _ ⟨x0, x1⟩ ⟨x, rfl⟩
    obtain ⟨⟨y, y0, ey⟩, rest⟩ := And.intro (ends i).2.1 (sub_nonneg.2 x1)
    obtain ⟨isRegularRay_of_isWide, k⟩ := low i u.1 u.2.1 (b := (x : ℝ) • lag d • c i) 0 (lag d) (by omega) (cone i 0 (x * lag d) 0)
      (show ((s' i).toCircleProduct (T i)).mid _ = _ by simp only [map_smul, map_nsmul, mid, smul_zero, zero_smul]) (cone i 0 ((1 - x) * lag d) (lag d))
    refine ⟨isRegularRay_of_isWide, fun j l => ⟨?_, k j l⟩⟩
    have fits := breadth_nonneg (cone i (a := N • p i - (j • p i + (x : ℝ) • lag d • c i)) (N - (j + lag d : ℕ)) ((1 - x) * lag d) (lag d) (x0 := sub_nonneg.2 (Nat.cast_le.2 (by have := l.2; omega))))
    rw [map_sub, map_nsmul, nsmul_eq_mul, sub_nonneg] at fits
    exact ex_twistedQuotientProduct (g := (x : ℝ) • c i) (t := x * y) (a := j • p i) ((s' i).toCircleProduct (T i)) (ready i u.1).plain (by push_cast; positivity) (fun _ => by dsimp; rw [ey]; push_cast; ring) (cone i 0 x 0)
      (cone i (j - 1) (1 - x) 1 (x0 := sub_nonneg.2 (mod_cast l.1))) (lag d) (by module) (fits.trans (slow i).short) δ0.le⟩
  have turn := twist (x := 1) (y := 2⁻¹) (V := W) bent (fun i => ⟨cone i 1 (lag d) 0, cone i 0 0 (lag d)⟩) (by simp) (by norm_num) ⟨np.1, (weak np A0.pos (by omega)).2, deep⟩
    ((weak np A0.pos (by omega)).2.mono fun _ k => ⟨le_rfl, k⟩) middle final fun i =>
      LinearMap.ext fun q => (inv_mul_cancel_left₀ two_ne_zero _).trans ((congrArg (t i) (funext fun a => congrArg q (neg_add_cancel_right a _))).trans (one_mul _).symm)
  have follows {R I σ ρ} (le : I ≤ J) (down : Follows (H' := H') 𝒰 R h I σ ρ) := (down (M := M) (m := m) (E := (E · |>.1)) (S := S) (η := C * η) (by positivity) (E · |>.2)
    (good.mono fun i u => ⟨(link i u).mono (by unfold last; omega), fun j ⟨_, _⟩ => (le_add_of_nonneg_right pos.le).trans (size i u j ⟨‹_›, by omega⟩)⟩)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) (by positivity))
  have _ i : Nonempty (F i ⊞ F i ⟶ twistedQuotientProduct ((s i).toCircleProduct (T i)) (S i) ((d + 1) • h i)) := ⟨0⟩
  choose! f same using fun i u => halves_twistedQuotientProduct ((s i).toCircleProduct (T i)) (ready i u).plain ((s' i).toCircleProduct (T i)) rfl (ends i).1
  have rank := final.isRank np.ample (fun _ => kind _ _ ∅) hk
  have light {ε} (s : ∀ i, SmallSlopeLinePolarisation (h i) (p i) N ε) i u {j} (l : j ∈ Icc 1 k) := (len_twistedQuotientProduct (a := j • p i) ((s i).toCircleProduct (T i)) (ready i u).plain (by rw [map_nsmul, ((s i).mid_eq _).1])).trans
    ((ready i u).rows.choose_spec.2 j (Icc_subset_Icc_right (by omega) l)).2
  replace same i u {j} (l : j ∈ Icc 1 k) := same i u (j • p i) ⟨breadth_nonneg (cone i j 0 0), (s i).short.trans' (by
    rw [map_nsmul, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by have := mem_Icc.1 l; omega)) (breadth_nonneg (s i).nef))⟩
  have equal := (Values.rank_congr rank f ⟨_, good.mono fun i u _ l => ⟨(same i u l).1.trans_le (light s i u l), nofun⟩⟩ ⟨_, good.mono fun i u _ l => ⟨light s i u l, nofun⟩⟩
    (good.mono fun i u _ l => (same i u l).2.le)).symm.trans (rank.sum (M := F) (M' := F) ⟨_, good.mono fun i u _ l => ⟨light slow i u l, nofun⟩⟩ ⟨_, good.mono fun i u _ l => ⟨light slow i u l, nofun⟩⟩)
  refine chain_double ((congrArg (|_ - ·|) equal).ge.trans (follows le down)) turn main (follows le' down') rfl ?_
  rw [hδ]; linarith only [mul_le_mul_of_nonneg_right l₂ pos.le, mul_le_mul_of_nonneg_right l₁ (mul_nonneg ε0 m0)]

end FormsAsCovers.Summit.Prime.Rays
