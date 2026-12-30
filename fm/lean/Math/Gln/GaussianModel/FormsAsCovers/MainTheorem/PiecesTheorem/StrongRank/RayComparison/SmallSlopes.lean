import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RayComparison.NarrowTwist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.RankFunctionsAgree

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Rays
open CategoryTheory QuaternionForms RamanujanBound Filter Topology Robustness Robustness.Link Robustness.Values Finset
open Grand.Limit (Divisors IsConvex)
open Products.Rough (HasLengths convex_of convex_add convex_smul shift)
open Transport (IsAmple AreSmall)
open Transport.Frame (rowModuleFunctor)
open Summit.Near (EvenSiteBaseChange)
open Ranks (IsRank)
open Prime.StrongRankDescent hiding exists_true

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {N : ℕ} {ε : ℝ}

section
variable {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} {h e : Deg H} {p c f b : Deg H'}

structure IsWedge (δ : ℝ) (b : Deg H') : Prop where
  nonneg : 0 ≤ b.1
  mid (x : P) : b.1 (x, 0) = 0
  slight : |breadth b| ≤ δ

theorem IsWedge.smul {δ x : ℝ} (k : IsWedge δ b) (m : x ∈ Set.Icc 0 1) : IsWedge δ (x • b) :=
  ⟨smul_nonneg m.1 k.1, fun y => mul_eq_zero_of_right _ (k.mid y), by grw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg m.1, m.2, one_mul, k.slight]⟩

structure Bends (s : SmallSlopeLinePolarisation h p N ε) (K Λ : ℕ) (e : Deg H) (c f b : Deg H') : Prop where
  cv : IsConvex c.1
  flat (y : P × ℝ) : f.1 y = e.1 y.1
  zero : slopes f = 0
  le : f.1 ≤ c.1 ∧ ∀ x, c.1 (x, 0) = e.1 x
  slight : breadth (p + c - s.g) ≤ ε * s.L ∧ K * breadth c ≤ ε * s.L
  short : N * breadth (p + c) ≤ s.L
  wedge : IsWedge (ε * s.L) b
  wall : IsConvex (p + c + b).1 ∧ IsConvex (Λ • (p + c) - b).1

def Bends.linePolarisation {s : SmallSlopeLinePolarisation h p N ε} {K Λ} (k : Bends s K Λ e c f b) : SmallSlopeLinePolarisation (h + e) (p + c) N ε where
  L := s.L
  polar := s.polar
  mid := funext fun x => congrArg₂ (· + ·) (congrFun s.mid x) (k.le.2 _)
  u := s.u + f
  g := s.g
  flat x := congrArg₂ (· + ·) (s.flat x) (k.flat x)
  ends := s.ends
  le := add_sub_right_comm p c s.g ▸ add_le_add s.le k.le.1
  rest := convex_add s.rest k.cv (add_sub_right_comm ..)
  slight := k.slight.1
  short := k.short

set_option maxHeartbeats 800000 in
theorem leak_equation_arc_inclusion (T : PolarisedCircleProduct Y H H') {M : Y.Mod H} [HasLengths M] (plain : ∀ a, Summit.Model.Over.IsOver M a ∧ tame M a = ⊤) (k : IsWedge (ε * T.L) b) {a m}
    (le : Summit.Model.dim M (T.mid a) ≤ m) : letI F := Values.spaces ((lined T).obj M); equationIsoErrorLeak (𝕋 := rooted Y.line) F a (a + b) ≤ ε * m ∧ len (F.obj (a + b)) ≤ m := by
  have mid : T.mid (a + b) = T.mid a := Subtype.ext (funext fun x => add_eq_left.2 (k.mid x))
  refine ⟨?_, (len_lined T plain mid).trans le⟩
  have pos : 0 ≤ (a + b - a).1 := (add_sub_cancel_left a b).symm ▸ k.nonneg
  have _ : Mono (((lined T).obj M).act a (a + b) (X.line.self.all.of (a + b - a) 1)) := (ModuleCat.mono_iff_injective _).2 fun u v same => by
    have one {x y : Deg H} (e : y = x) : Function.Injective (Summit.Model.Over.mul M x y 1) := by
      rw [e, Summit.Model.Over.mul, sub_self, Tests.Filtration.of_one, M.act_one]; exact Function.injective_id
    have key := T.incl_mul (M := M) (Diagonal.PartialClassEmbedding.ground_mem Y.line (X.line.self.all.one pos)) (Y.all.one fun _ => pos _) (by simp only [map_one])
    have eq := (Diagonal.PartialClassEmbedding.groundMap Y.line H').res_act (turn (T.long M)) (X.line.self.all.one pos)
    exact T.incl_injective (one mid (((key u).symm.trans (congrArg (T.incl M (a + b)) ((congr($eq u).symm.trans same).trans congr($eq v)))).trans (key v)))
  have _ : Mono ((Values.spaces ((lined T).obj M)).act a (a + b) (X.line.self.all.of (a + b - a) 1)) :=
    (ObjectProperty.ι _).mono_of_mono_map ((GenericFibreTheory.Rational.toQuot _).map_mono (((lined T).obj M).act a (a + b) _))
  have size (a) : len ((Values.spaces ((lined T).obj M)).obj a) = _ := (Rate.Fast.len_toSpaces ..).trans (dim_turn.trans (PolarisedCircleProduct.dim_long T (a := a) (plain _).1 (plain _).2))
  have L0 : (0 : ℝ) < T.L := by simp
  have more := width_le (L := T.L) (v := slopes (a + b)) (w := slopes a)
  change _ ≤ _ + |breadth (a + b) - breadth a| / _ at more
  grw [map_add breadth, add_sub_cancel_left, k.slight, mul_div_cancel_right₀ _ L0.ne'] at more
  rw [equationIsoErrorLeak, isoError_eq, rank_of_mono, size, size, mid]
  linarith only [mul_le_mul_of_nonneg_right more (Summit.Model.dim_nonneg (M := M) (a := T.mid a)),
    mul_le_mul_of_nonneg_left le (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans k.slight) L0)]

end

set_option maxHeartbeats 1600000 in
theorem exists_ray_comparison_of_isWedge (d : ℕ) : ∃ n : ℕ, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H H'} {h : Deg H} {p c v W : Deg H'} {N L : ℕ} {ε η m δ} (s : SmallSlopeLinePolarisation h p N ε) (T : ShiftRepresentation Y)
    {M : Y.Mod H} [HasLengths M] (A j : ℕ) {b}, 2 * (A + j) + n < L → L ≤ N → 0 ≤ η → 0 ≤ ε * m → n * (η + ε * m) ≤ δ → IsAmple (X.line.self.all.rich H') p → 0 ≤ W.1 → slopes c = 0 →
    (∀ a, Summit.Model.Over.IsOver M a ∧ tame M a = ⊤) → IsRun (M.twist ((s.toCircleProduct T).mid c)) h ((s.toCircleProduct T).mid W) L η m → IsWedge (ε * s.L) v → j • p + c + v = b →
    IsRegularRay (𝕋 := rooted Y.line) A δ ((rowModuleFunctor _ _).obj (Values.spaces ((lined (s.toCircleProduct T)).obj M))) p b W := by
  obtain ⟨⟨n, isRegularRay_of_isWide⟩, w, big⟩ := And.intro (exists_isRegularRay d) (exists_nat_ge (Ranks.weight (d + 1)))
  refine ⟨n + w + 2 * (d + 3), fun {P _ X Y H H' h p c v W N L ε η m δ} s T M _ A j b low high η0 ε0 le am W0 flat plain run wedge e => ?_⟩
  subst e
  obtain ⟨𝔸, deg, reg⟩ := (isRegularRay_of_isWide s T (A + (d + 3)) j (by omega) high η0 ε0 le_rfl am W0 flat plain run rfl).flaw
  have mid : (s.toCircleProduct T).mid v = 0 := Subtype.ext (funext wedge.mid)
  refine ⟨am, ⟨𝔸, deg, fun k ⟨_, _⟩ => ?_⟩, fun k ⟨_, _⟩ a b y z => spaces_kills (lined_kills _ W0 z (mul_untwist (g := (s.toCircleProduct T).mid c) <|
    run.kills (k + j) (mem_Icc.2 (by omega)) _ _ (by simp only [← y, map_add, map_nsmul, s.mid_eq, mid]; module) (by rw [← z, map_add]; module)))⟩
  obtain ⟨f, eq⟩ := exists_equation (𝕋 := rooted Y.line) (Values.spaces ((lined (s.toCircleProduct T)).obj M)) 0 v
  have near := (Ranks.defect_le_add_of_isoError_le (𝔸 := 𝔸) (c := k • p + (j • p + c)) (η := ε * m) f fun i l => by
    rw [eq, add_zero]
    exact (leak_equation_arc_inclusion (s.toCircleProduct T) plain wedge ((congrArg (Summit.Model.dim M) (by simp only [deg, map_add, map_nsmul, s.mid_eq]; module)).trans_le
      (run.rows.choose_spec.2 (k + j + i) (mem_Icc.2 (by omega))).2)).1).2
  have same (a) := deg ▸ Products.Rough.koszulDefect_top_rowModule (𝔸 := 𝔸) (N := Values.spaces ((lined (s.toCircleProduct T)).obj M)) (a := a)
  rw [Hodge.koszulHomologyLength_twist, Hodge.koszulHomologyLength_twist, add_zero, add_assoc] at near
  refine (same _).trans_le (near.trans ((add_le_add ((same _).ge.trans (reg k ⟨‹_›, by omega⟩)) (mul_le_mul big (le_add_of_nonneg_left η0) ε0 w.cast_nonneg)).trans (le.trans' ?_)))
  rw [← add_mul]; gcongr; exact_mod_cast le_self_add

theorem near_twists {ι : Type} {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange Y} {h a b : ∀ i, Deg (H i)} {am : ∀ i, IsAmple (Y.all.rich (H i)) (h i)} {σ η m}
    (k : IsRank 𝒰 (L := fun i => stage (𝕋 i) (am i) (kind _ _ ∅)) N σ) (M : Ground H 𝕋)
    (near : ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 N, len ((M i).obj (n • h i + a i)) ≤ m ∧ equationIsoErrorLeak (M i) (n • h i + a i) (n • h i + b i) ≤ η ∧ len ((M i).obj (n • h i + b i)) ≤ m) :
    |σ (fun i => (M i).twist (a i)) - σ fun i => (M i).twist (b i)| ≤ N * (N * η) := by
  choose f eq using fun i => exists_equation (M i) (a i) (b i)
  exact k.near f ⟨m, near.mono fun _ k n l => ⟨(k n l).1, nofun⟩⟩ ⟨m, near.mono fun _ k n l => ⟨(k n l).2.2, nofun⟩⟩
    (near.mono fun i k => (sum_le_card_nsmul _ _ η fun n l => (eq i _).trans_le (k n l).2.1).trans (by simp))

theorem abs_sub_le_of_chain {r u v w z y q a b c e : ℝ} (h₀ : |r - u| ≤ a) (h₁ : |u - v| ≤ b) (h₂ : |1 * v - w| ≤ c) (h₃ : |1 * z - 1 * w| ≤ c) (h₄ : |y - z| ≤ b) (h₅ : |q - y| ≤ a)
    (le : 2 * (a + b + c) ≤ e) : |1 * r - q| ≤ e := by rw [abs_le] at *; constructor <;> linarith

set_option maxHeartbeats 1200000 in
theorem exists_rays_agree_of_small_slopes (d n J Λ : ℕ) [NeZero d] {K} (one : K ∈ Set.Icc (lag d) (lag d + 1)) : ∀ᶠ N : ℕ in atTop, ∀ ⦃P ι : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃Y : X.Over⦄ ⦃𝒰 : Ultrafilter ι⦄
    ⦃H H' : ι → _⦄ ⦃𝕋 : ι → EvenSiteBaseChange Y⦄ ⦃h e : ∀ i, Deg (H i)⦄ ⦃p c f b W V : ∀ i, Deg (H' i)⦄ ⦃ε : ℝ⦄ (s : ∀ i, SmallSlopeLinePolarisation (h i) (p i) N ε) (T : ∀ i, ShiftRepresentation (𝕋 i).base.flat)
    [∀ i, Fact (X.IsBig (H i))] [∀ i, Fact (X.line.IsBig (H' i))] ⦃t⦄ ⦃ρ ρ' : Ground H 𝕋 → ℝ⦄, letI R i := (s i).toCircleProduct (T i); 0 ≤ ε → (∀ i, Bends (s i) K Λ (e i) (c i) (f i) (b i)) →
    Normed X.line 𝒰 N W t p 1 → Normed X.line 𝒰 N W t (p + c) 1 → Transport.Deep X.line 𝒰 (fun i => t i ∘ₗ shift (K • c i)) (fun i => {(W i).1}) (p + c) 1 →
    IsMeter 𝒰 n J R h p (fun i => {(W i).1}) t ρ → IsMeter 𝒰 n J R (h + e) (p + c) (fun i => {(V i).1}) (fun i => t i ∘ₗ shift (K • c i - b i)) ρ' →
    (∀ᶠ i in 𝒰, (∃ δ > (0 : ℝ), δ • (H' i).1 ≤ (p i + c i).1) ∧ (W i).1 ≤ (V i).1 ∧ AreSmall X.line.self {(V i).1} ((N : ℝ)⁻¹ • (p i + c i))) →
    Agrees 𝒰 N K h e (fun i => (R i).mid (W i)) 1 ε ρ ρ' := by
  obtain ⟨⟨far, late⟩, line⟩ := (exists_line (d + 1)).choose_spec.choose_spec
  rw [← lag_def] at far line; rw [← delay_def] at line late
  obtain ⟨⟨n', aux, n0⟩, least, most⟩ := And.intro ((Values.exists_final (d + 1) (delay d)).and (eventually_gt_atTop 0)).exists one
  replace line := line n n' (K - lag d) (by omega); rw [Nat.add_sub_cancel' least] at line
  obtain ⟨A, line, twist, A0⟩ := (line.and ((exists_twist (d + 1) _ n n' Λ late).and (eventually_gt_atTop n'))).exists
  obtain ⟨⟨a₁, covers⟩, a₂, isRegularRay_of_isWide⟩ := And.intro (exists_covers d) (exists_ray_comparison_of_isWedge d)
  obtain ⟨k, hk⟩ : ∃ k, last (d + 1) n + (3 * n ^ 2 + 4 * reward (d + 1) n) + 1 + (d + 1 + 1) + delay d ≤ k := ⟨_, le_rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, 2 * (A + K) + (a₁ + a₂ + 1) + 3 * J + k = L := ⟨_, rfl⟩
  obtain ⟨C, C1, level⟩ := exists_serves d K L
  have trade : 0 ≤ conversionConstantCost d := by unfold conversionConstantCost; positivity
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  filter_upwards [level, eventually_ge_atTop (last d L + K + (2 * d + 3)), large (2 * ((A * (a₁ + a₂ + 1 : ℕ) + k * k) * (2 * C))),
    large (2 * (J * C + A * ((a₁ + a₂ + 1 : ℕ) * (conversionConstantCost d * C) + 1)))]
    with N level l₀ l₁ l₂ P ι _ X Y 𝒰 H H' 𝕋 h e p c f b W V ε s T _ _ t ρ ρ' ε0 bend np nq deep ⟨_, σ, final, I, le, down⟩ ⟨ag, σ', final', I', le', down'⟩ more M Γ η m pos ⟨B, uniform⟩ cover
  unfold last at l₀; clear late
  obtain ⟨ω, ω0, level⟩ := level B η pos
  obtain ⟨θ, ⟨r, level⟩, uniform⟩ := (level.and (halves.eventually (uniform ω ω0))).exists
  have less : (N : ℝ)⁻¹ ≤ (A : ℝ)⁻¹ := inv_anti₀ (Nat.cast_pos.2 A0.pos) (Nat.cast_le.2 (by omega))
  have weak {g} (norm : Normed X.line 𝒰 N W t g 1) : Normed X.line 𝒰 A W t g 1 := ⟨norm.1, norm.le (inv_pos.2 (Nat.cast_pos.2 A0.pos)) (by rw [inv_inv]; norm_cast; omega), norm.3⟩
  obtain ⟨τ, middle⟩ := aux (𝕋 := lines 𝕋) ag (nq.le (inv_pos.2 (Nat.cast_pos.2 n0)) (by rw [inv_inv]; norm_cast; omega)) deep
  obtain ⟨U, good : ∀ᶠ i in 𝒰, i ∈ U, each⟩ := (uniform.and ((weak nq).small.and (more.and cover))).exists_mem
  choose hall small eff wide covered using each
  have m0 : 0 ≤ m := let ⟨i, u⟩ := good.exists; (add_nonneg (len_nonneg _) pos.le).trans ((wide i u).len_le 1 (by omega) (.inl rfl))
  have all i : ∃ (E E' : (𝕋 i).base.flat.Sheaf (H i)) (S : Products.GradedSubmodules E.M) (S' : Products.GradedSubmodules E'.M), ((∀ a, tame E.M a = ⊤) ∧ ∀ a, tame E'.M a = ⊤) ∧ (i ∈ U →
      letI Q := (Products.GradedSubmodules.quot S).twist ((d + 1) • (h i + e i)); letI V := ((s i).toCircleProduct (T i)).mid (W i)
      Serves (h i + e i) V L (C * η) (2 * C * m) (M i) S ∧ Serves (h i) V L (C * η) (2 * C * m) ((M i).twist ((K + (2 * d + 3)) • e i)) S' ∧
        (Products.GradedSubmodules.quot S').twist ((d + 1) • h i) = Q.twist (K • e i) ∧ IsReady Q (h i + e i) {V.1} L (conversionConstantCost d * (C * η)) (2 * C * m) r) := by
    by_cases u : i ∈ U; swap; exact ⟨Free.sheaf _ one_pos _, Free.sheaf _ one_pos _, ⊥, ⊥, ⟨tame_free _, tame_free _⟩, (u · |>.elim)⟩
    obtain ⟨E, E', S, S', k⟩ := level (wide i u) ((eff i u).1.imp fun δ => .imp_right fun k => by rw [← (s i).polar, ← (bend i).linePolarisation.mid]; exact fun _ => k _) (covered i u) (hall i u)
    exact ⟨E, E', S, S', ⟨k.1.tame, k.2.1.tame⟩, fun _ => k⟩
  choose E E' S S' plain long short same ready using all
  clear level aux
  have _ i : Nonempty (Bed (H' i) (lines 𝕋 i)) := nonempty_freeCoverSubspace _ _
  have _ i : HasLengths ((Products.GradedSubmodules.quot (S i)).twist ((d + 1) • (h i + e i))) := fun a => hasLengths_quot (M := (E i).M) _
  have _ i : HasLengths ((Products.GradedSubmodules.quot (S' i)).twist ((d + 1) • h i)) := fun a => hasLengths_quot (M := (E' i).M) _
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (a₁ + a₂ + 1 : ℕ) * (conversionConstantCost d * (C * η) + ε * (2 * C * m)) + η := ⟨_, rfl⟩
  have η0 : 0 ≤ conversionConstantCost d * (C * η) := by positivity
  have z : 0 ≤ ε * (2 * C * m) := by positivity
  have within {a : ℕ} (l : a ≤ a₁ + a₂ + 1) : a * (conversionConstantCost d * (C * η) + ε * (2 * C * m)) ≤ δ := by grw [l, hδ]; exact le_add_of_nonneg_right pos.le
  have mid i : letI R := (s i).toCircleProduct (T i); R.mid (p i) = h i ∧ R.mid (c i) = e i ∧ R.mid (f i) = e i :=
    ⟨((s i).mid_eq _).1, Subtype.ext (funext (bend i).le.2), Subtype.ext (funext fun _ => (bend i).flat _)⟩
  have zero i : slopes (K • f i) = 0 := by rw [map_nsmul, (bend i).zero, smul_zero]
  have eq i u := (same i u).trans (congrArg _ (show K • e i = ((s i).toCircleProduct (T i)).mid (K • f i) by rw [map_nsmul, (mid i).2.2]))
  have wedge i : IsWedge (ε * (s i).L) (K • (c i - f i)) := ⟨nsmul_nonneg (sub_nonneg.2 (bend i).le.1) K, fun x => by simp [(bend i).le.2, (bend i).flat], by
    rw [map_nsmul, map_sub, show breadth (f i) = 0 by simp [breadth, (bend i).zero], sub_zero, abs_of_nonneg (nsmul_nonneg (breadth_nonneg (bend i).cv) _), nsmul_eq_mul]; exact (bend i).slight.2⟩
  let F i := twistedQuotientProduct ((s i).toCircleProduct (T i)) (S i) ((d + 1) • (h i + e i))
  have high i u {v} (w : IsWedge (ε * (s i).L) v) {j} (l : j ∈ Icc 1 L) := leak_equation_arc_inclusion (a := j • (p i + c i)) ((s i).toCircleProduct (T i)) (ready i u).plain w
    (by simpa only [map_add, map_nsmul, mid] using ((long i u).rows.choose_spec.2 j l).2)
  have row i (u : i ∈ U) {j} (l : j ∈ Icc 1 L) : Summit.Model.dim ((Products.GradedSubmodules.quot (S i)).twist ((d + 1) • (h i + e i))) (((s i).toCircleProduct (T i)).mid (j • p i + K • f i)) ≤ 2 * C * m := by
    simpa only [map_add, map_nsmul, mid, same i u] using! ((short i u).rows.choose_spec.2 j l).2
  have low i u {j} (l : j ∈ Icc 1 L) := (show j • p i + K • f i + K • (c i - f i) = j • p i + K • c i by module) ▸
    And.intro ((len_lined ((s i).toCircleProduct (T i)) (ready i u).plain rfl).trans (row i u l)) (leak_equation_arc_inclusion ((s i).toCircleProduct (T i)) (ready i u).plain (wedge i) (row i u l))
  choose! Γ' has bed using fun i u => covers (K := L) (M := (Products.GradedSubmodules.quot (S i)).twist ((d + 1) • (h i + e i))) (B := r) (bend i).linePolarisation (T i) (by omega) (by omega) η0 z (nq.ample i) (small i u)
    (by rw [zeroSlices, Set.image_singleton]; exact ready i u)
  have bent : IsCoveredAndNearlyGenerated (𝕋 := lines 𝕋) A δ 𝒰 Λ (p + c) b W (2 * C * m) Γ' F := ⟨by rw [hδ]; positivity,
    ⟨_, fun ω z => eventually_nhdsWithin_of_forall fun θ y => good.mono fun i u x m => (bed i u x m).imp_right (· θ (le_of_lt y) ω z.le)⟩, more.mono fun _ => And.left,
    good.mono fun i u => covers_mono (has i u) (within (by omega)), good.mono fun i u x unit _ =>
      ⟨isRegularRay_of_isWide (c := 0) (L := L) (bend i).linePolarisation (T i) A 0 (by omega) (by omega) η0 z (within (by omega)) (nq.ample i) (small i u _ rfl).1 (map_zero _) (ready i u).plain
        (by rw [map_zero, Values.twist_zero]; exact ⟨(long i u).rows, (long i u).kills⟩) ((bend i).wedge.smul unit) (by module), fun j ⟨_, _⟩ =>
          (high i u ((bend i).wedge.smul unit) (mem_Icc.2 (by omega))).imp_left fun l I => (leak_ex_top_le_add_ex_top _ _ _ I).trans (add_le_add (l.trans ((within le_add_self).trans' (by simpa using η0)))
            (le_mul_of_one_le_left (Products.Rough.ex_nonneg ..) (one_le_pow₀ one_le_two)))⟩⟩
  have main := line (𝕋 := lines 𝕋) (g := p + c) (h := p) (W := W) (Γ := Γ') (η := δ) (m := 2 * C * m) (M := F)
    ⟨bent.pos, bent.uniform, bent.le.mono fun i l => ⟨convex_of (bend i).cv (add_sub_cancel_left ..), l⟩, bent.covers, (good.and bent.regularRays).mono fun i ⟨u, k⟩ =>
      ⟨zero_smul ℝ (b i) ▸ (k 0 (by simp) ⟨0, by simp⟩).1, isRegularRay_of_isWide (L := L) (s i) (T i) A (K - (d + 1 + 1)) (by omega) (by omega) η0 z (within (by omega)) (np.ample i) (small i u _ rfl).1 (zero i)
        (ready i u).plain (eq i u ▸ ⟨(short i u).rows, (short i u).kills⟩) (wedge i) (by rw [sub_nsmul _ (by omega), Pi.add_apply]; module)⟩,
      (good.and bent.regularRays).mono fun i ⟨u, k⟩ j l => ⟨(congrArg (len <| (F i).obj ·) (by module)).trans_le ((k 0 (by simp) ⟨0, by simp⟩).2 j l).2,
        (congrArg (len <| (F i).obj ·) (by rw [Pi.add_apply]; module)).trans_le (low i u (j := j + K) (mem_Icc.2 (by have := l.2; omega))).2.2⟩⟩ (c := 1) (by simp) (weak np) (weak nq) final
    (by simpa only [Pi.add_apply, add_sub_cancel_left, one_smul] using middle)
  have turn := twist (x := 1) (y := 1) bent (bend · |>.wall) (by simp) (by simp) ⟨nq.1, (weak nq).2, deep⟩
    (more.mono fun i k => ⟨k.2.1, forall_eq.2 ⟨(k.2.2 _ rfl).1, _, rfl, (k.2.2.dom rfl).of_le (nq.ample i).nef less⟩⟩) final' middle fun i =>
      congrArg _ (LinearMap.ext fun q => congrArg (t i) (funext fun a => congrArg q (show a + (K • c i - b i) + b i = a + K • c i by module)))
  have first := (down (M := fun i => (M i).twist ((K + (2 * d + 3)) • e i)) (m := m) (E := E') (S := S') (η := C * η) (by positivity) (plain · |>.2)
    (good.mono fun i u => ⟨(short i u).link.mono (by unfold last; omega), fun j ⟨_, _⟩ =>
      (le_add_of_nonneg_right pos.le).trans ((wide i u).len_le j (by omega) (.inr rfl))⟩)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) (by positivity))
  have second := (down' (M := M) (m := m) (E := E) (S := S) (η := C * η) (by positivity) (plain · |>.1) (good.mono fun i u => ⟨(long i u).link.mono (by unfold last; omega), fun j ⟨_, _⟩ =>
    (le_add_of_nonneg_right pos.le).trans ((wide i u).len_le j (by omega) (.inl rfl))⟩)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le') (by positivity))
  have iso i u := exists_iso ((s i).toCircleProduct (T i)) ((ready i u).plain · |>.2) (zero i) (eq i u)
  have few {j} (l : j ∈ Icc 1 k) : j ∈ Icc 1 L := Icc_subset_Icc_right (by omega) l
  have equal := final_congr (𝕋 := lines 𝕋) final (M := fun i => (F i).twist (K • f i)) (M' := fun i => twistedQuotientProduct ((s i).toCircleProduct (T i)) (S' i) ((d + 1) • h i))
    (good.mono fun i u => (iso i u).map .symm) (good.mono fun i u j l => (low i u (few l)).1) hk
  have early := near_twists (𝕋 := lines 𝕋) (a := (K • f ·)) (b := (K • c ·)) (final.isRank np.ample (fun _ => kind _ _ ∅) hk) F (good.mono fun i u j l => low i u (few l))
  have later := near_twists (𝕋 := lines 𝕋) (a := fun _ => 0) (b := b) (final'.isRank nq.ample (fun _ => kind _ _ ∅) hk) F (good.mono fun i u j l =>
    ⟨zero_smul ℝ (b i) ▸ (high i u ((bend i).wedge.smul (x := 0) (by simp)) (few l)).2, by rw [add_zero]; exact high i u (bend i).wedge (few l)⟩)
  simp only [Values.twist_zero] at later; simp only [Pi.add_apply, add_sub_cancel_left] at main
  refine abs_sub_le_of_chain ((congrArg (|_ - ·|) equal).le.trans first) early main turn later second ?_
  rw [hδ]; linarith only [mul_le_mul_of_nonneg_right l₂ pos.le, mul_le_mul_of_nonneg_right l₁ (mul_nonneg ε0 m0)]

end FormsAsCovers.Summit.Prime.Rays
