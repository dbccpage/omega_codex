import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.ReadingUniformModulus
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.GroundFieldTest

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Generic Robustness.Ranks
open Transport.Frame (rowModuleFunctor)
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Diagonal.PartialClassEmbedding (groundMap)

section

variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r} {A : Rich 𝔸}
  [Ring R] [Algebra ℚ R] [BigLength R] {κ : Kind 𝒜} {h : G} {V : GrMod 𝒜 (ModuleCat.{0} R)} {η v w e f : ℝ} {s t : 𝔸.Mod R → ℝ}

theorem RoundingTestNear.add (k : RoundingTestNear κ h V s η v e) (l : RoundingTestNear κ h V t η w f) : RoundingTestNear κ h V (s + t) η (v + w) (e + f) := fun _ _ x y => by
  grw [Pi.add_apply, add_sub_add_comm, abs_add_le, k x y, l x y]

theorem RoundingTestNear.mul (k : RoundingTestNear κ h V t η v e) (c : ℝ) : RoundingTestNear κ h V (c * t ·) η (c * v) (|c| * e) := fun _ _ x y => by grw [← mul_sub, abs_mul, k x y]

theorem RoundingTestNear.sum {ι : Type} [Fintype ι] {t : ι → 𝔸.Mod R → ℝ} {v e : ι → ℝ} (k : ∀ i, RoundingTestNear κ h V (t i) η (v i) (e i)) : RoundingTestNear κ h V (∑ i, t i ·) η (∑ i, v i) (∑ i, e i) := fun _ _ x y => by
  grw [← Finset.sum_sub_distrib, Finset.abs_sum_le_sum_abs]; exact Finset.sum_le_sum fun i _ => k i x y

theorem IsUnitTest.roundingTestNear_of_isNear [HasStandard 𝔸] {t} (k : IsUnitTest A κ h t) (moves : Rate.Moves 𝒜 .univ) (am : IsAmple A h) (small : κ.Small A ((reach r : ℝ)⁻¹ • h)) (pos : 0 < η) {M Q}
    (onto : IsOnto V κ h (reach r)) (cast : Casts V ((rowModuleFunctor _ _).obj M) κ h (reach r) η) (near : Generic.IsNear κ h (reach r) M Q η) (le : |t Q - v| ≤ e) :
    RoundingTestNear κ h V (t ·) η v ((Scale.slack r + 1) * η + e) := fun _ _ x y => (abs_sub_le _ _ _).trans <| add_le_add (by
  simpa using k.agree (n := 1) (V' := V) moves am small le_rfl pos onto ⟨cast.1, ⟨fun _ => 𝟙 _, by simp⟩, fun _ _ => (by simp [error, two_mul] : _ = (0 : ℝ)).trans_le pos.le⟩
    (fun _ => cast.1) (fun _ _ _ _ => one_mul _) cast near x y) le

end

variable (d : ℕ) [NeZero d]

set_option maxHeartbeats 1600000 in
theorem value_of_round_bracket : ∀ᶠ N : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {D : Generic.Scale ℕ (Y.all.rich H)} {R : ℕ → Type} [∀ m, Ring (R m)]
    [∀ m, Algebra ℚ (R m)] [∀ m, BigLength (R m)] {M : Generic.Weak N D.𝒰 fun m => D.stage (R m) m} (ρ : M.FiniteModuleReading (reach d)) {K : M.Parts}
    {V : ∀ m, GrMod (Y.all.deg H) (ModuleCat.{0} (R m))} {θ : ℕ → Generic.Test (X.self.all.axes H)} {z c : Deg H} {W : ℕ → Deg H} {η v e : ℝ},
    Rate.Moves (X.self.all.deg H) .univ → 0 ≤ z.1 → (∀ m, D.κ m = kind Y z (W m) ∧ 0 ≤ (W m).1) → M.Steady K → M.Steady ⊤ → M.KoszulHomologyLE ⊤ K η → 0 < η →
    (∀ m, ∃ f : Shadow (M.V m) ((V m).twist c) {a | a ∈ (Y.all.rich H).nef}, ∀ a, Function.Surjective (f.app a) ∧ (K m).row a = (f.app a).hom.ker) →
    (∀ m, IsOnto (((groundMap Y H).res (V m)).twist c) (kind X.self z (W m)) (D.h m) (reach d) ∧ IsUnitTest (X.self.all.rich H) (kind X.self z (W m)) (D.h m) (θ m)) →
    (∀ m (E : (Y.all.axes H).Mod (R m)), (withUnit (D.stage (R m) m) (M.y m)).κ.Has (D.h m) E → θ m ((groundProper Y).cx (Tests.Space.polar H).2 E) = D.t E) →
    |D.bracket (R := R) 1 (ρ.mod ⊤ K) - v| ≤ e →
    ∀ᶠ m in D.𝒰, RoundingTestNear (kind X.self z (W m)) (D.h m) (((groundMap Y H).res (V m)).twist c) (θ m ·) (N * η) v (((2 * Scale.slack d + 11 * reach d ^ 2 + 1) * N + 1) * η + e) := by
  filter_upwards [exists_tame d (reach d), eventually_gt_atTop 0] with N tame N0 P _ X Y H D R _ _ _ M ρ K V θ z c W η v e moves pz eq steady top flawed pos onto unit same le
  have := NeZero.of_pos N0
  have cv (m) {a} (k : a ∈ window (D.κ m) (D.h m) (reach d)) := (window_nef (D.ample m).nef (fun y u => ⟨(D.small m).2 y u, M.tiny m y u⟩) k).1
  obtain ⟨σ, -, -, gives⟩ := tame M
  obtain ⟨E, deep, rounds⟩ := gives steady top pos flawed
  have both := Rays.alike_two σ ρ ⟨steady, top, flawed⟩ ⟨steady, top, flawed⟩ pos fun m _ _ _ _ _ _ _ _ n _ => ⟨_, ne_top_of_le_ne_top ((gauge_rows _).trans_ne (ENNReal.sum_ne_top.2 fun j _ =>
    ne_top_of_le_ne_top ((M.weak m).finite (cv m (n j))) ((Generic.Part.elen_mod_obj ..).trans_le ((QuaternionForms.Gauge.mono _ le_top bot_le).trans (elen_eq_top_bot _).ge))))
      (QuaternionForms.Gauge.mono _ le_top le_rfl), rfl, rfl⟩
  filter_upwards [rounds, Rays.bracket_near σ σ le_rfl ⟨steady, top, flawed⟩ pos deep (rounds.mono fun _ k => k.1.2)] with m ⟨⟨cast, near⟩, has⟩ close
  obtain ⟨f, onto⟩ := onto m
  replace cast := Rays.casts_onto (f.mono fun _ => cv m) (fun a => ⟨(onto ⟨a, cv m a.2⟩).1, (onto ⟨a, cv m a.2⟩).2, rfl⟩) cast
  have small := D.small m
  dsimp only [Scale.stage] at cast near
  rw [(eq m).1] at cast near small
  obtain ⟨x, y⟩ := rounds_ground pz (eq m).2 (D.ample m) cast near
  refine fun _ _ a b => ((unit m).2.roundingTestNear_of_isNear moves (D.ample m) ⟨fun _ e => e ▸ ⟨(small.1 _ rfl).1, (small.1 _ rfl).2⟩, fun _ e => e ▸ small.2 _ rfl⟩ (by positivity) (unit m).1 x y le_rfl a b).trans ?_
  rw [same m _ has]; rw [abs_sub_comm] at close both
  linarith only [(abs_sub_le ..).trans (add_le_add close ((abs_sub_le ..).trans (add_le_add both le)))]

set_option maxHeartbeats 1600000 in
theorem value_of_unit_to_pole : ∀ᶠ N : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {D : Generic.Scale ℕ (Y.all.rich H)} {R : ℕ → Type} [∀ m, Ring (R m)]
    [∀ m, Algebra ℚ (R m)] [∀ m, BigLength (R m)] {M : Generic.Weak N D.𝒰 fun m => D.stage (R m) m} {K : M.Parts} {V : ∀ m, GrMod (Y.all.deg H) (ModuleCat.{0} (R m))}
    {θ : ℕ → Generic.Test (X.self.all.axes H)} {z u c : Deg H} {W : ℕ → Deg H} {η v e : ℝ}, letI J (m) := ((groundMap Y H).res (V m)).twist c
    Rate.Moves (X.self.all.deg H) .univ → 0 ≤ z.1 → 0 ≤ u.1 → (∀ m, D.κ m = kind Y z (W m) ∧ 0 ≤ (W m).1) → M.Steady K → M.Steady ⊤ → M.KoszulHomologyLE ⊤ K η → 0 < η →
    (∀ m, ∃ f : Shadow (M.V m) ((V m).twist c) {a | a ∈ (Y.all.rich H).nef}, ∀ a, Function.Surjective (f.app a) ∧ (K m).row a = (f.app a).hom.ker) → u ∈ (Y.all.rich H).nef →
    (∀ m, Dom (Y.all.rich H) ((N : ℝ)⁻¹ • D.h m) u ∧ IsWeak (Y.all.rich H) (kind Y u (W m)) (D.h m) (M.V m) ∧ (K m).IsSteady (Y.all.rich H) (kind Y u (W m))) →
    (∀ m, IsOnto (J m) (kind X.self u (W m)) (D.h m) (reach d) ∧ IsUnitTest (X.self.all.rich H) (kind X.self u (W m)) (D.h m) (θ m)) →
    (∀ᶠ m in D.𝒰, RoundingTestNear (kind X.self z (W m)) (D.h m) (J m) (θ m ·) (N * η) v e) →
    ∀ᶠ m in D.𝒰, RoundingTestNear (kind X.self u (W m)) (D.h m) (J m) (θ m ·) (N * η) v ((Scale.slack d + 1) * (N * η) + e) := by
  filter_upwards [exists_tame d (reach d), eventually_gt_atTop 0] with N tame N0 P _ X Y H D R _ _ _ M K V θ z u c W η v e moves pz pu eq steady top flawed pos onto nef pole unit worth
  let L (m) := withUnit (D.stage (R m) m) ((Y.all.cox H).form u)
  let M' : Generic.Weak N D.𝒰 L := { M with
    tiny m := Set.forall_mem_insert.2 ⟨Split.nef_of (A := Y.all.rich H) (b := D.h m - u) ((pole m).1.of_le (D.ample m).nef N.cast_inv_le_one).2, M.tiny m⟩
    small m := ⟨(M.small m).1, by rintro y (k | rfl | k); exacts [(M.small m).2 y (.inl k), nef, (M.small m).2 y (.inr k)]⟩
    weak m := { M.weak m with unit p := by rintro y (k | k | k); exacts [(M.weak m).unit p y (.inl k), (pole m).2.1.unit p y k, (M.weak m).unit p y (.inr k)] } }
  obtain ⟨E, -, rounds⟩ := (tame M').choose.rounds (X := K) (Y := ⊤) (fun m => by rintro y (k | k | k); exacts [steady m (.inl k), (pole m).2.2 k, steady m (.inr k)])
    (fun m => by
      rintro y (k | k | k); exacts [top m (.inl k), fun _ p => (Submodule.map_top _).trans (LinearMap.range_eq_top.2 ((pole m).2.1.unit p y k rfl).2), top m (.inr k)]) pos flawed
  filter_upwards [rounds, worth] with m ⟨cast, near⟩ worth
  obtain ⟨f, onto⟩ := onto m
  have cv {a} (k : a ∈ window (L m).κ (D.h m) (reach d)) := (window_nef (D.ample m).nef (fun y k => ⟨(M'.small m).2 y (.inr k), M'.tiny m y k⟩) k).1
  replace cast := Rays.casts_onto (f.mono fun _ => cv) (fun a => ⟨(onto ⟨a, cv a.2⟩).1, (onto ⟨a, cv a.2⟩).2, rfl⟩) cast
  let l : Stage d := { D.stage (R m) m with κ := kind Y u (W m) }
  have same : (L m).κ = (withUnit l ((Y.all.cox H).form z)).κ := by dsimp only [L, withUnit, Scale.stage]; rw [(eq m).1]; exact congrArg _ (Set.pair_comm ..)
  have small := D.small m; have x := cast.forget (l := D.stage (R m) m); have y := near.forget (l := D.stage (R m) m)
  dsimp only [Scale.stage] at x y
  rw [(eq m).1] at x y small; rw [same] at cast near
  obtain ⟨x, y⟩ := rounds_ground pz (eq m).2 (D.ample m) x y
  obtain ⟨a, b⟩ := rounds_ground pu (eq m).2 (D.ample m) (cast.forget (l := l)) (near.forget (l := l))
  exact (unit m).2.roundingTestNear_of_isNear moves (D.ample m) ⟨fun _ e => e ▸ ⟨(small.1 _ rfl).1, (small.1 _ rfl).2⟩, fun _ e => e ▸ nef⟩ (by positivity) (unit m).1 a b (worth x y)

set_option maxHeartbeats 1600000 in
theorem value_of_near_module {N K : ℕ} [NeZero N] {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {D : Generic.Scale ℕ (Y.all.rich H)} {R L : ℕ → Type} [∀ m, Ring (R m)]
    [∀ m, Algebra ℚ (R m)] [∀ m, BigLength (R m)] [∀ m, Ring (L m)] [∀ m, Algebra ℚ (L m)] [∀ m, BigLength (L m)] {M : Generic.Weak N D.𝒰 fun m => D.stage (R m) m} (ρ : M.FiniteModuleReading K)
    (wide : reach d ≤ K) {S T : M.Parts} {V : ∀ m, GrMod (Y.all.deg H) (ModuleCat.{0} (R m))} {U : ∀ m, GrMod (Y.all.deg H) (ModuleCat.{0} (L m))} {η v e κ : ℝ}
    (reg : M.Steady S ∧ M.Steady T ∧ M.KoszulHomologyLE T S η) (pos : 0 < η ∧ 0 < κ) (unit : ∀ m, IsUnitTest (Y.all.rich H) (D.κ m) (D.h m) fun _ _ _ _ E => D.t E / κ)
    (near : ∀ᶠ m in D.𝒰, Casts ((T m).mod (S m)) (V m) (D.κ m) (D.h m) (reach d) (N * η) ∧ IsOnto ((T m).mod (S m)) (D.κ m) (D.h m) (reach d) ∧
      ∀ a ∈ window (D.κ m) (D.h m) (reach d), elen ((V m).obj a) ≠ ⊤)
    (same : ∀ m {α β : Type} [Fintype α] [Fintype β] (a : α → window (D.κ m) (D.h m) (reach d)) (b : β → window (D.κ m) (D.h m) (reach d)) (s : α → β → Y.all.Alg H),
      (∀ i j, s i j ∈ Y.all.deg H (b j - a i)) → Grand.ParametrisedFamilies.gauge _ (matrix (V m) (a · |>.1) (b · |>.1) s).range ⊥ = Grand.ParametrisedFamilies.gauge _ (matrix (U m) (a · |>.1) (b · |>.1) s).range ⊥)
    (le : |D.bracket (R := R) 1 (ρ.mod T S) - v| ≤ e) :
    ∀ᶠ m in D.𝒰, RoundingTestNear (D.κ m) (D.h m) (U m) (D.t ·) (N * η) v (κ * ((Scale.slack d + 1) * (N * η)) + (5 * reach d ^ 2 * N + 1) * η + e) := by
  obtain ⟨η0, κ0⟩ := pos; have := NeZero.pos N
  obtain ⟨E, deep, rounds⟩ := ρ.less wide reg.1 reg.2.1 η0 reg.2.2
  filter_upwards [rounds, near, Generic.abs_rank_sub (D.extends_bracket R 1) deep (rounds.mono fun _ => And.right) η0] with m ⟨cast, round⟩ near close _ Q x y
  have key := (unit m).agree (n := 1) D.moves (D.ample m) (D.small m) le_rfl (by positivity) near.2.1 near.1 near.2.2
    (fun a b s k => (one_mul _).trans (same m a b s k)) x y cast round
  simp only [NNReal.coe_one, one_mul, mul_one, ← sub_div, abs_div, abs_of_pos κ0, div_le_iff₀' κ0] at key
  simp only [Units.val_one, Int.cast_one, one_mul] at close
  rw [abs_le] at key close le ⊢
  constructor <;> linarith! only [key.1, key.2, close.1, close.2, le.1, le.2, show 0 ≤ (reach d : ℝ) ^ 2 * N * η by positivity]

end FormsAsCovers.Summit.Prime.Lift
