import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.TwoRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.RowsPreserved
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.TranslatedRay
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.CoverHypotheses

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Whole.Data
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Polytopes
open Covers (Cvx In cvx Turning Numbers freeCoverPerm)
open Summit.Transport (Dom IsAmple cost)
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Blur.True (thetas)
open Diagonal (IsLarge flatGroundFieldEmbedding)
open scoped Pointwise NNReal Grand.Volume
variable {P : Type} [Divisors P] {d n N k K : ℕ} [NeZero d] {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready L n} (D : Data X c) {H : (convex P).Convex}
open Join (fibre)
variable [Variety.Consts (Middle.Legs c.toSetup) X.self.Fn] {I : Type}

omit [Variety.Consts (Middle.Legs c.toSetup) X.self.Fn] in
theorem flat_tilt (κ i g) (t : ℝ) : IsConvex (t • D.tilt κ i g) :=
  have flat (φ) (t : ℝ) : IsConvex (t • D.pole φ) := D.toModel.isPull.convex (.of_unit (Submodule.smul_mem _ t (D.shtukas.units.unit (c.Θ.γ 0 - φ))))
  ((flat (c.γ i) (t * κ)).add (flat (g.1 • (c.γ 0).1) (-t))).congr fun _ => by dsimp [tilt]; ring

variable {D} in
set_option maxHeartbeats 800000 in
theorem isReady {far T 𝓣 ε b γ j K'} {w x ξ a δ ε₀ : ℝ} {E : Middle.Scene c.toSetup X N far} {A : Covers.Setting E H b T k 𝓣 ε} {p : PolarisationData D H} {M} (run : IsRun p A M) (l : Fin k)
    (m : γ ∈ D.labels) (e : Turning X D.slow H (D.turn γ)) {ray u : E.I × ℕ → Deg H} (val : ∀ q, 2 ≤ M q ∧ ray q = fibre p + (M q - 1) • p.Z) (large : IsLarge p.h.1)
    (flat : ∀ q, Dom (X.self.all.rich H) 0 (e.deg (ray q) - u q)) (close : A.IsClose run.window D.unit K' w x ξ)
    (near : ∀ ξ, ∀ v ∈ [(A.g · |>.p), u], InteriorAlongRays.Close E.T.𝒰 (A.covers run.window j ξ) x (run.window · |>.q) v) (inner : ∀ ξ, Inner.IsInner K δ a E.T.𝒰 (A.covers run.window j ξ))
    (narrow : 8 * (K * x) ≤ a) (small : K * δ ≤ 1 ∧ δ ≤ 32⁻¹) (long : K + 1 ≤ b.K) (le : ε₀ ≤ δ / 16) (little : ∀ᶠ q in E.T.𝒰, In (ε₀ * M q) p.Z (A.z l q)) :
    A.IsReady run.window j K δ a x (e.deg <| ray ·) u (A.z l) := by
  have eq (q) : e.deg (ray q) = e.deg (fibre p) + (M q - 1) • p.Z := (val q).2 ▸ deg_ray p e _ _
  have am : IsAmple (X.self.all.rich H) (e.deg (fibre p)) := Values.ample_turn (e := e.shift) e.same (Join.ample_fibre p)
  have pos (q) := sub_nonneg.2 (one_le_two.trans (val q).1)
  have unit (q) (t : ℝ) {a} (e : t • ((run.window q).q - (A.r q).Z - (run.window q).e) = a) : Cvx a := (close.convex_smul_sub t q).congr (by rw [← e, close.sum]; module)
  have := A.half; have := b.mem.1; have := run.x; have := run.y
  exact ⟨fun ξ => ⟨close.mem.1, fun q => eq q ▸ am.add (p.cZ.smul (pos q)), flat, fun q => ⟨unit q 1 (a := 0 + _) (by module), unit q (-1) (a := 0 - _) (by module)⟩, near ξ, (inner ξ).edge,
      fun q => In.of (K := 2) (A.r q).cZ ((((cvx am).smul two_pos.le).add (p.cZ.smul (sub_nonneg.2 (val q).1))).congr (by rw [eq, run.Z]; module))⟩, inner, narrow, small, long,
    fun q => ((A.r q).pos (1 - A.x) (1 - A.y) 0 (by rw [A.polarisation_eq_neg_row, (A.r q).eq]; module)).1,
    (exists_fixed am p.cZ (p.Q + p.h)).imp fun _ => .imp_right fun k => .of_forall fun q => eq q ▸ run.polar q ▸ k _ (val q).1 _ le_rfl,
    fun q => ⟨D.large_turn m ((val q).2 ▸ (large_ray p large (pos q)).1), run.polar q ▸ (large_ray p large (zero_le_two.trans (val q).1)).2⟩,
    fun q => ⟨(A.kills l q).mem, (A.kills l q).nonneg⟩, little.mono fun q k => In.mono (by simpa only [In, run.Z, mul_smul] using k) (A.r q).cZ le, run.vol⟩

variable {D} in
def HasSides (p : PolarisationData D H) (S : Robustness.Scale I H) (b : Numbers) (cell : Set (GL (Fin n) 𝔸)) (K N₁ R r : ℕ) (w x θ ξ B s : ℝ) (δ δ' η : ℝ≥0) (bound : ℝ → ℝ≥0) : Prop :=
  ∀ ⦃N far k T 𝓣 ε⦄ ⦃E : Middle.Scene c.toSetup X N far⦄ ⦃A : Covers.Setting E H b T k 𝓣 ε⦄ ⦃M⦄ (run : IsRun p A M) (l : Fin k) ⦃i : E.I × ℕ → I⦄ ⦃ray : E.I × ℕ → Deg H⦄
    ⦃Y : E.I × ℕ → X.Over⦄ ⦃F : ∀ q, (Y q).Cx H⦄ ⦃j w' ξ' am σ C v⦄ ⦃a : ℚ⦄, letI 𝕋 q := Values.slowCopier (flatGroundFieldEmbedding (A.Y' q)) D.slower
  Tendsto i E.T.𝒰 S.l → (∀ q, M q = S.N (i q) ∧ 2 ≤ M q ∧ S.𝒵 (i q) = {(A.z l q).1} ∧ ray q = fibre p + (M q - 1) • p.Z) →
  A.IsClose run.window D.unit K w' x ξ' → Inner.IsInner K δ a E.T.𝒰 (A.cover run.window j) → 8 * (K * x) ≤ a →
  (∀ q g, In (b.range d) (A.g q).p g → Summit.Model.dim (A.M q j) g = (F q).obj.chi g) → Tendsto (fun q => w * S.t (i q) (F q).obj.chi) E.T.𝒰 (𝓝 v) →
  Values.Governs (H := fun _ => H) (𝕋 := 𝕋) (h := ray) N₁ E.T.𝒰 am (S.𝒵 <| i ·) (fun q => w • S.t (i q)) C (σ true) (σ false) →
  ∀ ⦃𝓑 level⦄, (∀ t ∈ 𝓑, A.extra t = 0 ∧ A.level t - A.y = (level t : ℚ)) → ∀ (m : ℕ) (g : c.𝔾), g.1 ∈ cell → ∀ ⦃υ : E.I × ℕ → Deg H⦄,
  (∀ q, (υ q).1 = D.tilt p.κ (E.clock.term q.1) g) → ∀ e : ℚ, (e : ℝ) ∈ Icc 0 (δ / 12 : ℝ) →
    (A.input freeCoverPerm).HasSide 𝓑 level r j a e η (X₁ := D.slow) (Diagonal.Seeds.twice (D.label (D.lift g⁻¹))).toRingHom (Join.origins D g · |>.2) (fun t q => (t : ℝ) • ray q + (t : ℝ) • υ q)
      (Covers.IsShown E.T.𝒰 𝕋 am (S.𝒵 <| i ·) σ m R r θ ξ B s v δ' η bound)

set_option maxHeartbeats 3200000 in
theorem exists_sides (slack : ℝ) (N₁ r : ℕ) {R : ℕ} (R0 : 0 < R) : ∀ᶠ K : ℕ in atTop, ∃ Λ > (0 : ℝ≥0), ∃ s : ℝ≥0, ∀ m > (0 : ℝ), ∀ a > (0 : ℝ), ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0,
    ∀ᶠ ε₀ in 𝓝[>] 0, ∀ β ∈ (D.factor slack).moves, ∃ cell ∈ 𝓝 1, ∀ x > (0 : ℝ), ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ j in atTop, ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ᶠ Δ in 𝓝[>] 0,
    ∀ {H} {h : Deg H} (p : PolarisationData D H), majorant ≤ H.1 → (∀ g ∈ D.labels, SameDegrees H H (D.turn g)) → (∀ x, D.zeros x ∈ Deg H) →
    IsAmple (X.self.all.rich H) h → IsLarge h.1 → h.1 ∈ Icc 0 (m • majorant) →
    p.j = j ∧ p.κ = κ ∧ p.h = y • h → ∀ {I : Type} {S : Robustness.Scale I H}, (D.slowFactor slack).IsGood S h p.Z β a Δ ε₀ → ∀ᶠ η in 𝓝[>] 0,
    ∀ b : Numbers, K + d + 4 ≤ b.K → b.T ≤ δ / 12 → b.η ≤ η → cost d 1 * b.s ≤ 1 → ∃ ξ > 0, ∃ B bound, ∀ δ' > 0, ∀ᶠ θ in 𝓝[>] 0,
      HasSides p S b cell K N₁ R r w x θ ξ B s δ δ' (Λ * δ) bound := by
  obtain ⟨N₀, N0, shown⟩ := Covers.Setting.exists_shown (𝔠 := c.toSetup) X N₁ r R0
  refine Eventually.filter_mono (map_add_atTop_eq_nat 1).ge (eventually_map.2 ?_)
  filter_upwards [shown, D.exists_feeds slack N₀ N0, eventually_ge_atTop (r + 3)] with K ⟨Λ', L, s, shown⟩ feeds long
  obtain ⟨Λ, ⟨shown, has⟩, Λ0⟩ := ((shown.and (Covers.Setting.eventually_hasSide (𝔠 := c.toSetup) X K)).and (eventually_gt_atTop 0)).exists
  refine ⟨Λ, Λ0, s, fun m m0 a a0 => (feeds m m0 a a0).mono fun w feeds => ?_⟩
  have tiny (f : ℝ → ℝ) (b) (l : f 0 < b) (k : Continuous f := by fun_prop) : ∀ᶠ x in 𝓝[>] 0, f x ≤ b := nhdsWithin_le_nhds ((k.tendsto 0).eventually_le_const l)
  filter_upwards [Ioc_mem_nhdsGT (show 0 < (1 / (K + 32) : ℝ≥0) by positivity)] with δ ⟨(δ0 : (0 : ℝ) < δ), (le : (δ : ℝ) ≤ 1 / (K + 32))⟩
  have small : (K * δ : ℝ) ≤ 1 ∧ (δ : ℝ) ≤ 32⁻¹ := by
    rw [le_div_iff₀ (by positivity)] at le; constructor <;> linarith only [le, δ0, mul_nonneg K.cast_nonneg δ0.le]
  filter_upwards [feeds δ δ0, Ioc_mem_nhdsGT (show (0 : ℝ) < δ / 16 by positivity)] with ε₀ ⟨β₁, near₁, feeds⟩ mε β moves
  obtain ⟨β₂, near₂, under⟩ := D.exists_under
  obtain ⟨cell, near, sub⟩ := mem_inf_principal.1 (inter_mem (inter_mem near₁ near₂) moves)
  refine ⟨cell⁻¹, inv_mem_nhds_one _ near, fun x x0 => (feeds x x0).mono fun κ feeds => (feeds.and (under x x0)).mono fun j ⟨feeds, under⟩ =>
    (feeds.and self_mem_nhdsWithin).mono fun y ⟨feeds, y0⟩ => feeds.mono fun Δ feeds H h p top same zeros am large mem ⟨ej, eκ, eh⟩ I S good => ?_⟩
  subst ej eκ
  replace large : IsLarge p.h.1 := eh ▸ large_smul y0 large
  have faster {β'} (sub : β' ⊆ β) (k) := D.good_faster (β := β') D.toFast { good with moved := fun ρ m => good.moved ρ (sub m), steady := fun ρ m => good.steady ρ (sub m) } am k p.cZ
  obtain ⟨⟨⟨b₀, full₀⟩, b₁, full₁⟩, k₁, -, fixed₁⟩ := And.intro (And.intro good.full (faster (empty_subset β) nofun).full) (exists_fixed (add_comm p.h p.Q ▸ p.ample.add p.cQ) p.cZ h)
  filter_upwards [Covers.Level.eventually_true K X δ0, tiny id δ δ0, tiny (|Λ' * (1 + |w| * |b₁| * cost d k₁)| * ·) δ (by simpa using δ0)] with η fits lη lη' b far low le size
  replace far : K + d + 5 ≤ b.K := by push_cast at far; linarith only [far]
  have d0 := d.cast_nonneg (α := ℝ)
  obtain ⟨ξ, ⟨under, thin⟩, mξ⟩ := (((under p rfl large).and ((Covers.tendsto_deepModuleThinness b.lim d (b.range d) b.s).eventually_le_const δ0)).and (Ioc_mem_nhdsGT δ0)).exists
  refine ⟨ξ, mξ.1, Covers.Setting.bound b d L (d + 2), (Covers.Setting.bound b d L · |>.toNNReal), fun δ' pos => ?_⟩
  filter_upwards [Icc_mem_nhdsGT (show (0 : ℝ) < 16⁻¹ by simp), tiny (fun θ => ((1 + 64 * θ) ^ d - 1) * Covers.Setting.bound b d L (2 * (r + R : ℕ) + 2)) δ' (by simpa using pos)] with θ mθ jump
  intro _ _ _ _ _ _ E A M run l i ray Y F j _ _ am' σ C v a₀ lim val close inner narrow chi value governs 𝓑 level rows k g near υ tilt e me
  choose eM two eZ eray using val
  obtain ⟨⟨γ, label⟩, eγ⟩ : ∃ γ, D.lift g⁻¹ = γ := ⟨_, rfl⟩
  have res : resGL n γ.toGL = g.1⁻¹ := by simpa only [eγ] using! D.res_lift g⁻¹
  obtain ⟨⟨in₁, in₂⟩, moves⟩ := sub (show resGL n γ.toGL ∈ cell from res ▸ near) label
  let τ := D.turning label (same γ label)
  have relabel : ExactTestTheory.relabel (D.turn γ) = τ.deg := funext fun a => dite_eq_left (τ.deg a).2
  have ample {v} (am : IsAmple (X.self.all.rich H) v) : IsAmple (X.self.all.rich H) (τ.deg v) := Values.ample_turn (e := τ.shift) τ.same am
  have one : (S.𝒵 <| i ·) = fun q => {(A.z l q).1} := funext eZ
  have flat (q) : Dom (X.self.all.rich H) 0 (τ.deg (ray q) - τ.deg (ray q + υ q)) := by
    have k (t : ℝ) : Cvx (t • τ.deg (υ q)) := τ.shift.isPull.convex (show IsConvex (t • (υ q).1) from tilt q ▸ D.flat_tilt p.κ _ g t)
    rw [map_add]; exact ⟨(k (-1)).nef, (k 1).nef⟩
  have polar (ξ) : InteriorAlongRays.IsPolar D.χ c.Θ D.π E.T.𝒰 (A.covers run.window j ξ) p.j ((p.r : ℝ) • majorant) p.Z (E.clock.term ·.1) (E.clock.idx ·.1) := { run.isPolar j with }
  replace feeds (ξ) := feeds (faster (singleton_subset_iff.2 moves) (forall_eq.2 (relabel ▸ ample am))) p.big zeros am mem p.base γ in₁ rfl (τ.deg h).2 (relabel ▸ ample am)
    (C := A.covers run.window j ξ) (t := fun q => w • S.t (i q)) (t' := fun q => ExactTestTheory.moved (D.turn γ) (w • S.t (i q))) (v := (τ.deg <| ray ·)) (u := fun q => τ.deg (ray q + υ q))
    lim (polar ξ) (fun _ => rfl) (fun _ => .rfl) (fun _ => .rfl) fun q => by
      have sum : (run.window q).q = p.Q + S.N (i q) • p.Z := by rw [close.sum, run.Q, run.Z, eM]
      refine ⟨eM q ▸ one_le_two.trans (two q), congrArg Subtype.val sum, congrArg Subtype.val (show (A.g q).p = (run.window q).q + y • h by rw [run.polar, sum, eh, eM]; module), flat q, ?_⟩
      rw [← D.polar_turn res, ← D.turn_base p.base γ, ← tilt, ← eM]
      exact congrArg (·.1 ∘ D.turn γ) (show ray q + υ q = (1 - p.κ : ℝ) • p.Q + υ q + ((1 - p.κ) * y) • h + (M q - 1) • p.Z by rw [eray, fibre, eh]; module)
  rw [one] at feeds governs ⊢
  have ready := isReady (j := j) run l label τ (fun q => ⟨two q, eray q⟩) large flat close (fun ξ v m => ((feeds ξ).choose_spec.near v (List.mem_append_left [_] m)).2)
    (fun ξ => Covers.isInner_true inner (fun _ => fits _ _ _ _ _ _ le size far) (by linarith only [far, d0])) (by push_cast at narrow; linarith only [narrow, x0]) small
    (by linarith only [far, d0]) mε.2 ((lim.eventually good.small).mono fun q k => by
      obtain ⟨-, z, e, dom⟩ := k.2 _ ((eZ q).ge rfl)
      rw [eM, ← Subtype.ext e]; exact dom)
  have my : (e + A.x : ℝ) ∈ Icc 0 (δ / 6 : ℝ) := by rw [run.x]; constructor <;> linarith only [me.1, me.2, low, b.mem.1]
  obtain ⟨k₂, -, fixed₂⟩ := exists_fixed (ample (Join.ample_fibre p)) p.cZ (τ.deg h)
  rw [eγ]
  refine has τ ready close ⟨long, K.le_succ⟩ ⟨le.trans lη, by linarith only [low, small.2]⟩ ⟨Rat.cast_nonneg.1 me.1, my.2⟩ rows (D.origin_unit g) (fun t q => congrArg τ.deg (smul_add ..).symm)
    (shown τ (b := |w| * |b₁| * cost d k₁) (b' := |w| * |b₀| * cost d k₂) (D.isTurn label) ((eventually_ge_atTop 1).and
      (IsLarge.eventually_le ⟨1, one_pos, by rwa [one_smul]⟩ (τ.shift.isPull.convex H.2))).exists ready my feeds ?_ governs chi value ?_
      ((mul_le_mul (le_abs_self _) le b.η0.le (abs_nonneg _)).trans lη') mξ thin ?_ k mθ jump)
  · refine (lim.eventually ((full₁.hasNorm w k₁).and (((D.shift label).full (fun _ => τ.same) full₀).hasNorm w k₂))).mono fun q k =>
      ⟨k.1 ((A.g q).ap _) (ready.large q).2 ?_, k.2 (ample (am' q)) (ready.large q).1 ?_⟩
    · rw [run.polar, ← eM]; exact fixed₁ _ (two q) _ (sub_le_self _ zero_le_one)
    beta_reduce
    rw [relabel, eray, deg_ray, deg_ray, ← eM]; exact fixed₂ _ (two q) _ le_rfl
  · refine (lim.eventually good.few.choose_spec).mono fun q k => ⟨eray q ▸ (large_ray p large (sub_nonneg.2 (one_le_two.trans (two q)))).1.nonneg, funext fun z => ?_⟩
    have := congrFun (D.turn_base (k.2 _ ((eZ q).ge rfl)).1 γ) z
    rw [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, show p.Z.1 (D.turn γ z) = _ from congrFun (D.turn_base p.base γ) z] at this
    exact sub_right_injective this
  refine (under γ in₂ (C := A.covers run.window j A.still) (v := fun _ => τ.deg (fibre p)) (polar _) fun _ => ⟨(ample (Join.ample_fibre p)).nef, rfl⟩).le fun q z =>
    sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ mξ.1.le) _
  rw [eray, deg_ray, close.sum, run.Z]
  have x := (A.r q).nonneg.1 z; have y := nonneg p.base z
  simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at x y ⊢
  linarith only [x, y]

end FormsAsCovers.Summit.Robustness.Whole.Data
