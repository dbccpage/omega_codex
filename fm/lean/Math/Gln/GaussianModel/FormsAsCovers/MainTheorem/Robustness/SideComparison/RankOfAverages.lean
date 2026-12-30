import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.Lemmas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ConcreteSetting
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.UniformGenerators

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Join
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology FormsAsCovers.Blur.ModuleRanks
open Grand.Variety (late)
open Whole (levels)
open Diagonal.Seeds (twice)
open Set (Icc)
open scoped ENNReal NNReal Grand.Volume
variable {P I : Type} [Divisors P] {d n r k R N : ℕ} [NeZero d] {X : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready Ω n} {D : Whole.Data X c} {H : (convex P).Convex}

omit [NeZero d] in
theorem Side.IsTame.mono {𝕋} {A : Side X H _} {p Z θ B B' δ η η'} (h : A.IsTame 𝕋 p Z k R r θ B δ η) (a : B ≤ B') (b : η ≤ η') : A.IsTame 𝕋 p Z k R r θ B' δ η' :=
  ⟨h.1, h.2, h.3, let ⟨Γ, M, j, f, x, y, z, l⟩ := h.bed; ⟨Γ, M, j, f, x, y, z, (l · · |>.trans a)⟩,
    h.dies.imp fun _ => .imp_right (.imp_right (·.trans (ENNReal.coe_le_coe.2 b)))⟩

omit [NeZero d] in
theorem Side.IsTame.anti {𝕋} {A : Side X H _} {p Z θ B δ η} (h : A.IsTame 𝕋 p Z N R r θ B δ η) (le : k ≤ N) : A.IsTame 𝕋 p Z k R r θ B δ η :=
  { h with dies := h.dies.imp fun _ => .imp_right (.imp_left fun l j i => l j ⟨i.1, i.2.trans le⟩) }

omit [NeZero d] in
theorem Side.IsRegular.mono {𝕋} {A : Side X H _} {p am ξ s η η'} (h : A.IsRegular 𝕋 (p := p) am r ξ s η) (le : η ≤ η') : A.IsRegular 𝕋 am r ξ s η' :=
  ⟨(h.1 · · |>.trans le), h.2, fun _ _ a b c => (h.3 a b c).imp (·.trans (ENNReal.coe_le_coe.2 le)) (·.trans (ENNReal.coe_le_coe.2 le))⟩

theorem exists_heights {𝓠 : Finset ℚ} {ζ : ℚ} {θ : ℝ} (sub : ∀ ⦃x⦄, x ∈ 𝓠 → (x : ℝ) ∈ Icc (1 / 8 : ℝ) (r + 1)) (mem : ζ ∈ Icc 0 1) (pos : 0 < θ) : ∃ 𝓛 : Finset ℚ,
    (∀ x ∈ 𝓛, (x : ℝ) ∈ Icc (1 / 16 : ℝ) (2 * r + 3)) ∧ (∀ x ∈ Icc (1 / 16 : ℝ) (2 * r + 5 / 2), ∃ y ∈ 𝓛, (y : ℝ) ∈ Icc x (x + θ)) ∧ ∀ x ∈ 𝓠, x ∈ 𝓛 ∧ x + ζ ∈ 𝓛 := by
  obtain ⟨𝓛, inside, dense⟩ := exists_mesh (a := 1 / 16) (b := 2 * r + 3) (by linarith [r.cast_nonneg (α := ℚ)]) pos
  push_cast at inside dense
  have z : (0 : ℝ) ≤ ζ ∧ (ζ : ℝ) ≤ 1 := mod_cast mem
  have := r.cast_nonneg (α := ℝ)
  refine ⟨𝓛 ∪ (𝓠 ∪ 𝓠.image (· + ζ)), Finset.forall_mem_union.2 ⟨inside, Finset.forall_mem_union.2 ⟨fun x m => by have := sub m; grind,
    Finset.forall_mem_image.2 fun x m => by have := sub m; push_cast; grind⟩⟩, fun x m => ?_, by simp +contextual⟩
  obtain ⟨a, -, b, i, k, l⟩ := dense x ⟨m.1, by linarith [m.2]⟩
  exact ⟨b, Finset.mem_union_left _ i, k.2, by linarith [k.1]⟩

theorem exists_rows {β : Type} (b : β) {𝓑 : Set β} {level : β → ℚ} {𝓠 : Finset ℚ} {ζ : ℚ} {Λ e : ℝ} (pos : 0 < ζ) (le : Λ * ζ ≤ e)
    (h : ∀ t ∈ 𝓠, (∃ b ∈ 𝓑, level b = t) ∧ ∃ b ∈ 𝓑, level b = t + ζ) :
    ∃ row : ℚ → Bool → β, ∀ t ∈ 𝓠, (∀ o, row t o ∈ 𝓑) ∧ level (row t false) = t ∧ t < level (row t true) ∧ Λ * (level (row t true) - t : ℝ) ≤ e := by
  have := Nonempty.intro b
  choose! x i p using (h · · |>.1)
  choose! y j q using (h · · |>.2)
  exact ⟨fun t o => cond o (y t) (x t), fun t m => by simp [i t m, j t m, p t m, q t m, pos, le]⟩

theorem pole_eq (i) : D.pole (c.γ i) = D.unit i := by rw [← c.terms]; rfl

variable (p : Whole.PolarisationData D H) (S : Robustness.Scale I H)

variable {p} in
theorem big_fibre (large : Diagonal.IsLarge p.h.1) : D.slow.IsBig (fibre p).1 := (large_fibre large).isBig (ample_fibre p).nef le_rfl

theorem eventually_deep (N : ℝ) : ∀ᶠ i in S.l, (fibre p).1 + N • D.footed.size ≤ (slowLevel p S i).p := by
  obtain ⟨a, z, l⟩ := p.base.2
  refine (S.top.eventually_ge_atTop (2 * (|N| * a))).mono fun i k => add_le_add le_rfl ((smul_le_smul_of_nonneg_right (le_abs_self N) (Whole.Data.nonneg D.size_mem)).trans
    ((smul_le_smul_of_nonneg_left l (abs_nonneg N)).trans ((smul_smul ..).trans_le (smul_le_smul_of_nonneg_right (b := p.Z.1) ?_ (Whole.Data.nonneg p.base)))))
  linarith only [k, le_height S i]

variable (D) in
set_option maxHeartbeats 3200000 in
theorem exists_weighs (K : ℕ) : ∃ k R r : ℕ, (k + 2 * D.footed.e + 3 ≤ R ∧ R < r) ∧ ∃ C₀ > (0 : ℝ), ∃ C : ℝ, ∀ {H I} (p : Whole.PolarisationData D H) (S : Robustness.Scale I H) {t} {z : I → Deg H} {cell} {η : ℝ≥0} {ξ : ℝ},
    Diagonal.IsLarge p.h.1 → (∀ i, S.𝒵 i = {(z i).1}) → D.HasMargin (fibre p) p.κ → (∀ ε ≥ 0, Compare.HasNearQuotientTests D.footed.map S.l (slowLevel p S) t (lag d) 1 ε) →
    (∀ᶠ i in S.l, Summit.Transport.AreSmall D.slow.self (S.𝒵 i) ((k + 1 : ℝ)⁻¹ • (slowLevel p S i).p)) → IsCompact (cell : Set (Blur.Diagonal.Label n)) → 0 < η → 0 < ξ →
    ∃ δ > (0 : ℝ≥0), ∀ (m K₂ Λ s : ℝ≥0) (b : ℝ) (bound), ∀ η₂ > 0, ∀ a ≥ (0 : ℚ), ∀ w ∈ Set.Ioc (0 : ℚ) (1 / 32), ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ (𝓐 : _) (𝓛 : Finset ℚ),
    (∀ x ∈ 𝓛, (x : ℝ) ∈ Icc (1 / 16 : ℝ) (2 * r + 3)) ∧ (∀ x ∈ Icc (1 / 16 : ℝ) (2 * r + 5 / 2), ∃ y ∈ 𝓛, (y : ℝ) ∈ Icc x (x + 5 * θ)) ∧
    ∀ {T} (Γ : Course (2 * r + d + 3) p S) {σ} (υ : c.𝔾 → Whole.Level → Deg H), Reads levels Γ.level Γ.copier (fun q => t (Γ.s q)) σ → (∀ i, Ranks.IsRank levels (L := Γ.stage) K (σ i)) →
    (∀ g q, (υ g q).1 = D.tilt p.κ q.1.1 g) → letI := D.hosts.consts; ∀ {U : Middle.Input Γ.scene T m} {𝓑 level} {Good : Bool → Prop} {v : Bool → ℝ}, Γ.Suits k R z U →
    U.IsRuled r Λ Γ.toOver 𝓑 level (5 * θ) r Γ.polar → (∀ x ∈ 𝓛, ∃ b ∈ 𝓑, level b = x) →
    ∀ u ≤ (1 / 16 : ℚ), (∀ j, Good j → ∀ g : c.𝔾, g.1 ∈ Subtype.val '' cell → ∀ e ∈ Icc 0 u,
      U.HasSide 𝓑 level r j a e η (X₁ := D.slow) (twice (D.label (D.lift g⁻¹))).toRingHom (origins D g · |>.2) (fun x q => (x : ℝ) • Γ.polar q + (x : ℝ) • υ g q)
        (Γ.IsTrue σ k (R + 1) r (5 * θ) ξ b s (v j) (δ / 2) η bound)) →
    Whole.Weighs U Good v {g | g.1 ∈ Subtype.val '' cell} u a (C₀ * η) C ⟨w, r + 1 + a, ↑(δ / 100), K₂, η₂, 𝓐, 𝓛⟩ := by
  obtain ⟨⟨k₁, letters⟩, k₂, k0, cancel⟩ := And.intro (exists_letters D) (exists_cancel d)
  obtain ⟨R, ⟨C₁, letters⟩, high⟩ := (((tendsto_add_atTop_nat 1).eventually letters).and (eventually_ge_atTop (K + k₁ + k₂ + d + 2 * D.footed.e + 3))).exists
  obtain ⟨C₂, cancel⟩ := cancel (R + 1) (by omega)
  obtain ⟨r, letters, long, power⟩ := ((letters (2 * (R + 1))).and ((eventually_gt_atTop (2 * (R + 1) + d)).and (eventually_ge_atTop (2 ^ (d + 1))))).exists
  refine ⟨k₁ + k₂, R, r, by omega, |C₁| * 24 + 1 + r * r * 24, by positivity, 1 + 2 * (C₂ * torsionSplittingConstantCost d (R + 1)), ?_⟩
  intro H I p S t z cell η ξ large eq margin settles small compact η0 ξ0
  obtain ⟨δ, ⟨δ0, δη⟩, grids⟩ := exists_grid (r := r) (η := 12 * (2 * η)) (by omega) (by positivity) ξ0
  refine ⟨δ, δ0, fun m K₂ Λ s b bound η₂ η₂0 a a0 w mw => ?_⟩
  obtain ⟨B, step⟩ := Middle.Input.Sheet.eventually_isStep c.toSetup (r + 1 + a) m K₂ (δ := δ / 100) mw.1 (by positivity)
  obtain ⟨e₀, step, tiny⟩ := (step.and (((Rat.continuous_coe_real.tendsto 0).eventually_le_const (u := η₂) (by simpa)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨ζ, ζ0, ζ1, next⟩ := ((eventually_le_nhds (one_pos (α := ℚ))).and
    (((Rat.continuous_coe_real.tendsto 0).const_mul (Λ : ℝ)).eventually_le_const (u := (e₀ : ℝ)) (by simpa using step.pos.1))).exists_gt
  filter_upwards [grids, (((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul 5).const_mul (Short.slope (2 * frank n - 2) r K₂ m Λ : ℝ)).eventually_lt_const
    (u := ((δ / 2 : ℝ≥0) : ℝ)) (by simpa), Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 160 by norm_num)] with θ ⟨𝓠, θ0, g₂, g₃, g₄, g₅, sparse⟩ slope mesh
  obtain ⟨𝓛, inside, dense, contains⟩ := exists_heights (Finset.forall_mem_image.1 g₄) ⟨ζ0.le, ζ1⟩ (by positivity : 0 < 5 * θ)
  let size := Short.bound d (2 * frank n - 2) (2 * r + d + 3) K₂ m
  let Z : Budget r := ⟨⟨_, θ, ξ, δ, _, θ0, g₂, g₃, g₄, g₅⟩, 𝓠, rfl, sparse, p.κ, e₀, step.pos.1, k₁, R + 1, max b (size (d + 2)), s, B, bound ⊔ size⟩
  have less {j : ℝ} (pos : 0 < j) (le : j ≤ (k₁ + k₂ : ℕ) + 1) := small.mono fun i h => Values.small_of_le h (slowLevel p S i).ample.nef (inv_anti₀ pos le)
  obtain ⟨𝓐, main⟩ := letters (l := S.l) (t := t) Z (slowFrame S large) rfl rfl rfl rfl compact (big_fibre large) margin (eventually_deep p S)
    (less (by positivity) (by simp [Z])) (settles 0 le_rfl) ⟨le_rfl, zero_le_one⟩ s.2 ((zero_mul _).trans_le Z.η.2)
  refine ⟨𝓐, 𝓛, inside, dense, ?_⟩
  let := D.hosts.consts
  intro T Γ σ υ reads rank tilt U 𝓑 level Good v suits ruled has u u1 sides
  have lim := Whole.tendsto_levels Γ.deep
  have pos (q) : 0 ≤ (Γ.polar q).1 := ((slowFrame S large).base.mem (Γ.s q)).1.trans ((slowFrame S large).base.mem _).2
  have up := (lim.eventually small).mono fun q h => And.intro (pos q) fun g m => (h g m).1
  have flaws (j) (i : j ∈ Finset.Icc 1 (2 * (R + 1))) := Ranks.isRank_irr (𝒰 := levels) (L := Γ.stage) (n := j) (N := r) (by clear * - i; grind) (by clear * - i long; grind) power
  refine weighs_of (E := Γ.scene) (fun i => (Γ.isRank (rank i)).mono (by omega)) (fun j i => (Γ.isRank (flaws j i)).mono (by omega)) (by positivity)
    (fun j good F built ν g mem M alike e twist => ?_) fun F built M good src x x0 reg => ?_
  swap
  · obtain ⟨fit, B, killed⟩ := Γ.eventually_killed (k := k₂) (R := R) eq (by omega) x0 up ⟨suits.1, fun j i => suits.2 j ⟨i.1, le_add_left i.2⟩⟩ built good src reg
    exact (cancel (L := Γ.level) (𝕋 := Γ.copier) reads (fun i => (rank i).mono (by omega)) (fit.anti (by omega)) (by unfold torsionSplittingConstantCost Ranks.weight; positivity)
      ((lim.eventually (less (j := k₂) (Nat.cast_pos.2 k0) (by push_cast; linarith only [k₁.cast_nonneg (α := ℝ)]))).mono fun _ => .intro ((slowFrame S large).proper _))
      killed).trans_eq (mul_assoc ..).symm
  have order (x : ℚ) (q : Whole.Level) : (x : ℝ) • D.pole (g.1 • (c.γ 0).1) =
      ((x : ℝ) • ((p.net Γ.scales).h q.1 + (p.net Γ.scales).ray q) - ((x : ℝ) • Γ.polar q + (x : ℝ) • υ g q)).1 := by
    rw [eq_add_of_sub_eq (Γ.sub_polar q)]
    generalize Γ.polar q = y
    push_cast; rw [tilt, Whole.Data.tilt, pole_eq]; module
  obtain ⟨A, A', left, right, copies, φ, W, joined, acts, ties⟩ := ruled.exists_sides (Tame := Z.Tames (slowLevel p S) (s := Γ.s) Γ.copier) (𝓠 := 𝓠) (ε := δ / 9) (η := 2 * η) built alike step a0
    tiny ⟨twist.1, twist.2.trans u1⟩ ⟨mw.2, le_rfl⟩ (Finset.forall_mem_image.1 g₄) (by
      simp only [← NNReal.coe_le_coe, ← NNReal.coe_lt_coe] at δ0 δη ⊢; push_cast at δ0 δη ⊢; constructor <;> linarith only [δ0, δη])
    (originUnit (D.hosts.fn.comp (c.M.acts.hom g))) (originUnit D.hosts.fn) (fun x q => ⟨Summit.Model.Over.IsCleared.sections_le_of_le (order x q).le (origin_mem D g x),
      Summit.Model.Over.IsCleared.sections_le_of_le (by rw [Rat.cast_neg, neg_smul, order x q]; exact (neg_sub ..).le) (origin_mem D g (-x))⟩)
    (p := (twice (D.label (D.lift g⁻¹))).toRingHom) (Good := Γ.IsTrue σ (k₁ + k₂) (R + 1) r (5 * θ) ξ b s (v j) (δ / 2) η bound)
    (by rw [mul_div_cancel_left₀ η two_ne_zero]; exact sides j good g mem e twist) fun M x slim good => by
      refine ⟨fun q => ⟨by apply Middle.Input.Sheet.finite_side, inf_le_left⟩, ?_, fun x => (slim.bounded x).mono fun _ l => l.trans (ENNReal.coe_le_coe.2 le_sup_right)⟩
      exact (Γ.tames (l := k₁) (R := R) eq ⟨by positivity, by dsimp only [id]; linarith only [mesh.2]⟩ slope (by omega) le_self_add (by positivity : 0 < 12 * (2 * η)) up suits slim good).mono
        fun _ h => h.mono le_sup_right le_rfl
  have more : η ≤ 12 * (2 * η) := (le_mul_of_one_le_left' one_le_two).trans (le_mul_of_one_le_left' (by norm_num))
  obtain ⟨row, rows⟩ := exists_rows (Γ.scene.index 0).1 ζ0 next fun x m => (contains x m).imp (has _) (has _)
  obtain ⟨regular, near⟩ := main (joined.case (L := slowLevel p S) (z := Z) (s := Γ.s) (𝕋 := Γ.copier) left ⟨right.finite,
    right.tame.mono fun _ h => (h.mono le_sup_left more).anti le_self_add, fun x => (right.bounded x).mono fun _ l => l.trans (ENNReal.coe_le_coe.2 le_sup_left)⟩ acts row rows
    (fun q => smul_le_smul_of_nonneg_right ((Γ.height_eq q).trans_le (sub_le_self _ zero_le_one)) (Whole.Data.nonneg p.base)) Γ.eventually_le Γ.deep mem
    (right.regular.mono fun _ h => h.mono more) (υ g) (tilt g) ties)
  have side {σ} (h : Ranks.IsRank levels (L := Γ.stage) r σ) := rank_side D (𝕋 := Γ.𝕋) (p.net Γ.scales).ample (⟨Γ.U, Γ.V ·, ∅⟩) Γ.link h copies
  have total {x y w v : ℝ} (a : |x - y| ≤ r * (r * (δ / 100 : ℝ≥0))) (b : |x - w| ≤ C₁ * (12 * (2 * η) : ℝ≥0)) (c : |w - v| ≤ η) : |y - v| ≤ (|C₁| * 24 + 1 + r * r * 24) * η := by
    grw [abs_sub_le y x, abs_sub_comm y, a, abs_sub_le x w, b, c, div_le_self (zero_le (a := δ)) (by norm_num), δη]
    push_cast; linarith only [mul_le_mul_of_nonneg_right (le_abs_self C₁) η.coe_nonneg]
  refine ⟨fun i => total (side ((rank i).mono (by omega))).2 (near reads i (rank i)) (right.rank i), fun j i => total (w := 0) (side (flaws j i)).2 ?_ (by simp)⟩
  exact le_of_tendsto (((side (flaws j i)).1.tendsto_irr (by clear * - i; grind) (by clear * - i long; grind)).sub_const 0).abs
    (regular.mono fun _ h => (abs_of_nonneg (sub_nonneg.2 Ranks.koszulHomologyLength_nonneg₂)).trans_le ((sub_zero _).trans_le (h j i)))

end FormsAsCovers.Summit.Robustness.Join
