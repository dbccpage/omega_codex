import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.RankOfAverages
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.GoodTestBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Join
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology
open Whole (levels)
open Covers (freeCoverPerm)
open Set (Icc)
open scoped NNReal Grand.Volume
variable {P I : Type} [Divisors P] {d n r N : ℕ} [NeZero d] {X : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready Ω n} {H : (convex P).Convex}

omit [NeZero d] in
theorem isRuled [Variety.Consts (Middle.Legs c.toSetup) X.self.Fn] {far b T k 𝓣 ε} {X₁ : Summit.Model P d} {E : Middle.Scene c.toSetup X N far} (A : Covers.Setting E H b T k 𝓣 ε)
    (O : A.scene.Over X₁ H) {𝓑 : Set E.β} {level : E.β → ℚ} {θ h} {Λ : ℝ≥0} (rows : ∀ t ∈ 𝓑, A.extra t = 0 ∧ A.level t - A.y = level t) (ray : ∀ q, (A.r q).Z = O.ray q)
    (lip : ∀ {b b'}, A.extra b = 0 → A.extra b' = 0 → A.level b ≤ A.level b' → ((A.input freeCoverPerm).rank b' : ℝ) ≤ (A.input freeCoverPerm).rank b + Λ * (A.level b' - A.level b))
    (base : ∀ b ∈ 𝓑, ∀ q, A.scene.base b q = O.deg q ((level b : ℝ) • O.ray q)) (le : ∀ b ∈ 𝓑, level b ≤ 2 * r + 3)
    (dense : ∀ t ∈ Icc (1 / 16 : ℝ) (2 * r + 5 / 2), ∃ b ∈ 𝓑, (level b : ℝ) ∈ Icc t (t + θ)) (pos : ∀ q, 0 ≤ (O.ray q).1) (wide : 2 * r + d + 3 ≤ N)
    (window : ∀ t ∈ Finset.Icc 1 r, (E.index t).1 ∈ 𝓑) (flat : ∀ q (t : ℝ), IsConvex (t • (O.h q - (h : _ → Deg H) q)).1) : (A.input freeCoverPerm).IsRuled r Λ O 𝓑 level θ r h := by
  have step {a b} (i : a ∈ 𝓑) (j : b ∈ 𝓑) : (level b - level a : ℝ) = A.level b - A.level a := by linarith only [(rows a i).2, (rows b j).2]
  refine ⟨⟨base, le, dense, fun a i b j l => ?_⟩, fun a i b j _ q s m t => A.input_steps (rows a i).1 (rows b j).1 t s ?_, pos, wide, le_rfl, window, flat⟩
  · rw [step i j]; exact lip (rows a i).1 (rows b j).1 (by linarith only [step i j, Rat.cast_le (K := ℝ) |>.2 l])
  rwa [← step i j, ray]

omit [NeZero d] in
theorem hasSide_mono [Variety.Consts (Middle.Legs c.toSetup) X.self.Fn] {far T m} {X₁ : Summit.Model P d} {E : Middle.Scene c.toSetup X N far} {U : Middle.Input E T m}
    {𝓑 level j a e η p v deg Good Good'} (h : U.HasSide (X₁ := X₁) (H := H) 𝓑 level r j a e η p v deg Good) (le : Good ≤ Good') : U.HasSide 𝓑 level r j a e η p v deg Good' :=
  h.imp fun _ => .imp fun _ => .imp_right (.imp_left (le _))

set_option maxHeartbeats 3200000 in
theorem _root_.FormsAsCovers.Summit.Robustness.Whole.Data.reads (D : Whole.Data X c) (slack : ℝ) : D.Reads slack := by
  let := D.hosts.consts
  obtain ⟨N₁, governs, enough, N0⟩ := ((eventually_governs d).and ((eventually_ge_atTop (dial d).K).and (eventually_gt_atTop 0))).exists
  obtain ⟨k, R, r, rows, C₀, C0, C, weighs⟩ := exists_weighs D N₁
  obtain ⟨K, ⟨Λ, Λ0, s, sides⟩, long⟩ := ((D.exists_sides slack N₁ r R.succ_pos).and (eventually_ge_atTop (2 * r + d + 3 + 3))).exists
  refine ⟨2 * r + d + 3, K, C, by omega, long, fun m a => ?_⟩
  obtain ⟨B, settled, sides, B0⟩ := ((exists_settled D slack m a (lag d)).and ((tendsto_inv_atTop_nhdsGT_zero.eventually
    (sides (max m 1) (by positivity) (max a 1) (by positivity))).and (eventually_gt_atTop 0))).exists
  refine ⟨B, B0, fun ε pos => ?_⟩
  have real := (NNReal.continuous_coe.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨δ, sides, δ0 : 0 < δ, δ1, cheap⟩ := (sides.and (eventually_mem_nhdsWithin.and ((real.eventually_le_const (u := 8⁻¹) (by simp)).and
    (((real.const_mul (Λ : ℝ)).const_mul C₀).eventually_le_const (u := ε) (by simpa))))).exists
  obtain ⟨u, u0, twist⟩ := exists_pos_rat_lt (show (0 : ℝ) < δ / 12 by positivity)
  obtain ⟨ε₀, sides, settled, ε0, tiny⟩ := (sides.and (settled.and (Ioc_mem_nhdsGT (show (0 : ℝ) < min 1 (min (N₁ : ℝ)⁻¹ (k + 1 : ℝ)⁻¹) / 2 by positivity)))).exists
  simp only [le_div_iff₀' (two_pos (α := ℝ)), le_min_iff] at tiny
  refine ⟨δ, ⟨δ0, δ1⟩, u, u0, ε₀, ε0, fun β moves => ?_⟩
  obtain ⟨_, near, sides⟩ := sides β moves
  obtain ⟨cell, compact, inside, near⟩ := exists_cell c near
  refine ⟨_, near, fun x x0 => ?_⟩
  have x1 : 0 < min x K := lt_min x0 (Nat.cast_pos.2 (by omega))
  obtain ⟨ξ, ξ0, close⟩ := Whole.exists_close K D ⟨x1, min_le_right ..⟩ one_pos
  refine ⟨min ξ (δ / 12), by positivity, ?_⟩
  filter_upwards [tendsto_cast.eventually (sides _ x1), tendsto_cast.eventually (Ioc_mem_nhdsGT one_half_pos)] with κ sides half
  filter_upwards [sides, settled, close, eventually_margin D] with j sides settled close margin
  filter_upwards [margin κ (Rat.cast_pos.1 half.1)] with ρ margin
  filter_upwards [settled, D.eventually_zeros] with H settled zeros h _ major same ample large mem
  filter_upwards [sides, eventually_mem_nhdsWithin] with y sides (y0 : 0 < y)
  obtain ⟨Δ₁, Δ0, settle⟩ := settled large mem.2 y y0 κ
  obtain ⟨Δ, side, Δ0, less⟩ := (sides.and (Ioc_mem_nhdsGT Δ0)).exists
  refine ⟨Δ, Δ0, ?_⟩
  rintro Z base p ⟨ej, rfl, er, eh, rfl⟩ I S good z ez
  have sides := @side
  have wide : Diagonal.IsLarge p.h.1 := let ⟨t, z, l⟩ := large; ⟨t / y, div_pos z y0, by rwa [eh, Submodule.coe_smul, smul_smul, div_mul_cancel₀ _ y0.ne']⟩
  have settled := settle p ej rfl half.2 eh base.2
  obtain ⟨deep, settles⟩ := settled S (good_mono good le_rfl less) z ez
  obtain ⟨full, norm⟩ := exists_norm good wide y0 eh B⁻¹
  filter_upwards [sides p major same zeros ample large ⟨mem.1, mem.2.trans (smul_le_smul_of_nonneg_right (le_max_left ..) (majorant_pos · |>.le))⟩ ⟨ej, rfl, eh⟩
    (good_mono good (le_max_left ..) le_rfl), Ioc_mem_nhdsGT ξ0] with η sides small b eK short eη size cost
  obtain ⟨step, step0, bed, bound, sides⟩ := sides b eK.ge (short.trans (min_le_right ..)) eη.le cost
  obtain ⟨δ₂, δ₂0, weighs⟩ := weighs p S wide ez (margin p ej rfl er) settles (eventually_small good ε0.le tiny.2.2) compact (mul_pos Λ0 δ0) step0
  obtain ⟨L, lip⟩ := Covers.Setting.exists_lipschitz X c.toSetup 1 b
  refine ⟨∅, fun _ => ∅, fun a₀ t => ∀ (𝓑 : Whole.Heights (2 * r + d + 3) b) ⦃scales T 𝓣 e⦄ (W : Whole.Covering p scales b T 1 𝓣 e) (s : Whole.Level → I) ⦃Y : Whole.Level → X.Over⦄
    (E : ∀ q, Bool → (Y q).Cx H) (v : Bool → ℝ), (∀ i, Tendsto (s ⟨i, ·⟩) Variety.late S.l) → (∀ q, scales.N q = S.N (s q) ∧ (∀ l, W.z l q = z (s q)) ∧
      ∀ j g, Covers.In (b.range d) (p.Q + p.h + scales.N q • p.Z) g → Summit.Model.dim (W.M q j) g = (E q j).obj.chi g) →
    (∀ j, Tendsto (fun q => B⁻¹ * S.t (s q) (E q j).obj.chi) levels (𝓝 (v j))) → (∀ x ∈ t.𝓛, ((x : ℝ), (x : ℝ)) ∈ 𝓑.𝓑) → letI A := W.setting 𝓑 ∅ fun _ => ∅
    Whole.Weighs (A.input freeCoverPerm) (fun j => Inner.IsInner K δ a₀ levels (A.cover (W.isRun 𝓑 ∅ fun _ => ∅).window j)) v {g | g.1 ∈ Subtype.val '' cell} u a₀ ε C t, fun a₀ high => ?_,
    fun 𝓑 scales T 𝓣 e W s Y E top eq ⟨_, one, _, fine⟩ => ?_⟩
  swap
  · choose v lim using fun j => exists_limit good wide y0 eh B⁻¹ (Whole.tendsto_levels top) one (fine j)
    exact ⟨_, v, fun j => by simpa only [mul_inv_cancel_left₀ B0.ne'] using (lim j).const_mul B, fun _ _ k => k 𝓑 W s E v top eq lim⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℚ) < 1 / 32 by norm_num)] with w narrow
  refine ⟨r + 1 + a₀, ↑(δ₂ / 100), by positivity, fun K₂ η₂ η0 => ?_⟩
  have five : Tendsto (5 * · : ℝ → ℝ) (𝓝[>] 0) (𝓝[>] 0) := by simpa using TendstoNhdsWithinIoi.const_mul (b := (5 : ℝ)) (by norm_num) (tendsto_id (x := 𝓝[>] 0))
  obtain ⟨θ, sides, 𝓐, 𝓛, range, dense, weighs⟩ := ((five.eventually (sides _ (half_pos δ₂0))).and
    (weighs (b.thickness d 1 c.M.X.tower.v).toNNReal K₂ L s bed bound η₂ η0 a₀ (Rat.cast_nonneg.1 (high.trans' (by positivity))) w narrow)).exists
  replace range (x : ℚ) (m : x ∈ 𝓛) : 1 / 16 ≤ x ∧ x ≤ (2 * r + 3 : ℚ) := by rify; exact range x m
  refine ⟨𝓐, 𝓛, fun x m => (range x m).imp_right (·.trans (mod_cast by omega)), fun 𝓑 scales T 𝓣 e W s Y E v top eq lim has => ?_⟩
  let Γ := W.course (S := S) 𝓑 ∅ (fun _ => ∅) s top (eq · |>.1)
  have along := Whole.tendsto_levels top
  have few := along.eventually (eventually_small good ε0.le tiny.2.1)
  obtain ⟨σ, reads⟩ := exists_reads (L := Γ.level) (t := fun q => (B⁻¹ • S.t) (s q)) Γ.copier enough few (Fine.deep_comp deep along fun _ => le_rfl)
  replace governs := governs (b := full) reads ((few.and (along.eventually norm)).mono fun q h => ⟨(slowFrame S wide).proper _, h⟩)
  obtain ⟨rat, back⟩ := (Rat.cast_injective (α := ℝ)).hasLeftInverse
  let low : Set 𝓑.𝓑 := {x | rat x.1.1 = x.1.1 ∧ rat x.1.1 ≤ 2 * r + 3}
  replace has (x) (m : x ∈ 𝓛) : ∃ o ∈ low, rat o.1.1 = x := ⟨⟨_, has x m⟩, ⟨congrArg _ (back x), (back x).trans_le (range x m).2⟩, back x⟩
  have diagonal (x) (m : x ∈ low) : letI A := W.setting 𝓑 ∅ fun _ => ∅; A.extra x = 0 ∧ A.level x - A.y = rat x.1.1 := by
    change (p.plane scales).row (x.1.1 - min x.1.1 x.1.2, x.1.2 - min x.1.1 x.1.2) = 0 ∧ min x.1.1 x.1.2 / 1 + 2 * b.T - 2 * b.T = _
    rw [← (𝓑.range x x.2).1, m.1, min_self, sub_self]; exact ⟨funext fun _ => by simp [Covers.Plane.row], by ring⟩
  have run := W.isRun 𝓑 ∅ fun _ => ∅
  replace close := (close run ej (short.trans (min_le_left ..)) (eη.trans_le small.2) size eK.ge (by omega)).1 1 ⟨by linarith only [W.half], le_rfl⟩
  refine weighs_mono (weighs Γ (fun g q => ⟨_, tilt_mem D p.κ q.1.1 g⟩) reads (Bool.rec governs.right governs.left) (fun _ _ => rfl) (U := (W.setting 𝓑 ∅ fun _ => ∅).input freeCoverPerm)
    (𝓑 := low) (level := fun x : 𝓑.𝓑 => rat x.1.1) ?_ ?_ has u (by rify; linarith only [twist, δ1]) fun j inner g m e o => ?_) cheap
  · exact W.suits 𝓑 _ _ s top _ (i := 0) (eq · |>.2.1 0) rows.1 (by omega) ((eventually_comes good (by linarith only [tiny.1])).mono fun _ h => h _ ((ez _).ge rfl))
  · refine isRuled (W.setting 𝓑 ∅ fun _ => ∅) Γ.toOver diagonal run.Z (lip _) (fun (x : 𝓑.𝓑) m q => ?_) (fun _ => And.right)
      (fun t m => let ⟨x, i, o⟩ := dense t m; (has x i).imp fun _ k => ⟨k.1, by rwa [← k.2] at o⟩)
      (fun q => smul_nonneg (zero_le_two.trans (scales.two q)) (Whole.Data.nonneg p.base)) le_rfl (fun t m => ?_) fun q t => ?_
    · change (p.plane scales).row x.1 q = (rat x.1.1 : ℝ) • scales.N q • p.Z
      simp only [Covers.Plane.row, ← (𝓑.range x x.2).1, m.1]; module
    · have nat (x : ℕ) : rat x = x := back x
      exact ⟨congrArg _ (nat _), (nat _).trans_le (mod_cast by clear * - m; grind)⟩
    exact Set.mem_of_eq_of_mem (congrArg Subtype.val ((congrArg (t • ·) (Γ.sub_polar q)).trans (smul_smul ..))) (D.flat_unit _ _)
  exact hasSide_mono (sides run 0 (i := s) (ray := Γ.polar) (F := (E · j)) along (fun q => ⟨(eq q).1, scales.two q, (ez _).trans (congrArg ({·.1}) ((eq q).2.1 0).symm),
    congrArg (fibre p + · • p.Z) (Γ.height_eq q)⟩) close inner (high.trans' (by grw [min_le_left])) (eq · |>.2.2 j) (lim j) governs diagonal k g (inside m)
    (υ := fun q => ⟨_, tilt_mem D p.κ q.1.1 g⟩) (fun _ => rfl) e ⟨Rat.cast_nonneg.2 o.1, (Rat.cast_le.2 o.2).trans twist.le⟩) fun _ k => ⟨k.1, k.2, k.3, k.4, k.5⟩

end FormsAsCovers.Summit.Robustness.Join
