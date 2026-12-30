import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.CoverSequence

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open Robustness.Bridge hiding Limit Plain Whole
open GaussianFoundations.Galois
open Robustness.Middle (Legs)
open scoped Grand.Volume
open scoped ENNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝔠 : Blur.ModuleRanks.Setup Ω n}
  [Consts (Legs 𝔠) X.self.Fn] {N k : ℕ} {distant : Bool} {E : Middle.Scene 𝔠 X N distant} {H : (convex P).Convex} {c : Numbers} {T t : ℚ} {𝓣 : Finset ℚ} {ε b y μ : ℝ}

def Numbers.steps (c : Numbers) (d : ℕ) : ℕ := ⌊d * (c.K + 1) / c.T⌋₊ + 1

def Numbers.thickness (c : Numbers) (d k : ℕ) (v : ℝ) : ℝ := (k + 1) * ((d + 1) ^ c.steps d * ((c.m + c.m') * (2 * c.K) ^ d / v))

namespace Setting
variable (A : Setting E H c T k 𝓣 ε) (γ : 𝔖)

variable (E) in
theorem runs : E.clock.fst.Runs E.T.𝒰 := ⟨E.free.relative.lattices.runs.1, E.free.relative.lattices.runs.2⟩

theorem thick_piece (π : A.Piece) (x : 3 * c.T ≤ b ∧ b ≤ c.K) {𝒢} (mem : π.s ∈ 𝒢) : IsThick E.Z E.Q E.f (action γ (runs E) third (A.S · |>.ρ)) 𝒢
    ((d + 1) ^ c.steps d * ((c.m + c.m') * (2 * c.K) ^ d / 𝔠.M.X.tower.v)) fun t q => site γ (E.clock.fst.row E.Q (π.lat b) (t - π.s) q) := by
  obtain ⟨⟨μ, le, vol⟩, ⟨T0, T1⟩, half, one⟩ := And.intro (A.volumes _ ⟨c.mem.1, c.mem.2.trans A.one⟩ (1 / 2) (by norm_num)) (And.intro c.mem (And.intro A.half A.one))
  have many : d * (c.K + 1) / c.T < c.steps d := mod_cast Nat.lt_floor_add_one _
  have n0 : (0 : ℝ) < c.steps d := many.trans_le' (by positivity)
  have am (q) : IsAmple (X.self.all.rich H) (c.T • (A.r q).Z + (1 / 2 : ℝ) • (A.r q).w) := ample_of (A.r q).ample one_half_pos ((A.r q).cZ.smul T0.le).congr _
  have key := A.hosts.isThick_add γ (runs E) A.deg third π.mem.1 π.image am vol
    (a := fun q => (c.steps d : ℝ)⁻¹ • (b • (A.r q).Z + π.B q - (c.T • (A.r q).Z + (1 / 2 : ℝ) • (A.r q).w)))
    (fun q => Cvx.smul ((π.low q).add ((A.r q).cZ.smul (x := b - 2 * c.T) (by linarith))).congr (inv_pos.2 n0).le)
    (fun q => ample_of (am q) (sub_pos.2 ((div_lt_one n0).2 many)) ((((π.high q).add ((A.r q).pos 0 (c.K - b + c.T) ((c.K + 1 - c.T) / (2 * c.T)) rfl le_rfl (by linarith)
      (div_nonneg (by linarith) (by positivity))).1).smul (x := d / c.steps d) (by positivity)).congr (by match_scalars <;> field_simp <;> ring)) _) (c.steps d)
  simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ n0.ne', add_sub_cancel] at key
  have := 𝔠.M.X.tower.v_pos; have := vol.pos; have := π.mem.1
  exact (key.shift mem (by grw [le, π.mem.2])).congr (A.eventually_isLargeIndexLevel.mono fun q h t => congrArg (site γ) (iSup_pos h))

theorem thick_sub (j) (x : 3 * c.T ≤ b ∧ b ≤ c.K) :
    IsThick E.Z E.Q E.f (action γ (runs E) third (A.S · |>.ρ)) {0, T} (c.thickness d k 𝔠.M.X.tower.v) fun t q => site γ (A.sub j t b q) :=
  IsThick.sum (fun i => A.thick_piece γ (A.piece j i) x (by cases i <;> simp [piece, whole])) (fun _ _ => .id) (fun _ _ _ _ => rfl) rfl
    (fun t q => .of_eq (by simp only [Submodule.map_id]; exact ((site γ).map_iSup _).symm)) (by simp [Numbers.thickness])

abbrev row (t : ℚ) (b : ℝ) := E.clock.fst.row E.Q (A.whole.lat b) t

theorem low_le (j i) (l : c.T ≤ b ∧ b ≤ c.K) (q) : (A.piece j i).Z q (b • (A.r q).Z + (A.piece j i).B q) ≤ (A.S q).Ker j ((A.r q).row (A.piece j i).s b) := by
  have low := (A.piece j i).ample l.1 q
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ := And.intro l (And.intro c.mem (And.intro A.one (d.cast_nonneg (α := ℝ))))
  obtain _ | i := i
  · obtain ⟨⟨_, _⟩, _⟩ := ((A.S q).side j).mem
    refine (((A.S q).side j).le _).trans ?_
    generalize ((A.S q).side j).t = s at *
    exact (A.S q).ker_mono j (ample_of low one_pos ((A.g q).cu.smul (x := s) (by linarith)).congr _)
      ((A.r q).pos (c.T - s) (c.T - s) (c.T - s) (by simp only [piece, A.eqT, (A.r q).eq]; module))
  have k := A.kills i q
  have am := A.whole.ample l.1 q
  change (A.S q).Γ _ ≤ (A.S q).Ker j (((0 : ℚ) : ℝ) • _ + _)
  rw [Rat.cast_zero, zero_smul, zero_add]
  simp only [piece, whole] at low am ⊢
  exact ((A.S q).side j).shows.kills low am ((A.S q).deep j).plain (by simpa using k.nonneg) (((A.S q).deep j).kills _ k.mem k.nonneg _ _
    (((In.of (K := c.K + 1) (cvx low) ((((A.g q).le.smul (x := c.K + 1) (by linarith)).add (k.small.1.add ((A.r q).pos (c.K + 1) (c.K + 1 - b - c.T) c.K rfl).1)).congr
      (by rw [(A.r q).eq]; module))).add (A.g q).near).mono (A.g q).cp (by nlinarith))
    (((In.of (K := c.K) (cvx am) ((((A.g q).le.smul c.K0).add ((A.r q).pos c.K (c.K - b) (c.K - 1) rfl).1).congr (by rw [(A.r q).eq]; module))).add (A.g q).near).mono (A.g q).cp (by nlinarith))
    (by push_cast; module))

theorem shift_mem (j i) : ((A.piece j i).s : ℝ) ∈ Set.Icc 0 c.T := by cases i <;> simp [piece, whole, A.eqT, c.mem.1.le]

theorem ample_row (l : c.T ≤ b) {q} {a : Deg H} (x : Cvx a) : IsAmple ((A.Y' q).flat.all.rich H) (a + (b • (A.r q).Z + (A.r q).w)) :=
  ample_of (A.whole.ample l q) one_pos (x.congr (by simp only [whole]; module)) _

theorem piece_le (j i) (l : c.T ≤ b ∧ b ≤ c.K) (t : ℚ) (q) : E.clock.fst.row E.Q ((A.piece j i).lat b) (t - (A.piece j i).s) q ≤
    A.row t b q ⊓ (A.S q).Ker j ((t : ℝ) • A.hodge q + (b • (A.r q).Z + (A.r q).w)) := by
  obtain e | ⟨z, h⟩ := (A.piece j i).lat_cases b (t - (A.piece j i).s) q
  · exact e.trans_le bot_le
  have s0 := (A.shift_mem j i).1
  have t0 : 0 ≤ t := (Rat.cast_nonneg.1 s0).trans (sub_nonneg.1 z)
  have am := A.ample_row (q := q) l.1 ((A.convex_hodge q).smul (x := t) (by positivity))
  rw [row, A.whole.lat_eq t0 l.1 h]
  refine le_trans (iSup_le fun _ => gen_le (((A.S q).side j).shows.closed am) fun s m => (A.low_le j i l q).trans
    (((A.S q).side j).shows.maps (A.ample_row l.1 ((A.r q).cQ.smul s0)) am ((A.Y' q).flat.sec_le (fun p => ?_) (pull_mem _ _ m)))) (le_inf (((A.S q).side j).shows.le am) le_rfl)
  have := mul_le_mul_of_nonneg_left (A.le_hodge h p) s0
  change ((t - _ : ℚ) : ℝ) * (A.hodge q).1 p ≤ t * (A.hodge q).1 p + _ - (_ * (A.r q).Q.1 p + _)
  rw [Rat.cast_sub]; linarith

theorem good (m : t ∈ 𝓣) (b) (i : E.I) : letI s := (A.exists_offset i).choose
    Level.Good c t (A.level b + s) ∧ Level.Good c t (A.level b) ∧ A.level b ∈ Set.Icc (A.level b + s) (A.level b + s + c.step d) := by
  obtain ⟨⟨⟨_, _⟩, -⟩, ⟨_, _, -⟩, _, _⟩ := And.intro (A.exists_offset i).choose_spec (And.intro (c.step_spec d) (A.mem b))
  refine ⟨⟨A.half, A.one, A.rows t m, ?_, ?_⟩, ⟨A.half, A.one, A.rows t m, ?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem le_level (b) : c.T ≤ A.level b := by linarith [(A.mem b).1, c.mem.1]

theorem sub_le (j t b q) : A.sub j t (A.level b) q ≤ A.row t (A.level b) q := iSup_le fun i => (A.piece_le j i ⟨A.le_level b, (A.mem b).2⟩ t q).trans inf_le_left

theorem row_eq (z : 0 ≤ t) (l : c.T ≤ b) {q} (h : A.IsLargeIndexLevel q) : A.row t b q = (A.S q).Γ ((t : ℝ) • A.hodge q + (b • (A.r q).Z + (A.r q).w)) := A.whole.lat_eq z l h

theorem ker_near (h : Level.Good c t b) (j) {q} (late : A.IsLargeIndexLevel q) : Rk ((A.S q).Ker j ((A.r q).row t b)) (A.sub j t b q) ≤ 2 * .ofReal c.η := by
  refine (Rk.anti_right (le_iSup_of_le none ?_)).trans ((A.S q).image_near (A.r q) j h h ⟨le_rfl, le_add_of_nonneg_right (c.step_spec d).1.le⟩)
  obtain ⟨⟨_, _, ⟨_, _⟩, _, _⟩, _⟩ := And.intro h c.mem.1
  have z : 0 ≤ t - T := Rat.cast_nonneg (K := ℝ) |>.1 (by rw [Rat.cast_sub, A.eqT]; linarith)
  have l : c.T ≤ b := by linarith
  refine le_trans ((((A.S q).side j).image.grows ((A.r q).pos (t - c.T) (b - c.T) (1 - c.T) (by rw [(A.r q).eq]; module)).1 ((A.piece j none).cvx z l q) ?_).1) ((A.piece j none).lat_eq z l late).ge
  exact le_trans (le_of_eq (by simp only [piece, (A.r q).eq]; push_cast; rw [A.eqT]; module))
    (add_le_add (smul_le_smul_of_nonneg_left (A.le_hodge late) (Rat.cast_nonneg (K := ℝ) |>.2 z)) le_rfl)

theorem onValues_eq : onValues E.S (fun q => (A.Y' q).flat.Cᵐᵒᵖ) (A.V γ) = (action γ (runs E) third (A.S · |>.ρ)).act := funext fun q => RingHom.ext fun s =>
  congrArg (fun s => siteEnd γ ((A.S q).ρ s)) <| show up _ (A.coeff.hom q.1 (QuaternionForms.move _ ((E.S q.1).ι (ev (ev s))))) = QuaternionForms.move _ (Diagonal.PartialClassEmbedding.groundFn _ s) by
    rw [← Diagonal.True.hom_move, A.coeff.eq, up_raise, ← Diagonal.True.hom_move, ← Transport.move_trans _ third, move_third, ← Transport.move_trans]; rfl

theorem convex_extra_and_sub (b q) : Cvx (A.extra b q) ∧ Cvx ((1 - c.T) • (A.r q).Z - A.extra b q) := (A.aside b).elim
  (fun e => by simpa only [e, Pi.zero_apply, sub_zero] using ⟨Cvx.zero, (A.r q).cZ.smul (sub_nonneg.2 c.mem.2)⟩) (·.2 q)

abbrev shifted (π : A.Piece) (low : ∀ q, Cvx (c.T • (A.r q).Z + (A.r q).w - π.B q)) (b : E.β) : A.Piece :=
  { π with B q := π.B q + A.extra b q, low q := ((π.low q).add (A.convex_extra_and_sub b q).1).congr, high q := ((low q).add (A.convex_extra_and_sub b q).2).congr }

theorem shifted_eq (π low) {b} (e : A.extra b = 0) : A.shifted π low b = π := by simp only [shifted, e, Pi.zero_apply, add_zero]

theorem shifted_window (π low) (b : E.window) : A.shifted π low b = π := A.shifted_eq π low ((A.aside b).resolve_right (·.1 b.2))

theorem piece_low (j i q) : Cvx (c.T • (A.r q).Z + (A.r q).w - (A.piece j i).B q) := by
  have := c.mem.1
  obtain _ | i := i
  exacts [((A.r q).pos 0 (2 * c.T) c.T (by simp only [piece]; module)).1, (A.kills i q).small.1.congr (by simp only [piece]; module)]

abbrev wholeAt := A.shifted A.whole fun q => ((A.r q).cZ.smul c.mem.1.le).congr (add_sub_cancel_right ..).symm

abbrev pieceAt (j i) := A.shifted (A.piece j i) (A.piece_low j i)

abbrev rowAt (t : ℚ) (b : E.β) := E.clock.fst.row E.Q ((A.wholeAt b).lat (A.level b)) t

abbrev subAt (j : Bool) (t : ℚ) (b : E.β) (q) : A.Sub q := ⨆ i, E.clock.fst.row E.Q ((A.pieceAt j i b).lat (A.level b)) (t - (A.piece j i).s) q

theorem subAt_le (j t b q) : A.subAt j t b q ≤ A.rowAt t b q := iSup_le fun i => by
  obtain e | ⟨z, h⟩ := (A.pieceAt j i b).lat_cases (A.level b) (t - (A.piece j i).s) q
  · exact e.trans_le bot_le
  have l := A.le_level b
  have t0 : 0 ≤ t := (Rat.cast_nonneg.1 (A.shift_mem j i).1).trans (sub_nonneg.1 z)
  have x := (A.pieceAt j i b).cvx z l q
  rw [rowAt, Piece.lat_eq _ z l h, Piece.lat_eq _ t0 l h]
  obtain _ | i := i
  · obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := And.intro ((A.S q).side j).mem c.mem.1
    have am := ample_of (a := _ + ((A.S q).side j).t • (A.g q).u) (A.g q).ample (by linarith)
      (x.congr (add_sub_cancel_right _ (((A.S q).side j).t • (A.g q).u)).symm) (A.Y' q).flat
    refine (((A.S q).side j).le _).trans ((((A.S q).side j).shows.le am).trans ((A.S q).free.grows (cvx am) ((A.wholeAt b).cvx t0 l q) (sub_nonneg.1 ?_)).1)
    generalize ((A.S q).side j).t = s at *
    exact (add_nonneg ((A.r q).pos (c.T - s) (c.T - s) (c.T - s) rfl).2 (smul_nonneg c.mem.1.le (sub_nonneg.2 (A.le_hodge h)))).trans_eq
      (by simp only [piece, whole, Rat.cast_sub, A.eqT, (A.r q).eq]; push_cast; module)
  exact ((A.S q).free.grows x ((A.wholeAt b).cvx t0 l q) (by simpa [piece, whole] using (A.kills i q).nonneg)).1

theorem thick_subAt (j b) :
    IsThick E.Z E.Q E.f (action γ (runs E) third (A.S · |>.ρ)) {0, T} (c.thickness d k 𝔠.M.X.tower.v) fun t q => site γ (A.subAt j t b q) :=
  IsThick.sum (fun i => A.thick_piece γ (A.pieceAt j i b) (A.mem b) (by cases i <;> simp [piece, whole])) (fun _ _ => .id) (fun _ _ _ _ => rfl) rfl
    (fun t q => .of_eq (by simp only [Submodule.map_id]; exact ((site γ).map_iSup _).symm)) (by simp [Numbers.thickness])

theorem volumes_at (b) : ∃ μ ≤ (2 * c.K) ^ d,
    HasVolumes (2 * frank n - 2) E.Z E.Q E.clock.fst E.T.𝒰 (fun q => ↑(A.level b • (A.r q).Z + ((A.r q).w + A.extra b q))) (X.vol <| A.g · |>.u) μ := (A.shifts b).elim
  (fun e => by simpa only [e, Pi.zero_apply, add_zero, one_smul] using A.volumes _ ⟨c.mem.1.trans_le (A.le_level b), (A.mem b).2⟩ 1 (by simp)) id

set_option maxHeartbeats 800000 in
theorem exists_lattices (b) : ∃ r : NNReal, (0 < r ∧ r ≤ (c.thickness d k 𝔠.M.X.tower.v).toNNReal) ∧
    ∃ L : E.Z.Lattices E.Q E.clock.fst A.scene.T.𝒰 A.scene.T.ℓ (onValues E.S (fun q => (A.Y' q).flat.Cᵐᵒᵖ) (A.V γ)) fun D q => site γ ((A.wholeAt b).lat (A.level b) D q),
    (L.ambient E.free.holds).IsFree A.scene.T.G 𝔠.Y r ∧ ∀ j, (L.ambient E.free.holds).IsThick A.scene.T.G 𝔠.Y {0, T} (c.thickness d k 𝔠.M.X.tower.v).toNNReal
      fun t => L.action.sub fun q => site γ (A.subAt j t b q) := by
  obtain ⟨μ, le, vol⟩ := A.volumes_at b
  obtain ⟨L, free⟩ := A.hosts.isFree γ (runs E) A.deg third c.m0 ((A.wholeAt b).ample (A.le_level b)) vol fun q => (A.S q).free
  obtain ⟨L', eq⟩ := exists_cut (Γ' := fun D q => site γ ((A.wholeAt b).lat (A.level b) D q)) L A.hosts.holds A.eventually_isLargeIndexLevel (fun q h _ => congrArg (site γ) (iSup_pos h))
    fun q h _ => (congrArg (site γ) (iSup_neg h)).trans (site γ).map_bot
  rw [← eq] at free
  have := 𝔠.M.X.tower.v_pos; have := vol.pos; have := c.m0; have := c.m'0; have := c.K0
  rw [A.onValues_eq]
  refine ⟨_, ⟨Real.toNNReal_pos.2 (by positivity), Real.toNNReal_mono ?_⟩, L', free, fun j =>
    IsThick.ambient L' E.free.holds (A.thick_subAt γ j b) fun t q => (site γ).monotone (A.subAt_le j t b q)⟩
  exact le_trans (by gcongr; linarith) ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by simp))).trans (le_mul_of_one_le_left (by positivity) (by simp)))

theorem sizeAt (l : c.T ≤ b) (a t i) : ∃ x, ∀ n, Rk (E.clock.fst.row E.Q ((A.wholeAt a).lat b) t (i, n)) ⊥ ≤ .ofReal x := by
  obtain ⟨k, k0, dom⟩ := A.dom i
  refine ⟨c.m * (t * k + b + 1) ^ d, fun n => ?_⟩
  obtain e | ⟨z, h⟩ := (A.wholeAt a).lat_cases b t (i, n)
  · rw [e, Rk.self]; exact zero_le
  have t0 := Rat.cast_nonneg (K := ℝ) |>.2 z; have := c.mem.1.trans_le l; have := c.mem.1
  rw [Piece.lat_eq _ z l h]
  exact (A.S _).size ((A.wholeAt a).cvx z l _) (by positivity) (((((dom n).smul t0).add ((A.r (i, n)).pos (b + 1) c.T b rfl).1).add (A.convex_extra_and_sub a (i, n)).2).congr
    (by simp only [whole, (A.r (i, n)).eq]; module))

theorem bounded (far : distant) (t b q g) :
    Rk (((E.F q.1).times (A.Y' q).flat.Cᵐᵒᵖ (A.V γ q)).prod (E.F q.1).gens ∅ (site γ (A.rowAt t b q)) ((E.ρ q).deg g)) ⊥ ≠ ∞ := by
  obtain ⟨U, convex, le⟩ := E.bounded q g
  obtain ⟨W, x, z, bases, wide⟩ := A.bases far q convex
  have l := (A.le_level b).trans (le_add_of_nonneg_right z)
  have all (φ : UltraPower X.F tripleUltrafilter) : Lies ∅ᶜ φ := (OpField.lies φ).mono (by simp)
  let τ := (E.F q.1).times (A.Y' q).flat.Cᵐᵒᵖ (A.V γ q)
  have key := (E.F q.1).plain.prod_le_of_bases (N := A.V γ q) Rk (T := ∅) (Z := site γ (A.rowAt t b q))
    (Z' := site γ (E.clock.fst.row E.Q ((A.wholeAt b).lat (A.level b + x)) t q)) ⟨.refl _, by simp⟩ (fun a _ => (OpField.lies a).mono (by simp)) τ.mul bases (E.slopes.copy _ W)
    le_rfl τ.mul_y (fun a _ => (A.wholeAt b).takes (W := ∅) l le_rfl t q _ ((sub_self (A.level b + x)).symm ▸ A.const_mem q a) (all _))
    fun φ w _ => (A.wholeAt b).takes (W := ∅) (A.le_level b) (le_add_of_nonneg_right z) t q _ ((add_sub_cancel_left (A.level b) x).symm ▸ wide φ w) (all _)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top (E.slopes.finite q.1 convex) (Rk.mono_left
    ((Submodule.span_mono (Set.image2_subset_left (E.F q.1).plain.subset_seed)).trans (Rk.le_closure _))), ENNReal.ofReal_ne_top⟩)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((Rk_site γ _ ⊥).trans_le ((A.sizeAt l b t q.1).choose_spec q.2)))) ((Rk.mono_left (Submodule.span_le.2 ?_)).trans key)
  rintro _ ⟨s, a, -, u, m, ξ, i, rfl⟩
  obtain ⟨z, mem, rfl⟩ := IsCleared.sections_le_of_le le a
  exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem ⟨_, Diagonal.PartialClassEmbedding.fn_mem mem, u, m, ((E.F q.1).eq _ u).symm⟩ ⟨ξ, i, rfl⟩)

variable {A} in
theorem Based.near_span {W U} (h : A.Based W U) {b} {𝒯 : ∀ q : E.I × ℕ, Set (E.S q.1).Φ} {U₀ : ∀ q, A.Sub q} (takes : ∀ i, ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ n in late, ∀ φ ∈ 𝒯 (i, n),
      Lies Wᶜ φ → U₀ (i, n) ≤ (U (A.level b + θ) _).comap ((A.S _).ρ (up _ (A.coeff.hom i φ)))) :
    ulim E.T.𝒰 (fun q => Rk (.span (A.Y' q).flat.Cᵐᵒᵖ {v : A.V γ q | ∃ φ ∈ 𝒯 q, Lies Wᶜ φ ∧ ∃ ξ : A.V γ q, ξ ∈ site γ (U₀ q) ∧ φ • ξ = v}) (site γ (U (A.level b) q))) = 0 :=
  (E.nested.ulim _).trans <| bot_unique <| ultralimit_le <| .of_forall fun i => le_of_forall_gt_imp_ge_of_dense fun ε z =>
    let ⟨θ, k, takes⟩ := ((h.near b i ε z).and (takes i)).exists
    (ultralimit_mono (takes.mono fun n l => (Rk.mono_left (Submodule.span_le (p := site γ (U (A.level b + θ) (i, n))) |>.2
      (by rintro _ ⟨φ, m, off, ξ, j, rfl⟩; exact l φ m off j))).trans (Rk_site ..).le)).trans k.2

variable {A} in
theorem Piece.takes_piece (π : A.Piece) {B low high q U φ} (l : c.T ≤ b) (l' : c.T ≤ y) (cv : IsConvex U) (le : U ≤ ↑((y - b) • (A.r q).Z + π.B q - B q))
    (m : φ ∈ limits A.𝓐 U) (t) : E.clock.fst.row E.Q (Piece.lat { π with B, low, high } b) t q ≤ (E.clock.fst.row E.Q (π.lat y) t q).comap ((A.S q).ρ (up _ φ)) := by
  let σ : A.Piece := { π with B, low, high }
  obtain e | ⟨z, h⟩ := σ.lat_cases b t q
  · exact e.trans_le bot_le
  rw [σ.lat_eq z l h, π.lat_eq z l' h]
  exact π.wide q (σ.cvx z l q) (π.cvx z l' q) (wideSec_mono (le.trans_eq (by simp only [σ]; push_cast; module)) (up_mem _ _ cv m))

theorem conveyed_piece (far : distant) (π low t a b i) : ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ n in late, ∀ φ ∈ E.𝒯 a b (i, n), E.clock.fst.row E.Q ((A.shifted π low a).lat (A.level a)) t (i, n) ≤
    (E.clock.fst.row E.Q ((A.shifted π low b).lat (A.level b + θ)) t _).comap ((A.S _).ρ (up _ (A.coeff.hom i φ))) :=
  eventually_nhdsWithin_of_forall fun θ (p : 0 < θ) => (A.rows_interchanged far a b i θ p).mono fun _ h φ m => let ⟨_, cv, le, m⟩ := (h φ m).2
    (A.shifted π low b).takes_piece (low := (A.shifted π low a).low) (high := (A.shifted π low a).high) (A.le_level a) ((A.le_level b).trans (le_add_of_nonneg_right p.le)) cv
      (le.trans_eq (by push_cast; module)) m t

theorem conveyed_rel (far : distant) (t a b i) : ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ n in late, ∀ φ ∈ E.𝒯 a b (i, n), Lies (placed Middle.taken)ᶜ φ →
    A.rel t (A.level a) (i, n) ≤ (A.rel t (A.level b + θ) _).comap ((A.S _).ρ (up _ (A.coeff.hom i φ))) := by
  obtain ⟨⟨⟨_, neg⟩, -⟩, _, half, -⟩ := And.intro (A.exists_offset i).choose_spec (c.step_spec d)
  filter_upwards [Ioo_mem_nhdsGT (neg_pos.2 neg)] with θ ⟨p, _⟩
  filter_upwards [A.rows_interchanged far a b i θ p] with n h φ m off
  unfold rel
  by_cases k : t ∈ 𝓣 <;> simp only [k, ite_true, ite_false, bot_le]
  obtain ⟨⟨l, e⟩, U, -, le, m⟩ := (h φ m).imp_left (· ⟨t, k⟩)
  exact A.respects k (by linarith [(A.mem a).1]) (by linarith) (by linarith [(A.mem b).2]) _ (limits_mono _ (le.trans_eq (by rw [e]; push_cast; module)) m)
    ((OpHom.lies_iff _).2 off)

set_option maxHeartbeats 1600000 in
def input : Middle.Input A.scene T (c.thickness d k 𝔠.M.X.tower.v).toNNReal where
  V := A.V γ
  values _ := A.values γ
  comm _ := A.comm γ
  Γ b D q := site γ ((A.wholeAt b).lat (A.level b) D q)
  Z j t b q := site γ (A.subAt j t b q)
  Rel t b q := site γ (A.rel (A.stretch * t) (A.level b) q ⊓ A.rowAt t b q)
  lattices b := (A.exists_lattices γ b).choose_spec.2.choose
  le t b q := ⟨fun j => (site γ).monotone (A.subAt_le j t b q), (site γ).monotone inf_le_right⟩
  based t b := ⟨((A.wholeAt b).based t).isBased γ b, fun j => (Based.iSup fun i => (A.pieceAt j i b).based _).isBased γ b,
    ((A.based_rel _).inf ((A.wholeAt b).based t)).isBased γ b⟩
  carried t := by
    by_cases e : A.extra = 0; swap; · simp [Carried, A.plain.resolve_left e]
    simp only [subAt, rowAt, A.shifted_eq _ _ (congrFun e _)]
    exact ⟨(A.whole.based t).carried (W := ∅) γ, fun j => (Based.iSup fun i => (A.piece j i).based _).carried (W := ∅) γ, ((A.based_rel _).inf (A.whole.based t)).carried γ⟩
  each t b i := (A.sizeAt (A.le_level b) b t i).elim fun _ l => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ultralimit_le (.of_forall fun n => (Rk_site γ _ ⊥).trans_le (l n)))
  finite t b q D m := let ⟨x, z, l⟩ := A.coeff.bounded q D m; (A.sizeAt ((A.le_level b).trans (le_add_of_nonneg_right z)) b t q.1).elim fun _ k =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((Rk.mono_left (spread_le γ ((A.wholeAt b).takes (A.le_level b) (le_add_of_nonneg_right z) t q) m
      (by rwa [add_sub_cancel_left]))).trans ((Rk_site γ _ ⊥).trans_le (k q.2)))
  rank b := (A.exists_lattices γ b).choose
  pos b := (A.exists_lattices γ b).choose_spec.1.1
  small b := (A.exists_lattices γ b).choose_spec.1.2
  free b := (A.exists_lattices γ b).choose_spec.2.choose_spec.1
  thick j b := (A.exists_lattices γ b).choose_spec.2.choose_spec.2 j
  reached far t V := ⟨fun a b => ((A.wholeAt b).based t).near_span γ fun i => (A.conveyed_piece far _ _ t a b i).mono fun _ h => h.mono fun _ h φ m _ => h φ m,
    fun j a b => (Based.iSup fun i => (A.pieceAt j i b).based _).near_span γ fun i =>
      (eventually_all.2 fun l => A.conveyed_piece far _ (A.piece_low j l) (t - (A.piece j l).s) a b i).mono fun _ h => (eventually_all.2 h).mono fun _ h φ m _ =>
        iSup_le fun l => (h l φ m).trans (Submodule.comap_mono (le_iSup_of_le l le_rfl)),
    RowsNearlyInterchanged.mono (S := E.S) (N := A.V γ) (T := limitOf E.T.𝒰 fun q => (A.Y' q).flat) (𝒯 := E.𝒯) (V := placed Middle.taken)
      (fun a b => ((A.based_rel _).inf ((A.wholeAt b).based t)).near_span γ fun i =>
      ((A.conveyed_rel far _ a b i).and (A.conveyed_piece far _ _ t a b i)).mono fun _ h => (h.1.and h.2).mono fun _ h φ m l => inf_le_inf (h.1 φ m l) (h.2 φ m))
      (by unfold placed; gcongr; rintro _ ⟨_, ⟨s, -, rfl⟩, rfl⟩; exact ⟨s, rfl⟩)⟩
  bounded := A.bounded γ

theorem input_Γ (b : E.window) : (A.input γ).Γ b.1 = fun D q => site γ (A.whole.lat (A.level b) D q) :=
  congrArg (fun (π : A.Piece) D q => site γ (π.lat (A.level b) D q)) (A.shifted_window _ _ b)

theorem input_Z (j t) (b : E.window) : (A.input γ).Z j t b.1 = fun q => site γ (A.sub j t (A.level b) q) := funext fun q =>
  congrArg (site γ) (by simp only [subAt, A.shifted_window])

theorem input_Rel (t) (b : E.window) : (A.input γ).Rel t b.1 = fun q => site γ (A.rel (A.stretch * t) (A.level b) q ⊓ A.row t (A.level b) q) := funext fun q =>
  congrArg (site γ) (by simp only [rowAt, A.shifted_window])

def all (q) : (A.Y' q).flat.Fn →+* Module.End (A.Y' q).flat.Cᵐᵒᵖ (A.V γ q) := (siteEnd γ).comp (A.S q).ρ

theorem closed (q) : Saturated (⊥ : Submodule (A.Y' q).flat.Cᵐᵒᵖ (A.V γ q)) := closed_sited γ (A.S q).closed

theorem odd (q) {J : (A.Y' q).flat.C → (A.Y' q).flat.C} (eq : ∀ c, γ • Variety.ev c = Variety.ev (J c)) (b t) : letI U : Submodule _ (A.V γ q) := site γ (A.rowAt t b q)
    Rk U (.span _ {ξ ∈ U | ∀ c, A.all γ q (emb (A.Y' q).flat.C _ (J c)) ξ = op (ev c) • ξ}) = 0 := by
  have l := A.le_level b
  obtain e | ⟨z, h⟩ := (A.wholeAt b).lat_cases (A.level b) t q
  · exact Rk.eq_zero (((site γ).monotone e.le).trans bot_le)
  obtain ⟨F, -, -, i, -, e⟩ := (A.S q).free
  replace e := ((A.wholeAt b).lat_eq z l h).trans (e _ ((A.wholeAt b).cvx z l q))
  let a := (t : ℝ) • A.hodge q + (A.level b • (A.r q).Z + (A.wholeAt b).B q)
  obtain ⟨_, u, odd, top⟩ := F.plain.exists_odd a
  refine Rk.zero_trans ((Rk_site γ _ (i.val a).range).trans (Rk.le_closure_iff.1 e.le)) (Rk.eq_zero ((site γ).le_symm_apply.1 ?_))
  rw [← Submodule.map_top, ← top, Submodule.map_le_iff_le_comap, Submodule.span_le]
  refine Set.range_subset_iff.2 fun j => Submodule.subset_span (R := (A.Y' q).flat.Cᵐᵒᵖ) (M := A.V γ q) ⟨e.ge (Rk.le_closure _ ⟨_, rfl⟩), fun c => ?_⟩
  obtain ⟨s, k⟩ := UltraPower.mk_surjective late (J c)
  change (A.S q).ρ _ (i.val _ _) = op (γ • ev c) • i.val _ (u j)
  rw [eq, ← k, ← fn_const, ← i.comm (const_mem_sub s _), odd j s, map_smul]

end Setting

end FormsAsCovers.Summit.Robustness.Covers
