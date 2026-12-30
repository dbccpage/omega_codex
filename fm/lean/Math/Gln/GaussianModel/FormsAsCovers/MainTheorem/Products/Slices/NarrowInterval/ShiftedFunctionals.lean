import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.NarrowInterval.KoszulRecurrence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.NarrowInterval.FiniteDifferences

noncomputable section
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Products.Narrow
open Grand Grand.Limit RamanujanBound Filter Topology Finset Products.Lat Products.Lat.Stage Products.Lat.Product
open Order.Ideal (principal)

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {w g o : Point} {τ : ι → Transport.Test H} {A δ η : ℝ}

section
open Rough
variable {Y : X.Over} {M : Y.Mod H}

def reindex (Z : GradedSubmodules M) (f : Deg H → Deg H) (h : ∃ g, f = (· + g)) : (M : Y.Mod H) × GradedSubmodules M :=
  ⟨⟨fun a => M.obj (f a), fun a b => M.act (f a) (f b), by obtain ⟨g, rfl⟩ := h; exact (M.twist g).3, by obtain ⟨g, rfl⟩ := h; exact (M.twist g).4,
    by obtain ⟨g, rfl⟩ := h; exact (M.twist g).5⟩, fun a => Z.1 (f a), fun _ _ => Z.2 _ _⟩

theorem span_congr {h} (am : Transport.IsAmple (Y.all.rich H) h) {S T : Y.Sheaf H} {Z : GradedSubmodules S.M} {U : GradedSubmodules T.M} (e : (⟨S.M, Z⟩ : (M : Y.Mod H) × GradedSubmodules M) = ⟨T.M, U⟩) :
    (Rough.span am S Z).T.A.obj.chi = (Rough.span am T U).T.A.obj.chi := by cases S; cases T; cases e; rfl

theorem hilbert_twist {h c g e : Deg H} (am : Transport.IsAmple (Y.all.rich H) h) (S : Y.Sheaf H) (p : IsConvex (c - h).1) (a : IsConvex g.1) (b : IsConvex e.1) (Z : GradedSubmodules S.M) :
    hilbert h c (GradedSubmodules.twist Z (g + e)) = Rough.shift e (hilbert h (c + e) (GradedSubmodules.twist Z g)) := by
  have q : IsConvex (c + e - h).1 := add_sub_right_comm c e h ▸ Divisors.add_mem p b
  refine (hilbert_eq am (Lat.isSheaf_of (S.twist (g + e) (Divisors.add_mem a b))) p _).trans (.trans ?_ (congrArg _ (hilbert_eq am (Lat.isSheaf_of (S.twist g a)) q _).symm))
  ext x; simp only [Rough.shift_apply]
  refine congr (span_congr am ?_) (show x + (h - c) = x + e + (h - (c + e)) by abel)
  change reindex Z (· + (c - h) + (g + e)) ⟨_, funext fun _ => add_assoc ..⟩ = reindex Z (· + (c + e - h) + g) ⟨_, funext fun _ => add_assoc ..⟩
  congr 1; funext; abel

theorem diff_poly (t : Transport.Test H) {e : Deg H} (nef : IsConvex e.1) (w g) (V : W.Sub) (k n) :
    (fwdDiff 1)^[d + 1] (fun j : ℕ => t (Rough.shift (j • e) (poly w g V k n))) = 0 := by
  have key m p : (fwdDiff 1)^[m] (fun j : ℕ => t (Rough.shift (j • e) p)) = fun j => t (Rough.shift (j • e) (twisting ℝ e ((.X - .C 1) ^ m) p)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', map_mul, Module.End.mul_apply]
      generalize twisting ℝ e _ p = q
      ext j; rw [fwdDiff, ← map_sub]; congr 1; ext a; simp [twisting, succ_nsmul, add_assoc]
  obtain ⟨E, h⟩ := exists_hilbert_eq (F.deg (w + reciprocalStep k) n) (F.centre w • F.deg (w + reciprocalStep k) n) (GradedSubmodules.twist (V n) (F.deg g n))
  rw [key, poly, h, map_smul, twisting_chi (A := (W.Y n).all.rich H) nef E]; ext; simp

theorem exists_middle {v : Point} (plain : w .round = 0 ∧ w .rest = 0) (centre : F.centre v = F.centre w) (sum : v + o = w) : ∃ C : ℝ, ∀ {W : Stage F} (V : W.Sub) (g) {τ A η} {s : ℚ≥0},
    F.Bounds v τ A → s ≤ 1 → 0 < η → letI e := (F.centre w + s) • o
    ∀ᶠ x : ℕ × ι in F.𝒱, |τ x.2 (poly v (g + e) V x.1 x.2) - τ x.2 (Rough.shift (F.deg e x.2) (poly w g V x.1 x.2))| ≤ |C| * (A * F.nearCostConst₂ w * (Stage.quotientIrregularity w g V + η) + η) := by
  obtain ⟨_, -, shift⟩ := exists_shift d
  obtain ⟨C, z, shift⟩ := shift (F.centre w + 1) (by simp)
  refine ⟨F.ruleCostThreshold w * C, fun {W} V g τ A η s b l p => ?_⟩
  filter_upwards [b.ready p (W.eventually_isSlim_twist w g), Stage.eventually_isNear plain g V p] with x ⟨κ, ω, B, eq, t, slim⟩ near
  have am := (Frame.window (F := F) v x).ample
  have cv {t : ℝ} (z : 0 ≤ t) g := Divisors.smul_mem z (F.convex_deg g x.2)
  have step : F.step w x = F.step v x + F.deg o x.2 := by rw [← F.deg_add, add_right_comm, sum]
  replace t := isTestOn_empty.1 (shift (g := -(F.centre w • F.step v x)) F.big areSmall_empty (slim 0).mem am (F.convex_deg ..) (conv (cv (F.centre w).cast_nonneg (v + Lat.reciprocalStep x.1)))
    ⟨conv (F.convex_deg (v + Lat.reciprocalStep x.1) x.2) (by ext; simp [Frame.step]; ring),
      conv (cv (t := 2 * F.centre w + 1) (by positivity) (v + Lat.reciprocalStep x.1)) (by ext; simp [Frame.step]; ring)⟩ (isTestOn_empty.2 t))
  have key := (F.rules w x).narrow (Z := GradedSubmodules.twist (V x.2) _) (c' := F.centre w • F.step v x + F.deg ((F.centre w + s) • o) x.2) (Frame.window w x) (slim x.1) am
    (conv (F.convex_deg o x.2) (by simp [step]))
    ⟨conv (Divisors.add_mem (F.convex_deg (v + Lat.reciprocalStep x.1) x.2) (cv (t := 1 + s) (by positivity) o)) (by rw [step, F.deg_smul]; ext; simp [Frame.step]; ring),
      conv (Divisors.add_mem (F.convex_deg (v + Lat.reciprocalStep x.1) x.2) (cv (t := 1 - s) (sub_nonneg.2 (mod_cast l)) o)) (by rw [step, F.deg_smul]; ext; simp [Frame.step]; ring)⟩ t
    (add_zero (F.centre w • F.step w x) ▸ near (F.slight_zero x) le_rfl)
  have twist := hilbert_twist (c := F.centre v • F.step v x) ((Frame.window v x).am _) (W.sheaf x.2) ((Frame.window (F := F) v x).one
    (move_lt_half (d := d)).pos) (F.convex_deg g x.2) (F.convex_deg ((F.centre w + s) • o) x.2) (V x.2)
  rw [← F.deg_add] at twist
  have back (a e : Deg H) p : Rough.shift (-a) (Rough.shift (a + e) p) = Rough.shift e p := by ext; simp [add_assoc]
  rw [LinearMap.comp_apply, back, map_sub, map_sub] at key
  simp only [poly, map_smul, smul_eq_mul, ← mul_sub]
  erw [twist, centre]
  exact Frame.abs_le_of_unit (key.trans_eq (by rw [abs_of_nonneg (by positivity), ← eq]; ring))

end

variable (F) in
def order : ℕ := F.r₁ + 1 + (d + 1)

structure IsEven (q Q : ℕ) (g : Point) (V : W.Sub) (δ : ℝ) : Prop where
  pos : g.Pos
  tame (o : Point) : V.IsTame (g + o)
  wide : quotientIrregularity (grid q 1 1 1) g V ≤ δ
  narrow : ∀ j ≤ Q, quotientIrregularity (grid q 0 1 1) (g + grid Q j 0 0) V ≤ δ
  fault (j : ℕ) : j + (F.r₁ + 1) ≤ Q → ∑ o ∈ F.wideBox (grid q 0 1 1), fault (W.vertex F.first (1 / Q)) (g + grid Q j 0 0 + o) V ⊤ ≤ δ

theorem grid_nsmul (Q j : ℕ) : grid Q j 0 0 = j • Dir.one.by (1 / Q) := by ext i; cases i <;> simp [grid, div_eq_mul_inv]

theorem span_narrow (q) : F.span (grid q 0 1 1) = F.span (grid q 1 1 1) := by simp [Frame.span, Frame.others, grid]

theorem centre_narrow (q) : F.centre (grid q 0 1 1) = F.centre (grid q 1 1 1) := by simp only [Frame.centre, Frame.margin, span_narrow]

variable (F) in
theorem exists_even {q : ℕ} (wide : F.centre (grid q 1 1 1) < q) : ∃ C : ℝ, ∀ {W : Stage F} {g} {V : W.Sub} {δ τ A j}, letI Q := order F * q
    letI t n := τ n ∘ₗ Rough.shift (F.deg (grid Q j 0 0) n)
    IsEven q Q g V δ → j ≤ Q → F.Bounds (grid q 0 1 1) τ A → F.Bounds (grid q 1 1 1) t A → |test τ (grid q 0 1 1) (g + grid Q j 0 0) V - test t (grid q 1 1 1) g V| ≤ C * (A * δ) := by
  have qp := wide.pos
  have np : 0 < order F := by simp [order]
  obtain ⟨C₁, recur⟩ := exists_recurrence F.first (1 / (order F * q : ℕ)) (grid q 0 1 1)
  obtain ⟨C₂, centre⟩ := exists_middle (F := F) (o := grid q 1 0 0) (by simp [grid]) (centre_narrow q) (by ext i; cases i <;> simp [grid])
  set Q := order F * q with hQ
  let R : ℝ := (4 * Q + 1) ^ order F
  refine ⟨R * (2 ^ (d + 1) * C₁ + |C₂| * F.nearCostConst₂ (grid q 1 1 1)), fun {W g V δ τ A j} h l b b' => ?_⟩
  refine Frame.le_of_mul_eta (R * (2 ^ (d + 1) + |C₂| * (A * F.nearCostConst₂ (grid q 1 1 1) + 1))) fun η p => le_of_tendsto ((b.tendsto ..).sub (b'.tendsto ..)).abs ?_
  have small i (_ : i ∈ range Q) : ∀ᶠ x : ℕ × ι in F.𝒱, i + (F.r₁ + 1) ≤ Q →
      |(fwdDiff 1)^[F.r₁ + 1] (fun j => τ x.2 (poly (grid q 0 1 1) (g + grid Q j 0 0) V x.1 x.2)) i| ≤ C₁ * (A * δ) + η := eventually_imp_distrib_left.2 fun l => by
    have := recur (g := g) (j := i) (V := V) ⟨h.pos.add _, fun o => add_assoc g .. ▸ h.tame _,
      fun k (m : k ≤ F.r₁ + 1) => by simpa only [grid_nsmul, add_smul, add_assoc] using h.narrow (i + k) (by omega), grid_nsmul Q i ▸ h.fault i l⟩ b
    refine (Tendsto.abs ?_).eventually_le_const (lt_add_of_le_of_pos this p)
    simp only [fwdDiff_iter_eq_sum_shift, grid_nsmul]
    exact tendsto_finsetSum _ fun _ _ => (b.tendsto ..).const_smul _
  filter_upwards [(range Q).eventually_all.2 small, (range (order F)).eventually_all.2 fun i m => centre V g b (Steps.tick_le (mem_range.1 m).le) p] with x small near
  have z : 0 ≤ |C₂| * (A * F.nearCostConst₂ (grid q 1 1 1) * (δ + η) + η) := by have := b.nonneg; have := quotientIrregularity_nonneg.trans h.wide; positivity
  have room : order F * F.centre (grid q 1 1 1) + order F ≤ Q := Nat.mul_le_mul_left _ wide
  have eq := order.eq_1 F
  have z' : 0 ≤ 2 ^ (d + 1) * (C₁ * (A * δ) + η) := mul_nonneg (by positivity) ((abs_nonneg _).trans (small 0 (mem_range.2 (by omega)) (by omega)))
  let u j := τ x.2 (poly (grid q 0 1 1) (g + grid Q j 0 0) V x.1 x.2)
  let v j := τ x.2 (Rough.shift (F.deg (grid Q j 0 0) x.2) (poly (grid q 1 1 1) g V x.1 x.2))
  refine (abs_le_of_diff (u := u - v) (L := Q) le_rfl (room.trans Q.le_succ) (fun i l => le_add_of_le_of_nonneg ?_ z) (fun i l => le_add_of_nonneg_of_le z' ?_) j (by omega)).trans_eq (by ring)
  · have : (fwdDiff 1)^[order F] v = 0 := by
      simp only [v, grid_nsmul, F.deg_nsmul]
      rw [order, Function.iterate_add_apply, diff_poly _ (F.convex_deg ..)]
      exact Function.iterate_fixed (fwdDiff_const ..) _
    rw [← add_zero ((fwdDiff 1)^[_] _), ← this, ← fwdDiff_iter_add, sub_add_cancel]
    exact abs_diff_le (L := Q) (fun i l => small i (mem_range.2 (by omega)) l) (d + 1) i (by omega)
  · have e : grid Q (order F * F.centre (grid q 1 1 1) + i) 0 0 = (F.centre (grid q 1 1 1) + i / order F : ℚ≥0) • grid q 1 0 0 := by
      generalize F.centre _ = c
      funext k; cases k <;> simp [grid, hQ]; field_simp
    have := b.nonneg
    simp only [Pi.sub_apply, u, v, e]; grw [near i (mem_range.2 l), h.wide]

end FormsAsCovers.Summit.Products.Narrow
