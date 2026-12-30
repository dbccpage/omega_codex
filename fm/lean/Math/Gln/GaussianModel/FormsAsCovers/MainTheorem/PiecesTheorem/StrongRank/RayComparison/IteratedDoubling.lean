import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RayComparison.RayChanges

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open CategoryTheory Filter Topology Transport RamanujanBound Robustness.Link
open Grand.Limit (Divisors IsConvex majorant)
open Fibres (polars sharp)
open Products.Rough (shift)
open Robustness.Covers (Cvx)
open Robustness.Degrees (IsLean)
open FormsAsCovers.Shear (tw)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex}
variable {N S E E' i j J : ℕ} {z W U : Deg H} {t : Generic.Test (X.self.all.axes H)} {Θ : Set P} {𝓦 : Set (P → ℝ)} {K a σ κ δ ε l Δ x : ℝ} {Λ : SlopedWallSystem N z W t Θ U 𝓦 K a σ S} {n : ℕ → ℕ}
  {h : ℕ → Deg H} {s g : ℕ → Deg Λ.H'} {Y : X.Over} {𝕋 : ℕ → Summit.Near.EvenSiteBaseChange Y} {𝒰 : Ultrafilter ℕ}

open Rays (lag)

variable (Λ κ δ E i j n h s) in
structure SlopedWallSystem.Holds : Prop extends SlopedWallSystem.Bears E i j κ δ Λ n h s where
  upper (m : ℕ) : Cvx (s m - (2 : ℝ)⁻¹ • Λ.k.up (h m) - Λ.least U κ E i j (n m))
  lower (m : ℕ) : Cvx (h m - (2 : ℝ) • (κ • Tests.Space.polar H + z + (N * n m : ℝ) • Λ.D i))

theorem SlopedWallSystem.test_twist (g u : ℕ → Deg Λ.H') (m) : Λ.test E n g m ∘ₗ shift (u m) = Λ.test E n (fun m => g m + u m) m :=
  LinearMap.ext fun F => congrArg (fun F => E * n m * Λ.τ F) (shift_shift (g m) (u m) F)

namespace SlopedWallSystem.Holds
variable (b : Holds E i j κ δ Λ n h s)
include b

theorem spare (m) : Cvx (s m - (2 : ℝ)⁻¹ • Λ.k.up (h m) - κ • Tests.Space.polar Λ.H' - (n m : ℝ) • Λ.Ω i) :=
  (((b.upper m).add (Λ.k.convex_up₂ Λ.nef.1)).add ((Λ.k.convex_up₂ (Λ.nef.2.1 j)).smul (x := n m * (2 * E)) (by positivity))).congr

theorem half (m) : Cvx ((2 : ℝ) • s m - Λ.k.up (h m)) :=
  ((((b.spare m).add ((Cvx.of (a := Tests.Space.polar Λ.H') Λ.H'.2).smul b.pos.1.le)).add ((Λ.nef.2.2.1 i).smul (n m).cast_nonneg)).smul zero_le_two).congr

theorem more {e : ℕ → Deg H} (cv : ∀ m, Cvx (e m) ∧ 0 ≤ (e m).1) : Holds E i j κ δ Λ n (h + e) (s + fun m => Λ.k.up (e m)) :=
  ⟨b.flat cv, fun m => ((b.upper m).add ((Λ.k.convex_up₂ (cv m).1).smul (x := 2⁻¹) (by simp))).congr (by simp only [Pi.add_apply, map_add]; module),
    fun m => ((b.lower m).add (cv m).1).congr (sub_add_eq_add_sub ..)⟩

variable {o k E₀ : ℕ} {y L : ℝ} (wide : Generic.reach d ≤ N ∧ Generic.reach (d + 1) ≤ N) (work : Λ.Work U 𝓦 K a κ l ε E i) (round : ∀ m, IsRound X.self z W t (h m) L)
  (few : E₀ ≤ E ∧ 0 ≤ y ∧ 2 * y + o + (2 * (d + 1) + 3 + k : ℕ) ≤ K) (norms : 0 < L ∧ 0 < l)
include wide work round few norms

set_option maxHeartbeats 1000000 in
theorem rig {e g : ℕ → Deg H} (hyp : ∀ m, (IsConvex (e m).1 ∧ 0 ≤ (e m).1) ∧ Dom (X.self.all.rich H) (y • (h m + e m)) (g m)) :
    letI q := Λ.ray E n (s + fun m => Λ.k.up (e m)); letI τ := Λ.test E n fun m => (o * (E₀ * n m) : ℝ) • Λ.k.tips + Λ.k.up (g m)
    Rig N k z t (Λ.w i) n (fun m => (E * n m : ℝ) • ⟨_, Λ.k.point⟩) (h + e) g q τ (L * cost d y) l ∧ Deep X.line atTop (H := fun _ => Λ.H') τ (Λ.eqs i n) q (2 * (a + N)) ∧
      ∀ ⦃u : Deg H⦄, u.1 ∈ 𝓦 → (∀ᶠ m in atTop, Cvx (h m + e m - (2 * (a + N)) • u)) → (∀ᶠ m in atTop, AreSmall X.line.self {(Λ.k.up u).1} ((N : ℝ)⁻¹ • q m)) ∧
        Deep X.line atTop (H := fun _ => Λ.H') τ (insert (Λ.k.up u).1 <| Λ.eqs i n ·) q ε := by
  have c := b.more (hyp · |>.1)
  generalize (s + fun m => Λ.k.up (e m)) = r at c ⊢
  obtain ⟨less, y0, few⟩ := few
  have N0 := (Generic.reach_pos d).trans_le wide.1; have gap : (0 : ℝ) ≤ E - E₀ := sub_nonneg.2 (mod_cast less); have a0 := Λ.pos.1; have := cost_twist_constant_pos d y
  have dom (m) : Dom (X.line.self.all.rich Λ.H') ((2 * y + o) • Λ.ray E n r m) ((o * (E₀ * n m) : ℝ) • Λ.k.tips + Λ.k.up (g m)) :=
    have most := (((c.half m).smul y0).add ((c.nef m).smul o.cast_nonneg)).add (Λ.k.convex_tips₂.smul (x := (2 * y * E + o * (E - E₀)) * n m) (by positivity))
    ⟨nef_of <| ((most.add (Λ.k.convex_up₂ (of_nef (hyp m).2.1))).add (Λ.k.convex_tips₂.smul (x := 2 * o * E₀ * n m) (by positivity))).congr (by simp only [Pi.add_apply, map_add, map_smul]; module),
      nef_of <| (most.add (Λ.k.convex_up₂ (of_nef (hyp m).2.2))).congr (by simp only [Pi.add_apply, map_sub, map_smul]; module)⟩
  have fits (m) : (Λ.w i).Fits N z (n m) ((E * n m : ℝ) • ⟨_, Λ.k.point⟩) (h m + e m) (Λ.ray E n r m) :=
    (Λ.w i).fits (Λ := E * n m) N0 c.pos.1 (by positivity) (Λ.nonneg i) (Λ.nef.2.2.2 _ (.inl rfl)) (Λ.low i) (Λ.high i) (fun _ => rfl)
      ⟨(c.pulled m).2, add_nonneg (fun x => ((c.pulled m).2 x.1).trans (c.above m x)) fun x => mul_nonneg (by positivity) (abs_nonneg x.2)⟩ (c.lower m)
      ((isConvex_val (c.spare m)).congr fun x => by change (r m).1 x - 2⁻¹ * (h m + e m).1 x.1 - κ * Λ.H'.1 x - n m * (Λ.Ω i).1 x = _; dsimp; field_simp; ring)
  obtain ⟨deep, -, edge⟩ := work c.late c.past fun m => (dom m).of_le (c.ample E m).nef (few.trans' (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  refine ⟨⟨wide, ⟨mul_pos norms.1 this, norms.2⟩, fits, fun m => Λ.natural _ (c.low _ m), fun {m _ _ _ _ M} has => ?_, fun {m _ _ _ _ _ _} => Λ.wide _ (c.low _ m) (.inr (.inr rfl)),
    fun m => ?_, ?_, fun {m _ _ _ _ _} => Λ.slope _ _ _ (c.ample E m)⟩, deep_le deep (by linarith only [a0, N.cast_nonneg (α := ℝ)]), fun u mem under => ?_⟩
  · exact (round m _ (c.low _ m) ((hyp m).1.1.congr fun _ => (add_sub_cancel_left ..).symm) _ _ (has_twist (c.low _ m) has _)).trans
      ((mul_le_mul_of_nonneg_left (size_tw (c.low _ m).nef (hyp m).2 M) norms.1.le).trans (mul_assoc ..).ge)
  · rw [SlopedWallSystem.test_twist _ fun m => -((2 * (d + 1) + 3 + k) • Λ.ray E n r m)]; exact Λ.nearly _ _
  · rw [funext (SlopedWallSystem.test_twist _ fun m => -((2 * (d + 1) + 3 + k) • Λ.ray E n r m))]
    exact (work c.late c.past fun m => .of_le (c.ample E m).nef 
      (((dom m).add (Dom.refl (nsmul_mem (nef_of (of_nef (c.ample E m).nef)) (2 * (d + 1) + 3 + k))).neg).congr (by module) rfl) few).2.1
  obtain ⟨cu, u0⟩ := Λ.nef.2.2.2 _ (.inr mem)
  replace under := under.mono fun _ k => (Λ.k.convex_up₂ k).smul (x := 2⁻¹) (by simp)
  refine ⟨under.mono fun m k => forall_eq.2 ⟨fun x => u0 x.1, _, rfl, (Dom.refl (nef_of (Λ.k.convex_up₂ cu))).mono (nef_of <| ((((k.add ((c.half m).smul (x := 2⁻¹) (by simp))).add
    ((Λ.k.convex_up₂ cu).smul a0.le)).add (Λ.k.convex_tips₂.smul (x := E * n m) (by positivity))).smul (inv_nonneg.2 N.cast_nonneg)).congr ?_)⟩,
    edge mem (under.mono fun m k => ((k.add (c.upper m)).add ((Λ.k.convex_up₂ cu).smul N.cast_nonneg)).congr ?_)⟩
  all_goals simp only [Pi.add_apply, map_sub, map_smul]; match_scalars <;> field_simp <;> ring

def line (pos : 0 < N ∧ 0 < E) (le : 2 * δ ≤ ε * E ∧ ε ≤ 1) : Line N k z W t Θ 𝓦 n h y ε (2 * (a + N)) (L * cost d y) l where
  w := Λ.w i
  points m := (E * n m : ℝ) • ⟨_, Λ.k.point⟩
  p := Λ.ray E n s
  τ := Λ.test E n fun m => (o * (E₀ * n m) : ℝ) • Λ.k.tips
  linePolarisation m := b.linePolarisation pos le m rfl
  width m := width_eq (b.circle pos m) fun _ => by rw [Nat.cast_mul]; rfl
  large := b.large pos.2
  covers := Λ.covers i
  rig e g hyp := by
    have := b.rig wide work round few norms hyp
    rw [show Λ.ray E n (s + fun m => Λ.k.up (e m)) = fun m => Λ.ray E n s m + Λ.k.up (e m) from funext fun _ => add_right_comm ..,
      ← funext (SlopedWallSystem.test_twist _ fun m => Λ.k.up (g m))] at this
    exact this

end SlopedWallSystem.Holds

variable (d) in
set_option maxHeartbeats 1000000 in
theorem exists_doublings : ∀ᶠ J : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H} [Fact (X.IsBig H.1)] {z W U : Deg H} {t Θ 𝓦 K a σ S}
    {Λ : SlopedWallSystem (X := X) N z W t Θ U 𝓦 K a σ S} {E₀ F i j κ δ n h s g l Δ} {x k : ℝ} {𝒰 : Ultrafilter ℕ} {Y : X.Over} {𝕋 : ℕ → Summit.Near.EvenSiteBaseChange Y} {T : ∀ m, ShiftRepresentation (𝕋 m).base.flat},
    SlopedWallSystem.Bears F i j κ δ Λ n h s → (∀ E ∈ Finset.Icc E₀ F, Λ.Work U 𝓦 K a κ l Δ E i ∧ ∀ m, Dom (X.line.self.all.rich Λ.H') (k • Λ.ray E n s m) (g m)) →
    0 < E₀ ∧ |2 * x| * a ≤ 1 ∧ (𝒰 : Filter ℕ) ≤ atTop ∧ k + lag d ≤ K → ∀ (r : ℕ) {E ρ τ} {ε : ℝ}, E₀ ≤ E ∧ 2 ^ r * (2 * E) = F → 2 * δ ≤ ε * E ∧ ε ≤ 1 →
    SlopedWallSystem.Reads E i J Λ n h s 𝒰 T (x • Λ.test E n g) ρ → SlopedWallSystem.Reads F i J Λ n h s 𝒰 T (x • Λ.test F n g) τ →
      Rays.RanksNearlyAgree 𝒰 (H := fun _ => H) N h (fun m => Λ.k.mid (n m • (Λ.w i).K)) ((r + 1) * N) (2 * N * ε) ρ τ := by
  filter_upwards [exists_reads d] with J reads
  filter_upwards [reads, Rays.exists_doubled d (Rays.opened d) J, eventually_gt_atTop 0] with N reads main N0
  intro P _ X H _ z W U t Θ 𝓦 K a σ S Λ E₀ F i j κ δ n h s g l Δ x k 𝒰 Y 𝕋 T b work ⟨E0, unit, late, few⟩
  have one : |x| * a ≤ 1 := unit.trans' (mul_le_mul_of_nonneg_right (by clear * -; grind) Λ.pos.1.le)
  have sign {E} {ε : ℝ} (le : E₀ ≤ E) (l : 2 * δ ≤ ε * E) : 0 ≤ ε := nonneg_of_mul_nonneg_left (l.trans' (by have := b.pos.2; positivity)) (mod_cast E0.trans_le le)
  have step {E ρ τ} {ε : ℝ} (le : E₀ ≤ E) (most : 2 * E ≤ F) (slight : 2 * δ ≤ ε * E ∧ ε ≤ 1) (u : SlopedWallSystem.Reads E i J Λ n h s 𝒰 T (x • Λ.test E n g) ρ)
      (v : SlopedWallSystem.Reads (2 * E) i J Λ n h s 𝒰 T (x • Λ.test (2 * E) n g) τ) : Rays.RanksNearlyAgree 𝒰 (H := fun _ => H) N h (fun m => Λ.k.mid (n m • (Λ.w i).K)) N (N * ε) ρ τ := by
    have sum : Λ.ray (2 * E) n s = Λ.ray E n s + fun m => (E * n m : ℝ) • Λ.k.tips := funext fun _ => by simp only [Pi.add_apply, Ribs.ray]; module
    have tips (m) := Λ.k.convex_tips₂.smul (x := E * n m) (by positivity); have pos := E0.trans_le le; have ε0 := sign le slight.1
    have deep {E'} (l : E ≤ E' ∧ E' ≤ F) {x} (one : |x| * a ≤ 1) := have w := work E' (Finset.mem_Icc.2 ⟨le.trans l.1, l.2⟩)
      ((b.less l.2).deep (g := fun m => g m + -(lag d • (E * n m : ℝ) • Λ.k.tips)) w.1 late one few fun m => (add_smul k (lag d) (Λ.ray E' n s m)).symm ▸ (w.2 m).add
        (((Dom.refl (nsmul_mem (nef_of (tips m)) (lag d))).mono (nef_of <| (((b.nef m).add ((Λ.k.convex_tips₂.smul (sub_nonneg.2 (Nat.cast_le.2 l.1))).smul (n m).cast_nonneg)).smul
          (lag d).cast_nonneg).congr)).neg))
    have back (m) := congrArg ((2 : ℝ) • ·) (SlopedWallSystem.test_shift (x := x) (E := E) (n := n) g (fun m => -(lag d • (E * n m : ℝ) • Λ.k.tips)) m)
    have twice (g m) : (2 : ℝ) • (x • Λ.test E n g) m = (x • Λ.test (2 * E) n g) m := LinearMap.ext fun F =>
      show 2 * (x * (E * n m * Λ.τ (shift (g m) F))) = x * ((2 * E : ℕ) * n m * Λ.τ (shift (g m) F)) by push_cast; ring
    have n₁ := b.normed (deep ⟨le_rfl, by omega⟩ unit) (fun m => (back m).trans (smul_smul (2 : ℝ) x (Λ.test E n _ m))) rfl
    have n₂ := b.normed (deep ⟨by omega, most⟩ one) (fun m => (back m).trans (twice _ m)) sum
    replace v := meter_congr (τ' := (2 : ℝ) • x • Λ.test E n g) v.2 (twice g) sum
    exact main (H := fun _ => H) (H' := fun _ => Λ.H') (t := x • Λ.test E n g) (p := Λ.ray E n s) (c := fun m => (E * n m : ℝ) • Λ.k.tips) (b.linePolarisation ⟨N0, pos⟩ slight · rfl)
      (fun m => b.linePolarisation (E' := 2 * E) ⟨N0, by omega⟩ ⟨slight.1.trans (by gcongr; omega), slight.2⟩ m (congrFun sum m).symm) T ε0 (fun m =>
        ⟨(b.circle ⟨N0, by omega⟩ m).trans (.trans (by ring) (congrArg _ (b.circle ⟨N0, pos⟩ m).symm)), ⟨E * n m, by positivity, fun _ => by push_cast; rfl⟩, tips m, isConvex_val <| (b.nef m).congr⟩)
      n₁ n₂ (have w := work E (Finset.mem_Icc.2 (by omega)); (b.less (by omega)).deep w.1 late one (few.trans' (by simp)) w.2) u.2 v fun m => ⟨b.low Y m, (b.large pos).imp fun _ => .imp_right (· m)⟩
  clear main
  intro r
  induction r with
  | zero =>
    intro E ρ τ ε ⟨le, same⟩ slight u v M Γ η m pos uniform cover
    rw [pow_zero, one_mul] at same
    have m0 := (add_nonneg (len_nonneg _) pos.le).trans (cover.exists.choose_spec.2 1 ⟨le_rfl, N0⟩); have := sign le slight.1
    exact (step le same.le slight u (same ▸ v) pos uniform cover).trans (by push_cast; linarith only [show 0 ≤ N * ε * m by positivity])
  | succ r ih =>
    intro E ρ τ ε ⟨le, same⟩ slight u v M Γ η m pos uniform cover
    have most : 2 * E ≤ F := same ▸ Nat.le_mul_of_pos_left _ (by positivity)
    have next : 2 * δ ≤ ε / 2 * (2 * E : ℕ) ∧ ε / 2 ≤ 1 := ⟨by push_cast; linarith only [slight.1], by linarith only [slight.2]⟩
    obtain ⟨⟨μ, mid⟩, w⟩ := And.intro (reads (b.less most) (by omega) next 𝒰 T) (work (2 * E) (Finset.mem_Icc.2 (by omega)))
    replace mid := mid.reads ((b.less most).deep w.1 late one (few.trans' (by simp)) w.2)
    exact (abs_sub_le ..).trans ((add_le_add (step le most slight u mid pos uniform cover) (ih ⟨by omega, .trans (by ring) same⟩ next mid v pos uniform cover)).trans_eq (by push_cast; ring))

end FormsAsCovers.Summit.Prime.Strong
