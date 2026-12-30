import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.ValueTransfer

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Prime
open CategoryTheory Filter Finset
open Transport.Frame (rowModuleFunctor)
open Generic (Casts Shadow error window reach koszul)
open Grand.Limit (Divisors)
open GaussianFoundations.Laurent (Op)
local notation "Cvx" => Grand.Limit.IsConvex
namespace Lift
open RamanujanBound RamanujanBound.Axes Transport Robustness.Ranks
open FormsAsCovers.Summit.Diagonal.PartialClassEmbedding (groundMap)
variable {B : Ground} {P : Type} [Divisors P] {d K : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {R : Inner Y H A} {split : B.SplitsAt tripleUltrafilter}
  {z W Φ a b h : Deg H} (c : B.Cell tripleUltrafilter) [Algebra ℚ (Op A.L)] [∀ m, Algebra ℚ (Op (c.Λ m).L)] {δ η : ℝ}

theorem eventually_castsUp {p : R.Poles split} {y} (pole : p.Mem Φ y) {e : Deg H} (sum : a + b = e) (ch : Cvx h.1)
    (ca : Cvx a.1) (cb : Cvx (a + b).1) (pos : 0 ≤ b.1) (lt : δ < η)
    (k : ∀ n ∈ Icc 1 K, Loses R (n • h + a) (n • h + a + b) δ) : ∀ᶠ m in hyperfilter ℕ, ∀ {j : ℕ} {z W : Deg H}, Cvx z.1 → Cvx (h + j • Φ - z).1 →
      letI V := R.module split c m; Casts (V.twist a) (V.twist e) (Generic.kind Y z W) (h + j • Φ) K η := by
  have lo (n : ℕ) : Cvx (n • h + a).1 := (Products.Rough.convex_nsmul ch n).add ca
  have hi (n : ℕ) : Cvx (n • h + a + b).1 := add_assoc _ a b ▸ (Products.Rough.convex_nsmul ch n).add cb
  filter_upwards [(Finset.eventually_all _).2 fun n i => (k n i).eventually split c (lo n) (hi n) pos lt] with m k j z W cz room
  have row (g : Deg H) : g + a + b = g + e := by simp only [add_assoc, sum]
  let V := R.module split c m; let x := (Y.all.cox H).form b
  have comm {g g' s t t'} (mem : s ∈ Y.all.deg H (g' - g)) (e : g + b = t) (f : g' + b = t') : V.act g g' s ≫ V.act g' t' x.x = V.act g t x.x ≫ V.act t t' s := by
    subst e f; exact ((toTwistF _ _ x.cen x.g).app V).comm ..
  refine ⟨fun i => (length_cone_module (R.cone split c m) (Grand.Limit.IsConvex.add (window_nef (A := Y.all.rich H) (h := h + j • Φ) (ch.add (p.isConvex (pole_nsmul pole j)))
    (fun _ e => by rw [Set.mem_singleton_iff.1 e]; exact ⟨cz, room⟩) i).1 ca)).trans_ne ENNReal.ofReal_ne_top, ⟨fun g => V.act (g + a) (g + e) x.x, fun g g' s mem => ?_⟩,
    fun n i => .trans (le_of_eq ?_) (k n i)⟩
  · have up (a) : s ∈ Y.all.deg H (g' + a - (g + a)) := by simpa using mem
    exact comm (up a) (row _) (row _)
  have late := pole_nsmul pole (n * j)
  have iso {g t} (e : g + (n * j) • Φ = t) : IsIso (V.act g t (Y.all.of ((n * j) • Φ) (y ^ (n * j) :))) := by
    subst e
    have eq : V.act g _ (Y.all.of (g + (n * j) • Φ - g) _) = _ := (R.cone split c m).mul_eq (Model.Over.mem_step (p.sec late) g)
    conv_lhs at eq => rw [add_sub_cancel_left]
    rw [eq]; exact (ConcreteCategory.isIso_iff_bijective _).2 (Inner.Poles.bijective c m late g)
  have one := @iso (n • h + a) (n • (h + j • Φ) + a) (by module); have two := @iso (n • h + a + b) (n • (h + j • Φ) + e) (by rw [← row]; module)
  exact congr($(objectLength_congr (@asIso _ _ _ _ _ one).symm).toReal + $(objectLength_congr (@asIso _ _ _ _ _ two).symm).toReal - 2 * $((imageLength_epi_comp (V.act (n • h + a) _ _) _).symm.trans
    ((congrArg erank (comm (g := n • h + a) (g' := n • (h + j • Φ) + a) (s := Y.all.of ((n * j) • Φ) (y ^ (n * j) :))
      (by convert Tests.Filtration.of_mem (F := Y.all) ((n * j) • Φ) _ using 2; module) rfl (row _))).trans (imageLength_comp_mono ..))).toReal)

set_option maxHeartbeats 800000 in
theorem eventually_moved {p : R.Poles split} {y} (pole : p.Mem Φ y) (unit : p.Mem z 1) (z0 : 0 ≤ z.1) (ch : Cvx h.1) (ca : Cvx a.1) (cb : Cvx b.1) {x : Deg H} (cx : Cvx x.1)
    (le : a ≤ b ∧ a ≤ x) (pos : 0 < η) (lt : δ < η) (loses : ∀ n ∈ Icc 1 (Generic.reach d), Loses R (n • h + a) (n • h + b) δ ∧ Loses R (n • h + a) (n • h + x) δ) :
    ∀ᶠ m in hyperfilter ℕ, ∀ {j : ℕ} {W : Deg H} {t : Generic.Test (Y.all.axes H)} {l v ε : ℝ}, letI κ := Generic.kind Y z W; letI g := h + j • Φ
      Transport.IsAmple (Y.all.rich H) g → κ.Small (Y.all.rich H) ((Generic.reach d : ℝ)⁻¹ • g) → Cvx (g - z).1 → 0 < l →
      (IsUnitTest (Y.all.rich H) κ g fun _ _ _ _ E => l⁻¹ * t E) → HasRounding κ g ((R.twist cb).cone split c m) t η v ε →
      RoundingTestNear κ g ((R.module split c m).twist x) (t ·) η v (l * ((Generic.Scale.slack d + 1) * (η + η)) + ε) := by
  filter_upwards [eventually_castsUp (K := Generic.reach d) c pole (add_sub_cancel a b) ch ca (by rwa [add_sub_cancel]) (sub_nonneg.2 le.1) lt fun n i => by
      rw [add_add_sub_cancel]; exact (loses n i).1,
    eventually_castsUp (K := Generic.reach d) c pole (add_sub_cancel a x) ch ca (by rwa [add_sub_cancel]) (sub_nonneg.2 le.2) lt fun n i => by
      rw [add_add_sub_cancel]; exact (loses n i).2]
  rintro m up twice j W t l v ε am small room l0 test ⟨L, _, _, ψ, M, E, cast, near, close⟩ M' E' one two
  have cv (w : Generic.window (Generic.kind Y z W) (h + j • Φ) (Generic.reach d)) : Cvx w.1.1 :=
    (window_nef (A := Y.all.rich H) am.nef (fun _ e => by rw [Set.mem_singleton_iff.1 e]; exact ⟨p.isConvex unit, room⟩) w.2).1
  have onto : Generic.IsOnto ((R.module split c m).twist a) (Generic.kind Y z W) (h + j • Φ) (Generic.reach d) := by
    rintro n - _ rfl
    suffices ∀ a b, a + z = b → Epi ((R.module split c m).act a b ((Y.all.cox H).form z).x) from this (n • (h + j • Φ) - z + a) _ (by abel)
    rintro a _ rfl
    rw [show ((Y.all.cox H).form z).x = Y.all.of (a + z - a) 1 from (ite_eq_left z0).trans (by rw [add_sub_cancel_left]; rfl),
      show (R.module split c m).act a _ (Y.all.of (a + z - a) 1) = _ from (R.cone split c m).mul_eq (Model.Over.mem_step (p.sec unit) a), ModuleCat.epi_iff_surjective]
    exact (Inner.Poles.bijective c m unit a).2
  obtain ⟨cast, near⟩ := rounds_back (.self cast.finite pos.le) pos.le cast near
  have first := test.agree (n := 1) (Transport.Frame.moves Y H) am small le_rfl (add_pos pos pos) onto
    (have k := up (j := j) (W := W) (p.isConvex unit) room; ⟨k.1, k.2.imp fun _ k n i => (k n i).trans (le_add_of_nonneg_left pos.le)⟩)
    (fun w i => (length_cone_module (R.cone split c m) (a := w + b) ((cv ⟨w, i⟩).add cb)).trans_ne ENNReal.ofReal_ne_top) (fun f g s mem => (one_mul _).trans <| .trans (by
      classical
      have val (i j) := Tests.Filtration.value_mem (mem i j)
      have one := rank_cone (R.cone split c m) (a := (f · + b)) (b := (g · + b)) (fun i => (cv (f i)).add cb) (fun i => (cv (g i)).add cb) fun i j => Model.Over.mem_shift (val i j) b
      have two := rank_cone ((R.twist cb).cone split c m) (cv <| f ·) (cv <| g ·) val
      simp only [add_sub_add_right_eq_sub, fun i j => Tests.Filtration.of_value (mem i j)] at one two
      exact (Prime.gauge_eq ..).trans ((one.trans two.symm).trans (Prime.gauge_eq ..).symm))
      (Inner.Folding.AdaptedToRay.gauge_coneMap ((R.twist cb).cone split c m) ψ (cv <| f ·) (cv <| g ·) mem).symm) cast near
  have second := first.forth (twice (j := j) (W := W) (p.isConvex unit) room) pos.le
  have last := second one two
  simp only [NNReal.coe_one, one_mul, mul_one, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 l0), inv_mul_le_iff₀ l0, zero_add] at last
  exact (abs_sub_le ..).trans (add_le_add last close)

end Lift
end FormsAsCovers.Summit.Prime
