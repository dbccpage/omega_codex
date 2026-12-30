import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Tests.ValueFromBracket
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Conclusion.GenericHypotheses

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

section

variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r K : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r}
  [Ring R] [Algebra ℚ R] [BigLength R] {κ : Kind 𝒜} {h : G} {U V : GrMod 𝒜 (ModuleCat.{0} R)} {η δ v e : ℝ} {t : 𝔸.Mod R → ℝ}

theorem rounds_back {M} {E : 𝔸.Mod R} (k : Casts U V κ h K δ) (pos : 0 ≤ δ) (x : Casts V ((rowModuleFunctor _ _).obj M) κ h K η) (y : Generic.IsNear κ h K M E η) :
    Casts U ((rowModuleFunctor _ _).obj M) κ h K (δ + η) ∧ Generic.IsNear κ h K M E (δ + η) :=
  let ⟨a, f, p⟩ := k; let ⟨b, g, q⟩ := x
  ⟨⟨a, f.comp g, fun n m => (error_then (f.app _) (g.app _) (a (Generic.rung m).2) (b (Generic.rung m).2) (Generic.hasRows_rowModule _ _)).trans (add_le_add (p n m) (q n m))⟩,
    near_iso y (.refl _) (le_add_of_nonneg_left pos)⟩

theorem RoundingTestNear.forth (w : RoundingTestNear κ h U t (δ + η) v e) (k : Casts U V κ h (reach r) δ) (pos : 0 ≤ δ) : RoundingTestNear κ h V t η v e := fun _ _ x y => (rounds_back k pos x y).elim (w ·)

end

variable {B : Ground} {P : Type} [Divisors P] {d K : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {R : Inner Y H A} {split : B.SplitsAt tripleUltrafilter}
  {z W Φ a b h : Deg H} (c : B.Cell tripleUltrafilter) [Algebra ℚ (Op A.L)] [∀ m, Algebra ℚ (Op (c.Λ m).L)] {δ η : ℝ}

set_option maxHeartbeats 1600000 in
theorem eventually_casts {p : R.Poles split} {y} (pole : p.Mem Φ y) (ch : Cvx h.1) (ca : Cvx a.1) (cb : Cvx (a + b).1) (pos : 0 ≤ b.1) (lt : δ < η)
    (k : ∀ n ∈ Icc 1 K, Loses R (n • h + a) (n • h + a + b) δ) : ∀ᶠ m in hyperfilter ℕ, ∀ {j : ℕ} {z W : Deg H}, Cvx z.1 → Cvx (h + j • Φ - z).1 →
      letI V := (groundMap Y H).res (R.module split c m); Casts (V.twist a) (V.twist (a + b)) (Generic.kind X.self z W) (h + j • Φ) K η := by
  have lo (n : ℕ) : Cvx (n • h + a).1 := (Products.Rough.convex_nsmul ch n).add ca
  have hi (n : ℕ) : Cvx (n • h + a + b).1 := add_assoc _ a b ▸ (Products.Rough.convex_nsmul ch n).add cb
  filter_upwards [(Finset.eventually_all _).2 fun n i => (k n i).eventually split c (lo n) (hi n) pos lt] with m k j z W cz room
  let V := R.module split c m; let x := (Y.all.cox H).form b
  have comm {g g' s t t'} (mem : s ∈ Y.all.deg H (g' - g)) (e : g + b = t) (f : g' + b = t') : V.act g g' s ≫ V.act g' t' x.x = V.act g t x.x ≫ V.act t t' s := by
    subst e f; exact ((toTwistF _ _ x.cen x.g).app V).comm ..
  refine ⟨fun i => (length_cone_module (R.cone split c m) (Grand.Limit.IsConvex.add (window_nef (A := X.self.all.rich H) (h := h + j • Φ) (ch.add (p.isConvex (pole_nsmul pole j)))
    (fun _ e => by rw [Set.mem_singleton_iff.1 e]; exact ⟨cz, room⟩) i).1 ca)).trans_ne ENNReal.ofReal_ne_top, ⟨fun g => V.act (g + a) (g + (a + b)) x.x, fun g g' s mem => ?_⟩,
    fun n i => .trans (le_of_eq ?_) (k n i)⟩
  · have up (a) : s ∈ X.self.all.deg H (g' + a - (g + a)) := by simpa using mem
    exact (GrMod.restrict_act _ _ (groundMap Y H).alg_mem V (up a) =≫ _).trans ((comm ((groundMap Y H).alg_mem _ _ (up a)) (add_assoc ..) (add_assoc ..)).trans
      (_ ≫= (GrMod.restrict_act _ _ (groundMap Y H).alg_mem V (up _)).symm))
  have late := pole_nsmul pole (n * j)
  have iso {g t} (e : g + (n * j) • Φ = t) : IsIso (V.act g t (Y.all.of ((n * j) • Φ) (y ^ (n * j) :))) := by
    subst e
    have eq : V.act g _ (Y.all.of (g + (n * j) • Φ - g) _) = _ := (R.cone split c m).mul_eq (Model.Over.mem_step (p.sec late) g)
    conv_lhs at eq => rw [add_sub_cancel_left]
    rw [eq]; exact (ConcreteCategory.isIso_iff_bijective _).2 (Inner.Poles.bijective c m late g)
  have one := @iso (n • h + a) (n • (h + j • Φ) + a) (by module); have two := @iso (n • h + a + b) (n • (h + j • Φ) + (a + b)) (by module)
  exact congr($(objectLength_congr (@asIso _ _ _ _ _ one).symm).toReal + $(objectLength_congr (@asIso _ _ _ _ _ two).symm).toReal - 2 * $((imageLength_epi_comp (V.act (n • h + a) _ _) _).symm.trans
    ((congrArg erank (comm (g := n • h + a) (g' := n • (h + j • Φ) + a) (s := Y.all.of ((n * j) • Φ) (y ^ (n * j) :))
      (by convert Tests.Filtration.of_mem (F := Y.all) ((n * j) • Φ) _ using 2; module) rfl (add_assoc ..))).trans (imageLength_comp_mono ..))).toReal)

end Lift

end FormsAsCovers.Summit.Prime
