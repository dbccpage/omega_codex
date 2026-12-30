import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.PreimageInSum
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Tests.StrongBrackets

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Inner.Folding
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone
open FormsAsCovers.Summit.Strong.Defect (twists slots home)
local notation "Cvx" => Grand.Limit.IsConvex
section
variable {P K₁ ι : Type} [OpField K₁] [Limit.Divisors P] {d N W : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {B : Ground} {A : B.Tame tripleUltrafilter}
  [Fintype ι] [DecidableEq ι] {𝔸 : ι → Window 𝕏.self H d} {R Q : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {g : ι → Deg H}
  {F : Q.Folding fun l : Finset (Fin (d + 1)) × ι => g l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h} {f₀ : 𝕏.self.C →ₒ B.E} {Θ : Ray 𝕏.self H N} [Algebra ℚ (Op A.L)]
  [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {T U : Set Site} {o : Deg H}
variable (S : (F.under (.root 𝕐)).Term (p.under (.root 𝕐)) (R.under (.root 𝕐)) f₀ Θ W) (π : R.Map Q) {Λ : SheafLayout (B.rows ∪ T) ∅ (R.twist S.cv)} {φ : K₁ →ₒ Op A.L}
  (δ : Descent (R.twist S.cv) Λ.J φ.toRingHom) {z : Op A.L}
variable {f : 𝕐.C →ₒ B.E} {c : Bool → B.Cell tripleUltrafilter} (Ξ : Θ.Above 𝕐) (ready : R.IsReady h f Ξ.ray) (O : ∀ b, CellChoice f (c b))

theorem koszul_extend {K : Type} [OpField K] {V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [Summit.Products.Rough.HasLengths V] (𝔹 : RamanujanBound.Axes (𝕐.all.deg H) d) (a)
    {X Y : Generic.Part V} (le : X ≤ Y) : Generic.koszul 𝔹 (Y.mod ⊥) a ≤ Generic.koszul 𝔹 (Y.mod X) a + Generic.koszul 𝔹 (X.mod ⊥) a := by
  obtain ⟨D, -, sum⟩ := Rays.exists_diff V 𝔹 a
  replace le : Rays.chainsOf 𝔹 a X ≤ Rays.chainsOf 𝔹 a Y := Submodule.pi_mono fun _ _ => le _
  have x := sum ⊥ X; have y := sum ⊥ Y; have both := sum X Y; have null := sum X X
  rw [show Rays.chainsOf 𝔹 a (⊥ : Generic.Part V) = ⊥ from Submodule.pi_univ_bot] at x y
  generalize Rays.chainsOf 𝔹 a X = U at le x both null; generalize Rays.chainsOf 𝔹 a Y = Z at le y both
  replace null : Rk (U.map D) U = 0 := (mul_eq_zero.1 (add_eq_zero.1 (null.trans (Rk.eq_zero le_rfl))).2).resolve_left two_ne_zero
  have more : Rk (Z.map D) U ≤ Rk (Z.map D) (U.map D) := (Rk.triangle _ (U.map D) _).trans_eq (by rw [null, add_zero])
  refine ENNReal.le_of_add_le_add_right (a := 2 * Rk (Z.map D) ⊥) (ENNReal.mul_ne_top (by simp) (Rk.ne_top _ _)) ?_
  rw [y, ← QuaternionForms.Gauge.add_of_le Rk le bot_le, ← both, ← x, ← QuaternionForms.Gauge.add_of_le Rk (Submodule.map_mono (f := D) le) bot_le]
  grw [more]; exact le_of_eq (by ring)

open _root_.FormsAsCovers.Summit.Prime.Inner.Folding.Term in
set_option maxHeartbeats 1200000 in
theorem Term.koszul_low {c : B.Cell tripleUltrafilter} (O : CellChoice f₀ c) (same : S.π.app = π.app) (good : (δ.base h).IsGood Ξ.ray) (k : S.tuple.IsKernel T z) (cut : F.Cuts p T z)
    (one : F.IsOver π φ 1) (entries : F.IsOver π φ z) {η} (lt : S.tuple.irr z.ker + S.tuple.irr ⊤ < η) {t} (pos : 1 ≤ t) (le : t + (d + 1) ≤ W) (e) :
    Generic.koszul Ξ.ray.𝔹 ((F.low p π δ (cond e z 1)).mod ⊥) (t • Θ.𝔹.h) ≤ .ofReal ((d + 2) * η) := by
  obtain ⟨⟨k₀, k₁⟩, γ, a, b⟩ := And.intro (kernel_const _ k) (exists_between (lt_sub_iff_add_lt.2 lt))
  have i₁ := k.irr_nonneg' h c; have i₀ := k₀.irr_nonneg' h c
  rw [Tuple.ker_zero'] at i₀
  have γ0 := i₁.trans a.le; have rest : 0 ≤ η - γ := by linarith only [b, i₀]
  have cut₁ : F.Cuts p T 1 := ⟨cut.out, .of_fixed smul_one, fun x _ _ => ⟨x, by simp⟩⟩
  have y := S.shows_low π δ same k cut entries; have x := S.shows_low π δ same k₁ cut₁ one
  have all := shows_top (Λ := layoutUnder Λ) (base := S.lowBase δ) k₀ fun n v => (S.mem_lowBase (Z := ⊤) δ (nef Θ n)
    (mem_coneBase (C := δ.C) (e := A.ι.toRingHom.comp φ.toRingHom) (X := ⊤) (T := 0) ((R.twist S.cv).farChart h Λ.J) _ (nef Θ n) fun _ => iff_of_true trivial (by simp)) v).2 (by simp)
  have first := (koszul_lowPart (Θ.exists_axes_baseChange 𝕐) _ _).ge.trans (y.koszul_le_of_irr_ker_lt O x (η := γ) (t := t) a pos le)
  have second := (koszul_lowPart (Θ.exists_axes_baseChange 𝕐) ⊤ _).ge.trans (all.koszul_le_of_irr_ker_lt O x (η := η - γ) (t := t) (by rw [Tuple.ker_zero']; linarith only [b]) pos le)
  have finite : Summit.Products.Rough.HasLengths δ.C.module := fun a => ⟨by have := good.finite a; rwa [Summit.Generic.elen_eq_top_bot, Prime.gauge_eq] at this⟩
  have low : Generic.koszul Ξ.ray.𝔹 ((F.low p π δ 1).mod ⊥) (t • Θ.𝔹.h) ≤ .ofReal ((d + 2) * (η - γ)) :=
    (Rays.koszul_between (𝔸 := Ξ.ray.𝔹) (X := ⊥) (Y := F.low p π δ 1) (fun _ _ _ => Rk.ne_top _ _) fun _ => bot_le).trans ((add_le_add (Fibres.Finer.FibreRefinement.koszul_whole (𝔹 := Ξ.ray.𝔹)
      (by simpa only [pow_one] using Ξ.ray.zero 1) (Weak.isConvex_of_ample Θ.ample.1) (nef Θ t) good.good).le second).trans_eq (zero_add _))
  cases e
  · exact low.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sub_le_self _ γ0) (by positivity)))
  exact (koszul_extend Ξ.ray.𝔹 _ (X := F.low p π δ 1) (Y := F.low p π δ z) (low_mono δ)).trans ((add_le_add first low).trans_eq
    (by rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add, add_sub_cancel]))

end
end FormsAsCovers.Summit.Prime.Inner.Folding
