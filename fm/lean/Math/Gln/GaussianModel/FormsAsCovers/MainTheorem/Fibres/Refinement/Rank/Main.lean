import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Rank.ChartedSubmodule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Rank.DensityMeasure
import Gln.GaussianModel.FormsAsCovers.PresentedModules.Heart.StructureSheaf
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.ComparisonRank

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda
open Grand.Limit (Divisors IsConvex)
open Model.Over (Flat)

variable {P F Ω C ι : Type} [OpField F] [OpField Ω] [OpField C] [Divisors P] {d : ℕ} [NeZero d] {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {J : Site ↪ Site}
  {h o Φ z z' : Deg H} {a e η : ℝ} {q : ℕ} {E : 𝕐.Sheaf H} {L : Flat fun _ => E.M} [Consts 𝕐.C F] [Serves 𝕐.C F] {S : Exchange 𝕐.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω}
  {W : Plane S φ T.reserved} {B : Prime.Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {k : Deg H → ℕ} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)} {j : C →+* Up W.E}
  {𝒰 : Ultrafilter ι} {m p : ι → ℝ} {τ : ι → Transport.Test H} {y : Fin (d + 1) → Subring.center 𝕐.Ring} {M : GrMod (𝕐.all.deg H) (ModuleCat.{0} Cᵐᵒᵖ)} (c : Coords W R j M)
  {X Y : Generic.Part M} {𝔹 : Axes (𝕐.all.deg H) d}

theorem vol_base (big : 2 < d) (ample : T.Ample L (T.deg 1)) (𝒪 : Order 𝕐.C F) (pos : 0 < a) (free : ∀ b : Deg H, IsConvex b.1 → Model.dim E.M b = a * 𝕏.vol b) (v) (v0 : 0 ≤ v) :
    𝕏.vol (T.deg v) = 0 := by
  obtain ⟨_, ⟨A⟩⟩ : ∃ l, Nonempty (T.Sited L 𝒪 (T.deg 1) l) := by simpa using ample.exists_sited 𝒪 le_rfl
  have line {t : ℝ} (p : 0 ≤ t) : 𝕏.vol (T.deg (t, t)) = t ^ d * 𝕏.vol (T.deg 1) := by
    rw [← 𝕏.vol_smul (T.isConvex zero_le_one) p, ← Submodule.coe_smul, ← map_smul]; congr 3; ext <;> simp
  have sign {v} (p : 0 ≤ v) : 0 ≤ 𝕏.vol (T.deg v) := nonneg_of_mul_nonneg_right (free _ (T.isConvex p) ▸ ENNReal.toReal_nonneg) pos
  have low := sign zero_le_one
  have zero : 𝕏.vol (T.deg 1) = 0 := low.eq_or_lt'.resolve_right fun lt => not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono' _ ((eventually_ge_atTop 1).mono fun n l => by
    grw [← map_add, show (1 : ℝ × ℝ) + ((n : ℝ), (n : ℝ)) = (1 + (n : ℝ), 1 + (n : ℝ)) from rfl, free _ (T.isConvex (and_self_iff.2 (by dsimp; positivity))), line (by positivity),
      le_div_iff₀ (by positivity), ← show (n : ℝ) ^ 3 ≤ (1 + n) ^ d from pow_le_pow_left₀ n.cast_nonneg (by simp) 3 |>.trans (pow_le_pow_right₀ (by simp) big)]
    linarith only) (tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos pos lt))) _ (ample.self.tendsto_dim A.1)
  have p : 0 ≤ v.1 ⊔ v.2 := le_sup_of_le_left v0.1
  exact le_antisymm (((Model.Effective.of_nonneg (X := 𝕏) (by simpa using T.nonneg (sub_nonneg.2 (show v ≤ (v.1 ⊔ v.2, v.1 ⊔ v.2) from ⟨le_sup_left, le_sup_right⟩)))).vol_le
    (T.isConvex v0) (T.isConvex (v := (v.1 ⊔ v.2, v.1 ⊔ v.2)) ⟨p, p⟩)).trans (by rw [line p, zero, mul_zero])) (sign v0)

omit [Serves 𝕐.C F] in
theorem sec_eq_bot (flat : ∀ v ≥ 0, 𝕏.vol (T.deg v) = 0) (cv : IsConvex h.1) (big : 0 < 𝕏.vol h) (v) (t : ℕ) (pos : 0 < t) : 𝕐.all.sec ↑(T.deg v - t • h) = ⊥ :=
  le_bot_iff.1 fun _ m => Or.resolve_right m fun ⟨U, _, near, le, _⟩ => by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_one.2 pos
    have u : U + (t • h).1 ∈ 𝕐.tower.space.Convex := add_mem ⟨_, near⟩ (𝕏.exists_near (Prime.many cv t))
    have top : h.1 + (U + (t • h).1) ≤ (T.deg (v ⊔ 0)).1 := fun p => by
      have x := le p; have y := T.nonneg (sub_nonneg.2 (le_sup_left (a := v) (b := 0))) p
      simp at x y ⊢; linarith
    obtain ⟨⟨_, x⟩, _, y⟩ := And.intro (add_mem (show h.1 ∈ 𝕐.tower.space.Convex from 𝕏.exists_near cv) u) (𝕏.exists_near (T.isConvex (le_sup_right (a := v))))
    exact big.not_ge ((Language.vol_le_add (T := 𝕐.tower) (𝕏.exists_near cv) u).trans (((Model.Effective.of_nonneg (X := 𝕏) (sub_nonneg.2 top)).vol_le x.1 y.1).trans_eq (flat _ le_sup_right)))

namespace Coords

variable (J h X) in
structure IsGood : Prop where
  keeps : c.Keeps J X
  onto : ∃ δ > (0 : ℝ), IsConvex (h - T.deg (δ, δ)).1 ∧
    ∀ t : ℕ, IsConvex (t • h - T.deg (δ, δ)).1 → X.row (t • h) ≤ (X.row _).map (M.act (t • h - T.deg (δ, δ)) _ (𝕐.all.of (T.deg (δ, δ)) 1)).hom

variable (bed : IsAdmissibleSetting 𝔹.h Φ z z' e W R j y) (ν : ℤˣ → Sites.Sub W R j → Sites.Sub W R j → ℝ)

variable {c} in
def IsGood.sub (x : c.IsGood J 𝔹.h X) : {Z : Sites.Sub W R j // Z.IsSteady bed.round} := ⟨x.keeps.sub bed.holds, let ⟨_, p, q, k⟩ := x.onto; x.keeps.isSteady bed.holds _ p q k⟩

variable (J) in
open Classical in
def measure (s : ℤˣ) (Y X : Generic.Part M) : ℝ := if x : c.IsGood J 𝔹.h Y ∧ c.IsGood J 𝔹.h X then ν s (x.1.sub bed) (x.2.sub bed) else 0

variable {c ν}

theorem measure_eq (w : c.IsGood J 𝔹.h Y) (x : c.IsGood J 𝔹.h X) (s) : c.measure J bed ν s Y X = ν s (w.sub bed) (x.sub bed) := by simp [measure, w, x]

variable [HasLengths M] (axes : 𝔹.cen = (𝕐.all.cen 𝔹.h <| y ·))
include axes

theorem IsGood.sub_koszulDefect_le_of_isGood (x : c.IsGood J 𝔹.h X) {t : ℕ} (pos : 0 ≤ η) (l : Generic.koszul 𝔹 (X.mod ⊥) (t • 𝔹.h) ≤ .ofReal η) : (x.sub bed).1.scalarKoszulHomology bed.round y t ≤ η := by
  rw [Strong.Defect.koszul_forth (f := CategoryTheory.CategoryStruct.id M) X fun _ _ => by simp [Strong.Defect.IsNull], ENNReal.ofReal_le_ofReal_iff pos, axes] at l
  refine (x.keeps.defect_submodule_eq bed.holds bed.round bed.divides.mem (Strong.Defect.forth (CategoryTheory.CategoryStruct.id M) X)
    (funext fun a => le_antisymm ?_ (Strong.Defect.le_back (CategoryTheory.CategoryStruct.id M) X a)) t).trans_le l
  rintro _ ⟨v, -, rfl⟩; exact v.2

theorem isMeasure {ray : IsRay 𝒰 m p} (k : bed.IsDensity q τ ray a ν) (pos : 0 < a) (ε) : Prime.Strong.IsMeasure 𝔹 (c.IsGood J 𝔹.h) (measureCount d q) ε (c.measure J bed ν · · · / a) := by
  have mono {X Y} (x : c.IsGood J 𝔹.h X) (w : c.IsGood J 𝔹.h Y) : X ≤ Y → x.sub bed ≤ w.sub bed := x.keeps.sub_mono bed.holds w.keeps
  have gap {X Y} (w : c.IsGood J 𝔹.h Y) (x : c.IsGood J 𝔹.h X) (t) : bed.gap (w.sub bed) (x.sub bed) t = _ := (x.keeps.excess_submodule_row_eq bed.holds _ w.keeps).trans (gauge_ex ..).symm
  refine ⟨fun s X Y Z x w v l l' => ?_, fun s X x => by rw [measure_eq bed x x, k.zero, zero_div], fun s X Y X' Y' η x w x' w' l l' u v p le => ?_, fun {X Y η m} x w l p m0 slim => ?_⟩
  · grw [measure_eq bed v x, measure_eq bed w x, measure_eq bed v w, k.add s (mono x w l) (mono w v l'), add_div]
  · rw [measure_eq bed w x, measure_eq bed w' x', ← sub_div, abs_div, abs_of_pos pos, div_le_iff₀' pos]
    exact k.near s (mono x w l) (mono x' w' l') (mono x x' u) (mono w w' v) p fun t m => by rw [gap, gap, gap]; exact le t m
  grw [measure_eq bed w x, measure_eq bed w x, ← add_div, abs_div, abs_of_pos pos, ← m0, add_zero, div_le_iff₀' pos]
  exact k.close (mono x w l) p fun t m => ⟨x.sub_koszulDefect_le_of_isGood bed axes p.le (slim t m).2.2, w.sub_koszulDefect_le_of_isGood bed axes p.le (slim t m).2.1⟩

end Coords
end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
