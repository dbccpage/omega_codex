import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.NaturalTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.ProductTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.Slope

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open CategoryTheory Filter Topology Transport RamanujanBound NumberField Robustness.Link Robustness.Link.Wide
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open FormsAsCovers.Near.Copy (whole)
open Fibres (polars sharp hilbertTest)
open Generic (IsNatural PullbackFormula Sums SeesOnly IsAway)
open StrongRankDescent (root even onLines)

variable {P : Type} [Divisors P] {d n N : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [Grand.HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero N]
  [NeZero n] {pr : P → Graph.Pair n} {f : Tests.Global.Lattices n N → ℝ} {σ L : ℝ} {Z V : P → ℝ} {Φ : PullbackFormula Z pr f σ} {ξ : Tests.Poly P} {z W h : Deg H} {t : Generic.Test (Y.all.axes H)}
  {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {j : ℕ}

def IsRound (Y : X.Over) (z W : Deg H) (t : Generic.Test (Y.all.axes H)) (h : Deg H) (L : ℝ) : Prop :=
  ∀ (b : ℕ) ⦃g : Deg H⦄, IsAmple (Y.all.rich H) g → IsConvex (g.1 - h.1) →
  ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (E : (Y.all.axes H).Mod R), (Generic.kind Y z (b • W)).Has g E → |t E| ≤ L * size g E

theorem exists_round (le : Generic.IsBounded Y z W t L) (am : IsAmple (Y.all.rich H) h) : ∃ L > 0, IsRound Y z W t h L := by
  obtain ⟨K, K0, top⟩ := ((eventually_ge_atTop 0).and (am.eventually ((convex P).polar H))).exists
  have := cost_twist_constant_pos d K
  refine ⟨(|L| + 1) * cost d K, by positivity, fun b g am more R _ _ _ E has => (le b am R E has).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul ((le_abs_self L).trans (le_add_of_nonneg_right zero_le_one)) ((size_polar _).ge.trans (Transport.size_le (K := K) am.nef
    (top.mono ((more.const_mul K0).congr fun _ => mul_sub ..)) E)) (size_polar E ▸ size_nonneg ..) (by positivity)

variable (Y Φ ξ z W t L) in
structure IsFinite : Prop where
  within : Φ.Within (Deg H)
  poly : ξ ∈ MvPolynomial.supported ℝ (Deg H)
  unit : IsConvex z.1 ∧ 0 ≤ z.1
  supportCondition : W.1 = Z
  sums (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] : Sums Y z Φ.1 ξ (t (R := R))
  bounded : Generic.IsBounded Y z W t L
  natural (b : ℕ) ⦃h⦄ : IsAmple (Y.all.rich H) h → IsNatural (Y.all.rich H) (Generic.kind Y z (b • W)) h t

omit [Algebra ℚ R] [NeZero d] in
theorem has_one {𝒵} {E : (Y.all.axes H).Mod R} (k : (kindOf Y.all 𝒵 {z}).Has h E) (m : W ∈ 𝒵) : (Generic.kind Y z W).Has h E :=
  ⟨k.thick, fun _ e => k.kill _ ⟨_, m, e.symm⟩, fun _ e => k.unit _ ⟨_, rfl, e.symm⟩⟩

namespace IsFinite
variable (k : IsFinite Y L Φ ξ z W t)
include k

theorem nonneg (j : ℕ) : 0 ≤ (j • W).1 := nsmul_nonneg (k.supportCondition ▸ Φ.eff.2) j

theorem exists_scale : ∃ (D : Generic.Scale ℕ (Y.all.rich H)) (b c : _), IsFiniteScale z W Φ ξ D b c ∧
    ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (E : (Y.all.axes H).Mod R), c * D.t E = t E := by
  obtain ⟨K, dom⟩ := ((IsAmple.polar (A := Y.all.rich H)).eventually W).exists
  have pos : 0 < |L| * cost d 1 + 1 := by have := cost_twist_constant_pos d 1; positivity
  obtain ⟨D, on, eq⟩ := k.bounded.exists_scale (K := 1) (h := (convex P).polar H) k.natural .polar dom k.unit.1
    (by rw [one_smul]; exact .refl H.2) zero_le_one pos (le_add_of_nonneg_right zero_le_one) 1 le_rfl
  replace eq (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (E) := (eq_inv_mul_iff_mul_eq₀ pos.ne').1 (eq R E)
  exact ⟨D, _, _, ⟨k.within, k.poly, k.unit.1, k.unit.2, k.supportCondition, on.kind, pos.ne', fun R _ _ _ => by simpa only [eq] using k.sums R⟩, eq⟩

theorem iso {E F : (Y.all.axes H).Mod R} (am : IsAmple (Y.all.rich H) h) (has : (Generic.kind Y z (j • W)).Has h E) (e : E ≅ F) : t E = t F :=
  sums_iso (k.sums R) (Generic.isAway_of am has) (k.supportCondition ▸ Generic.liesOn_of has (k.supportCondition ▸ Φ.eff.2)) e

theorem swap {Y' : X.Over} (e : Into Y'.all H Y) {𝒵} {E : (Y'.all.axes H).Mod R} (am : IsAmple (Y.all.rich H) h) (has : (kindOf _ 𝒵 {z}).Has h E) (m : j • W ∈ 𝒵) (g) :
    t ((tw _ R g).obj (e.cx E)) = t (e.cx ((tw _ R g).obj E)) := k.iso am (has_twist am (has_one (e.has_wideDirectImage has) m) g) (Far.Line.direct_tw e.proper.axes g E).some.symm

end IsFinite

variable (Φ X) (U : Tests.Flat.IsUnits fun p => (pr p).chain)
include U

set_option maxHeartbeats 800000 in
theorem eventually_wide (poly : ξ ∈ MvPolynomial.supported ℝ (whole P).Div) : ∀ᶠ H in polars P, ∀ {z W : Deg H} {t L}, IsFinite X.self L Φ ξ z W t →
    ∀ {Y : X.Over} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {Q : (Y.wide.axes H).Mod R} {h 𝒵} {j : ℕ} (g), IsAmple (Y.all.rich H) h → j • W ∈ 𝒵 → (kindOf _ 𝒵 {z}).Has h Q →
      t ((tw _ R g).obj ((even Y.flat H).cx ((Into.flat Y H).cx Q))) = t ((tw _ R g).obj ((root Y H).cx ((Into.old Y H).cx Q))) := by
  obtain ⟨S, large, same⟩ := test_eq d (ρ := id) Φ (fun _ => id) U poly
  filter_upwards [large, sums_eq d Φ.1 poly] with H mem both z W t L k Y R _ _ _ Q h 𝒵 j g am m has
  obtain ⟨D, b, c, scale, eq⟩ := k.exists_scale
  rw [k.swap _ am (Into.has_wideDirectImage _ has) m, k.swap _ am (Into.has_wideDirectImage _ has) m,
    both (even Y.flat H) (root Y.flat H) k.unit.1 k.unit.2 k.supportCondition (𝒱 := {z}) rfl m am (k.sums R) (k.sums R) (has_twist (F := Y.flat.all) am ((Into.flat Y H).has_wideDirectImage has) g), ← eq, ← eq]
  exact congrArg _ (same scale (Into.flat Y H) (Into.old Y H) (.self _) (.self _) ((convex P).polar H).2 (𝒱 := {z}) (j := j) mem am rfl m has g)

theorem eventually_root : ∀ᶠ H in polars P, ∀ {z W : Deg H} {t L}, IsFinite X.self L Φ ξ z W t → ∀ {Y : X.Over} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {t' h} {j : ℕ}
    {E : (Y.all.axes H).Mod R}, SeesOnly Y z (sharp pr) → Sums Y z Φ.1 ξ t' → IsAmple (Y.all.rich H) h → (Generic.kind Y z (j • W)).Has h E → t ((root Y H).cx E) = t' E := by
  filter_upwards [sums_unique d Φ] with H unique z W t L k Y R _ _ _ t' h j E sees sums am has
  have old := (Proper.self Y).sums Φ ((convex P).polar H).2 (fun _ => id) U k.within k.poly k.unit.2 (k.sums R)
  have same : (Φ.pull (ρ := id) (fun _ => id) U).1 = Φ.1 := by
    unfold PullbackFormula.pull; dsimp only; congr 1; exact funext₂ fun _ _ => MvPolynomial.rename_id_apply _
  rw [same, show MvPolynomial.rename (· ∘ id) ξ = ξ from MvPolynomial.rename_id_apply _] at old
  exact unique k.unit.1 k.unit.2 sees old sums (Generic.isAway_of am has) (k.supportCondition ▸ Generic.liesOn_of has (k.supportCondition ▸ Φ.eff.2))

variable (d) in
abbrev lineTest (ζ : Summit.Exact.Class P) (V : P → ℝ) (r : ℝ) (H' : (convex (P × ℝ)).Convex) : Test H' :=
  hilbertTest H' (d + 1) (ζ.pull Prod.fst) (Summit.Exact.point (V ∘ Prod.fst) (r * ·.2))

def strict (V : P → ℝ) (r : ℝ) (x : P × ℝ) : ℝ := V x.1 - max (r * x.2) 0

variable (d) in
abbrev turned {H' : (convex (P × ℝ)).Convex} (ξ : Tests.Poly P) (g : Deg H') (t : Test H') := twisted (Tests.Cox.const (d + 1) 0) (ξ.rename (· ∘ (Prod.fst : P × ℝ → P))) g t

set_option maxHeartbeats 800000 in
theorem eventually_slope {ζ r} (ext : Fibres.Extends pr V ζ f σ) (concave : IsConvex (-V)) (r0 : 0 ≤ r) : ∀ᶠ H' in polars (P × ℝ), ∀ {H} {z W : Deg H} {t L}, IsFinite X.self L Φ ξ z W t →
    ∀ (pull : H.1 ∘ Prod.fst ∈ Deg H'), letI up := (onLines X).deg pull; SeesOnly X.line.self (up z) (Prod.fst ⁻¹' sharp pr) →
    ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {Q : (X.line.self.all.axes H').Mod R} {p a K : Deg H'} {j : ℕ} {c Λ : ℝ} (g), IsAmple (X.line.self.all.rich H') p →
      (Generic.kind _ (up z) (up (j • W))).Has p Q → Grand.GradedComplexes.Kills ((X.line.self.all.cox H').form K) (𝟙 Q.obj) → 0 ≤ c → K.1 ∈ Set.Icc 0 (c • (strict V r)⁺) →
      a.1 = Λ • ((r * ·.2) ⊔ 0 : P × ℝ → ℝ) → turned d ξ (up g) (Λ • lineTest d ζ V r H') Q.obj.chi =
        t ((tw _ R g).obj ((onLines X).cx pull ((tw _ R a).obj Q))) - t ((tw _ R g).obj ((onLines X).cx pull ((tw _ R 0).obj Q))) := by
  have line := (flat_line (P := P)).1.const_mul r0
  have div : strict V r ∈ (whole (P × ℝ)).Div := neg_mem_iff.1 (Tests.Space.mem_div (Y := whole _)
    (((pulls_line concave).add (Divisors.sup_mem line IsConvex.zero)).congr fun _ => by simp [strict]; ring))
  obtain ⟨S, large, slope⟩ := slope_eq (d + 1) (υ := (r * ·.2)) (C := (strict V r)⁺) Φ ext pulls_line (units_line U) (neg_mem_iff.1 (Tests.Space.mem_div (Y := whole _) concave)) le_sup_left
    ⟨line, (flat_line.2.const_mul r0).congr fun _ => mul_neg ..⟩ (Tests.Space.sup_div div (zero_mem _)) (posPart_nonneg _)
    fun _ _ l => le_max_of_le_left ((le_max_left ..).trans (sub_pos.1 (posPart_pos_iff.1 l)).le)
  filter_upwards [large] with H' mem H z W t L k pull sees R _ _ _ Q p a K j c Λ g am has kills c0 le eq
  obtain ⟨D, b, e, scale, same⟩ := k.exists_scale
  have swap (a) : t ((tw _ R g).obj ((onLines X).cx pull ((tw _ R a).obj Q))) = t ((onLines X).cx pull ((tw _ R (a + (onLines X).deg pull g)).obj Q)) :=
    k.iso .polar (has_twist .polar ((onLines X).has_cx pull k.unit.2 (k.nonneg j) H.2 am (has_twist am has a)) g)
      ((Far.Line.direct_tw ((onLines X).proper pull).axes g _).some.symm ≪≫ (Far.Line.direct_iso _ (Tests.Mods.twAdd Q (by first | rfl | exact add_comm ..))).some)
  rw [swap, swap, ← same, ← same, ← mul_sub, ← slope (Λ := Λ) scale (onLines X) pull mem sees am has
    (((liesOn_iff_kills le.1).2 ⟨1, (one_smul ℕ K).symm ▸ kills⟩).of_le c (fun x _ => le.2 x) c0) (by rw [← eq, add_sub_add_right_eq_sub, sub_zero]), chi_tw, zero_add]
  rfl

end FormsAsCovers.Summit.Prime.Strong
