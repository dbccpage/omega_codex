import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.Product
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.CoveredModuleRank
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.RankStability

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Rays

open CategoryTheory QuaternionForms RamanujanBound Filter Topology Robustness Robustness.Link Robustness.Values Finset
open Grand.Limit (Divisors IsConvex)
open Products.Rough (HasLengths ex_mono)
open Transport (IsAmple AreSmall)
open Transport.Frame (rowModuleFunctor)
open Summit.Near (EvenSiteBaseChange)
open Ranks (IsRank)
open Prime.StrongRankDescent hiding exists_true
open Products.Rough (convex_of convex_add convex_smul shift)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {N : ℕ} {ε : ℝ}

def fewer {H H'} {h : Deg (P := P) H} {p : Deg H'} (s : SmallSlopeLinePolarisation h p N ε) {K} (l : K ≤ N) : SmallSlopeLinePolarisation h p K ε :=
  { s with short := (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (breadth_nonneg s.nef)).trans s.short }

def more {H H'} {h e : Deg (P := P) H} {p c : Deg H'} (s : SmallSlopeLinePolarisation h p N ε) (cv : IsConvex c.1) (flat : ∀ x, c.1 x = e.1 x.1) (zero : slopes c = 0) : SmallSlopeLinePolarisation (h + e) (p + c) N ε where
  L := s.L
  polar := s.polar
  mid := funext fun x => congrArg₂ (· + ·) (congrFun s.mid x) (flat _)
  u := s.u + c
  g := s.g
  flat x := congrArg₂ (· + ·) (s.flat x) (flat x)
  ends := s.ends
  le := add_sub_right_comm p c s.g ▸ add_le_add_left s.le c.1
  rest := convex_add s.rest cv (add_sub_right_comm ..)
  slight := by simpa [breadth, zero] using s.slight
  short := by simpa [breadth, zero] using s.short

theorem len_lined {H H'} (T : PolarisedCircleProduct Y H H') {M : Y.Mod H} [HasLengths M] (plain : ∀ a, Summit.Model.Over.IsOver M a ∧ tame M a = ⊤) {a b} (e : T.mid a = b) :
    len ((Values.spaces ((lined T).obj M)).obj a) ≤ Summit.Model.dim M b := e ▸
  (Rate.Fast.len_toSpaces ..).trans_le ((dim_turn.trans (PolarisedCircleProduct.dim_long _ (plain _).1 (plain _).2)).trans_le (mul_le_of_le_one_left Summit.Model.dim_nonneg width_mem.2))

theorem exists_iso {H H'} (T : PolarisedCircleProduct Y H H') {M M' : Y.Mod H} [HasLengths M] [HasLengths M'] {c} (t : ∀ a, tame M a = ⊤) (flat : slopes c = 0) (e : M' = M.twist (T.mid c)) :
    Nonempty (Values.spaces ((lined T).obj M') ≅ (Values.spaces ((lined T).obj M)).twist c) := by
  subst e; exact ⟨Rate.Fast.toSpaces.mapIso (X := ⟨_, _⟩) (Y := ⟨((lined T).obj M).twist c, fun a => (hasLengths_lined T (a + c)).1⟩) (ObjectProperty.isoMk _ (lined_twist T t flat).some)⟩

theorem halves : Tendsto (· / 2) (𝓝[>] 0) (𝓝[>] (0 : ℝ)) := by
  simpa using ((continuous_id.div_const (2 : ℝ)).continuousWithinAt (x := 0)).tendsto_nhdsWithin (s := .Ioi 0) (t := .Ioi 0) fun _ => half_pos (α := ℝ)

theorem three {x a b c e δ : ℝ} (m : x ∈ Set.Icc 0 1) (p : |a - b| ≤ δ) (q : |x * b - c| ≤ ε) (r : |e - c| ≤ δ) : |x * a - e| ≤ 2 * δ + ε := by
  replace p : |x * (a - b)| ≤ δ := by grw [abs_mul, abs_of_nonneg m.1, m.2, one_mul, p]
  rw [abs_le] at *; constructor <;> linarith

theorem spaces_kills {H} {K : Type} [GaussianFoundations.Laurent.OpField K] {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] {a b x} (z : M.act a b x = 0) :
    ((rowModuleFunctor _ _).obj (Values.spaces M)).act a b x = 0 := gradedPoints_act_eq_zero (ObjectProperty.hom_ext _ ((congrArg (GenericFibreTheory.Rational.toQuot _).map z).trans (Functor.map_zero ..)))

theorem over_twist {H} {M : Y.Mod H} {a g} (o : Summit.Model.Over.IsOver M (a + g)) : Summit.Model.Over.IsOver (M.twist g) a := by
  simpa only [Summit.Model.Over.IsOver, Summit.Model.Over.Sheaf.mul_twist] using! o

theorem mul_untwist {H} {M : Y.Mod H} {a b g} (z : Summit.Model.Over.mul (M.twist g) (a - g) (b - g) 1 = 0) : Summit.Model.Over.mul M a b 1 = 0 := by
  replace z : Summit.Model.Over.mul M (a - g + g) (b - g + g) 1 = 0 := (Summit.Model.Over.Sheaf.mul_twist ..).symm.trans z
  rwa [sub_add_cancel, sub_add_cancel] at z

theorem koszulLength_le_of_iso_twist {H} {K : Type} [GaussianFoundations.Laurent.OpField K] {M M' : GrMod (Y.all.deg H) (GenericFibreTheory.Rational.Spaces Kᵐᵒᵖ)} (𝔸 : Axes (Y.all.deg H) d) {a b g} (i : M' ≅ M.twist g) (e : a + g = b) :
    Products.Rough.submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules ((rowModuleFunctor _ _).obj M)) b ≤ Ranks.koszulHomologyLength₃ 𝔸 M' a := by
  have := (Ranks.defect_le_add_of_isoError_le (𝔸 := 𝔸) i.hom (c := a) fun _ _ => (isoError_of_isIso ((GrMod.eval _ _ _).map i.hom)).le)
  rw [← e, ← Products.Rough.submoduleKoszulLength_twist]
  exact (Products.Rough.koszulDefect_top_rowModule (N := M.twist g)).trans_le (by linarith only [this.1, this.2])

structure IsRun {H} (M : Y.Mod H) (h W : Deg H) (L : ℕ) (η m : ℝ) : Prop where
  rows : ∃ y : Fin (d + 1) → Subring.center Y.Ring, (∀ i, (y i).1 ∈ Y.all.sec h) ∧ ∀ i ∈ Icc 1 L, Link.rowKoszulLength M y h (i • h) ≤ .ofReal η ∧ Summit.Model.dim M (i • h) ≤ m
  kills : ∀ i ∈ Icc 1 L, ∀ a b, i • h = b → a + W = b → Summit.Model.Over.mul M a b 1 = 0

set_option maxHeartbeats 800000 in
theorem exists_isRegularRay (d : ℕ) : ∃ n : ℕ, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H H'} {h : Deg H} {p c W : Deg H'} {N L : ℕ} {ε η m δ} (s : SmallSlopeLinePolarisation h p N ε) (T : ShiftRepresentation Y)
    {M : Y.Mod H} [HasLengths M] (A j : ℕ) {b}, 2 * (A + j) + n < L → L ≤ N → 0 ≤ η → 0 ≤ ε * m → n * (η + ε * m) ≤ δ → IsAmple (X.line.self.all.rich H') p → 0 ≤ W.1 → slopes c = 0 →
    (∀ a, Summit.Model.Over.IsOver M a ∧ tame M a = ⊤) → IsRun (M.twist ((s.toCircleProduct T).mid c)) h ((s.toCircleProduct T).mid W) L η m → j • p + c = b →
    IsRegularRay (𝕋 := rooted Y.line) A δ ((rowModuleFunctor _ _).obj (Values.spaces ((lined (s.toCircleProduct T)).obj M))) p b W := by
  refine (exists_axes d).imp fun n axes P _ X Y H H' h p c W N L ε η m δ s T M _ A j b low high η0 ε0 le am W0 flat plain run e => ?_
  subst e
  obtain ⟨𝔸, deg, reg⟩ := axes (M := M.twist ((s.toCircleProduct T).mid c)) s T low high η0 ε0 am (fun a => ⟨over_twist (plain _).1, tame_twist (plain · |>.2) ..⟩) run.rows
  obtain ⟨iso⟩ := exists_iso (s.toCircleProduct T) (M := M) (plain · |>.2) flat rfl
  refine ⟨am, ⟨𝔸, deg, fun k ⟨_, _⟩ => ?_⟩, fun k ⟨_, _⟩ a b y z => spaces_kills (lined_kills _ W0 z (mul_untwist (g := (s.toCircleProduct T).mid c) ?_))⟩
  · have := (koszulLength_le_of_iso_twist (b := k • p + (j • p + c)) 𝔸 iso (by module)).trans ((reg (k + j) ⟨by omega, by omega⟩).trans le)
    rwa [deg] at this
  exact run.kills (k + j) (mem_Icc.2 (by omega)) _ _ (by simp only [← y, map_add, map_nsmul, s.mid_eq]; module) (by rw [← z, map_add]; module)

set_option maxHeartbeats 800000 in
theorem exists_fork (d : ℕ) : ∃ n : ℕ, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H H'} {h e : Deg H} {p c W : Deg H'} {N L : ℕ} {ε η m δ B} (s : SmallSlopeLinePolarisation h p N ε) (T : ShiftRepresentation Y)
    {E E' : Y.Sheaf H} (S : Products.GradedSubmodules E.M) (S' : Products.GradedSubmodules E'.M) (A K : ℕ), 2 * (A + K) + n < L ∧ L ≤ N ∧ d + 1 < K → 0 ≤ η → 0 ≤ ε * m → n * (η + ε * m) ≤ δ →
    IsAmple (X.line.self.all.rich H') p → AreSmall X.line.self {W.1} ((A : ℝ)⁻¹ • (p + c)) → ((IsConvex c.1 ∧ slopes c = 0) ∧ ∀ y, c.1 y = e.1 y.1) →
    letI Q := (Products.GradedSubmodules.quot S).twist ((d + 1) • (h + e)); letI Q' := (Products.GradedSubmodules.quot S').twist ((d + 1) • h); letI V := (s.toCircleProduct T).mid W
    IsReady Q (h + e) {V.1} L η m B → IsRun Q (h + e) V L η m → IsRun Q' h V L η m → Q' = Q.twist (K • e) →
    letI F := twistedQuotientProduct (s.toCircleProduct T) S ((d + 1) • (h + e)); letI F' := twistedQuotientProduct (s.toCircleProduct T) S' ((d + 1) • h)
    ∃ Γ : Bed H' (rooted Y.line), Values.Covers Γ {W.1} (p + c) A δ F ∧
      (∀ x ∈ Set.Icc (1 : ℝ) A, Γ.R.dim (x • (p + c)) ≤ (A + (d + 2)) ^ d * B ∧ ∀ θ ≥ (0 : ℝ), ∀ ω ≥ 0, Hall Γ.R (x • (p + c)) (θ • (p + c)) ω) ∧
      (IsRegularRay (𝕋 := rooted Y.line) A δ ((rowModuleFunctor _ _).obj F) (p + c) 0 W ∧ IsRegularRay (𝕋 := rooted Y.line) A δ ((rowModuleFunctor _ _).obj F) p (K • (p + c) - (d + 1 + 1) • p) W) ∧
      (∀ j ∈ Set.Icc 1 A, len (F.obj (j • (p + c))) ≤ m ∧ len (F.obj (j • p + K • (p + c))) ≤ m) ∧ Nonempty (F' ≅ F.twist (K • (p + c - p))) ∧ ∀ j ∈ Icc 1 L, len (F'.obj (j • p)) ≤ m := by
  obtain ⟨⟨a, covers⟩, b, isRegularRay_of_isWide⟩ := And.intro (exists_covers d) (exists_isRegularRay d)
  refine ⟨a + b, fun {P _ X Y H H' h e p c W N L ε η m δ B} s T E E' S S' A K ⟨low, high, far⟩ η0 ε0 le am small ⟨⟨cv, flat⟩, pull⟩ ready long short same => ?_⟩
  have _ : HasLengths ((Products.GradedSubmodules.quot S).twist ((d + 1) • (h + e))) := fun a => hasLengths_quot (M := E.M) _
  have _ : HasLengths ((Products.GradedSubmodules.quot S').twist ((d + 1) • h)) := fun a => hasLengths_quot (M := E'.M) _
  have mid : (s.toCircleProduct T).mid p = h ∧ (s.toCircleProduct T).mid c = e := ⟨(s.mid_eq _).1, Subtype.ext (funext fun _ => pull _)⟩
  have less {k : ℕ} (l : k ≤ a + b) : k * (η + ε * m) ≤ δ := by grw [l, le]
  have ag := am.add (show c ∈ (X.line.self.all.rich H').nef from cv); have W0 := (small _ rfl).1
  have zero : slopes (K • c) = 0 := by rw [map_nsmul, flat, smul_zero]
  have eq := same.trans (congrArg _ (show K • e = (s.toCircleProduct T).mid (K • c) by rw [map_nsmul, mid.2]))
  obtain ⟨Γ, has, bed⟩ := covers (K := L) (M := (Products.GradedSubmodules.quot S).twist ((d + 1) • (h + e))) (B := B) (more s cv pull flat) T (by omega) high η0 ε0 ag small
    (by rw [zeroSlices, Set.image_singleton]; exact ready)
  have first := isRegularRay_of_isWide (c := 0) (b := 0) (L := L) (more s cv pull flat) T A 0 (by omega) high η0 ε0 (less le_add_self) ag W0 (map_zero _) ready.plain
    (by rw [map_zero, Values.twist_zero]; exact long) (by module)
  have second := isRegularRay_of_isWide (b := K • (p + c) - (d + 1 + 1) • p) (L := L) s T A (K - (d + 1 + 1)) (by omega) high η0 ε0 (less le_add_self) am W0 zero ready.plain (eq ▸ short)
    (by rw [sub_nsmul _ far]; module)
  have iso := exists_iso (s.toCircleProduct T) (ready.plain · |>.2) zero eq
  rw [← add_sub_cancel_left p c] at iso
  refine ⟨Γ, covers_mono has (less le_self_add), bed, ⟨first, second⟩, fun j ⟨_, _⟩ => ⟨?_, ?_⟩, iso, fun j l => ?_⟩
  · exact (len_lined (s.toCircleProduct T) ready.plain (by simp only [map_add, map_nsmul, mid])).trans (long.rows.choose_spec.2 j (mem_Icc.2 (by omega))).2
  · have := (short.rows.choose_spec.2 (j + K) (mem_Icc.2 (by omega))).2
    rw [same] at this
    exact (len_lined (b := (j + K) • h + K • e) (s.toCircleProduct T) ready.plain (by simp only [map_add, map_nsmul, mid]; module)).trans this
  exact (len_lined (M := (Products.GradedSubmodules.quot S').twist ((d + 1) • h)) (s.toCircleProduct T) (same ▸ fun a => ⟨over_twist (ready.plain _).1, tame_twist (ready.plain · |>.2) ..⟩)
    (by rw [map_nsmul, mid.1])).trans (short.rows.choose_spec.2 j l).2

end FormsAsCovers.Summit.Prime.Rays
