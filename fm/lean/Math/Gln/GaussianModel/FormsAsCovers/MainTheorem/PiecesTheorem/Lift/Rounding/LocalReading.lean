import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.LiftOfRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.RoundScale

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Generic Finset Robustness.Ranks GenericFibreTheory.Rational
open Language.Thick (coh)
open Transport.Frame (rowModuleFunctor)
open FormsAsCovers.Summit.Far.Lift (numbers)
open scoped NNReal

variable {r : ℕ} [NeZero r] {R : Type} [Ring R] [Algebra ℚ R] [BigLength R]

theorem near_short {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} {κ : Kind 𝒜}
    {h M η N K} {Q : 𝔸.Mod R} (k : Generic.IsNear κ h N M Q η) (l : K ≤ N) : Generic.IsNear κ h K M Q η :=
  let ⟨Z, u, v, e⟩ := k.2; ⟨k.1, ⟨Z, u, v, fun n m => e n (Icc_subset_Icc_right l m)⟩, fun n m => k.3 n (Icc_subset_Icc_right l m)⟩

variable (r) in
set_option maxHeartbeats 800000 in
theorem exists_turn : ∃ N ≥ reach r, ∃ C ≥ (1 : ℝ), ∀ (l : Stage r) [HasStandard l.𝔸] {M : l.Mod} {Q₀ Q : l.Cx} {η y t p κ}, Implies l.𝔸 l.κ κ → l.κ.Small l.A ((N : ℝ)⁻¹ • l.h) → l.κ.unit = {y} →
    Split.Spares l.A l.h y → Away _ l.κ M → 0 < η → Generic.IsNear l.κ l.h N M Q₀ η → Split.IsEven l.A M {c | Dom l.A ((N : ℝ) • l.h) c} η → IsUnitTest l.A l.κ l.h t →
    Generic.IsNear l.κ l.h (reach r) (M.twist (3 • l.h)) Q η → (∀ p ∈ l.A.nef, ∀ E : l.Cx, l.κ.Has l.h E → l.κ.Has p E) → p ∈ l.A.nef → l.h - p ∈ l.A.nef →
      ∃ E : l.Cx, Generic.IsNear κ p (reach r) (M.twist (3 • l.h)) E (C * η) ∧ |t E - t Q| ≤ C * η ∧ l.κ.Under l.h (fun θ => cost r 3 * (C * l.κ.gauge l.h θ Q₀)) E := by
  obtain ⟨N, N0, C, one, away⟩ := First.exists_away r (reach r + 3)
  refine ⟨N + reach r, by omega, max C ((Scale.slack r + 1) * C), le_max_of_le_left one, fun l _ M Q₀ Q η y t p κ sub small unit spares inv pos first even test second any lo hi => ?_⟩
  have nef := l.ample.nef
  replace small {k : ℕ} (p : 0 < k) (le : k ≤ N + reach r) : l.κ.Small l.A ((k : ℝ)⁻¹ • l.h) := small.mono nef (inv_anti₀ (mod_cast p) (Nat.cast_le.2 le))
  obtain ⟨E, Z, u, v, has, apex, thin, ties⟩ := away l (small N0 (by omega)) unit spares inv (near_short first (by omega)) (even.mono (fun _ k => Dom.of_le nef k (mod_cast by omega)) le_rfl)
  have near {p κ} (sub : Implies l.𝔸 l.κ κ) (lo : p ∈ l.A.nef) (hi : l.h - p ∈ l.A.nef) :
      Generic.IsNear κ p (reach r) (M.twist (3 • l.h)) ((FormsAsCovers.Shear.tw _ _ (3 • l.h)).obj E) (C * η) :=
    have k (n) (m : n ∈ Icc 1 (reach r)) := ties (n • p + 3 • l.h) (Split.nef_of (nsmul_mem lo n)) (Split.nef_of (add_mem (nsmul_mem hi n) (nef_sub nef (mem_Icc.1 m).2)))
    ⟨(sub _).2.1 _ _ (any p lo _ (First.has_tw l.ample has _)),
      NearCommonModule.iso (First.cohTw E _).symm ⟨Z.twist (3 • l.h), (GrMod.twistF _ _ _).map u, (GrMod.twistF _ _ _).map v, fun n m =>
      ⟨⟨Split.inverts_twist ((sub _).1 _ apex _), Split.inverts_twist ((sub _).1 _ inv _), Split.inverts_twist ((sub _).1 _ has.inverts _)⟩,
        (k n m).2, (k n m).3⟩⟩, fun n m => (Frame.irreg_tw ..).trans_le (k n m).4⟩
  refine ⟨_, near_iso (near sub lo hi) (.refl _) (by grw [← le_max_left]), ?_, fun θ m =>
    (First.gauge_tw nef (((Dom.refl nef).smul zero_le_three).congr rfl (by module)) m.1).trans (mul_le_mul_of_nonneg_left
      ((thin θ m).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Kind.gauge_nonneg m.1))) (cost_twist_constant_pos ..).le)⟩
  have refl : Casts ((rowModuleFunctor _ _).obj (M.twist (3 • l.h))) ((rowModuleFunctor _ _).obj (M.twist (3 • l.h))) l.κ l.h (reach r) (C * η) :=
    ⟨fun _ => hasRows_rowModule _ _, ⟨fun _ => 𝟙 _, by simp⟩, fun _ _ => (by simp [error, two_mul] : _ = (0 : ℝ)).trans_le (by positivity)⟩
  have key := test.agree (n := 1) l.moves l.ample (small (reach_pos r) (by omega)) le_rfl (by positivity) (fun n _ y m =>
    @IsIso.epi_of_iso _ _ _ _ _ (@Functor.map_isIso _ _ _ _ _ _ ((isFinite _).ι ⋙ Frame.points _) _ (First.away_twist inv (3 • l.h) (n • l.h) y m))) refl (fun _ _ => hasRows_rowModule _ _) (fun _ _ _ _ => one_mul _) refl
    (near_iso second (.refl _) (le_mul_of_one_le_left pos.le one)) refl (near (fun _ _ _ _ => ⟨fun _ => id, fun _ _ => id, rfl⟩) nef (by simp))
  grw [← le_max_right]; simpa [mul_assoc] using key

variable (r) in
noncomputable irreducible_def breadth : ℕ := (exists_turn r).choose

abbrev CountableRowsSections (G B : Type) := {s : Set G × Set B // s.1.Countable ∧ s.2.Countable}

namespace CountableRowsSections

variable {G B : Type}

instance instNonempty : Nonempty (CountableRowsSections G B) := ⟨(∅, ∅), by simp⟩

instance instIsDirectedLe : IsDirected (CountableRowsSections G B) (· ≤ ·) := ⟨fun x y => ⟨⟨x.1 ⊔ y.1, x.2.1.union y.2.1, x.2.2.union y.2.2⟩, le_sup_left (a := x.1), le_sup_right (a := x.1)⟩⟩

theorem row (a : G) : ∀ᶠ q : CountableRowsSections G B in atTop, a ∈ q.1.1 := (eventually_ge_atTop (⟨({a}, ∅), by simp⟩ : CountableRowsSections G B)).mono fun _ l => l.1 rfl

theorem sec (s : B) : ∀ᶠ q : CountableRowsSections G B in atTop, s ∈ q.1.2 := (eventually_ge_atTop (⟨(∅, {s}), by simp⟩ : CountableRowsSections G B)).mono fun _ l => l.2 rfl

theorem swap {l : Filter ℕ} {p : ℕ → CountableRowsSections G B → Prop} (k : ∀ᶠ m in l, ∀ᶠ q in atTop, p m q) : ∀ᶠ q in atTop, ∀ᶠ m in l, p m q := by
  choose! s spec using fun m (k : ∀ᶠ q in atTop, p m q) => eventually_atTop.1 k
  exact eventually_atTop.2 ⟨⟨(⋃ m, (s m).1.1, ⋃ m, (s m).1.2), Set.countable_iUnion (s · |>.2.1), Set.countable_iUnion (s · |>.2.2)⟩, fun q l =>
    k.mono fun m k => spec m k q ⟨Set.iUnion_subset_iff.1 l.1 m, Set.iUnion_subset_iff.1 l.2 m⟩⟩

end CountableRowsSections

structure Reads (l : Stage r) (T : Halves l.𝒜) (κ₀ : Kind l.𝒜) (ν : l.Cx → ℝ) (Z : CountableRowsSections l.G l.B → GrMod l.𝒜 (ModuleCat.{0} R)) (V : GrMod l.𝒜 (ModuleCat.{0} l.c.R)) (h s c : l.G)
    (Ξ : Set l.G) (K : ℕ) (n η : ℝ) : Prop where
  len {t : l.Cx → ℝ} {v e : ℝ} : RoundingTestNear l.κ h (V.twist c) t η v e → ∃ E, (∀ᶠ q in atTop, |n * (elen ((Z q).obj c)).toReal - ν E| ≤ η) ∧ |t E - v| ≤ e ∧
    ∀ k ≤ K, k • (l.h - s) ∈ Ξ → |E.obj.chi (k • l.h) - (elen (V.obj (k • l.h + c))).toReal| ≤ η
  flaw (𝔹) [Same l.𝔸 𝔹] {x : l.G} : (∀ k ≤ r + 2, x + k • 𝔹.h ∈ Ξ) → ∀ᶠ q in atTop, Generic.koszul 𝔹 (Z q) (x + c) ≤ .ofReal η
  test {t : Generic.Test l.𝔸} {θ : l.Cx → ℝ} {o w : ℕ} {C v e δ : ℝ} {p : l.G} {κ : Kind l.𝒜} : 1 ≤ C → o + (r + 3) * w + 3 ≤ K → C * η ≤ δ → IsUnitTest l.A l.κ h t →
    (∀ (L : Type) [Ring L] [Algebra ℚ L] [BigLength L] (Λ : Lifter T l.κ l.h (numbers r).N ν L), Λ.Doubles l.A h κ₀ (t ·) θ (breadth r) o w C) → RoundingTestNear l.κ h (V.twist c) θ δ v e →
    IsAmple l.A (p + s) → h - (p + s) ∈ l.A.nef → κ.Small l.A ((reach r : ℝ)⁻¹ • (p + s)) → IsUnitTest l.A κ (p + s) t → (∀ k ≤ reach r, k • p ∈ Ξ) →
    Implies l.𝔸 l.κ κ → (∀ y ∈ κ.unit, p + s - y.g ∈ l.A.nef) → (∀ q, IsOnto ((Z q).twist c) κ (p + s) (reach r)) →
      ∀ β : Bounds l.G, ∀ᶠ q in atTop, β.BoundedRoundingTestNear κ (p + s) ((Z q).twist c) (n * t ·) δ v ((Generic.Scale.slack r * n + 3) * δ + e)

def Shrinks (l : Stage r) (h : l.G) : Prop := ∃ C ≥ (0 : ℝ), ∀ (L : Type) [Ring L] [Algebra ℚ L] [BigLength L], ∀ p ∈ l.A.nef, ∀ E : l.𝔸.Mod L,
  (l.κ.Has h E → l.κ.Has p E) ∧ (h - p ∈ l.A.nef → l.κ.Under p (C * l.κ.gauge h · E) E)

structure AreAlike (l : Stage r) {L : CountableRowsSections l.G l.B → Type} [∀ q, Ring (L q)] [∀ q, BigLength (L q)] (Z Γ : CountableRowsSections l.G l.B → GrMod l.𝒜 (ModuleCat.{0} R))
    (U : ∀ q, GrMod l.𝒜 (ModuleCat.{0} (L q))) (n : ℝ≥0) : Prop where
  le : ∀ a ∈ l.A.nef, ∃ m : ℝ≥0, ∀ q, elen ((Z q).obj a) ≤ m ∧ elen ((Γ q).obj a) ≤ m
  finite (q) : ∀ a ∈ l.A.nef, elen ((U q).obj a) ≠ ⊤
  same (q) {α β : Type} [Fintype α] [Fintype β] {a : α → l.G} {b : β → l.G} {s : α → β → l.B} : (∀ i, a i ∈ l.A.nef ∧ a i ∈ q.1.1) → (∀ j, b j ∈ l.A.nef ∧ b j ∈ q.1.1) →
    (∀ i j, s i j ∈ l.𝒜 (b j - a i)) → (∀ i j, s i j ∈ q.1.2) → n * Grand.ParametrisedFamilies.gauge _ (matrix (Γ q) a b s).range ⊥ = Grand.ParametrisedFamilies.gauge _ (matrix (U q) a b s).range ⊥

variable (r) in
set_option maxHeartbeats 2400000 in
theorem exists_reads : ∃ C ≥ (1 : ℝ), ∀ᶠ K : ℕ in atTop, ∀ (l : Stage r) [HasStandard l.𝔸] {R : Type} {L : CountableRowsSections l.G l.B → Type} [Ring R] [Algebra ℚ R] [BigLength R] [∀ q, Ring (L q)]
    [∀ q, Algebra ℚ (L q)] [∀ q, BigLength (L q)] {T κ₀} {ν : l.Cx → ℝ} (Λ : ∀ q, Lifter T l.κ l.h (numbers r).N ν (L q)) {S : l.Cx} (has : l.κ.Has l.h S) {Z Γ : _ → GrMod l.𝒜 (ModuleCat.{0} R)}
    {U : ∀ q, GrMod l.𝒜 (ModuleCat.{0} (L q))} {V W₀ W₁ W₂} (f : ∀ q, Shadow (Z q) (Γ q) W₀) (u : ∀ q, Shadow (U q) ((rowModuleFunctor _ _).obj (First.module (Λ q) (First.rowsOf has))) W₁)
    (v : Shadow V ((rowModuleFunctor _ _).obj (coh 0 S)) W₂) {h s c : l.G} {Ξ Ω : Set l.G} {n : ℝ≥0} {ε y} {j : l.G} (_ : coh 0 S ≅ (coh 0 S).twist j),
    First.Suits l K ν → IsAmple l.A h → h - l.h ∈ l.A.nef → Kind.Has κ₀ h S → l.κ.Has h S → Shrinks l h → l.κ.unit = {y} ∧ Split.Spares l.A h y → 1 ≤ n → 0 < ε →
    IsLower l.A W₀ ∧ IsLower l.A W₁ ∧ IsLower l.A W₂ → c ∈ Ω → (∀ k ≤ reach r, k • (h - s) ∈ Ξ) → (∀ a ∈ Ω, a ∈ l.A.nef) → (∀ a ∈ l.A.nef, elen (V.obj a) ≠ ⊤) →
    (∀ x ∈ Ξ, ∀ k ≤ K, x + c + k • s ∈ Ω) → (∀ q, ∀ a ∈ Ω, ∃ m, error ((f q).app ⟨a, m⟩) ≤ ε / n) → (∀ q, ∀ a ∈ Ω, ∃ m, error ((u q).app ⟨a, m⟩) ≤ ε) → (∀ a ∈ Ω, ∃ m, error (v.app ⟨a, m⟩) ≤ ε) →
    AreAlike l Z Γ U n → (∀ a ∈ Ω, ∀ k ≤ K, Frame.irreg S (k • l.h + a) ≤ ε) →
    (∀ x, Dom l.A ((K : ℝ) • h) x → Frame.irreg S (x + (c + j)) ≤ ε ∧ ∀ i < 0, S.obj.hl (x + (c + j)) i = 0) → Reads l T κ₀ ν Z V h s c Ξ K n (C * ε) := by
  obtain ⟨J, J0, C, C0, flaw⟩ := First.exists_koszulLength_module_le r (numbers r).N
  have spec := (exists_turn r).choose_spec
  rw [← breadth_def] at spec
  obtain ⟨long, F, F1, turn⟩ := spec
  obtain ⟨D, D1, D₀, D₁, D₂⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop (4 + (numbers r).N : ℝ)).and ((eventually_ge_atTop (C + (r + 2) * (6 * 2 ^ (r + 1) * 2))).and
    (eventually_ge_atTop (F * (2 ^ (r + 1) * (r + 2) + C)))))).exists
  refine ⟨D, D1, (eventually_ge_atTop (J + (numbers r).N + breadth r + (r + 2) * breadth r + 3)).mono ?_⟩
  intro K big l _ R L _ _ _ _ _ _ T κ₀ ν Λ S has Z Γ U V _ _ _ f u v h s c Ξ Ω n ε y j period suits am less has₀ has' ⟨G, G0, any⟩ ⟨only, spares⟩ one pos down centre own cv fin ball
    first second third alike near far
  have n0 : (0 : ℝ) < n := one_pos.trans_le one
  have rungs {p} (ray : ∀ k ≤ reach r, k • p ∈ Ξ) (k) (m : k ∈ Icc 1 (reach r)) : k • (p + s) + c ∈ Ω :=
    Set.mem_of_eq_of_mem (by module) (ball _ (ray k (mem_Icc.1 m).2) k ((mem_Icc.1 m).2.trans (by omega)))
  have rows := sub_add_cancel h s ▸ rungs own
  have small {k : ℕ} (p : 0 < k) (le : k ≤ K) : l.κ.Small l.A ((k : ℝ)⁻¹ • l.h) := suits.1.mono l.ample.nef (inv_anti₀ (mod_cast p) (mod_cast le))
  have finite (q a m) : elen ((Z q).obj a) ≠ ⊤ ∧ elen ((Γ q).obj a) ≠ ⊤ := let ⟨_, k⟩ := alike.le a m; (k q).imp (ne_top_of_le_ne_top (by simp)) (ne_top_of_le_ne_top (by simp))
  have all (q : CountableRowsSections l.G l.B) : Tracks (Z q) _ (Ω ∩ q.1.1) n (2 * ε) q.1.2 :=
    (((f q).tracks (Ω := Ω ∩ q.1.1) (by positivity) fun a m => ⟨finite q a (cv a m.1), first q a m.1⟩).trans (N := U q) (n := n) (δ := 0) (η := ε)
      ⟨fun m => ⟨(finite q _ (cv _ m.1)).2, alike.finite q _ (cv _ m.1)⟩, fun x y m t => by simp [rk, ← alike.same q (x · |>.imp_left (cv _)) (y · |>.imp_left (cv _)) m t]⟩ n0.le (mul_one _)
      (by rw [mul_div_cancel₀ _ n0.ne', add_zero])).trans ((u q).tracks pos.le fun a m => ⟨⟨alike.finite q a (cv a m.1), hasRows_rowModule _ a⟩, second q a m.1⟩) zero_le_one (one_mul _) (by linarith only)
  have casts {δ} (le : ε ≤ δ) := v.casts (κ := l.κ) down.2.2 fin (cv _ centre) am.nef (fun y m => ⟨suits.1.2 y m, nef_trans less (suits.2 y m)⟩) (fun k m => third _ (rows k m)) le
  have le : ε ≤ D * ε := le_mul_of_one_le_left pos.le D1
  refine ⟨fun {t x e} worth => ?_, fun 𝔹 _ x mem => ?_, fun {t θ o w B x e δ p κ} B1 wide large test doubles worth short under tiny test' ray sub room onto β => ?_⟩
  · have ray (k) (m : k ∈ Icc 1 (reach r)) : Frame.irreg S (k • h + c) ≤ ε := by simpa using near _ (rows k m) 0 (by omega)
    refine ⟨_, ((CountableRowsSections.row c).and (CountableRowsSections.sec 1)).mono fun q m => ?_, worth (M := (coh 0 S).twist c) (casts le) (First.isNear_rows (First.has_tw am has' c) (First.cohTw S c).symm (by positivity)
      fun k m => (Frame.irreg_tw ..).trans_le ((ray k m).trans le)), fun k m x => ?_⟩
    · have b := abs_le.1 (First.len_lift (Λ q) l.ample has (a := c) fun k m => near c centre k (by rw [mem_Icc] at m; omega))
      have k := abs_le.1 ((all q).len m.2 ⟨centre, m.1⟩)
      rw [Frame.length_gradedPoints_obj, ENNReal.toReal_ofReal (len_nonneg _)] at k
      grw [← D₀]; exact abs_le.2 ⟨by linarith only [b.1, k.1], by linarith only [b.2, k.2]⟩
    replace x : k • l.h + c ∈ Ω := Set.mem_of_eq_of_mem (by module) (ball _ x k m)
    have a := (v.tracks (𝒮 := .univ) pos.le fun a m => ⟨⟨fin a (cv a m), hasRows_rowModule _ a⟩, third a m⟩).len trivial x
    rw [Frame.length_gradedPoints_obj, ENNReal.toReal_ofReal (len_nonneg _), one_mul, abs_sub_comm] at a
    have b := (Frame.abs_chi_le ((FormsAsCovers.Shear.tw _ _ c).obj S) (k • l.h)).trans ((Frame.irreg_tw ..).trans_le (near c centre k m))
    rw [show len ((coh 0 ((FormsAsCovers.Shear.tw _ _ c).obj S)).obj (k • l.h)) = len ((coh 0 S).obj (k • l.h + c)) from len_congr ((GrMod.eval _ _ (k • l.h)).mapIso (First.cohTw S c))] at b
    grw [abs_sub_le _ (len ((coh 0 S).obj (k • l.h + c))), a, b, ← D₀]; linarith only [pos, mul_nonneg (numbers r).N.cast_nonneg pos.le]
  · replace mem (k) (m : k ≤ r + 2) : x + c + k • 𝔹.h ∈ Ω := Set.mem_of_eq_of_mem (by module) (ball _ (mem k m) 0 (by omega))
    filter_upwards [(Set.finite_Iic (r + 1)).eventually_all.2 fun k _ => CountableRowsSections.row (x + c + k • 𝔹.h),
      (CountableRowsSections.sec 1).and (eventually_all.2 fun U => eventually_all.2 fun T => CountableRowsSections.sec (Koszul.coef 𝔹.cen U T).1)] with q known secs
    exact ((all q).koszul (δ := C * ε) one (by positivity) (by positivity) 𝔹 (fun k m => ⟨mem k (by omega), known k m⟩) secs ((Robustness.Hodge.koszulHomologyLength_eq_sum_homology ..).ge.trans (ENNReal.ofReal_le_ofReal
      (flaw 𝔹 (Λ q) ⟨small J0 (by omega), suits.2, suits.3⟩ has fun k m i l => add_assoc (k • _) (x + c) _ ▸ near _ (mem i l) k (by omega))))).trans
      (ENNReal.ofReal_le_ofReal (by grw [← D₁]; exact le_of_eq (by ring)))
  choose X Q source target close _ using fun q => Lifter.Doubles.centre (doubles _ (Λ q)) am has₀ has period pos (by omega) far
  obtain ⟨b, eq⟩ : ∃ b, 3 • h + b = c + j := ⟨_, add_sub_cancel ..⟩
  replace far {x} {k : ℕ} (m : Dom l.A ((k : ℝ) • h) x) (le : k + 3 ≤ K) : Frame.irreg S (x + b) ≤ ε ∧ ∀ i < 0, S.obj.hl (x + b) i = 0 := by
    rw [show x + b = x - 3 • h + (c + j) by rw [← eq]; abel]
    exact far (x - 3 • h) (((m.add (Dom.refl (l.A.nef.smul_mem zero_le_three am.nef)).neg).congr (add_smul ..).symm (by module)).of_le am.nef (mod_cast le))
  choose _ Q₀ _ early _ thin using fun q => Lifter.Doubles.centre (c := b) (K := K - 3) (doubles _ (Λ q)) am has₀ has (away_period has.inverts (only.ge rfl) 0).some pos (by omega)
    fun x m => by simpa using far m (by omega)
  obtain ⟨η, hη⟩ : ∃ η, η = B * ((2 ^ (r + 1) * (r + 2) + C) * ε) := ⟨_, rfl⟩
  have η0 : 0 < η := hη ▸ by positivity
  have more : B * (2 ^ (r + 1) * (r + 2) * ε) ≤ η := by rw [hη]; gcongr; exact le_add_of_nonneg_right C0
  have most : F * η ≤ δ := by grw [← large, ← D₂, hη]; exact le_of_eq (by ring)
  have less' := more.trans ((le_mul_of_one_le_left η0.le F1).trans most)
  replace le : ε ≤ δ := le.trans ((le_mul_of_one_le_left (by positivity) B1).trans large)
  have i (q) := (twist_iso ((Λ q).period (First.rowsOf has) period) eq).some
  choose Q' other equal thick using fun z => @turn ⟨⟨l.A, ⟨L z⟩⟩, l.moves, h, am, l.κ⟩ ‹_› _ (Q₀ z) (Q z) η y t (p + s) κ sub
    ⟨fun y m => ((small ((reach_pos r).trans_le long) (by omega)).1 y m).mono (Split.nef_of (l.A.nef.smul_mem (r := (breadth r : ℝ)⁻¹) (by positivity) less)), suits.1.2⟩ only spares
    (First.away_twist (First.away_lift (Λ z) _) b) η0 (near_iso (early z) (.refl _) more) (fun 𝔹 _ _ step a m => (Robustness.Hodge.koszulHomologyLength_twist ..).trans_le
      ((@flaw l 𝔹 ‹_› (L z) _ _ _ _ (Λ z) ⟨small J0 (by omega), suits.2, suits.3⟩ S has (a + b) ε fun k u q v => (congrArg _ (by abel)).trans_le
        (far (x := k • l.h + a + q • 𝔹.h) (k := k + breadth r + q * breadth r) (((((Dom.refl l.ample.nef).mono less).smul k.cast_nonneg).add m |>.add (Dom.smul step q.cast_nonneg)).congr
          (by module) (by module)) (by have := Nat.mul_le_mul_right (breadth r) v; omega)).1).trans
        (by grw [hη, ← B1, one_mul]; gcongr; exact le_add_of_nonneg_left (by positivity)))) test (near_iso (near_short (target z) long) (i z) more) (fun p m E => (any _ p m E).1) short.nef under
  replace rows := rungs ray
  replace room (y m) := And.intro (tiny.2 y m) (room y m)
  have inside {a} (m : a ∈ window κ (p + s) (reach r)) := add_mem (window_nef short.nef room m).1 (cv _ centre)
  have lim := ((((tendsto_gauge (First.has_tw am has' (b + 0 • y.g - o • h))).const_mul B).const_mul F).const_mul (cost r 3)).const_mul G
  simp only [mul_zero] at lim
  refine (test'.eventually (𝓕 := atTop) (U := fun q => (U q).twist c) (M := fun q => (First.module (Λ q) (First.rowsOf has)).twist c) l.moves short tiny one (pos.trans_le le) onto
    (fun q => (f q).casts down.1 (finite q · · |>.1) (cv _ centre) short.nef room (fun k m => first q _ (rows k m)) ((div_le_self pos.le one).trans le)) (fun a m => alike.le _ (inside m))
    (fun a b s m => ?_) (fun q => (u q).casts down.2.1 (alike.finite q) (cv _ centre) short.nef room (fun k m => second q _ (rows k m)) le) (fun q => near_iso (other q) (i q).symm most)
    ⟨_, lim, fun a => (numbers r).N * ∑ k ∈ Icc 1 (numbers r).N, |Frame.irreg S (k • l.h + (a + c))| + ν ((FormsAsCovers.Shear.tw _ _ (a + c)).obj S)⟩ β fun q => ⟨fun θ m => ?_, fun a =>
      sub_le_iff_le_add.1 (le_of_abs_le (First.len_lift (Λ q) l.ample has (a := a + c) fun k m =>
        (le_abs_self _).trans (single_le_sum (f := fun k : ℕ => |Frame.irreg S (k • l.h + (a + c))|) (fun _ _ => abs_nonneg _) m)))⟩).mono fun q key M E cast round hold => ?_
  · filter_upwards [eventually_all.2 fun i => CountableRowsSections.row ((a i).1 + c), eventually_all.2 fun j => CountableRowsSections.row ((b j).1 + c), eventually_all.2 fun i => eventually_all.2 fun j => CountableRowsSections.sec (s i j)] with q x y z
    exact alike.same q (fun i => ⟨inside (a i).2, x i⟩) (fun j => ⟨inside (b j).2, y j⟩) (by simpa using m) z
  · rw [Kind.gauge, (sub (L q)).2.2]
    exact ((any _ _ short.nef _).2 under θ m).trans (mul_le_mul_of_nonneg_left ((thick q θ m).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (thin q θ m) (zero_le_one.trans F1)) (cost_twist_constant_pos ..).le)) G0)
  have a := abs_le.1 (worth (M := (coh 0 S).twist c) (casts le) (near_iso (near_short (source q) long) (.refl _) less'))
  have b := abs_le.1 (key cast round hold)
  replace close := abs_le.1 ((close q).trans less'); replace equal := abs_le.1 ((equal q).trans most)
  exact abs_le.2 ⟨by linarith only [a.1, b.1, close.1, equal.1], by linarith only [a.2, b.2, close.2, equal.2]⟩

end FormsAsCovers.Summit.Prime.Lift
