import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.NestedRows
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.ConesCommute

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Inner
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology QuaternionForms Hodge Set
open Grand.Limit (Divisors IsConvex)
open Language.Thick (coh)
open scoped ENNReal

open Limits GenericFibreTheory.Rational
open Grand.GradedComplexes hiding mulFormComplexMap
open FormsAsCovers.Shear (tw twAdd twZero)
open FormsAsCovers.Tests.Mods hiding tw twAdd twZero

theorem kills_res {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
    {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {y : Form 𝒜} {E : 𝔸.Large R} (k : Kills y (𝟙 E)) (z : Form 𝒜) : Kills y (𝟙 (Descent.cone (E.times z.cen z.g))) := by
  have strict {E : 𝔸.Large R} {K} (i : E ≅ (𝔸.Q R).obj K) : Kills y (𝟙 E) ↔ (𝔸.Q R).map (mulFormComplexMap₂ y K) = 0 :=
    kills_id.trans ((Preadditive.IsIso.comp_right_eq_zero ..).symm.trans ((Eq.congr_left (Strict.toTwist (x := y.cen) (a := y.g) i)).trans (Preadditive.IsIso.comp_left_eq_zero ..)))
  rw [strict E.complexIso] at k
  rw [strict (timesCone z E.complexIso)]
  generalize E.cx = K at k
  let T := Operation.cone 𝔸 (toTwistF 𝒜 (ModuleCat.{0} R) z.cen z.g)
  have n {K L} (f : K ⟶ L) := NatIso.naturality_1 (Localization.fac (W := weak 𝔸 R) (T.F ⋙ 𝔸.Q R) (fun _ _ f h => T.weak f h) (𝔸.Q R)) f
  have zero : (𝔸.Q R).map (T.F.map (mulFormComplexMap₂ y K)) = 0 := by
    rw [← Functor.comp_map, ← n, Functor.comp_map, k, ← (𝔸.Q R).map_zero, ← Functor.comp_map, n, Functor.map_zero]
  have e := cone_natural (mulFormComplexMap₂ z K) (mulFormComplexMap₂ y) (fun _ _ _ _ u => ((toTwistF 𝒜 _ y.cen y.g).naturality u).symm) (mulFormComplexMap₂_comm y _)
  have m := CochainComplex.mappingCone.map_comp _ _ _ _ _ (mulFormComplexMap₂_comm z (mulFormComplexMap₂ y K)).symm (𝟙 _) _ ((times_twistComm z y.g K).1.trans (Category.id_comp _).symm)
  simp only [Category.comp_id, (times_twistComm y z.g K).2] at m
  rw [(Iso.eq_comp_inv _).2 (e.trans m), Functor.map_comp, Functor.map_comp]
  exact ((zero =≫ _) =≫ _).trans (by simp only [zero_comp])

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {𝒰 : Ultrafilter ι} {C : ι → Cover X} {Z : ∀ i, Set (Form ((C i).Y.all.deg (C i).H))}

theorem deeply_twist {h α : ∀ i, Deg (C i).H} {Q : ∀ i, (C i).Cx} {k : ℝ} (deep : HasDeepSizeBound 𝒰 h Q) (dom : ∀ᶠ i in 𝒰, h i ∈ (C i).A.nef ∧ Dom (C i).A (k • h i) (α i)) :
    HasDeepSizeBound 𝒰 h fun i => (tw _ _ (α i)).obj (Q i) := by
  refine deep.under (K := cost d k) (dom.mono fun _ => And.left) (dom.mono fun i ⟨n, e⟩ => ⟨(cost_twist_constant_pos ..).le, ?_⟩)
  rintro _ (_ | ⟨s, p⟩)
  · exact size_tw n e _
  dsimp only
  grw [size_tw n e, loss_tw n e]; linarith

section
variable {C : Cover X} {E F G : C.Cx} {h h' : Deg C.H}

def Stout (h : Deg C.H) (E : C.Cx) : Prop := Tendsto (thinOf h · E) (𝓝[>] 0) (𝓝 0)

theorem stout_iff : Stout h E ↔ HasDeepSizeBound (Y := fun _ => C.Y) (pure () : Ultrafilter Unit).1 (fun _ => h) fun _ => E := by
  refine ⟨fun k ε p => (k.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (size h E))).eventually_le_const (by simpa), fun k => tendsto_order.2 ⟨?_, ?_⟩⟩
  exacts [fun _ l => .of_forall fun _ => l.trans_le (thin_nonneg ..), fun _ p => (k.thin (half_pos p)).mono fun _ l => lt_of_le_of_lt l (half_lt_self p)]

namespace Stout
variable (s : Stout h E)
include s

theorem change (am : IsAmple C.A h) (n : h' ∈ C.A.nef) : Stout h' E :=
  let ⟨_, p, e⟩ := ((eventually_gt_atTop 0).and (eventually_dominates am n)).exists
  stout_iff.2 ((stout_iff.1 s).change p (.of_forall fun _ => ⟨am.nef, e⟩))

theorem twist (am : IsAmple C.A h) (g : Deg C.H) : Stout h ((tw _ _ g).obj E : C.Cx) :=
  let ⟨c, (k : Dom C.A (c • (convex P).polar C.H) g)⟩ := g.2
  let ⟨_, e⟩ := (eventually_dominates am k.nef).exists
  stout_iff.2 (deeply_twist (C := fun _ => C) (stout_iff.1 s) (.of_forall fun _ => ⟨am.nef, e.trans k⟩))

theorem iso (e : E ≅ F) : Stout h F := Tendsto.congr (fun _ => (isSize_thin ..).iso e) s

theorem ext₃ (e : IsExt E F G) (k : Stout h F) : Stout h G := squeeze_zero (fun _ => thin_nonneg ..) (fun _ => (isSize_thin ..).le₃ e) (by simpa using Tendsto.add s k)

end Stout
end

section
variable {i : ι} {E F : (C i).Cx} {h : Deg (C i).H} {t : (C i).Cx → ℝ}

theorem has_iff (am : IsAmple (C i).A h) : (kind (Z i)).Has h E ↔ Stout (C i).p E ∧ ∀ y ∈ Z i, Kills y (𝟙 E.obj) :=
  ⟨fun k => ⟨Stout.change k.1 am (C i).ample.nef, fun y m => kills_id.2 (congrArg (·.hom) (k.2 y m))⟩,
    fun k => ⟨k.1.change (C i).ample am.nef, fun y m => ObjectProperty.hom_ext _ (kills_id.1 (k.2 y m)), nofun⟩⟩

theorem member_iff (am : IsAmple (C i).A h) : (kind (Z i)).Has h E ↔ Member C Z i E := (has_iff am).trans (has_iff (C i).ample).symm

namespace Member
variable (m : Member C Z i E)
include m

theorem of (a : Stout (C i).p E → Stout (C i).p F) (b : ∀ y, Kills y (𝟙 E.obj) → Kills y (𝟙 F.obj)) : Member C Z i F :=
  (has_iff (C i).ample).2 (((has_iff (C i).ample).1 m).imp a fun k y m => b y (k y m))

theorem twist (g) : Member C Z i ((tw _ _ g).obj E) := of m (·.twist (C i).ample g) fun _ => kills_twist_obj.2

theorem cone (y) : Member C Z i (res y E) := of m (fun k => k.ext₃ (ext_res y E) (k.twist (C i).ample _)) fun _ k => kills_res k y

theorem adds (add : (kind (Z i)).IsAdditive (C i).p t) (e : E ≅ F) : t E = t F := by
  have z := isZero_zero ((C i).Cx)
  have n := of m (·.iso e) fun _ => kills_iso ((isFin _).ι.mapIso e)
  have ext := (IsExt.biprod E _).of_iso (.refl _) ((isoBiprodZero z).symm ≪≫ e) (.refl _)
  have o := of m (fun k => k.ext₃ ext (k.iso e)) fun _ _ => ((isFin _).ι.map_isZero z).eq_of_src ..
  linarith [add ext m n o, add ((IsExt.biprod _ _).of_iso (.refl _) (isoBiprodZero z).symm (.refl _)) o o o]

theorem poly (add : (kind (Z i)).IsAdditive (C i).p t) {l} (c : Covers l E.obj) (deg : ∀ y ∈ l, y.g = h) (a) :
    (fwdDiff 1)^[l.length] (fun j : ℕ => t ((tw _ _ (a + j • h)).obj E)) = 0 := by
  induction l generalizing E with
  | nil =>
    funext j
    have z := (tw _ _ (a + j • h)).map_isZero (IsZero.of_full_of_faithful_of_isZero (isFin _).ι E c.isZero)
    exact left_eq_add.1 (add ((IsExt.biprod _ _).of_iso (.refl _) (isoBiprodZero z).symm (.refl _)) (twist m (a + j • h)) (twist m (a + j • h)) (twist m (a + j • h)))
  | cons y l ih =>
    obtain ⟨rfl, deg⟩ := List.forall_mem_cons.1 deg
    rw [List.length_cons, Function.iterate_succ_apply,
      ← ih (cone m y) (c.tail (fun _ n => nil_cone' n _) (nil_of_pow (n := 2) (nil_of_kills (sq y ▸ kills_cone ..)))) deg]
    refine congrArg _ (funext fun j => ?_)
    rw [fwdDiff, ← adds (twist (twist m y.g) (a + j • y.g)) add (twAdd (by module) E),
      add ((ext_res y E).map (tw _ _ (a + j • y.g))) (twist m _) (twist (twist m _) _) (twist (cone m y) _), add_sub_cancel_left]

end Member
end

variable {h α : ∀ i, Deg (C i).H} {t : ∀ i, (C i).Cx → ℝ} {Q : ∀ i, (C i).Cx} {k m ξ : ℝ}

irreducible_def turnCostConst (d : ℕ) : ℝ := 8 * 2 ^ (d + 1) * (cost d (2 * d + 3) + 1) * 2

theorem turnCostConst_pos (d) : 0 < turnCostConst d := by have := cost_twist_constant_pos d (2 * d + 3); rw [turnCostConst_def]; positivity

theorem IsTest.twist (test : IsTest 𝒰 C Z h t) (deep : HasDeepSizeBound 𝒰 h Q) (pos : 0 < ξ) (one : ξ ≤ 1) (m1 : 1 ≤ m)
    (l : ∀ᶠ i in 𝒰, Member C Z i (Q i) ∧ size (h i) (Q i) ≤ m ∧ h i ∈ (C i).A.nef ∧ Dom (C i).A (ξ • h i) (α i)) :
    ∀ᶠ i in 𝒰, |t i ((tw _ _ (α i)).obj (Q i)) - t i (Q i)| ≤ turnCostConst d * m * ξ := by
  obtain ⟨n, n0, lo, hi⟩ : ∃ n > (0 : ℕ), n * ξ ≤ 1 ∧ 1 ≤ (n + 1) * ξ :=
    ⟨⌊1 / ξ⌋₊, Nat.floor_pos.2 (one_le_one_div pos one), (le_div_iff₀ pos).1 (Nat.floor_le (by positivity)), (div_le_iff₀ pos).1 (Nat.lt_floor_add_one _).le⟩
  have c0 := cost_twist_constant_pos d (2 * d + 3)
  have key {α : ∀ i, Deg (C i).H} (dom : ∀ᶠ i in 𝒰, Dom (C i).A (ξ • h i) (α i)) :
      ∀ᶠ i in 𝒰, |t i ((tw _ _ (ξ • h i)).obj (Q i)) - t i ((tw _ _ (α i)).obj (Q i))| ≤ turnCostConst d * m * ξ / 2 := by
    have bound j (le : j ∈ Iic ((d + 1) * n)) : ∀ᶠ i in 𝒰, |t i ((tw _ _ (α i + j • (ξ • h i - α i))).obj (Q i))| ≤ (cost d (2 * d + 3) + 1) * m := by
      replace le : (j : ℝ) ≤ (d + 1) * n := mod_cast le
      have e : ∀ᶠ i in 𝒰, h i ∈ (C i).A.nef ∧ Dom (C i).A ((2 * d + 3 : ℝ) • h i) (α i + j • (ξ • h i - α i)) := (l.and dom).mono fun i ⟨l, e⟩ => ⟨l.2.2.1,
        Dom.of_le (x := ξ + 2 * (j * ξ)) l.2.2.1 (e.add (((Dom.refl e.nef).sub e).smul j.cast_nonneg)).congr (by grw [le, mul_assoc, lo]; linarith)⟩
      filter_upwards [l, e, test.norm (deeply_twist deep e) (l.mono fun _ l => Member.twist l.1 _) 1 one_pos] with i l e b
      grw [b, size_tw e.1 e.2, l.2.1]; linarith
    filter_upwards [l, dom, test.add, (finite_Iic _).eventually_all.2 bound] with i l e add bound
    obtain ⟨s, deg, no⟩ := (C i).A.sections e.2
    have p := Member.poly l.1 add (covers_ofFn no _) (List.forall_mem_ofFn_iff.2 deg) (α i)
    rw [List.length_ofFn] at p
    have k := Labels.abs_step_le n0 _ p bound
    rw [one_smul, zero_smul, add_zero, add_sub_cancel, abs_mul, Nat.abs_cast] at k
    have : 1 ≤ 2 * ξ * n := by nlinarith only [hi, pos, Nat.one_le_cast (α := ℝ).2 n0]
    refine (le_mul_of_one_le_left (abs_nonneg _) this).trans ?_
    grw [mul_assoc, k, turnCostConst_def]
    generalize cost d (2 * d + 3) = c at c0
    rw [← sub_nonneg]; ring_nf; positivity
  filter_upwards [l, test.add, key (l.mono fun _ l => l.2.2.2), key (α := fun _ => 0) (l.mono fun _ l => .zero l.2.2.2.nef)] with i l add a b
  rw [Member.adds l.1 add (twZero rfl _).symm, abs_le]
  constructor <;> linarith [abs_le.1 a, abs_le.1 b]

end FormsAsCovers.Summit.Robustness.Inner
