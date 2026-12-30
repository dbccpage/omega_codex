import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.DeepTermRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.AgreementViaThirdModule

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Generic Finset Robustness.Ranks GenericFibreTheory.Rational
open Language.Thick (coh)
open Transport.Frame (rowModuleFunctor)
open FormsAsCovers.Shear (tw)
open Split (nef_of)
open scoped NNReal

section

variable {G B S R L : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r N K : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r}
  (A : Rich 𝔸) [Ring R] [Algebra ℚ R] [BigLength R] [Ring L] [Algebra ℚ L] [BigLength L] (κ : Kind 𝒜) (h : G) {a b c g : G} {ε η : ℝ} {Ω : Set G} {V V' : GrMod 𝒜 (ModuleCat.{0} R)}

def RoundingTestNear (V : GrMod 𝒜 (ModuleCat.{0} R)) (t : 𝔸.Mod R → ℝ) (η v e : ℝ) : Prop :=
  ∀ ⦃M E⦄, Casts V ((rowModuleFunctor _ _).obj M) κ h (reach r) η → Generic.IsNear κ h (reach r) M E η → |t E - v| ≤ e

def Lifter.Doubles {κ T ν} (Λ : Lifter (𝔸 := 𝔸) (R := R) T κ g N ν L) (κ₀ : Kind 𝒜) (t : 𝔸.Mod L → ℝ) (θ : 𝔸.Mod R → ℝ) (K o w : ℕ) (C : ℝ) : Prop :=
  ∀ {S : 𝔸.Mod R} {J : (Away R κ).FullSubcategory} (p : coh 0 S ⟶ J.obj) [Epi p] {η}, 0 < η → κ₀.Has h S → (∀ c, Dom A ((w : ℝ) • h) c → Frame.irreg S c ≤ η ∧ ∀ j < 0, S.obj.hl c j = 0) →
    Split.IsEven A J.obj {c | Dom A ((w : ℝ) • h) c} η → ∃ V Q, Generic.IsNear κ h K (J.obj.twist (o • h)) V (C * η) ∧
      Generic.IsNear κ h K ((First.module Λ J).twist (o • h)) Q (C * η) ∧ |t Q - θ V| ≤ C * η ∧ κ.Under h (C • (κ.gauge h · S)) Q

variable {A κ h}

variable (A) in
def IsLower (W : Set G) : Prop := ∀ a ∈ W, ∀ b ∈ A.nef, a - b ∈ A.nef → b ∈ W

theorem window_nef (nef : h ∈ A.nef) (tiny : ∀ y ∈ κ.unit, y.g ∈ A.nef ∧ h - y.g ∈ A.nef) : a ∈ window κ h K → a ∈ A.nef ∧ ∃ n ∈ Icc 1 K, n • h - a ∈ A.nef := by
  rintro ⟨n, m, rfl | ⟨y, u, rfl⟩⟩; exact ⟨nsmul_mem nef n, n, m, by simp⟩
  exact ⟨nef_of (add_mem (nef_sub nef (mem_Icc.1 m).1) (tiny y u).2), n, m, nef_of (tiny y u).1⟩

theorem _root_.FormsAsCovers.Summit.Generic.Shadow.casts {W} (u : Shadow V V' W) (down : IsLower A W) (fin : ∀ a ∈ A.nef, elen (V.obj a) ≠ ⊤) (cv : c ∈ A.nef) (nef : h ∈ A.nef)
    (tiny : ∀ y ∈ κ.unit, y.g ∈ A.nef ∧ h - y.g ∈ A.nef) (k : ∀ n ∈ Icc 1 K, ∃ m, error (u.app ⟨n • h + c, m⟩) ≤ ε) (le : ε ≤ η) : Casts (V.twist c) (V'.twist c) κ h K η :=
  have mem (a : window κ h K) : a + c ∈ W := let ⟨p, n, m, l⟩ := window_nef nef tiny a.2; down _ (k n m).1 _ (add_mem p cv) (nef_of l)
  ⟨fun m => fin _ (add_mem (window_nef nef tiny m).1 cv), ⟨fun a => u.app ⟨_, mem a⟩, fun a b _ m => u.comm ⟨_, mem a⟩ ⟨_, mem b⟩ (by simpa using m)⟩, fun n m => (k n m).2.trans le⟩

variable (𝔸 κ) in
def Implies (κ' : Kind 𝒜) : Prop := ∀ (L : Type) [Ring L] [Algebra ℚ L] [BigLength L], (∀ M, Away L κ M → Away L κ' M) ∧ (∀ h (E : 𝔸.Mod L), κ.Has h E → κ'.Has h E) ∧ κ'.U = κ.U

theorem near_iso {M M' : GrMod 𝒜 (Spaces R)} {Q : 𝔸.Mod R} (k : Generic.IsNear κ h K M Q ε) (i : M ≅ M') (l : ε ≤ η) : Generic.IsNear κ h K M' Q η :=
  ⟨k.1, (k.2.symm.iso i).symm.mono l, fun n m => (k.3 n m).trans l⟩

theorem away_period {M : GrMod 𝒜 (Spaces R)} (away : Away R κ M) {y} (unit : y ∈ κ.unit) (j : ℕ) : Nonempty (M ≅ M.twist (j • y.g)) := by
  refine ⟨Axes.Hom.isoMk' (fun g => @asIso _ _ _ _ _ (isIso_pow (M := M) (a := g) (y := y) (j := j) (fun i _ => ?_) rfl)) fun g k x m => ?_⟩
  · have := away (g + i • y.g + y.g) y unit; rwa [add_sub_cancel_right] at this
  exact (Split.act_then (M := M) m _).trans ((congrArg _ (Subring.mem_center_iff.1 (y.cen ^ j).2 x).symm).trans
    (Split.act_then (M := M) (by rw [add_sub_cancel_left]; exact SetLike.pow_mem_graded j y.mem) x).symm)

theorem twist_iso {M : GrMod 𝒜 (Spaces R)} {j} (i : M ≅ M.twist j) (e : a + b = c + j) : Nonempty (M.twist c ≅ (M.twist b).twist a) := by
  have eq (g) : g + c + j = g + a + b := by rw [add_assoc, add_assoc, e]
  have cast {a a' b b'} (p : a = a') (q : b = b') (x) : M.act a b x ≫ eqToHom (congrArg M.obj q) = eqToHom (congrArg M.obj p) ≫ M.act a' b' x := by subst p q; simp
  exact ⟨(GrMod.twistF _ _ c).mapIso i ≪≫ Axes.Hom.isoMk' (fun g => eqToIso (congrArg M.obj (eq g))) fun g k x _ => cast (eq g) (eq k) x⟩

def Lifter.period {T ν j} (Λ : Lifter (𝔸 := 𝔸) (R := R) T κ g N ν L) (J : (Away R κ).FullSubcategory) (i : J.obj ≅ J.obj.twist j) : First.module Λ J ≅ (First.module Λ J).twist j :=
  (First.lift Λ).mapIso (ObjectProperty.isoMk (Y := First.twist J j) _ i) ≪≫ First.liftTwist Λ J j

set_option maxHeartbeats 800000 in
theorem Lifter.Doubles.centre {T ν} {Λ : Lifter (𝔸 := 𝔸) (R := R) T κ g N ν L} {κ₀ t θ J o w C} (k : Λ.Doubles A h κ₀ t θ J o w C) (am : IsAmple A h) {S : 𝔸.Mod R} (has₀ : κ₀.Has h S) (has : κ.Has g S)
    {j : G} (i : coh 0 S ≅ (coh 0 S).twist j) (pos : 0 < ε) (le : o + (r + 3) * w ≤ K) (reg : ∀ x, Dom A ((K : ℝ) • h) x → Frame.irreg S (x + (c + j)) ≤ ε ∧ ∀ i < 0, S.obj.hl (x + (c + j)) i = 0) :
    letI η := C * (2 ^ (r + 1) * (r + 2) * ε)
    ∃ V Q, Generic.IsNear κ h J ((coh 0 S).twist c) V η ∧ Generic.IsNear κ h J ((First.module Λ (First.rowsOf has)).twist c) Q η ∧ |t Q - θ V| ≤ η ∧
      κ.Under h (C • (κ.gauge h · ((tw _ _ (c + j - o • h)).obj S))) Q := by
  have eq := add_sub_cancel (o • h) (c + j)
  generalize c + j - o • h = b at eq ⊢
  replace reg {x} {n : ℕ} (m : Dom A ((n : ℝ) • h) x) (l : n ≤ (r + 3) * w) : Frame.irreg S (x + b) ≤ ε ∧ ∀ i < 0, S.obj.hl (x + b) i = 0 := by
    simpa only [← eq, ← add_assoc, sub_add_cancel] using reg (x - o • h) (((m.add (Dom.refl (A.nef.smul_mem o.cast_nonneg am.nef)).neg).congr (add_smul ..).symm (by module)).of_le am.nef
      (by norm_cast; omega))
  obtain ⟨V, Q, x, z, l⟩ := k (J := First.twist (First.rowsOf has) b) (First.cohTw S b).hom (η := 2 ^ (r + 1) * (r + 2) * ε) (by positivity) (First.has_tw am has₀ b) (fun a m =>
    have k := reg m (Nat.le_mul_of_pos_left _ (by omega))
    ⟨(Frame.irreg_tw ..).trans_le (k.1.trans (le_mul_of_one_le_left pos.le (mod_cast Nat.succ_le_of_lt (by positivity)))), fun i l => by
      rw [← k.2 i l, cohomologyLength_eq, cohomologyLength_eq]; exact congrArg _ (len_congr ((GrMod.eval _ _ a).mapIso (Rate.Fast.rows_tw i b S).some))⟩)
    fun 𝔹 _ _ n a m => (Robustness.Hodge.koszulHomologyLength_twist ..).trans_le (defect_coh_le_of_irreg_le fun k l => add_right_comm a .. ▸ (reg (x := a + k • 𝔹.h) (n := (k + 1) * w)
      ((Dom.add m (Dom.smul n k.cast_nonneg)).congr (by module) (by module)) (Nat.mul_le_mul_right _ (by omega))).1)
  exact ⟨V, Q, near_iso x (twist_iso i eq).some.symm le_rfl,
    near_iso z ((GrMod.twistF _ _ _).mapIso (First.liftTwist Λ _ b) ≪≫ (twist_iso (Λ.period (First.rowsOf has) i) eq).some.symm) le_rfl, l⟩

variable (A κ h) in
structure IsUnitTest (t : Generic.Test 𝔸) : Prop where
  natural : Generic.IsNatural A κ h t
  le {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : 𝔸.Mod R} : κ.Has h E → |t E| ≤ size h E

set_option maxHeartbeats 800000 in
theorem IsUnitTest.agree [HasStandard 𝔸] {t} (k : IsUnitTest A κ h t) (moves : Rate.Moves 𝒜 .univ) (am : IsAmple A h) (small : κ.Small A ((reach r : ℝ)⁻¹ • h)) {n : ℝ≥0} (one : 1 ≤ n)
    (pos : 0 < η) {U : GrMod 𝒜 (ModuleCat.{0} L)} {M Q} (onto : IsOnto V κ h (reach r)) (x : Casts V V' κ h (reach r) η) (fin : ∀ a ∈ window κ h (reach r), elen (V'.obj a) ≠ ⊤)
    (same : ∀ {α β : Type} [Fintype α] [Fintype β] (a : α → window κ h (reach r)) (b : β → window κ h (reach r)) (s : α → β → B), (∀ i j, s i j ∈ 𝒜 (b j - a i)) →
      n * Grand.ParametrisedFamilies.gauge _ (matrix V' (a · |>.1) (b · |>.1) s).range ⊥ = Grand.ParametrisedFamilies.gauge _ (matrix U (a · |>.1) (b · |>.1) s).range ⊥)
    (y : Casts U ((rowModuleFunctor _ _).obj M) κ h (reach r) η) (near : Generic.IsNear κ h (reach r) M Q η) : RoundingTestNear κ h V (n * t ·) η (t Q) ((Generic.Scale.slack r * n + 1) * η) := fun M' E z near' => by
  obtain ⟨𝒰⟩ : Nonempty (Ultrafilter Unit) := inferInstance
  let D : Generic.Scale Unit A := ⟨𝒰, fun _ => h, fun _ => κ, t, moves, fun _ => am, fun _ => small, fun _ => k.1, by
    intro _ _ _ p; filter_upwards with _ _ _ _ _ _ c has _; exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (k.2 has) c.2) p.le⟩
  have lim {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {Q : 𝔸.Mod R} (k : κ.Has h Q) : Tendsto (κ.gauge h · Q) (𝓝[>] 0) (𝓝 0) := by
    simpa using! k.thick.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (size h Q))
  replace lim : Tendsto (fun θ => n * κ.gauge h θ E + κ.gauge h θ Q) (𝓝[>] 0) (𝓝 0) := by simpa using ((lim near'.1).const_mul (n : ℝ)).add (lim near.1)
  let F : Bool → Frame.Case r := Bool.rec ⟨A, ⟨R⟩⟩ ⟨A, ⟨L⟩⟩
  have bounded {c : ℝ≥0} {x : ENNReal} (f : x ≠ ⊤) : ∃ m : ℝ≥0, ∀ᶠ _ : Unit in (pure () : Ultrafilter Unit), c * x ≤ m :=
    ⟨_, .of_forall fun _ => (ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.coe_ne_top f)).ge⟩
  obtain ⟨_, key⟩ := (D.agree_third (ω := fun _ θ => n * κ.gauge h θ E + κ.gauge h θ Q) (η := n * η)
    ⟨fun _ _ m => add_nonneg (mul_nonneg n.2 (Kind.gauge_nonneg m.1)) (Kind.gauge_nonneg m.1), fun _ p => (lim.eventually_le_const p).mono fun _ l => .of_forall fun _ => l⟩
    pos (by positivity)).exists
  replace key := eventually_pure.1 (key (U := pure ()) (R := fun k _ => (F k).c.R) (c := fun k _ => k.rec n 1)
    (M := fun k _ => k.rec M' M) (Q := fun k _ => k.rec E Q) (e := fun _ _ => η) (V := fun k _ => k.rec V' U) (Z := fun _ => V)
    ⟨Bool.rec (fun a m => bounded (fin a m)) fun _ m => bounded (y.1 m), fun a b s m => ⟨Grand.ParametrisedFamilies.gauge _ (matrix U (a · |>.1) (b · |>.1) s).range ⊥,
      ne_top_of_le_ne_top ((gauge_rows _).trans_ne (ENNReal.sum_ne_top.2 fun j _ => y.1 (b j).2)) (QuaternionForms.Gauge.mono _ le_top le_rfl),
      Bool.rec (tendsto_const_nhds.congr fun _ => (same a b s m).symm) (tendsto_const_nhds.congr fun _ => (one_mul _).symm)⟩⟩
    (fun _ _ => ⟨_, eventually_pure.2 le_rfl⟩) (fun _ => onto) (fun _ m => bounded (x.1 m)) (fun _ => ⟨x, z⟩) (fun _ => y)
    (Bool.rec (fun _ => ⟨near', le_rfl⟩) fun _ => ⟨near, mul_le_mul_of_nonneg_right one pos.le⟩)
    (Bool.rec (fun _ m _ => le_add_of_nonneg_right (Kind.gauge_nonneg m.1)) fun _ m _ => (one_mul _).trans_le (le_add_of_nonneg_left (mul_nonneg n.2 (Kind.gauge_nonneg m.1)))) lim)
  change |1 * t Q - n * t E| ≤ _ at key
  rw [one_mul, abs_sub_comm] at key; linarith only [key]

variable (G) in
structure Bounds where
  ω : ℝ → ℝ
  lim : Tendsto ω (𝓝[>] 0) (𝓝 0)
  size : G → ℝ

variable (κ h) in
def Bounds.Hold (β : Bounds G) (M : GrMod 𝒜 (Spaces R)) (E : 𝔸.Mod R) : Prop := κ.Under h β.ω E ∧ ∀ a, len (M.obj a) ≤ β.size a

variable (κ h) in
def Bounds.BoundedRoundingTestNear (β : Bounds G) (V : GrMod 𝒜 (ModuleCat.{0} R)) (t : 𝔸.Mod R → ℝ) (η v e : ℝ) : Prop :=
  ∀ ⦃M E⦄, Casts V ((rowModuleFunctor _ _).obj M) κ h (reach r) η → Generic.IsNear κ h (reach r) M E η → β.Hold κ h M E → |t E - v| ≤ e

theorem tendsto_gauge {Q : 𝔸.Mod R} (k : κ.Has h Q) : Tendsto (κ.gauge h · Q) (𝓝[>] 0) (𝓝 0) := by
  simpa using! k.thick.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (size h Q))

set_option maxHeartbeats 1600000 in
theorem IsUnitTest.eventually [HasStandard 𝔸] {t} (k : IsUnitTest A κ h t) (moves : Rate.Moves 𝒜 .univ) (am : IsAmple A h) (small : κ.Small A ((reach r : ℝ)⁻¹ • h)) {n : ℝ≥0} (one : 1 ≤ n)
    (pos : 0 < η) {ι : Type} {𝓕 : Filter ι} {L : ι → Type} [∀ q, Ring (L q)] [∀ q, Algebra ℚ (L q)] [∀ q, BigLength (L q)] {V V' : ι → GrMod 𝒜 (ModuleCat.{0} R)}
    {U : ∀ q, GrMod 𝒜 (ModuleCat.{0} (L q))} {M : ∀ q, GrMod 𝒜 (Spaces (L q))} {Q : ∀ q, 𝔸.Mod (L q)} (onto : ∀ q, IsOnto (V q) κ h (reach r)) (x : ∀ q, Casts (V q) (V' q) κ h (reach r) η)
    (fin : ∀ a ∈ window κ h (reach r), ∃ m : ℝ≥0, ∀ q, elen ((V q).obj a) ≤ m ∧ elen ((V' q).obj a) ≤ m)
    (same : ∀ {α β : Type} [Fintype α] [Fintype β] (a : α → window κ h (reach r)) (b : β → window κ h (reach r)) (s : α → β → B), (∀ i j, s i j ∈ 𝒜 (b j - a i)) →
      ∀ᶠ q in 𝓕, n * Grand.ParametrisedFamilies.gauge _ (matrix (V' q) (a · |>.1) (b · |>.1) s).range ⊥ = Grand.ParametrisedFamilies.gauge _ (matrix (U q) (a · |>.1) (b · |>.1) s).range ⊥)
    (y : ∀ q, Casts (U q) ((rowModuleFunctor _ _).obj (M q)) κ h (reach r) η) (near : ∀ q, Generic.IsNear κ h (reach r) (M q) (Q q) η) (γ β : Bounds G) (hold : ∀ q, γ.Hold κ h (M q) (Q q)) :
    ∀ᶠ q in 𝓕, β.BoundedRoundingTestNear κ h (V q) (n * t ·) η (t (Q q)) ((Generic.Scale.slack r * n + 1) * η) := by
  by_contra no
  let J := {q // ¬β.BoundedRoundingTestNear κ h (V q) (n * t ·) η (t (Q q)) ((Generic.Scale.slack r * n + 1) * η)}
  obtain ⟨𝒰, le⟩ := exists_ultrafilter_iff.2 (comap_neBot_iff_frequently.2 ((not_eventually.1 no).mono fun q k => ⟨(⟨q, k⟩ : J), rfl⟩) : (𝓕.comap Subtype.val).NeBot)
  replace le := tendsto_iff_comap.2 le
  choose M' E z near' hold' far using fun q : J => by simpa only [Bounds.BoundedRoundingTestNear, not_forall] using q.2
  let D : Generic.Scale J A := ⟨𝒰, fun _ => h, fun _ => κ, t, moves, fun _ => am, fun _ => small, fun _ => k.1, by
    intro _ _ _ p; filter_upwards with _ _ _ _ _ _ c has _; exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (k.2 has) c.2) p.le⟩
  have lim : Tendsto (fun θ => max (n * β.ω θ) |γ.ω θ|) (𝓝[>] 0) (𝓝 0) := by simpa using (β.lim.const_mul (n : ℝ)).max γ.lim.abs
  let F (k : Bool) (q : J) : Frame.Case r := k.rec ⟨A, ⟨R⟩⟩ ⟨A, ⟨L q⟩⟩
  have bounded (a m) : ∃ b : ℝ≥0, ∀ q, n * elen ((V q).obj a) ≤ b ∧ n * elen ((V' q).obj a) ≤ b :=
    let ⟨b, l⟩ := fin a m; ⟨n * b, fun q => (l q).imp (mul_le_mul_right · _) (mul_le_mul_right · _)⟩
  have row {R : Type} [Ring R] [BigLength R] (V : GrMod 𝒜 (ModuleCat.{0} R)) (a) : Grand.ParametrisedFamilies.gauge _ (matrix V (fun _ : Unit => a) (fun _ : Unit => a) 1).range ⊥ = elen (V.obj a) := by
    rw [LinearMap.range_eq_top.2 fun v => ⟨v, by ext; simp [Generic.matrix]⟩, gauge_rows, Fintype.sum_unique]
  obtain ⟨_, key⟩ := (D.agree_third (ω := fun _ θ => max (n * β.ω θ) |γ.ω θ|) (η := n * η)
    ⟨fun _ _ _ => by positivity, fun _ p => (lim.eventually_le_const p).mono fun _ l => .of_forall fun _ => l⟩ pos (by positivity)).exists
  obtain ⟨q, (key : |1 * t (Q q) - n * t (E q)| ≤ _)⟩ := (key (U := 𝒰) (R := fun k q => (F k q).c.R) (c := fun k _ => k.rec n 1) (M := fun k q => k.rec (M' q) (M q))
    (Q := fun k q => k.rec (E q) (Q q)) (e := fun _ _ => η) (V := fun k q => k.rec (V' q) (U q)) (Z := (V ·))
    ⟨Bool.rec (fun a m => (bounded a m).imp fun _ l => .of_forall fun q => (l q).2) fun a m => (bounded a m).imp fun _ l =>
      (le.eventually (same (fun _ : Unit => ⟨a, m⟩) (fun _ : Unit => ⟨a, m⟩) 1 fun _ _ => by simpa using SetLike.one_mem_graded 𝒜)).mono fun q e => by
        rw [row, row] at e; exact (one_mul _).trans_le (e.ge.trans (l q).2), fun a b s m => by
      choose top l using fun j => fin _ (b j).2
      have lim := tendsto_map.mono_right (𝒰.map fun q : J => n * Grand.ParametrisedFamilies.gauge _ (matrix (V' q) (a · |>.1) (b · |>.1) s).range ⊥).le_nhds_lim
      exact ⟨_, ne_top_of_le_ne_top (b := n * ∑ j, (top j : ENNReal)) (by simp [ENNReal.mul_eq_top]) (le_of_tendsto' lim fun q =>
        mul_le_mul_right ((QuaternionForms.Gauge.mono _ le_top le_rfl).trans ((gauge_rows _).trans_le (sum_le_sum fun j _ => (l j q).2))) _),
        Bool.rec lim (lim.congr' ((le.eventually (same a b s m)).mono fun _ e => e.trans (one_mul _).symm))⟩⟩
    (Bool.rec (fun a => ⟨_, .of_forall fun q => mul_le_mul_of_nonneg_left ((hold' q).2 a) n.2⟩) fun a => ⟨_, .of_forall fun q => (one_mul _).trans_le ((hold q).2 a)⟩) (onto ·)
    (fun a m => (bounded a m).imp fun _ l => .of_forall fun q => (l q).1) (fun q => ⟨x q, z q⟩) (y ·)
    (Bool.rec (fun q => ⟨near' q, le_rfl⟩) fun q => ⟨near q, mul_le_mul_of_nonneg_right one pos.le⟩)
    (Bool.rec (fun θ m q => le_max_of_le_left (mul_le_mul_of_nonneg_left ((hold' q).1 θ m) n.2)) fun θ m q => le_max_of_le_right ((one_mul _).trans_le (((hold q).1 θ m).trans (le_abs_self _))))
    lim).exists
  rw [one_mul, abs_sub_comm] at key; exact far q (by linarith only [key])

end

open GaussianFoundations.Laurent (OpField)
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Diagonal.PartialClassEmbedding (groundMap)

local notation "Cvx" => Grand.Limit.IsConvex

variable {P F L : Type} [Divisors P] [OpField F] [Algebra ℚ F] [Ring L] [BigLength L] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {n : Deg H → ℕ}
  {z W g h top : Deg H} {V M : GrMod (Y.all.deg H) (ModuleCat.{0} Fᵐᵒᵖ)} {Ω : Set (Deg H)}

def _root_.FormsAsCovers.Summit.Generic.Shadow.ground (u : Shadow V M Ω) : Shadow ((groundMap Y H).res V) ((groundMap Y H).res M) Ω := ⟨u.app, fun a b _ m => by
  rw [GrMod.restrict_act _ _ (groundMap Y H).alg_mem _ m, GrMod.restrict_act _ _ (groundMap Y H).alg_mem _ m]; exact u.comm a b ((groundMap Y H).alg_mem _ _ m)⟩

def groundPeriod {M : GrMod (Y.all.deg H) (Spaces Fᵐᵒᵖ)} (e : M ≅ M.twist g) : (groundMap Y H).res M ≅ ((groundMap Y H).res M).twist g :=
  Axes.Hom.isoMk' (fun a => (GrMod.eval _ _ a).mapIso e) fun a b _ m => (GrMod.restrict_act _ _ (groundMap Y H).alg_mem M m =≫ _).trans ((e.hom.comm a b _).trans
    (_ ≫= (GrMod.restrict_act _ _ (groundMap Y H).alg_mem M (a := a + g) (b := b + g) (by simpa using m)).symm))

theorem length_cone_module (Γ : Weak.Cone F Y n) {a : Deg H} (p : Cvx a.1) : elen (Γ.module.obj a) = .ofReal (QuaternionForms.Mx.rk (Γ.act a a 1)) :=
  (elen_eq_top_bot _).trans ((gauge_eq ..).trans ((Rk_map _ (Γ.val_injective p) ⊤).trans (by rw [Submodule.map_top, Γ.range_val, Rk_img])))

set_option maxHeartbeats 1600000 in
theorem exists_casts {Γ : Weak.Cone F Y n} {Δ : Weak.Cone F X.self n} {f : F →+* F} (k : Fits X z W g) {b b' : ℕ}
    (same : ∀ a b s, (Δ.act a b s).map f = Γ.act a b (Diagonal.PartialClassEmbedding.ground Y s))
    (pz : 0 ≤ z.1) (pW : 0 ≤ W.1) (deep : b ≤ b') (am : IsAmple (Y.all.rich H) h) {Q : (Y.all.axes H).Mod Fᵐᵒᵖ} (has : (kind Y z (b • W)).Has h Q)
    (v : Shadow Γ.module ((rowModuleFunctor _ _).obj (coh 0 Q)) {c | Cvx c.1 ∧ top - c ∈ (Y.all.rich H).nef}) :
    ∃ (E : (X.self.all.axes H).Mod Fᵐᵒᵖ) (has : (kind X.self z (b' • W)).Has g E)
      (w : Shadow ((groundMap Y H).res Γ.module) ((rowModuleFunctor _ _).obj (coh 0 E)) {c | Cvx c.1 ∧ top - c ∈ (Y.all.rich H).nef}), (kind X.self z (b • W)).Has h E ∧
      (∀ j, (coh 0 Q ≅ (coh 0 Q).twist j) → Nonempty (coh 0 E ≅ (coh 0 E).twist j)) ∧
      (∀ a, Frame.irreg E a = Frame.irreg Q a ∧ ∀ i, E.obj.hl a i = Q.obj.hl a i) ∧ (∀ a, error (w.app a) = error (v.app a)) ∧
      ∀ {L : Type} [Ring L] [BigLength L] {τ N ν} {Λ : Lifter (𝔸 := X.self.all.axes H) (R := Fᵐᵒᵖ) τ (kind X.self z (b' • W)) g N ν L} (S : Sketch Δ f k Λ),
        ∃ u : Shadow S.V ((rowModuleFunctor _ _).obj (First.module Λ (First.rowsOf has))) (k.under top), ∀ {a : Deg H} {ε}, Cvx a.1 →
        (∀ n ∈ Icc 1 N, Frame.irreg Q (n • g + a) ≤ ε) → (∀ t ∈ [low k.support, high k.support], ∃ m, error (v.app ⟨t + a, m⟩) ≤ ε) → ∃ m, error (u.app ⟨a, m⟩) ≤ 6 * ε := by
  have has' : (kind X.self z (b' • W)).Has g ((groundProper Y).cx (Tests.Space.polar H).2 Q) :=
    (groundProper Y).has_cx _ pz (nsmul_nonneg pW b') k.ample.nef am ⟨has.thick, fun _ m => Set.mem_singleton_iff.1 m ▸ kills_iff.1 ((kills_iff.2 (has.kill _ rfl)).of_dvd
      ⟨_, ((Y.all.cox H).form_sub (g := b • W) (g' := b' • W) (nsmul_nonneg pW b) (nsmul_le_nsmul_left pW deep)).symm⟩), has.unit⟩
  have has₀ : (kind X.self z (b • W)).Has h _ := (groundProper Y).has_cx (Tests.Space.polar H).2 pz (nsmul_nonneg pW b) am.nef am has
  obtain ⟨D, down⟩ := exists_falls same v
  have i (j) : Nonempty (coh j ((groundProper Y).cx (Tests.Space.polar H).2 Q) ≅ (groundMap Y H).res (coh j Q)) := Far.Line.coh_direct ((groundProper Y).proper (Tests.Space.polar H).2).axes j Q
  have reg (a) : Frame.irreg _ a = Frame.irreg Q a := (groundProper Y).irregularity_directImage (Tests.Space.polar H).2 Q a
  generalize (groundProper Y).cx (Tests.Space.polar H).2 Q = E at *
  have size (j a) : len ((coh j E).obj a) = len ((coh j Q).obj a) := len_congr ((GrMod.eval _ _ a).mapIso (i j).some)
  obtain ⟨j⟩ := (i 0).map (rowModuleFunctor _ _).mapIso
  refine ⟨E, has', v.ground.comp ⟨(j.inv.app ·), fun a b x m => .trans (congrArg (· ≫ _) ((GrMod.restrict_act _ _ (groundMap Y H).alg_mem _ m).trans
      (congrArg ((isFinite _).ι ⋙ Frame.points _).map (GrMod.restrict_act _ _ (groundMap Y H).alg_mem (coh 0 Q) m)).symm)) (j.inv.comm a b x)⟩, has₀,
    fun t e => (i 0).map fun i => i ≪≫ groundPeriod e ≪≫ (GrMod.twistF _ _ t).mapIso i.symm,
    fun a => ⟨reg a, fun j => by rw [cohomologyLength_eq, cohomologyLength_eq, size]⟩, fun a => ?_, fun S => (S.cast has' D).imp fun u small a ε p irr rows => ?_⟩
  · have := (GrMod.isIso_iff j.inv).1 inferInstance a
    exact congr(_ + $(objectLength_congr (asIso (j.inv.app a)).symm).toReal - 2 * $(imageLength_comp_mono (v.app a) (j.inv.app a)).toReal)
  have close {c : Deg H} {m} (l : error (v.app ⟨c, m⟩) ≤ ε) (p : Cvx c.1) : D.IsClose c ε := by
    have x := ENNReal.toReal_le_of_le_ofReal (QuaternionForms.Mx.rk_nonneg _) ((imageLength_le_src (v.app ⟨c, m⟩)).trans_eq (length_cone_module Γ p))
    have y := rank_le_tgt (D.down c)
    rw [error, length_cone_module Γ p, Frame.length_gradedPoints_obj, ENNReal.toReal_ofReal (len_nonneg _), ENNReal.toReal_ofReal (QuaternionForms.Mx.rk_nonneg _)] at l
    rw [Falls.IsClose, ← Weak.Action.rk_map f, same, map_one]
    rw [down c m p, size] at y ⊢; constructor <;> linarith only [x, y, l]
  obtain ⟨⟨m₁, lo⟩, m₂, hi⟩ := And.intro (rows _ (.head _)) (rows _ (.tail _ (.head _)))
  exact ⟨⟨p, List.forall_mem_cons.2 ⟨m₁.2, List.forall_mem_cons.2 ⟨m₂.2, List.forall_mem_singleton.2
    (nef_of (b := top - (low k.support - z + a)) (add_mem m₁.2 (show z ∈ (Y.all.rich H).nef from k.nef)))⟩⟩⟩,
    small _ (fun n m => (reg _).trans_le (irr n m)) (close lo (k.rows.1.add p)) (close hi (k.rows.2.1.add p))⟩

end FormsAsCovers.Summit.Prime.Lift
