import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Matrices.ProportionalRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.WeakAndSocle
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.KoszulHomologyBound

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Filter Generic Finset Robustness.Ranks Tests.Filtration
open GaussianFoundations.Laurent (OpField Op)
open QuaternionForms (Mx.rk Rk)
open Grand.Limit (Divisors)
open Language.Thick (coh)
open Transport.Frame (rowModuleFunctor)
open Split (nef_of)

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _
local notation "Cvx" => Grand.Limit.IsConvex

theorem koszul_whole {r} {l : Stage r} (𝔹 : Axes l.𝒜 r) (V : GrMod l.𝒜 (ModuleCat.{0} l.c.R)) (e a) :
    Generic.koszul 𝔹 ((⊤ : Generic.Part (V.twist e)).mod ⊥) a ≤ Generic.koszul 𝔹 V (a + e) := sum_le_sum fun p _ => by
  let f : Shadow (V.twist e) ((⊤ : Generic.Part (V.twist e)).mod ⊥) .univ := ⟨fun _ => ModuleCat.ofHom ((Submodule.mkQ _).codRestrict _ fun v => ⟨v, trivial, rfl⟩),
    fun _ _ _ m => by rw [Generic.Part.act_mod m]; rfl⟩
  have zero {M : ModuleCat.{0} l.c.R} {X Y : Submodule l.c.R M} (k : X ≤ Y) : 𝔤 X Y ≤ 0 := (QuaternionForms.Gauge.mono _ k le_rfl).trans (by simp)
  refine (f.homol_le (δ := 0) p trivial trivial trivial (zero fun _ k => (Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val k))
    (zero fun ⟨_, v, _, e⟩ _ => ⟨v, Subtype.ext e⟩)).trans (le_of_eq ?_)
  rw [mul_zero, zero_add, zero_add, add_right_comm a e, Robustness.Hodge.homol, Robustness.Hodge.homol, Robustness.Hodge.cycles_eq (M := V) rfl (add_right_comm ..),
    Robustness.Hodge.bounds_eq (M := V) (a := a + p • 𝔹.h - 𝔹.h + e) (sub_add_cancel ..) (by abel)]; rfl

def IsCentred {r} (l : Stage r) (V : GrMod l.𝒜 (ModuleCat.{0} l.c.R)) (z e : l.G) (o K : ℕ) (Ω : Set l.G) (ε : ℝ) : Prop :=
  ∃ (Q : l.Cx) (top : _) (v : Shadow V ((rowModuleFunctor _ _).obj (coh 0 Q)) {c | top - c ∈ l.A.nef}), l.κ.Has l.h Q ∧ ∀ a ∈ l.A.nef, ∀ j : ℕ, Dom l.A (K • l.h) (a + j • z - o • l.h) → ∀ c, a + e = c →
    Transport.Frame.irreg Q c ≤ ε ∧ (∀ i < 0, Q.obj.hl c i = 0) ∧ ∃ m, ∀ b ∈ Ω, ∀ i : ℕ, b + i • z = a → error (v.app ⟨c, m⟩) ≤ ε

theorem error_then {R : Type} [Ring R] [BigLength R] {U V W : ModuleCat.{0} R} (f : U ⟶ V) (g : V ⟶ W) (u : elen U ≠ ⊤) (v : elen V ≠ ⊤) (w : elen W ≠ ⊤) : error (f ≫ g) ≤ error f + error g := by
  have key {U V : FiniteLengthCat R} (f : U ⟶ V) : isoError ((blur _).map f) = error f.hom := by rw [isoError_eq, rank_blur, error, erank_gauge]; simp; rfl
  have := isoError_comp_le ((blur R).map (ObjectProperty.homMk (X := ⟨U, u.lt_top⟩) (Y := ⟨V, v.lt_top⟩) f)) ((blur R).map (ObjectProperty.homMk (Y := ⟨W, w.lt_top⟩) g))
  rwa [← Functor.map_comp, key, key, key] at this

set_option maxHeartbeats 400000 in
theorem IsCentred.move {r} [NeZero r] {l : Stage r} {V e o K Ω Ω' ε δ} {x y : Axes.Form l.𝒜} (k : IsCentred l V y.g (e + x.g) o K Ω ε) (weak : IsWeak l.A l.κ l.h V) (unit : y ∈ l.κ.unit)
    (cy : y.g ∈ l.A.nef) (pos : 0 ≤ δ) (loss : ∀ b ∈ Ω', b ∈ Ω ∧ b + e ∈ l.A.nef ∧ b + e + x.g ∈ l.A.nef ∧ error (V.act (b + e) (b + e + x.g) x.x) ≤ δ) :
    IsCentred l V y.g e o K Ω' (δ + ε) := by
  obtain ⟨Q, top, v, has, k⟩ := k
  let u := (toTwistF _ _ x.cen x.g).app V
  let w : Shadow (V.twist x.g) ((rowModuleFunctor _ _).obj ((coh 0 Q).twist x.g)) {c | top - x.g - c ∈ l.A.nef} :=
    ⟨fun a => v.app ⟨a + x.g, nef_of a.2.out⟩, fun a b _ m => v.comm ⟨a + x.g, nef_of a.2.out⟩ ⟨b + x.g, nef_of b.2.out⟩ (by simpa using m)⟩
  let i := ((rowModuleFunctor _ _).mapIso (First.cohTw Q x.g)).inv
  have := (GrMod.isIso_iff i).1 inferInstance
  refine ⟨_, _, ((Shadow.of u).comp w).comp (.of i), First.has_tw l.ample has _, fun a p j dom c eq => ?_⟩
  obtain ⟨reg, neg, m, k⟩ := k a p j dom (c + x.g) (by rw [← eq, add_assoc])
  refine ⟨(Transport.Frame.irreg_tw ..).trans_le (le_add_of_nonneg_of_le pos reg), fun j n => ?_, nef_of m.out, fun b n j at' => ?_⟩
  · rw [← neg j n, cohomologyLength_eq, cohomologyLength_eq]; exact congrArg _ (len_congr ((GrMod.eval _ _ c).mapIso (Rate.Fast.rows_tw j x.g Q).some))
  obtain ⟨mem, lo, hi, small⟩ := loss b n
  have first : b + e + j • y.g = c := by rw [← eq, ← at', add_right_comm]
  have second : b + e + x.g + j • y.g = c + x.g := by rw [add_right_comm, first]
  have one := (ConcreteCategory.isIso_iff_bijective _).2 (weak.bijective unit cy lo first)
  have two := (ConcreteCategory.isIso_iff_bijective _).2 (weak.bijective unit cy hi second)
  have same : error (V.act c (c + x.g) x.x) = error (V.act (b + e) (b + e + x.g) x.x) := by
    rw [error, error, objectLength_congr (asIso (V.act (b + e) c (y.x ^ j))), objectLength_congr (asIso (V.act (b + e + x.g) (c + x.g) (y.x ^ j))), ← imageLength_epi_comp (V.act (b + e) c (y.x ^ j)),
      show V.act (b + e) c (y.x ^ j) ≫ V.act c (c + x.g) x.x = V.act _ (b + e + x.g) x.x ≫ V.act _ _ (y.x ^ j) from u.comm .., imageLength_comp_mono]
  refine .trans (le_of_eq ?_) ((error_then (V.act c (c + x.g) x.x) (v.app ⟨_, m⟩) (weak.finite (first ▸ add_mem lo (nsmul_mem cy j))) (weak.finite (second ▸ add_mem hi (nsmul_mem cy j)))
    (hasRows_rowModule _ _)).trans (add_le_add (same.trans_le small) (k b mem j at')))
  exact congr(_ + $(objectLength_congr (asIso (i.app c)).symm).toReal - 2 * $(imageLength_comp_mono (V.act c (c + x.g) x.x ≫ v.app ⟨c + x.g, m⟩) (i.app c)).toReal)

theorem IsCentred.shift {r} [NeZero r] {l : Stage r} {V U z e t o K Ω ε C} (k : IsCentred l V z (e + t) o K Ω ε) (u : Shadow U (V.twist t) C) (iso : ∀ a, IsIso (u.app a)) :
    ∃ (Q : l.Cx) (top : _) (v : Shadow U ((rowModuleFunctor _ _).obj (coh 0 Q)) {c | c ∈ C ∧ top - c ∈ l.A.nef}), l.κ.Has l.h Q ∧ ∀ a ∈ l.A.nef, ∀ j : ℕ, Dom l.A (K • l.h) (a + j • z - o • l.h) →
      ∀ c, a + e = c → Transport.Frame.irreg Q c ≤ ε ∧ (∀ i < 0, Q.obj.hl c i = 0) ∧ (c ∈ C → ∀ b ∈ Ω, ∀ i : ℕ, b + i • z = a → ∃ m, error (v.app ⟨c, m⟩) ≤ ε) := by
  obtain ⟨Q, top, v, has, k⟩ := k
  let w : Shadow (V.twist t) ((rowModuleFunctor _ _).obj ((coh 0 Q).twist t)) {c | c ∈ C ∧ top - t - c ∈ l.A.nef} :=
    ⟨fun a => v.app ⟨a + t, nef_of a.2.2⟩, fun a b _ m => v.comm ⟨a + t, nef_of a.2.2⟩ ⟨b + t, nef_of b.2.2⟩ (by simpa using m)⟩
  let i := ((rowModuleFunctor _ _).mapIso (First.cohTw Q t)).inv
  have := (GrMod.isIso_iff i).1 inferInstance
  refine ⟨_, _, ((u.mono fun _ => And.left).comp w).comp (.of i), First.has_tw l.ample has t, fun a p j dom c eq => ?_⟩
  obtain ⟨x, y, m, k⟩ := k a p j dom (c + t) (by rw [← eq, add_assoc])
  refine ⟨(Transport.Frame.irreg_tw ..).trans_le x, fun j n => ?_, fun mem b n j e => ⟨⟨mem, nef_of m.out⟩, .trans (le_of_eq ?_) (k b n j e)⟩⟩
  · rw [← y j n, cohomologyLength_eq, cohomologyLength_eq]; exact congrArg _ (len_congr ((GrMod.eval _ _ c).mapIso (Rate.Fast.rows_tw j t Q).some))
  exact congr($(objectLength_congr (asIso (u.app ⟨c, mem⟩))).toReal + $(objectLength_congr (asIso (i.app c)).symm).toReal -
    2 * $((imageLength_comp_mono (u.app ⟨c, mem⟩ ≫ v.app ⟨c + t, m⟩) (i.app c)).trans (imageLength_epi_comp (u.app ⟨c, mem⟩) (v.app ⟨c + t, m⟩))).toReal)

set_option maxHeartbeats 800000 in
theorem exists_centred (r K : ℕ) [NeZero r] : ∃ (o T q : ℕ) (C : ℝ), K ≤ o ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ {l : Stage r} {V : GrMod l.𝒜 (ModuleCat.{0} l.c.R)} (𝔹 : Axes l.𝒜 r) {y e w Ω η},
    IsWeak l.A l.κ l.h V → (y ∈ l.κ.unit ∧ ∀ t ∈ l.κ.unit, y.g - t.g ∈ l.A.nef) →
    l.κ.Small l.A ((N : ℝ)⁻¹ • l.h) → e ∈ l.A.nef → 𝔹.h ∈ l.A.nef → 𝔹.h + (w + 1 : ℕ) • y.g = l.h → 0 ≤ η →
    (∀ n ∈ Icc 1 T, n • 𝔹.h ∈ Ω ∧ Generic.koszul 𝔹 V (n • 𝔹.h + e) ≤ .ofReal η) →
    (∀ a ∈ Ω, a ∈ l.A.nef ∧ ∃ x : Fin (r + 1) → l.B, (∀ j, x j ∈ l.𝒜 (q • 𝔹.h)) ∧ 𝔤 (⨅ j, (V.act (a + e) (a + q • 𝔹.h + e) (x j)).hom.ker) ⊥ ≤ .ofReal η) →
    IsCentred l V y.g e o K Ω (C * η) := by
  obtain ⟨o, T, C, le, one, round⟩ := exists_rounding r K
  obtain ⟨_, q, -, -, weak⟩ := exists_weak r T
  refine ⟨o, T, q, C + 1, le, by linarith, (round.and weak).mono fun N ⟨round, weak⟩ l V 𝔹 y e w Ω η k unit small ce nef eq pos ray tight => ?_⟩
  have mem : y ∈ l.κ.unit := unit.1
  have cy := small.2 y mem
  have tiny (t) (m : t ∈ l.κ.unit) : l.h - t.g ∈ l.A.nef := by rw [← eq]; exact nef_of (add_mem (add_mem nef (nsmul_mem cy w)) (unit.2 t m))
  obtain ⟨F, f, has, clean, null, -⟩ := weak l small tiny _ (k.shift ce)
  have lost {b} (m : b ∈ Ω) (i : ℕ) (a : {c | T • l.h - c ∈ l.A.nef}) (at' : b + i • y.g = a) : 𝔤 (f.app a).hom.ker ⊥ ≤ .ofReal η := by
    obtain ⟨cb, x, deg, le⟩ := tight b m
    refine (QuaternionForms.Gauge.triangle ..).trans ((congrArg (· + _) (null a)).trans_le ((zero_add _).trans_le (.trans (QuaternionForms.Gauge.mono _ (fun v t => (Submodule.mem_iInf _).2 fun j => ?_) le_rfl)
      (((k.shift ce).socle_le mem cy cb (nsmul_mem nef q) deg (v := q * (w + 1)) at' rfl).trans le))))
    refine mem_torsion.1 t _ (nef_of (add_mem cb (nsmul_mem cy i)) (by rw [← eq]; module)) _ ?_
    convert SetLike.mul_mem_graded (SetLike.pow_mem_graded (q * (w + 1)) y.mem) (deg j) using 2; rw [← at']; module
  obtain ⟨Q, top, v, has, near⟩ := round (V := V) ⟨F, f, has, clean, k.shift ce, mem, fun t m => ⟨small.2 t m, tiny t m⟩, ⟨nef, cy⟩, eq, w.succ_pos⟩ small
    ⟨pos, fun n m a e => e.elim (fun e => lost (ray n m).1 0 a (by simp [e])) fun e => lost (ray n m).1 (n * (w + 1)) a (.trans (by rw [← eq]; module) e.symm)⟩
    fun n m => (koszul_whole ..).trans (ray n m).2
  refine ⟨Q, top, v, has, ?_⟩
  rintro a p j dom _ rfl
  obtain ⟨n, x, neg, onto, m, (same : _ = erank (f.app _))⟩ := near a p j dom
  refine ⟨by linarith only [x, pos], neg, m, fun b mem i e => ?_⟩
  have sum := rank_add_ker (f.app ⟨a, n⟩).hom
  rw [← elen_eq_top_bot, ← erank_gauge] at sum
  have := ENNReal.toReal_le_add (sum.ge.trans (add_le_add_right (lost mem i _ e) _)) (ne_top_of_le_ne_top ((k.shift ce).finite p) (le_self_add.trans sum.le)) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal pos] at this
  rw [error, same, Transport.Frame.length_gradedPoints_obj, ENNReal.toReal_ofReal (len_nonneg _)]
  exact (sub_le_sub_right (add_le_add this onto) _).trans_eq (by ring)

theorem exists_through (r K : ℕ) [NeZero r] : ∃ (o T q : ℕ) (C : ℝ), K ≤ o ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (l : Stage r) {V : GrMod l.𝒜 (ModuleCat.{0} l.c.R)} (𝔹 : Axes l.𝒜 r)
    (x y : Axes.Form l.𝒜) {p v z e w Ω η}, letI tight a := ∃ s : Fin (r + 1) → l.B, (∀ j, s j ∈ l.𝒜 (a + q • p - a)) ∧ 𝔤 (⨅ j, (V.act a (a + q • p) (s j)).hom.ker) ⊥ ≤ .ofReal η
    𝔹.h = p → x.g = v → y.g = z → IsWeak l.A l.κ l.h V → (y ∈ l.κ.unit ∧ ∀ t ∈ l.κ.unit, z - t.g ∈ l.A.nef) → l.κ.Small l.A ((N : ℝ)⁻¹ • l.h) → e + v ∈ l.A.nef → p ∈ l.A.nef →
    p + (w + 1 : ℕ) • z = l.h → 0 ≤ η → (∀ n ∈ Icc 1 T, Generic.koszul 𝔹 V (n • p + (e + v)) ≤ .ofReal ((r + 2) * η) ∧ tight (n • p + (e + v))) →
    (∀ b ∈ Ω, b ∈ l.A.nef ∧ b + e ∈ l.A.nef ∧ tight (b + e + v) ∧ error (V.act (b + e) (b + e + v) x.x) ≤ η) → IsCentred l V z e o K Ω (C * η) := by
  obtain ⟨o, T, q, C, low, C0, centred⟩ := exists_centred r K
  refine ⟨o, T, q, 1 + C * (r + 2), low, by positivity, centred.mono fun N centred => ?_⟩
  rintro l V 𝔹 x y _ _ _ e w Ω η rfl rfl rfl weak unit small ce cp eq pos ray rows
  have more := ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left pos (by norm_cast; omega) : η ≤ (r + 2) * η)
  rw [add_mul, one_mul, mul_assoc]
  refine (centred 𝔹 (Ω := (· • 𝔹.h) '' Icc 1 T ∪ Ω) weak unit small ce cp eq (by positivity) (fun n m => ⟨.inl ⟨n, m, rfl⟩, (ray n m).1⟩) ?_).move weak unit.1 (small.2 y unit.1) pos
    fun b m => ⟨.inr m, (rows b m).2.1, nef_of (add_mem (rows b m).1 ce), (rows b m).2.2.2⟩
  rintro b (⟨n, m, rfl⟩ | m) <;> rw [add_right_comm _ (q • _)]
  · exact ⟨nsmul_mem cp n, (ray n m).2.imp fun _ k => ⟨by simpa only [add_sub_cancel_left] using k.1, k.2.trans more⟩⟩
  rw [← add_assoc b]
  exact ⟨(rows b m).1, (rows b m).2.2.1.imp fun _ k => ⟨by simpa only [add_sub_cancel_left] using k.1, k.2.trans more⟩⟩

variable {B : Ground} {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {R : Inner Y H A} (split : B.SplitsAt tripleUltrafilter)
  (c : B.Cell tripleUltrafilter) {a b : Deg H} {δ η : ℝ}

theorem _root_.FormsAsCovers.Summit.Prime.Interior.IsRound.eventually {𝔹 : Axes (Y.all.deg H) d} [Same (Y.all.axes H) 𝔹] (k : Interior.IsRound R 𝔹.h a δ) (p : Cvx a.1) (nef : Cvx 𝔹.h.1) (lt : δ < η) :
    ∀ᶠ m in hyperfilter ℕ, Generic.koszul 𝔹 (R.module split c m) a ≤ .ofReal ((d + 2) * η) := by
  have cv (U : Finset (Fin (d + 1))) : Cvx (a + #U • 𝔹.h).1 := p.add (nsmul_mem (S := (convex P).Convex) nef _)
  have coef (T U) := Interior.coef_mem (z := 𝔹.cen) 𝔹.mem a U T
  refine (((tendsto_finsetSum univ fun U _ => split.tendsto_mat c (R.isLocal (s := 1) ⟨cv U, cv U, fun _ => Y.all.one_mem_sub _⟩)).sub
    ((split.tendsto_mat c (M := tiles fun T U => R.act (a + #T • 𝔹.h) (a + #U • 𝔹.h) fun _ => Y.all.value (Koszul.coef 𝔹.cen U T).1) fun _ _ =>
      R.isLocal ⟨cv _, cv _, fun _ => value_mem (coef ..)⟩ _ _).const_mul 2)).eventually_le_const ((k 𝔹 rfl).trans_lt lt)).mono fun m k => ?_
  refine (sum_le_card_nsmul _ _ (ENNReal.ofReal η) fun q _ => (homol_le 𝔹 _ _ q).trans ?_).trans_eq (by rw [← ENNReal.ofReal_nsmul]; simp)
  have one := rank_cone (R.cone split c m) cv cv fun T U => value_mem (coef T U)
  simp only [of_value (coef _ _), ← gauge_eq] at one ⊢
  have two := rank_add_ker (Summit.Model.koszul 𝔹 (R.module split c m) (a + #· • 𝔹.h))
  rw [← QuaternionForms.Gauge.add_of_le _ (show (Summit.Model.koszul 𝔹 (R.module split c m) (a + #· • 𝔹.h)).range ≤ LinearMap.ker _ by rintro _ ⟨v, rfl⟩; exact Summit.Model.koszul_koszul ..) bot_le,
    gauge_rows] at two
  generalize 𝔤 (Summit.Model.koszul 𝔹 (R.module split c m) (a + #· • 𝔹.h)).ker (Summit.Model.koszul 𝔹 (R.module split c m) (a + #· • 𝔹.h)).range = x at two ⊢
  rw [Summit.Model.koszul, block_eq, one] at two
  have fin (U) (_ : U ∈ univ) : elen ((R.module split c m).obj (a + #U • 𝔹.h)) ≠ ⊤ := (QuaternionForms.Rk.map_eq ((R.cone split c m).val_injective (cv U)) ⊤ ⊥).symm.trans_ne (QuaternionForms.Rk.ne_top _ _)
  lift x to NNReal using fun e => ENNReal.sum_ne_top.2 fin (by simp [← two, e])
  replace two := congrArg ENNReal.toReal two
  rw [ENNReal.toReal_sum fin, ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_ofReal (QuaternionForms.Mx.rk_nonneg _),
    sum_congr rfl fun U _ => show (elen ((R.module split c m).obj (a + #U • 𝔹.h))).toReal = _ from
      (Summit.Model.reach_one ..).symm.trans (R.reach_module split c m ⟨cv U, cv U, fun _ => Y.all.one_mem_sub _⟩)] at two
  refine ENNReal.ofReal_coe_nnreal.ge.trans (ENNReal.ofReal_le_ofReal (.trans (le_of_eq ?_) k))
  refine .trans ?_ (congrArg₂ (· - 2 * ·) two (Weak.Action.rk_map R.hide _))
  exact (by intros; ring : ∀ x y : ℝ, x = y + (x + y) - 2 * y) _ _

variable (R a b δ) in
def Loses : Prop := Interior.rank R a a + Interior.rank R b b - 2 * Interior.rank R a b ≤ δ

theorem Loses.eventually (k : Loses R a (a + b) δ) (p : Cvx a.1) (q : Cvx (a + b).1) (pos : 0 ≤ b.1) (lt : δ < η) :
    ∀ᶠ m in hyperfilter ℕ, error ((R.module split c m).act a (a + b) ((Y.all.cox H).form b).x) ≤ η := by
  have j : Joins (Y := Y) a (a + b) fun _ => 1 := ⟨p, q, fun _ => Model.Over.mem_step (Y.all.one pos) a⟩
  refine ((((split.tendsto_mat c (R.isLocal j)).const_mul 2).const_sub _).eventually_le_const (lt_of_le_of_lt k lt)).mono fun m k => .trans (le_of_eq ?_) k
  rw [show ((Y.all.cox H).form b).x = Y.all.of (a + b - a) 1 from (ite_eq_left pos).trans (by rw [add_sub_cancel_left]; rfl), error, erank_gauge, gauge_eq]
  exact congr($(R.dim_module split c m p) + $(R.dim_module split c m q) - 2 * $(R.reach_module split c m j))

def IsTwist (R S : Inner Y H A) (t : Deg H) : Prop := ∀ c m, ∃ u : Shadow (R.module split c m) ((S.module split c m).twist t) {a | Cvx a.1}, ∀ a, IsIso (u.app a)

variable (R a b δ) in
def Tight : Prop := ∃ x : Fin (d + 1) → Y.all.Alg H, (∀ j, x j ∈ Y.all.deg H (b - a)) ∧
  Interior.rank R a a - Mx.rk (.of fun l : _ × _ => R.act a b (fun _ => Y.all.value (x l.1)) l.2) ≤ δ

theorem Tight.eventually (k : Tight R a b δ) (p : Cvx a.1) (q : Cvx b.1) (lt : δ < η) :
    ∀ᶠ m in hyperfilter ℕ, ∃ x : Fin (d + 1) → _, (∀ j, x j ∈ Y.all.deg H (b - a)) ∧ 𝔤 (⨅ j, ((R.module split c m).act a b (x j)).hom.ker) ⊥ ≤ .ofReal η := by
  obtain ⟨x, mem, k⟩ := k
  refine (((split.tendsto_mat c (R.isLocal (s := 1) ⟨p, p, fun _ => Y.all.one_mem_sub _⟩)).sub (split.tendsto_mat c (M := .of fun l : _ × _ => R.act a b (fun _ => Y.all.value (x l.1)) l.2)
    fun _ _ => R.isLocal ⟨p, q, fun _ => value_mem (mem _)⟩ _ _)).eventually_le_const (k.trans_lt lt)).mono fun m k => ⟨x, mem, ?_⟩
  rw [gauge_eq, Rk_socle _ p q mem]
  exact ENNReal.ofReal_le_ofReal ((congrArg₂ _ (Weak.Action.rk_map R.hide _) (Weak.Action.rk_map R.hide (c.mat m (.of fun l : _ × _ => R.act a b (fun _ => Y.all.value (x l.1)) l.2)))).trans_le k)

end FormsAsCovers.Summit.Prime.Lift
