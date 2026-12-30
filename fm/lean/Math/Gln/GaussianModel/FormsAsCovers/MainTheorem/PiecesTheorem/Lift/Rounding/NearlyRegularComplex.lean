import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.TupleLiftRelations

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Filter GenericFibreTheory.Rational Generic Robustness.Ranks
open GaussianFoundations.Laurent (OpField)
open QuaternionForms (Mx.rk)
open Grand.Limit (Divisors)
open Language.Thick (coh)
open Transport.Frame (rowModuleFunctor)
open Split (nef_of)

local notation "Cvx" => Grand.Limit.IsConvex

theorem _root_.FormsAsCovers.Summit.Generic.Shadow.poles {r} {l : Stage r} {V} {Q : l.Cx} {top a y} (g : Shadow V ((rowModuleFunctor _ _).obj (coh 0 Q)) {c | top - c ∈ l.A.nef}) (w : IsWeak l.A l.κ l.h V)
    (has : l.κ.Has l.h Q) (unit : y ∈ l.κ.unit) (nef : y.g ∈ l.A.nef) (p : a ∈ l.A.nef) (m) (j : ℕ) : ∀ {b} (n), a + j • y.g = b →
      (∀ i, len ((coh i Q).obj a) = len ((coh i Q).obj b)) ∧ erank (g.app ⟨a, m⟩) = erank (g.app ⟨b, n⟩) := by
  induction j with
  | zero => rw [zero_smul, add_zero]; rintro _ _ rfl; exact ⟨fun _ => rfl, rfl⟩
  | succ j ih =>
    rw [succ_nsmul, ← add_assoc]; rintro _ n rfl
    replace p := add_mem p (nsmul_mem nef j)
    generalize a + j • y.g = b at *
    have k : top - b ∈ l.A.nef := nef_of (add_mem n.out nef)
    have := has.unit y unit
    have iso (i) : IsIso ((coh i Q).act b (b + y.g) y.x) := isIso_act (y := y.cen) b i
    have : IsIso (((rowModuleFunctor _ _).obj (coh 0 Q)).act b (b + y.g) y.x) := ((isFinite _).ι ⋙ Transport.Frame.points _).map_isIso ((coh 0 Q).act b (b + y.g) y.x)
    have := (ModuleCat.epi_iff_surjective _).2 (w.unit p y unit rfl).2
    refine ⟨fun i => ((ih k rfl).1 i).trans (len_congr (asIso ((coh i Q).act b _ y.x))), (ih k rfl).2.trans ?_⟩
    rw [← imageLength_epi_comp (V.act b (b + y.g) y.x), g.comm ⟨b, k⟩ ⟨_, n⟩ (by simpa using y.mem), imageLength_comp_mono]

theorem _root_.FormsAsCovers.Summit.Generic.IsWeak.shift {r} {l : Stage r} {V} {e : l.G} (w : IsWeak (R := l.c.R) l.A l.κ l.h V) (p : e ∈ l.A.nef) : IsWeak l.A l.κ l.h (V.twist e) where
  finite m := w.finite (add_mem m p)
  solid m := w.solid (add_mem m p)
  compact d t _ m k := w.compact (d · + e) t (add_mem m p) fun i => add_mem (k i) p
  unit m y u k := w.unit (add_mem m p) y u (k ▸ add_right_comm ..)
  kill {c} m y u k := by have := w.kill (add_mem m p) y u (nef_of (add_mem k p)); rwa [add_right_comm] at this
  thick {c} _ m k := (w.thick (add_mem m p) k).mono fun θ k => by rwa [add_right_comm] at k
  central := w.central

set_option maxHeartbeats 400000 in
theorem _root_.FormsAsCovers.Summit.Generic.Shadow.untwist {r} [NeZero r] {l : Stage r} {V : GrMod l.𝒜 (ModuleCat.{0} l.c.R)} {Q : l.Cx} {top e}
    (g : Shadow (V.twist e) ((rowModuleFunctor _ _).obj (coh 0 Q)) {c | top - c ∈ l.A.nef}) (has : l.κ.Has l.h Q) :
    ∃ (E : l.Cx) (v : Shadow V ((rowModuleFunctor _ _).obj (coh 0 E)) {c | top + e - c ∈ l.A.nef}), l.κ.Has l.h E ∧
      ∀ a, (∀ i, len ((coh i E).obj (a + e)) = len ((coh i Q).obj a)) ∧ ∀ m n, erank (v.app ⟨a + e, m⟩) = erank (g.app ⟨a, n⟩) := by
  have mem {c} (m : top + e - c ∈ l.A.nef) : top - (c + -e) ∈ l.A.nef := nef_of m
  have cast {a a' b b'} (p : a = a') (q : b = b') (x) : V.act a b x ≫ eqToHom (congrArg V.obj q) = eqToHom (congrArg V.obj p) ≫ V.act a' b' x := by subst p q; simp
  let u : Shadow V ((rowModuleFunctor _ _).obj ((coh 0 Q).twist (-e))) {c | top + e - c ∈ l.A.nef} := ⟨fun a => eqToHom (congrArg V.obj (neg_add_cancel_right a.1 e).symm) ≫ g.app ⟨_, mem a.2⟩, fun a b x m => by
    rw [reassoc_of% cast (neg_add_cancel_right a.1 e).symm (neg_add_cancel_right b.1 e).symm, Category.assoc]
    exact _ ≫= g.comm ⟨_, mem a.2⟩ ⟨_, mem b.2⟩ (by simpa using m)⟩
  let i := ((rowModuleFunctor _ _).mapIso (First.cohTw Q (-e))).inv
  have iso := (GrMod.isIso_iff i).1 inferInstance
  refine ⟨_, u.comp (.of i), First.has_tw l.ample has _, fun a => ⟨fun j => (len_congr ((GrMod.eval _ _ (a + e)).mapIso (Rate.Fast.rows_tw j (-e) Q).some)).trans
    (congrArg (fun a => len ((coh j Q).obj a)) (add_neg_cancel_right ..)), fun m n => (imageLength_comp_mono _ (i.app _)).trans ((imageLength_epi_comp ..).trans ?_)⟩⟩
  exact congrArg (fun a => erank (g.app a)) (Subtype.ext (add_neg_cancel_right ..))

def _root_.FormsAsCovers.Summit.Generic.Shadow.Rounds {r} {l : Stage r} {V} {Q : l.Cx} {top} (v : Shadow V ((rowModuleFunctor _ _).obj (coh 0 Q)) {c | top - c ∈ l.A.nef}) (a : l.G) (η : ℝ) (x : ENNReal) : Prop :=
  Transport.Frame.irreg Q a ≤ η ∧ (∀ i < 0, Q.obj.hl a i = 0) ∧ len ((coh 0 Q).obj a) ≤ x.toReal + η ∧ ∃ m, erank (v.app ⟨a, m⟩) = x

set_option maxHeartbeats 400000 in
theorem _root_.FormsAsCovers.Summit.Generic.exists_rounding (r K : ℕ) [NeZero r] : ∃ (o T : ℕ) (C : ℝ), K ≤ o ∧ 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ {w} {l : Stage r} {V : GrMod l.𝒜 (ModuleCat.{0} l.c.R)} {e 𝔹 y}
    (E : Embedding T w l (V.twist e) 𝔹 y) {η}, l.κ.Small l.A ((N : ℝ)⁻¹ • l.h) → E.Loses η →
    (∀ n ∈ Finset.Icc 1 T, Generic.koszul 𝔹 ((⊤ : Generic.Part (V.twist e)).mod ⊥) (n • 𝔹.h) ≤ .ofReal η) →
    ∃ (Q : l.Cx) (top : _) (v : Shadow V ((rowModuleFunctor _ _).obj (coh 0 Q)) {c | top - c ∈ l.A.nef}), l.κ.Has l.h Q ∧
      ∀ a ∈ l.A.nef, ∀ j : ℕ, Dom l.A (K • l.h) (a + j • y.g - o • l.h) → ∃ n, v.Rounds (a + e) (C * η) (erank (E.f.app ⟨a, n⟩)) := by
  obtain ⟨o, T, C, le, cast⟩ := exists_cast r K
  refine ⟨o + K, T, max C 1, by omega, le_max_right .., cast.mono fun N cast w l V e 𝔹 y E η small lose reg => ?_⟩
  obtain ⟨Q₀, v₀, has₀, clean, rank, near⟩ := cast E small lose reg
  obtain ⟨Q, v, has, moved⟩ := v₀.untwist has₀
  refine ⟨Q, _, v, has, fun a p j dom => ?_⟩
  have pos := lose.1
  have m : (o + 2 * K) • l.h - a ∈ l.A.nef := nef_of (add_mem dom.2 (nsmul_mem E.nef.2 j))
  have hi : (o + 2 * K) • l.h - (a + j • y.g - o • l.h + o • l.h) ∈ l.A.nef := nef_of dom.2
  obtain ⟨x, z⟩ := v₀.poles E.weak has₀ E.unit E.nef.2 p m j hi (sub_add_cancel ..).symm
  obtain ⟨s, t⟩ := near _ (nef_of dom.1) hi
  refine ⟨nef_trans (nef_sub l.ample.nef le) m, ?_, fun i l => by rw [cohomologyLength_eq, (moved a).1, ← cohomologyLength_eq]; exact clean m i l, ?_, nef_of m, ((moved a).2 _ m).trans (rank ..)⟩
  · grw [← le_max_left C 1, ← s]
    simp only [Transport.Frame.irreg, Tests.Mods.row, funext (cohomologyLength_eq Q _), funext (cohomologyLength_eq Q₀ _), (moved a).1, x, le_refl]
  rw [← rank a m, (moved a).1, x, z]; grw [← le_max_left C 1]; exact t

end FormsAsCovers.Summit.Prime.Lift
