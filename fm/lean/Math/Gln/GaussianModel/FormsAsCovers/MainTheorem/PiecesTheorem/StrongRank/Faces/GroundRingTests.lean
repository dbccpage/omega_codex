import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Tests.ThreeTestsExist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.LiftTests

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Lift
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Robustness Robustness.Ranks Fibres Generic
open FormsAsCovers.Tests.Cox (IsomorphismClass.out ob)
open FormsAsCovers.Summit.Generic (kind Sums)
open FormsAsCovers.Shear (tw)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P R : Type} [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [Ring R] [Algebra ℚ R] [BigLength R] {Z : P → ℝ}
  {z W a b h u : Deg H}

section
variable {l : List (P → ℝ)} (mem : ∀ υ ∈ l, υ ⊔ 0 ∈ Deg H) (thick : (theoryOf H R Y).IsThick (Lives Z Y z)) {χ : (theoryOf H R Y).Ob → ℝ}
include mem thick

theorem op_stretch (test : ∃ β, (theoryOf H R Y).IsTest (Lives Z Y z) β χ) (c : ℝ) {M} (live : Lives Z Y z M) :
    (theoryOf H R Y).op ((points l).rename (c • ·)) χ M = c ^ l.length * (theoryOf H R Y).op (points l) χ M := by
  induction l generalizing χ with
  | nil => simp [points]
  | cons υ l ih =>
    obtain ⟨_, test⟩ := test
    rw [show points (υ :: l) = .X (υ ⊔ 0) * points l from List.prod_cons, map_mul, MvPolynomial.rename_X, Tests.Sheaves.op_mul,
      thick.op_X_smul (u := υ ⊔ 0) (thick.exists_op test _).choose_spec live ((Y.all.cox H).mem_div.2 ⟨⟨_, mem υ (.head _)⟩, rfl⟩) c, ← Tests.Sheaves.op_mul, mul_comm (MvPolynomial.X _),
      mul_comm (MvPolynomial.X _), Tests.Sheaves.op_mul, Tests.Sheaves.op_mul, ih (List.forall_mem_cons.1 mem).2 (thick.exists_op test _), List.length_cons, pow_succ', mul_assoc]

theorem doubles_plain (test : ∃ β, (theoryOf H R Y).IsTest (Lives Z Y z) β χ) {c k t : ℝ} {Φ : Formula Z} {τ χ'} (h : Generic.Doubles Y z Φ ((points l).rename (c • ·)) χ τ) (e : χ' = k • χ)
    (factor : t * c ^ l.length = k) : Generic.Doubles Y z Φ (points l) χ' (t * τ ·) := by
  obtain ⟨s, term, sum⟩ := h
  refine ⟨(t * s · ·), fun j => ⟨fun _ _ _ e x y z => by linear_combination t * (term j).1 e x y z, fun x M live on => ?_⟩, fun E x y => by rw [tsum_mul_left, ← sum E x y]⟩
  beta_reduce
  rw [(term j).2 x M live on, e, map_smul, map_smul, ← Tests.Sheaves.op_mul, ← Tests.Sheaves.op_mul, mul_comm (Φ.ζ j x), mul_comm (Φ.ζ j x), Tests.Sheaves.op_mul, Tests.Sheaves.op_mul,
    op_stretch mem thick (thick.exists_op test.choose_spec _) c live, ← mul_assoc, factor]; rfl

end

variable (X Z z) in
def IsTurned (s t : Generic.Test (X.self.all.axes H)) (c : ℝ) (b : Deg H) : Prop := ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], ∃ f : (theoryOf H R X.self).Ob → ℝ,
  ∀ E : (X.self.all.axes H).Mod R, IsAway X.self z E → (theoryOf H R X.self).LiesOn Z (ob E) → t E = f (ob E) ∧ s E = c * f ((theoryOf H R X.self).twist b (ob E))

variable {s t : Generic.Test (X.self.all.axes H)} {c B : ℝ}

theorem isTurned_of {Φ : Formula Z} {ξ} (k : ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], ∃ χ, Generic.Doubles X.self z Φ ξ χ (t (R := R))) (ne : c ≠ 0) (b) :
    IsTurned X Z z (shifted t b) (fun _ _ _ _ E => c⁻¹ * t E) c b := fun R _ _ _ => by
  obtain ⟨_, f, -, sum⟩ := k R
  refine ⟨(c⁻¹ * ∑' l, f l ·), fun E x y => ⟨congrArg _ (sum E x y), ?_⟩⟩
  have on := (Tests.Sheaves.thick_liesOn _).twist b.1 y
  rw [Link.twist_object] at on ⊢; exact (sum _ (Link.away_tw x b) on).trans (mul_inv_cancel_left₀ ne _).symm

theorem twist_twist (M) : (theoryOf H R Y).twist b ((theoryOf H R Y).twist a M) = (theoryOf H R Y).twist ↑(b + a) M := by
  have div (g : Deg H) : g.1 ∈ (theoryOf H R Y).Div := (Y.all.cox H).mem_div.2 ⟨g, rfl⟩
  rw [← (theoryOf H R Y).twist_add (div _) (div _)]; simp only [Submodule.coe_add, add_comm]

theorem IsTurned.twist (k : IsTurned X Z z s t c b) (a) : IsTurned X Z z (shifted s a) t c (b + a) := fun R _ _ _ => (k R).imp fun f k E x y => by
  have on := (Tests.Sheaves.thick_liesOn _).twist a.1 y
  rw [← twist_twist]; rw [Link.twist_object a] at on ⊢; exact ⟨(k E x y).1, (k _ (Link.away_tw x a) on).2⟩

theorem IsTurned.eq (k : IsTurned X W.1 z s t c b) (pos : 0 ≤ z.1 ∧ 0 ≤ W.1) (am : IsAmple (Y.all.rich H) h) {n : ℕ} {E : (Y.all.axes H).Mod R} (has : (kind Y z (n • W)).Has h E) (a) :
    s.shifted Y a E = c * t.shifted Y (b + a) E := by
  obtain ⟨f, k⟩ := k R
  let e := groundProper Y; have m : H.1 ∘ id ∈ Deg H := (Tests.Space.polar H).2
  have on (a : Deg H) : (theoryOf H R Y).LiesOn W (ob ((tw _ _ a).obj E)) := by rw [← Link.twist_object]; exact (Tests.Sheaves.thick_liesOn _).twist _ (liesOn_of has pos.2)
  replace k (a) := k _ (e.isAway_directImage (z := z) m W.2 pos.2 pos.1 (Link.away_tw (isAway_of am has) a) (on a)) (e.liesOn_directImage m W.2 pos.2 (on a))
  refine (k a).2.trans (congrArg (c * ·) ((congrArg f ?_).trans (k (b + a)).1.symm))
  rw [← e.isoClass_directImage_out m ((tw _ _ a).obj E), ← e.isoClass_directImage_out m ((tw _ _ (b + a)).obj E), ← Link.twist_object (b + a), ← twist_twist, Link.twist_object a]
  exact ((e.commutes R W.1 m).twist b.2 (on a)).symm

theorem HasFull.above (k : HasFull X z W u s B) (pos : 0 ≤ z.1 ∧ 0 ≤ W.1) (am : IsAmple (Y.all.rich H) u) {x : ℝ} (x0 : 0 ≤ x) (dom : Dom (Y.all.rich H) (x • u) a) {n : ℕ}
    (cv : h - u ∈ (Y.all.rich H).nef) {E : (Y.all.axes H).Mod R} (has : (kind Y z (n • W)).Has h E) : |s.shifted Y a E| ≤ B * ((d + 1) * cost d d * cost d x) * size h E := by
  have high := Split.ample_of am cv; have := k.1; have := cost_twist_constant_pos d d
  have norm := @k.2 R _ _ _ n h
  refine (norm cv ((groundProper Y).has_cx (Tests.Space.polar H).2 pos.1 (nsmul_nonneg pos.2 n) high.nef high (First.has_tw high has a))).trans ?_
  have one : size h ((groundProper Y).cx (Tests.Space.polar H).2 ((tw _ _ a).obj E)) ≤ (d + 1) * cost d d * size h ((tw _ _ a).obj E) := (groundProper Y).size_directImage_le _ _ (h := h) high.nef
  grw [one, size_tw high.nef (dom.mono (Split.nef_of ((Y.all.rich H).nef.smul_mem x0 cv)) : Dom _ (x • h) a) E]; exact le_of_eq (by ring)

end FormsAsCovers.Summit.Prime.Lift
