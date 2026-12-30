import Gln.GaussianModel.RankTwo.Points.Legs.TaylorSeries
import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.Basic
import Gln.GaussianModel.RankTwo.Square.FunctionField.Basic
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.Defs
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.GenericValue

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Filter Topology Real
open ValuedField hiding move

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} {F : Far W} [F.Principal] {Q : Square Θ} [Q.Crossings] [Q.Taylor]
  [Q.Reciprocity] {ι : Type} [Finite ι] {c θ ε : ℝ} {A B : Posn → L.Sub ι} {m : Member}

variable (F) in
def markedPointValue (Y : Rules W) (g : G) (m : Member) : F.K.Sub Unit := F.member Y (fun _ => ⟨g * fricke, 1, 1, 0⟩) m

theorem value_fixed (Y : Rules W) (g k m) : F.value Y (F.fixed g k) m = F.limit.lim fun i => Y.fn (g * slide (k : Adele)) m.mirror (F.p i).frob := by
  refine F.limit.lim_congr (Y := fun _ => Y.member _ _) ?_
  filter_upwards [(F.tendsto_real.const_mul_atTop (m.pos 0)).eventually_ge_atTop (m.scale 1)] with i l
  have a := Y.val_eq (Near.upper (B := m.g * (g * fricke * dil (F.p i).leg⁻¹)) (s := m.leg 0 * (F.p i).leg) (w := m.leg 1) (α := 0)
    (by rwa [Leg.coe_mul, RayPrime.coe_leg]) (-(k * (F.p i).gen)))
  have b := Y.val_eq (Near.mirror (B := m.g * (g * slide (k : Adele) * dil (F.p i).leg)) (s := m.leg 1) (w := m.leg 0 * (F.p i).leg))
  have e : fricke * (dil (F.p i).leg⁻¹ * upper (toAdele (-(k * (F.p i).gen)))) = slide (k : Adele) * (dil (F.p i).leg * fricke) := by
    rw [dil_mul_upper, dil_mul_fricke, dil_inv, ← mul_assoc, ← mul_assoc, map_neg, map_mul, mul_neg, mul_left_comm, RayPrime.val_inv_mul_gen, fricke_mul_upper]; simp
  simp only [mul_assoc, e] at a b
  simpa [Rules.fn, Rules.member, Member.problem, Far.dir, mul_assoc] using a.symm.trans b

variable (u : F.HasUnit Q c)
include u

theorem excMod_eq_taylor (a : Q.IsFn₂ A) (b : Q.IsFn₂ B) (p : 0 < θ) :
    excMod θ (F.limit.lim fun i => A (F.p i).frob) (F.limit.lim fun i => B (F.p i).frob) = Q.taylor (θ / c) 0 A B :=
  u.excMod_eq (Legs.isGaloisExt_self _) a.1 b.1 (by simp) p

theorem excMod_mirror (a : Q.IsFn₂ A) (b : Q.IsFn₂ B) (p : 0 < θ) :
    excMod θ (F.limit.lim fun i => Square.mirror Θ A (F.p i).frob) (F.limit.lim fun i => Square.mirror Θ B (F.p i).frob) =
      excMod θ (F.limit.lim fun i => A (F.p i).frob) (F.limit.lim fun i => B (F.p i).frob) := by
  rw [excMod_eq_taylor u a b p, excMod_eq_taylor u (Square.Reciprocity.isFn_mirror a) (Square.Reciprocity.isFn_mirror b) p]
  simpa using Square.Reciprocity.taylor_mirror 0 a b (div_pos p u.pos)

variable (Y : Coordinate W) [H : Q.HasMembers Y]

theorem exists_drift (e : 0 < ε) : ∃ ξ > 0, ∀ (g : G) m θ, 0 < θ → θ ≤ ξ * m.scale 1 → Y.ex (m.problem ⟨g, 1, 1, 0⟩) ≤ ξ →
    distMod θ (F.limit.lim fun i => Y.fn g m (F.p i).frob) (F.limit.lim fun _ => Y.member ⟨g, 1, 1, 0⟩ m) ≤ ε := by
  obtain ⟨C, o, h⟩ := H.drift_le
  have := u.pos
  obtain ⟨ξ, x, l⟩ := exists_pos_mul_lt (pow_pos (div_pos e o) 2) (c⁻¹ + 1)
  refine ⟨ξ, x, fun g m θ p d k => ?_⟩
  have a := H.isFn g m
  have b : Q.IsFn₂ fun _ => Y.fn g m 0 := .const (a.mem 0)
  have n : Problem.ofPoint g 1 1 = ⟨g, 1, 1, 0⟩ := by simp [Problem.ofPoint]
  rw [← n] at k ⊢
  have v := Y.fn_position g m 1; have w := Y.count_position g m 1
  simp only [Leg.log_one, _root_.map_zero] at v w
  rw [← v]
  refine (congrArg₂ (· + ·) (excMod_eq_taylor u a b p) (excMod_eq_taylor u b a p)).trans_le ?_
  refine le_trans (by simp [Square.drift]) ((h g m (θ / c) 0 (by positivity)).trans ((le_div_iff₀' o).1 (sqrt_le_iff.2 ⟨by positivity, ?_⟩)))
  grw [← l, div_right_comm, (div_le_iff₀ (m.pos 1)).2 d, w, k, ← Y.zero_le_least]
  exact le_of_eq (by ring)

theorem exists_steady (p : 0 < θ) (e : 0 < ε) : ∃ ξ > 0, ∀ g m, m.scale 0 ≤ m.scale 1 → θ ≤ ξ * m.scale 1 → Y.ex (m.mirror.problem ⟨g, 1, 1, 0⟩) ≤ ξ →
    (∀ j k, excMod θ (F.value Y.toRules (F.fixed g j) m) (F.value Y.toRules (F.fixed g k) m) ≤ ε) ∧
      dist (ValuedField.red (F.value Y.toRules (F.fixed g 0) m)) (ValuedField.red (markedPointValue F Y.toRules g m)) ≤ ε := by
  obtain ⟨ξ, o, h⟩ := exists_drift u Y (half_pos e)
  refine ⟨ξ, o, fun g m l d x => ?_⟩
  have n (k : ℕ) : Near 0 (m.problem ⟨g * slide (k : Adele) * fricke, 1, 1, 0⟩) (m.mirror.problem ⟨g, 1, 1, 0⟩) := by
    simpa [Member.problem, mul_assoc] using Near.mirror.trans (Near.lower (B := m.g * g) (s := m.leg 1) (w := m.leg 0) l k)
  refine ⟨fun j k => ?_, ?_⟩
  · have v k := h _ m θ p d ((Y.ex_eq (n k)).trans_le x)
    simp only [Rules.member, Y.val_eq (n _)] at v
    rw [value_fixed, value_fixed, ← excMod_mirror u (H.isFn ..) (H.isFn ..) p, H.mirror_fn, H.mirror_fn, m.mirror_mirror]
    simp only [Anchor.mirror, neg_zero]
    grw [excMod_triangle _ (F.limit.lim fun _ => Y.val (m.mirror.problem ⟨g, 1, 1, 0⟩)) _ p, excMod_le_distMod _ _ p.le, excMod_le_distMod _ _ p.le, v, distMod_comm, v, add_halves]
  · have q := mul_pos o (m.mirror.pos 1)
    have := ((dist_red_le_distMod _ _ q).trans (h g m.mirror _ q le_rfl x)).trans (half_le_self e.le)
    rw [Rules.member, ← Y.val_eq (n 0)] at this
    rw [value_fixed]; simpa [markedPointValue, Far.member, Rules.member] using this

end RankTwoForms.Integers.Dense
