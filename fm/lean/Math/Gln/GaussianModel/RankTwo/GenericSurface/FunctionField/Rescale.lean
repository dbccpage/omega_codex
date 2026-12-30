import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.LegSymmetries
import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.UltraproductTypes
import Gln.GaussianModel.RankTwo.Planes.LegScaling

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Lattices Filter Real

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {P Q : Problem} {V : L.Div} {t h l : ℝ} {s w : Leg} {g : G}

theorem Problem.rescale_ofPoint (t : Leg) {e} : (ofPoint g s w e).scale t t = ofPoint g (t * s) (t * w) e := by simp [ofPoint]

theorem Congruent.rescale (n : Congruent W V h P Q) (t : Leg) {c} (one : 1 ≤ c) (le : (1 : ℝ) ≤ c * t) : Congruent W V (c * h) (P.scale t t) (Q.scale t t) := by
  have key {h : ℝ} {s : Leg} (a : 0 ≤ h) : h * s ≤ c * h * (t * s : Leg) := by rw [Leg.coe_mul]; nlinarith [mul_nonneg a s.pos.le]
  induction n with
  | near n => exact near ((n.scale t).mono (le_mul_of_one_le_left n.nonneg one))
  | frobenius q i j k u v =>
    simp only [Problem.rescale_ofPoint, mul_left_comm t]
    exact frobenius q i j (by positivity) (fun n => (u n).trans (power_mono (key k))) fun n => (v n).trans (power_mono (key k))
  | directionsOn e α α' S D b k u v o =>
    refine directionsOn e α α' S D (by rw [Leg.coe_mul, Leg.coe_mul]; gcongr 1) (by positivity) (by simpa only [Leg.coe_mul, mul_div_mul_left _ _ t.pos.ne'] using u) (v.trans ?_) o
    exact Finset.sum_le_sum fun 𝔭 m => smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_right (key k) (u 𝔭 m).1) ((W.wide e).div_nonneg _)
  | symm _ h => exact h.symm
  | trans _ _ a b => exact mul_add c .. ▸ a.trans b
  | mono _ l a => exact a.mono (by gcongr)

@[simps val ex defect sites] def Rules.rescale (Y : Rules W) (p : 0 < t) : Rules W :=
  have c := Y.C_pos
  have one : 1 ≤ 1 + t + t⁻¹ := by linarith [inv_pos.2 p]
  have le : 1 ≤ (1 + t + t⁻¹) * Leg.real t := by rw [Leg.coe_real p]; field_simp; nlinarith
  have k := le_mul_of_one_le_right c.le one
  have k' {l : ℝ} (q : 0 < sizeConst * l) : Y.C * (Leg.real t * l) ≤ Y.C * (1 + t + t⁻¹) * l := by
    have := pos_of_mul_pos_right q sizeConst_pos.le
    rw [mul_assoc, Leg.coe_real p]; gcongr; linarith [inv_pos.2 p]
  { val P := Y.val (P.scale (.real t) (.real t))
    ex P := Y.ex (P.scale (.real t) (.real t))
    defect V P := Y.defect V (P.scale (.real t) (.real t))
    C := Y.C * (1 + t + t⁻¹)
    sites := Y.sites
    one_le := Y.one_le.trans k
    countable := Y.countable
    on _ := Y.on _
    rk_val _ := Y.rk_val _
    bdl _ := Y.bdl _
    ex_nonneg _ := Y.ex_nonneg _
    ex_le _ := (Y.ex_le _).trans k
    exists_ex_le ε e := let ⟨B, s, w, h⟩ := Y.exists_ex_le ε e; ⟨B, s / .real t, w / .real t, by simpa⟩
    defect_nonneg _ _ := Y.defect_nonneg ..
    defect_le _ _ := (Y.defect_le ..).trans k
    ex_near n := (Y.ex_near (n.scale _)).trans (mul_le_mul_of_nonneg_right k n.nonneg)
    dist_near n := (Y.dist_near (n.scale _)).trans (mul_le_mul_of_nonneg_right k n.nonneg)
    ht_bound h := (Y.ht_bound ⟨(h.1.scale _).mono (mul_left_comm ..).le, h.2⟩).trans (k' h.1.pos)
    sum_bound S V h m d := (Y.sum_bound S V ⟨(h.1.scale _).mono (mul_left_comm ..).le, h.2⟩ m d).trans (k' h.1.pos)
    ex_congruent m n := (Y.ex_congruent m (n.rescale _ one le)).trans_eq (mul_assoc ..).symm
    dist_congruent m n := (Y.dist_congruent m (n.rescale _ one le)).trans_eq (by ring) }

@[simps toRules] def Coordinate.rescale (Y : Coordinate W) (p : 0 < t) : Coordinate W :=
  ⟨Y.toRules.rescale p, fun B s w c => by simpa [mul_left_comm (Leg.real t)] using Y.ex_scale B (.real t * s) (.real t * w) c⟩

theorem Rules.Moves.rescale {Y : Rules W} (h : Y.Moves) (p : 0 < t) : (Y.rescale p).Moves := h.imp fun _ h => ⟨h.1, fun ε e =>
  let ⟨B, B', s, w, b, h⟩ := h.2 ε e
  ⟨B, B', s / .real t, w / .real t, by rw [Leg.coe_div, Leg.coe_div]; gcongr 1, by simpa⟩⟩

theorem Rules.HasDegree.rescale {Y : Rules W} (h : Y.HasDegree) (p : 0 < t) : (Y.rescale p).HasDegree := fun B => by
  obtain ⟨c, pos, h⟩ := h B
  refine ⟨min c (c * t), by positivity, ?_⟩
  filter_upwards [h] with r h w
  filter_upwards [h (.real t * w)] with ζ h A b d
  grw [min_le_right, ← h A b (by simpa [mul_left_comm (Leg.real t)] using d.trans (min_le_left ..)), Leg.coe_mul, Leg.coe_real p]
  exact le_of_eq (by ring)

end RankTwoForms.Planes

namespace RankTwoForms.Members.Realises
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Generic

variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] {W : AllFields τ L} {S : Members Ω} {Y : Coordinate W} {t d : ℝ} (p : 0 < t)

theorem letter_rescale (P) : (Y.rescale p).letter P = Y.letter (P.scale (.real t) (.real t)) := by
  ext1 ⟨_ | g, m⟩ <;> simp [Rules.letter, Letter.problem, Member.problem, mul_left_comm (Leg.real t)]

def rescale (R : S.Realises Y) : S.Realises (Y.rescale p) := { R with
  fixed := by
    simpa [Rules.member, Member.problem, mul_left_comm (Leg.real t)] using tendsToType_comp R.fixed (GenericLegs.scale (.real t) (.real t))
  moving B := funext (letter_rescale (Y := Y) p) ▸ tendsToType_comp (f := (Problem.scale · (.real t) (.real t))) (R.moving B)
    (tendsto_iff_eventually.2 fun _ h => eventually_bind.2 ((GenericLegs.far_scale (.real t) (.real t)).eventually (eventually_bind.1 h))) }

theorem HasDegree.rescale {R : S.Realises Y} {ι : Type} [Finite ι] {X : Ω.Sub ι} (h : R.HasDegree X d) : (R.rescale p).HasDegree X (t * d) := fun ε pos => by
  filter_upwards [(tendsto_id.atTop_div_const p).eventually (h _ (div_pos pos p))] with Λ h e B
  filter_upwards [(GenericLegs.far_scale (.real t) (.real t)).eventually (h e B)] with l h
  filter_upwards [h] with ζ h
  have v : (R.rescale p).eval e (onLine B l ζ) = R.eval e (onLine B (.real t * l.1, .real t * l.2) ζ) := by rw [eval, letter_rescale]; rfl
  rw [v, show (R.rescale p).generic e = R.generic e from rfl]
  rw [id, Leg.coe_mul, Leg.coe_real p, mul_assoc t, ← mul_assoc, div_mul_cancel₀ _ p.ne'] at h
  convert mul_le_mul_of_nonneg_left h p.le using 1
  · rw [← abs_of_pos p, ← abs_mul, abs_of_pos p, mul_sub, ← mul_div_assoc, mul_div_mul_left _ _ p.ne']
  · field_simp

end RankTwoForms.Members.Realises
