import Gln.GaussianModel.RationalPoints.Construction.Transport.Modules.PointAddition
import Gln.GaussianModel.RationalPoints.Construction.Reading.DivisiblePoints

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter LineBundle Modules Values
variable {k : Type} [Field k] [Ground k] [CharZero k] {Y : Type} [Variety k Y] {L : Lin} [Ranked L] [Module k L.M] [Linear k L]
  {w : LPoint Y L} [w.Full] {φ : Y → M k}

namespace Tower
variable (T : Tower k L) (H : ℕ+)

def point : Point k L := -(T.scale (H * 2)).exists_hasPoint.choose

theorem hasPoint : (T.scale (H * 2)).HasPoint (-T.point H) := by
  convert (T.scale (H * 2)).exists_hasPoint.choose_spec
  rw [point, Point.neg_def (P := Exists.choose _), (Point.toL _).neg_point]; simp

theorem point_mem {K : Class L} [K.HasScalars k] (h : ∀ H, (T.scale H).ValuesInClass K) : K (T.point H line) :=
  (Point.toL_in ((T.scale (H * 2)).exists_hasPoint.choose_spec.mem (h _))).point ..

variable {T H} in
theorem point_eq (h : (T.scale (H * 2)).Models w φ 1) (s : φ.Surjective) (m : Morphism φ := by fun_prop) : T.point H = w.point (-φ ·) := by
  rw [← w.neg_point m, (h.pull (T.pull H 2) two_ne_zero).unique ((T.scale (H * 2)).exists_hasPoint.choose_spec.models.pull (T.pull H 2) two_ne_zero) s
    Function.surjective_id, Point.point_id, point]

theorem smul_point (n : ℕ+) : (n : ℕ) • T.point (H * n) = T.point H := by
  have h := (T.scale (H * n * 2)).exists_hasPoint.choose_spec.models.pull (S := T.scale (H * 2)) (mul_right_comm H 2 n ▸ T.pull (H * 2) n) n.ne_zero
  rw [mul_comm 1] at h
  rw [point_eq h.smul (nsmul_onto n.ne_zero), point, Point.neg_def, (Point.toL _).nsmul_point]; simp

theorem le_point {S : Values k L} {n : ℕ} (c : S.Covers (T.scale H) n) (ne : n ≠ 0) (m : Morphism φ) (e : w.point φ = T.point H) {ξ : LineBundle (M k)}
    (p : 0 < ξ.deg) {F : Type} [Finite F] {z : F → Tors k} (t : ∀ i, n • z i = 0) {E} (b : Subbundle E)
    (l : ∀ p, composed (fun i => (z i).1) (ξ * ((ofMap fun s => n • s - φ p) / ofMap fun s => n • s)).sec ≤ E p) : S ξ z ≤ w E := by
  obtain ⟨g, D, r, s, h⟩ := (T.hasPoint H).models
  rw [← e, w.neg_point m, w.toL_point (by fun_prop)] at h
  have h : (T.scale (H * 2)).Models w (-φ ·) 1 := ⟨g, _, fun _ => r _, fun z e => ⟨(s z e).1, fun _ => (s z e).2 _⟩, h.comp⟩
  refine ((h.pull (T.pull H 2) two_ne_zero).pull c ne).smul.le (o := (Variety.nonempty Y).some) p t b
    (.of_forall fun p => ⟨ofMap (· - φ p) / two k, ?_, ?_⟩)
  · change _ = dualHom (2 • -φ p)
    rw [smul_neg, map_neg, dualHom, AddMonoidHom.mk'_apply, dual_two]; simp
  · rw [map_div, pull_ofMap _ (by fun_prop), pull_ofMap _ (by fun_prop)]; exact l p

end Tower

namespace Lines
variable (Λ : Lines k L) (H : ℕ+)

theorem exists_pair : ∃ w : LPoint (Fin 2 → M k) L, w.Full ∧ (∀ i, w.point (· i) = (Λ.axis i).point H) ∧ w.point (fun p => p 0 - p 1) = Λ.diff.point H := by
  obtain ⟨w, _, a, b, c⟩ := Square.models (Λ.square (H * 2)) (exists_hasPoint _).choose_spec (exists_hasPoint _).choose_spec
  have m : Morphism fun p : Fin 2 → M k => ![-(p 0 + p 1), -p 1] := .pi (Fin.forall_fin_two.2 ⟨by simp; fun_prop, by simp; fun_prop⟩)
  refine ⟨w.map _ m, inferInstance, Fin.forall_fin_two.2 ⟨?_, ?_⟩, ?_⟩ <;> rw [w.point_map m]
  · exact (Tower.point_eq c fun p => ⟨![p, 0], by simp⟩).symm
  · rw [Tower.point, ← b, w.neg_point]; rfl
  · rw [Tower.point, ← a, w.neg_point]; simp

def pair : LPoint (Fin 2 → M k) L := (Λ.exists_pair H).choose

instance : (Λ.pair H).Full := (Λ.exists_pair H).choose_spec.1

theorem pair_axis (i) : (Λ.pair H).point (· i) = (Λ.axis i).point H := (Λ.exists_pair H).choose_spec.2.1 i

def halved : Divisible k (Fin 2) L where
  div := Λ.pair
  full _ := inferInstance
  mul H n := LPoint.ext_line (by simp) fun i => by
    have := congrArg (fun P : Point k L => P line) ((Λ.axis i).smul_point H n)
    simp only [← pair_axis] at this
    rw [(Λ.pair _).nsmul_point, (Λ.pair _).point_line, (Λ.pair _).point_line] at this
    rw [LPoint.map_lines]; exact this

def divisible : Divisible k (Fin 2) L := Λ.halved.map (fun p j => 2 • p j) (by fun_prop) fun _ _ _ => smul_comm ..

theorem div_two : Λ.divisible.div (H * 2) = Λ.pair H := Λ.halved.mul H 2

variable {Λ} {K : Class L} [K.HasScalars k]

private theorem mem_of_point {φ : (Fin 2 → M k) → M k} (m : Morphism φ) (e : ∀ p, φ (fun j => 2 • p j) = 2 • φ p) (h : K ((Λ.pair H).point φ line)) :
    K (Λ.divisible.div H fun p => line (φ p)) := by
  have := (Point.toL_in h).point (2 • ·) line
  rw [LPoint.point_point _ m, LPoint.point_line _ (m.nsmul 2)] at this
  rw [divisible, Divisible.map_div, LPoint.map_apply _ _ (Subbundle.line.comp _ m)]
  simp only [e]; exact this

theorem mem_axis {i} (h : ∀ H, ((Λ.axis i).scale H).ValuesInClass K) (H) : K (Λ.divisible.div H fun p => line (p i)) :=
  mem_of_point H (φ := (· i)) (by fun_prop) (by simp) (Λ.pair_axis H i ▸ Tower.point_mem _ H h)

theorem mem_diff (h : ∀ H, (Λ.diff.scale H).ValuesInClass K) (H) : K (Λ.divisible.div H fun p => line (p 0 - p 1)) :=
  mem_of_point H (φ := fun p => p 0 - p 1) (by fun_prop) (by simp [smul_sub]) (by rw [pair, (Λ.exists_pair H).choose_spec.2.2]; exact Tower.point_mem _ H h)

end Lines
end GaussianFoundations.Points.Construction
