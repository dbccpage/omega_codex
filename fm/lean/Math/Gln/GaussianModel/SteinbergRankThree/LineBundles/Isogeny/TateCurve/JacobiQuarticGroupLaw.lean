import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.IsogenyMatrices
import Mathlib.Tactic.LinearCombination
namespace SteinbergRankThree.Isogeny
namespace Pt
section
variable {R S F : Type*} [Ring R] [Ring S] [FunLike F R S] [RingHomClass F R S] (f : F) (t c : R) (P Q : Pt R)

def x : Fin 2 → R := ![P.x₀, P.x₁]

omit [Ring R] in @[simp] theorem x_zero : P.x 0 = P.x₀ := rfl
omit [Ring R] in @[simp] theorem x_one : P.x 1 = P.x₁ := rfl

@[simps] def scale : Pt R := ⟨c * P.x₀, c * P.x₁, c ^ 2 * P.η⟩

@[simps] def add : Pt R where
  x₀ := P.x₀ ^ 2 * Q.x₀ ^ 2 - P.x₁ ^ 2 * Q.x₁ ^ 2
  x₁ := P.x₀ * P.x₁ * Q.η + P.η * Q.x₀ * Q.x₁
  η := (P.x₀ ^ 2 * Q.x₀ ^ 2 + P.x₁ ^ 2 * Q.x₁ ^ 2) * (P.η * Q.η - 2 * t * P.x₀ * P.x₁ * Q.x₀ * Q.x₁) +
    2 * P.x₀ * P.x₁ * Q.x₀ * Q.x₁ * (P.x₁ ^ 2 * Q.x₀ ^ 2 + P.x₀ ^ 2 * Q.x₁ ^ 2)

@[simp] theorem scale_x (a) : (P.scale c).x a = c * P.x a := by fin_cases a <;> rfl
@[simp] theorem scale_one : P.scale 1 = P := by ext <;> simp
theorem add_x (a) : (add t P Q).x a = P.segre Q a 0 := by fin_cases a <;> rfl
omit [Ring R] [Ring S] in @[simp] theorem map_x (f : R → S) (a) : (P.map f).x a = f (P.x a) := by fin_cases a <;> rfl

theorem scale_map : (P.scale c).map f = (P.map f).scale (f c) := by ext <;> simp
theorem turn_map : (P.turn c).map f = (P.map f).turn (f c) := by ext <;> simp
theorem add_map : (add t P Q).map f = add (f t) (P.map f) (Q.map f) := by ext <;> simp [map_ofNat]
theorem segre_map (a b) : f (P.segre Q a b) = (P.map f).segre (Q.map f) a b := by fin_cases a <;> fin_cases b <;> simp [segre]
theorem Lies.map {t : R} {P : Pt R} (h : P.Lies t) (f : F) : (P.map f).Lies (f t) := by simpa [Lies, map_ofNat] using congrArg f h

end
variable {R : Type*} [CommRing R] (t c d : R) (P Q : Pt R)

theorem scale_scale : (P.scale d).scale c = P.scale (c * d) := by ext <;> simp <;> ring
theorem turn_scale : (P.scale c).turn d = (P.turn d).scale c := by ext <;> simp; ring
theorem add_scale : add t (P.scale c) (Q.scale d) = (add t P Q).scale (c ^ 2 * d ^ 2) := by ext <;> simp <;> ring

theorem segre_scale (a b) : (P.scale c).segre (Q.scale d) a b = c ^ 2 * d ^ 2 * P.segre Q a b := by
  fin_cases a <;> fin_cases b <;> simp [segre] <;> ring

variable {t P Q}

theorem Lies.scale (h : P.Lies t) (c : R) : (P.scale c).Lies t := by
  simp only [Lies, Pt.scale] at *; linear_combination c ^ 4 * h

theorem Lies.turn (h : P.Lies t) {i : R} (e : i ^ 4 = 1) (f : t * i ^ 2 = t) : (P.turn i).Lies t := by
  simp only [Lies, Pt.turn] at *; linear_combination h - P.x₁ ^ 4 * e + 2 * P.x₀ ^ 2 * P.x₁ ^ 2 * f

theorem Lies.det_segre (h : P.Lies t) (k : Q.Lies t) : (P.segre Q).det = 0 := by
  simp only [Lies, segre, Matrix.det_fin_two_of] at *
  linear_combination (Q.x₀ * Q.x₁) ^ 2 * h - (P.x₀ * P.x₁) ^ 2 * k

theorem Lies.add (h : P.Lies t) (k : Q.Lies t) : (add t P Q).Lies t := by
  simp only [Lies, Pt.add] at *; grind

end Pt

structure IsThetaUniformisation {G R : Type*} [Group G] [Ring R] (t : R) (P : G → Pt R) : Prop where
  lies (w) : (P w).Lies t
  one : P 1 = ⟨1, 0, 1⟩
  inv (w) : P w⁻¹ = (P w).turn (-1)
  segre (v w a b) : (P v).segre (P w) a b = (P (v * w)).x a * (P (v / w)).x b
  add (v w) : (P v).add t (P w) = (P (v * w)).scale (P (v / w)).x₀

end SteinbergRankThree.Isogeny
