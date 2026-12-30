import Gln.GaussianModel.SteinbergRankThree.Lamination.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.NullFunctions
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CanonicalWeight
import Gln.GaussianModel.SteinbergRankThree.Frames.HaarMeasure
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Laminations

noncomputable section

namespace SteinbergRankThree

open Maass Half Filter Topology MeasureTheory
open scoped NNReal

variable [Datum] {σ : Scale}

namespace Lam

instance : IsLamination Hs Γ G where
  transversal := inferInstance
  leafAction := inferInstance
  openPos := inferInstance
  free {γ g} e := Subtype.ext (Units.ext (addr.injective ((congrArg (·.1.1) (mul_eq_right.1 e : Γ.toG γ = 1)).trans (map_one _).symm)))
  proper R c := by
    obtain ⟨S, s, h⟩ := exists_isCompact R
    exact (Γ.finite (c.mul c.inv) s).subset fun γ ⟨⟨g, a, b⟩, z, x, y⟩ => ⟨⟨_, b, g⁻¹, by simpa, mul_inv_cancel_right ..⟩, h _ z x y⟩
  cocompact {Z} o := fun ⟨x, m⟩ => by
    obtain ⟨C, c, h⟩ := Γ.exists_compact_SL ((o.preimage (continuous_mul_const x)).mem_nhds (x := 1) (by simpa))
    obtain ⟨K, k⟩ := exists_spread_le (c.image Matrix.SpecialLinearGroup.continuous_toGL) 1
    obtain ⟨R, l⟩ := pow_unbounded_of_one_lt (K * ℓ ^ 1) one_lt_ell
    refine ⟨R, fun g z => ?_⟩
    obtain ⟨s, m⟩ := exists_smul_mem_chamber z
    obtain ⟨γ, a, b⟩ := h (g * x⁻¹) s⁻¹
    replace k := k _ ⟨_, b, rfl⟩ _ (chamber_subset m)
    rw [← Hs.sl_smul, mul_smul, inv_smul_smul, ← Γ.smul_Hs] at k
    exact ⟨γ, by simpa [mul_assoc, Γ.smul_G] using a, mem_region_iff_height.2 (by
      grw [height_le_spread (s • z), k, mem_region_iff_height.1 (chamber_subset m), l.le])⟩

theorem factor_mul_inv (γ δ : Γ) (z : Hs) : z.factor (unitMat (γ * δ : Γ))⁻¹ = z.factor (unitMat γ)⁻¹ * (γ⁻¹ • z).factor (unitMat δ)⁻¹ := by
  simp [Hs.factor_mul, Γ.smul_eq_unitMat, mul_comm]

theorem canon_inv_smul (γ : Γ) (z : Hs) : ‖(z.factor (unitMat γ)⁻¹)⁻¹‖₊ ^ 3 * canon (γ⁻¹ • z) = canon z := by
  rw [Γ.smul_eq_unitMat, canon_smul, show (unitMat γ⁻¹.1).1.det = 1 from (Γ.toSL γ⁻¹).2]; simp

def canonical (w : ℝ) : Cocycle σ Hs Γ where
  toFun γ i z := (z.factor (unitMat γ)⁻¹)⁻¹ ^ (3 * expo w i)
  isFn _ _ := by is_fn
  isMult _ := by ordinary
  one := by simp
  mul _ _ _ _ := by rw [factor_mul_inv, mul_inv, mul_pow]

def metric (w : ℝ) (i : σ) (_ : G) (z : Hs) : ℝ≥0 := canon z ^ expo w i

def polarisation : Polarisation Hs Γ where
  ω := canon ^ 2
  ample := ample_canon
  factor γ z := (z.factor (unitMat γ)⁻¹)⁻¹ ^ 6
  isFn _ := by is_fn
  one := by simp
  mul _ _ _ := by rw [factor_mul_inv, mul_inv, mul_pow]
  keeps γ z := by simp only [Pi.pow_apply, nnnorm_pow, ← canon_inv_smul γ z]; ring

def Point.setoid : Setoid (Gt × Hs) where
  r p q := ∃ δ : Dˣ, p.1 = q.1 * toGt δ ∧ unitMat δ • p.2 = q.2
  iseqv := ⟨fun _ => ⟨1, by simp⟩, fun ⟨δ, a, b⟩ => ⟨δ⁻¹, by simp [a, ← b]⟩, fun ⟨δ, a, b⟩ ⟨ε, c, d⟩ => ⟨ε * δ, by simp [*, mul_smul, mul_assoc]⟩⟩

def Point : Type := Quotient Point.setoid

instance : MulAction Gt Point where
  smul u := Quotient.map (fun p => (u * p.1, p.2)) fun _ _ ⟨δ, a, b⟩ => ⟨δ, by simp [a, mul_assoc], b⟩
  one_smul := Quotient.ind fun p => congrArg (Quotient.mk _) (by simp)
  mul_smul u v := Quotient.ind fun p => congrArg (Quotient.mk _) (by simp [mul_assoc])

def point (z : Hs) : Point := Quotient.mk _ (1, z)

theorem exists_smul_point (x : Point) : ∃ (u : Gt) (z : Hs), u • point z = x :=
  Quotient.inductionOn x fun p => ⟨p.1, p.2, congrArg (Quotient.mk _) (by simp)⟩

theorem smul_point_eq_iff {u v : Gt} {y z : Hs} : u • point y = v • point z ↔ ∃ δ : Dˣ, u = v * toGt δ ∧ unitMat δ • y = z :=
  Quotient.eq.trans (exists_congr fun _ => by simp)

theorem point_smul (δ : Dˣ) (z : Hs) : point (unitMat δ • z) = toGt δ • point z := by
  rw [← one_smul Gt (point _), eq_comm, smul_point_eq_iff]; exact ⟨δ, by simp⟩

def place (g : G) (z : Hs) : Point := (G.toGt g)⁻¹ • point z

theorem place_smul (γ : Γ) (g z) : place (γ • g) (γ • z) = place g z :=
  (smul_point_eq_iff.2 ⟨γ, by simp [Γ.smul_G, show G.toGt (Γ.toG γ) = toGt γ from rfl], (Γ.smul_eq_unitMat γ z).symm⟩).symm

theorem exists_place (x : Point) : ∃ g z, place g z = x := by
  obtain ⟨u, z, rfl⟩ := exists_smul_point x
  obtain ⟨δ, g, e⟩ := mem_Gt.1 u⁻¹.2
  have e : toGt δ * G.toGt g = u⁻¹ := Subtype.ext e
  exact ⟨g, unitMat δ⁻¹ • z, by rw [place, point_smul, smul_smul, map_inv, ← mul_inv_rev, e, inv_inv]⟩

def shift (g g' : G) (δ : Dˣ) : Gt := (G.toGt g')⁻¹ * toGt δ * G.toGt g

theorem smul_place_eq_iff {u : Gt} {g g' z z'} : u • place g z = place g' z' ↔ ∃ δ : Dˣ, u = shift g g' δ ∧ unitMat δ • z = z' := by
  simp only [place, smul_smul, smul_point_eq_iff, shift, mul_inv_eq_iff_eq_mul]

end Lam

end SteinbergRankThree
