import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Height
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Prime
import Gln.Motives.AbelianVarieties.Shtukas.Gluing.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Moduli
open Curves Family

variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} (M : Moduli ℓ) (hg : 0 < g)

def rational : Gluing.Rational (M.theta hg) where
  m := (M.family g).m
  ideal := (M.family g).base
  coord x := x.1
  injective := Subtype.val_injective
  range := Subtype.range_coe_subtype
  conj σ x := ⟨σ ∘ x.1, x.2.gal σ⟩
  coord_conj _ _ := rfl
  h_conj σ x := Curves.height_conj σ x.1
  h_le := ⟨1, fun _ => (one_mul _).ge⟩
  gal σ x := ⟨(M.family g).gal σ x.1, (M.family g).gal σ⁻¹ (σ ∘ x.1), (M.basic hg).gal_mul_inv x.2 σ, (M.basic hg).gal_inv_mul x.2 σ⟩
  gal_mul σ τ x := Units.ext ((M.basic hg).gal_mul x.2 σ τ)
  continuous x n := exists_openSubgroup ((M.basic hg).eventually_modN_gal_eq_one x.2 n)
  p₀ := M.p₁ hg
  cong p l _ c := ⟨⟨p, l, fun i => (c i).1⟩, ⟨p, l, fun i => (c i).2.1⟩, fun i => (c i).2.2⟩
  gal_carry {v e x y} σ he h := by
    have h' : (M.theta hg).Cong (σ • v) e ⟨σ ∘ x.1, x.2.gal σ⟩ ⟨σ ∘ y.1, y.2.gal σ⟩ :=
      ⟨⟨h.1.prime, h.1.large, by simpa using h.1.integral⟩, ⟨h.1.prime, h.1.large, by simpa using h.2.1.integral⟩,
        by simpa using h.2.2⟩
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, theta_carry he h, theta_carry he h']
    exact ((M.basic hg).red_gal (v.isPrimeOver h.1.prime) ((σ • v).isPrimeOver h.1.prime) (by simp)
      (le_of_max_le_left h.1.large) x.2 y.2 (theta_near he h)).symm
  unramified {v σ x} l int i e := Units.ext <| (M.basic hg).gal_eq_one (v.isPrimeOver i.1) ((M.p₀_le hg).trans l) x.2 int
    i.toAbs (congrArg Subtype.val e)

variable {M hg} (σ : GalQ) (x : (M.theta hg).Pt)

@[simp] theorem rational_coord : (M.rational hg).coord x = x.1 := rfl
@[simp] theorem rational_conj : ((M.rational hg).conj σ x).1 = σ ∘ x.1 := rfl
@[simp] theorem rational_gal : ((M.rational hg).gal σ x).val = (M.family g).gal σ x.1 := rfl
theorem rational_gal_inv : ((M.rational hg).gal σ x)⁻¹.val = (M.family g).gal σ⁻¹ (σ ∘ x.1) := rfl

end ShtukaTheory.Abelian.Moduli
