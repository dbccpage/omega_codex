import Gln.GaussianModel.Ramanujan.Cycles.ChernClass
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.EulerCharacteristic

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Test
variable {k : Type} [Field k] {X Y : Variety k} {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] {C : X.Covering Γ} {D : Y.Covering Γ}
  {ρ : Representation ℂ Γ M} {B : Type*} [AddCommGroup B] [Module ℂ B] {φ : X.Point → M →ₗ[ℂ] B} {c : X.Point → M} {V : X.Mod} {x : X.Point}
  {j : ℕ} {t : C.Test ρ}

namespace Covering

variable (C ρ φ) in
def Compatible : Prop := ∀ ⦃x y⦄, x ∈ C.Z → x ≤ y → ∀ m, φ x (ρ (C.move x y) m) = φ y m

variable (C ρ) in
abbrev degreeOn (η : X.Point) : C.Test ρ →ₗ[ℂ] M := degree fun y => ρ (C.move η y)

theorem compatible_move (h : x ∈ C.Z) (b : ∀ y ∈ C.Z, x ≤ y) : C.Compatible ρ fun y => ρ (C.move x y) := fun y z hy l m => by
  simp [← C.move_mul h (b y hy) l]

theorem compatible_const {ψ : M →ₗ[ℂ] B} (h : ∀ γ m, ψ (ρ γ m) = ψ m) : C.Compatible ρ fun _ => ψ := fun _ _ _ _ _ => h ..

theorem Compatible.comap (h : C.Compatible ρ φ) (f : D.Hom C) : D.Compatible ρ fun y => φ (f.pt y) := fun _ _ z l m => by
  rw [f.move_eq z l]; exact h (f.mem_Z.1 z) (f.pt_mono l) m

theorem Compatible.eq_of_le (h : C.Compatible ρ φ) (hx : x ∈ C.dom ρ c) {y : X.Point} (l : x ≤ y) : φ x (c x) = φ y (c y) := by
  rw [hx.2 y l, h hx.1 l]

end Covering

variable [X.Projective]

theorem isAdditive_euler (S : Set X.Point) (g : X.G) : IsAdditive S fun V : X.Mod => V.euler g where
  null n := Mod.euler_of_null n g
  exact f f' o i e s := ShortExact.euler (f := f) (g := f') (.of_exact i e s) o.coherent g

namespace Test

theorem chern_sub_mem (g : X.G) (h : t ∈ C.below ρ (j + 1 + 1)) : chern g t - (twist g t - t) ∈ C.below ρ j := by
  have u := neg_mem (twist_sub_mem (-g) h)
  simpa [chern, twist_twist] using sub_mem (todd_sub_mem g u) (twist_sub_mem g u)

theorem prod_chern_mem_below (l : List X.G) (h : t ∈ C.below ρ (j + l.length)) : (l.map chern).prod t ∈ C.below ρ j := by
  induction l generalizing j with
  | nil => exact h
  | cons g l ih => exact chern_mem_below g (ih (by rwa [add_right_comm]))

theorem chern_pow_mem_below (g : X.G) {n : ℕ} (h : t ∈ C.below ρ (j + n)) : (chern g ^ n : Module.End ℂ _) t ∈ C.below ρ j := by
  simpa using prod_chern_mem_below (t := t) (j := j) (.replicate n g) (by simpa)

theorem prod_chern_sub_mem (l : List X.G) (h : t ∈ C.below ρ (j + 1 + l.length)) :
    (l.map chern).prod t - (l.map fun g => (twist g - 1 : Module.End ℂ (C.Test ρ))).prod t ∈ C.below ρ j := by
  induction l generalizing j with
  | nil => simp
  | cons g l ih =>
    have h : t ∈ C.below ρ (j + 1 + 1 + l.length) := by rwa [add_right_comm]
    convert add_mem (chern_sub_mem g (prod_chern_mem_below l h)) (twist_sub_mem g (ih h)) using 1
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub]
    abel

end Test

namespace Covering.Compatible
variable (h : C.Compatible ρ φ) {b : B}
include h

theorem degree_symbol (hx : x ∈ C.Z) (o : V.Over x) (m : M) : degree φ (C.symbol ρ x V m) = V.euler 0 • φ x m := by
  refine lift_symbol (l := fun x V => V.euler 0 • φ x) (fun c => ⟨fun _ _ n => ?_, fun f g _ o i e s => ?_, fun hx l _ => ?_⟩) hx o m
  · simp [Mod.euler_of_null n]
  · rw [(isAdditive_euler _ 0).exact f g o.on i e s, add_smul]; rfl
  · simp [h.eq_of_le hx l]

theorem degree_gen (hx : x ∈ C.Z) (m : M) : degree φ (C.gen ρ x m) = x.sheaf.euler 0 • φ x m := h.degree_symbol hx x.over m

theorem degree_of (o : V.IsCoherentSupportedIn (C.dom ρ c)) (e : ∀ x ∈ X.supp V, φ x (c x) = b) : degree φ (C.of ρ c V) = V.euler 0 • b := by
  refine sub_eq_zero.1 <| (((C.isAdditive_of ρ c).map (degree φ)).sub ((isAdditive_euler _ 0).map (zmultiplesHom B b))).mem o ⊥ fun x hx g => ?_
  rw [of_eq_symbol (o.supp hx) (x.over.twist g), h.degree_symbol (o.supp hx).1 (x.over.twist g), e x hx]
  exact sub_self _

theorem degree_prod_chern (o : V.IsCoherentSupportedIn (C.dom ρ c)) (e : ∀ x ∈ X.supp V, φ x (c x) = b) {l : List X.G} (d : ∀ x ∈ X.supp V, x.dim ≤ l.length) :
    degree φ ((l.map chern).prod (C.of ρ c V)) = l.foldr fwdDiff V.euler 0 • b := by
  have z := prod_chern_sub_mem (j := 0) l (of_mem_below o fun x hx => by have := d x hx; omega)
  rw [below_zero, Submodule.mem_bot, sub_eq_zero] at z
  suffices ∀ g, degree φ (twist g ((l.map fun g => (twist g - 1 : Module.End ℂ (C.Test ρ))).prod (C.of ρ c V))) = l.foldr fwdDiff V.euler g • b by
    simpa [z] using this 0
  clear z d
  induction l with
  | nil => exact fun g => by simpa [twist_of o] using h.degree_of (o.twist g) e
  | cons a l ih => exact fun g => by simp [twist_twist, ih, fwdDiff, sub_smul]

end Covering.Compatible
end RamanujanBound.Variety
