import Gln.GaussianModel.Varieties.WeilCohomology.PermutationTrace
import Gln.GaussianModel.Varieties.WeilCohomology.Symmetry

noncomputable section
namespace GaussianVarieties.Weil.Super
open CategoryTheory MonoidalCategory CartesianMonoidalCategory H Function

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {E V W X Y : C} {T : Super E} {dim : C → ℕ} {m : ℕ}

theorem H.mul_eq (x y : T.H X) : x * y = (2⁻¹ : ℂ) • (y * x + y.par * x + y * x.par - y.par * x.par) := by
  have e (x : T.H X) : (x + x.par).par = (-1 : ℂ) ^ 0 • (x + x.par) := by simp [add_comm]
  have o (x : T.H X) : (x - x.par).par = (-1 : ℂ) ^ 1 • (x - x.par) := by simp
  have := congr($(mul_comm_of_par (e y) (e x)) + $(mul_comm_of_par (e y) (o x)) + $(mul_comm_of_par (o y) (e x)) + $(mul_comm_of_par (o y) (o x)))
  simp only [mul_add, add_mul, mul_sub, sub_mul] at this
  linear_combination (norm := module) (4⁻¹ : ℂ) • this

theorem H.chi_par (a : T.H X) : a.par.chi = a.chi := by simpa using (chi_swap a 1).symm

theorem H.int_mul_fst (ψ : T.H (X ⊗ Y)) (b) : (ψ * H.pull (fst ..) b).int = ψ.int * b := by
  have : ψ.par.int = ψ.int.par := by
    induction ψ using box_induction with
    | add _ _ a b => simp only [map_add, a, b]
    | box a b => simp [H.chi_par]
  rw [mul_eq ψ, mul_eq ψ.int]; simp [this]

theorem chi_kernel (N : T.Normal dim) (φ : T.H (W ⊗ X)) (g : Y ⟶ W) (a b) :
    (H.pull (lift (snd .. ≫ g) (fst ..)) φ * (H.pull (fst ..) a * H.pull (snd ..) b)).chi = (H.pull g (app φ a) * b).chi := by
  have (ψ : T.H (X ⊗ Y)) : (H.pull (lift (snd ..) (fst ..)) ψ).chi = ψ.chi :=
    N.chi_iso { hom := lift (snd ..) (fst ..), inv := lift (snd ..) (fst ..) } _ (by simp [N.dim_tensor, add_comm])
  rw [← this, app_apply, H.pull_int, ← int_mul_fst]
  exact .trans (by simp [mul_assoc]) (show H.chi (H.int _) = H.chi _ from T.chi_int _).symm

theorem pull_Δ_iso (N : T.Normal dim) (e : X ≅ Y) (d : dim X = dim Y) : T.pull (lift (fst .. ≫ e.hom) (snd .. ≫ e.hom)) (T.Δ Y) = T.Δ X := by
  have k (y : T.H Y) : (H.pull e.hom y).chi = y.chi := N.chi_iso e _ d
  have (φ : T.H (Y ⊗ Y)) (a) : app (H.pull (lift (fst .. ≫ e.hom) (snd .. ≫ e.hom)) φ) a = H.pull e.hom (app φ (H.pull e.inv a)) := by
    induction φ using box_induction with
    | add _ _ a b => simp only [map_add, LinearMap.add_apply, a, b]
    | box x y => simpa [← k] using app_box (H.pull e.hom x) (H.pull e.hom y) a
  exact of_injective (app_bijective.1 (LinearMap.ext fun a => by rw [of_pull, this]; simp))

theorem Δ_power (N : T.Normal dim) {x : Fin m → (W ⟶ X)} (p : IsPower x) (d : dim W = m * dim X) : T.Δ W = ∏ i, T.pull (lift (fst .. ≫ x i) (snd .. ≫ x i)) (T.Δ X) := by
  obtain ⟨V, y, q, e, h⟩ : ∃ (W : C) (x : Fin m → (W ⟶ X)), IsPower x ∧ dim W = m * dim X ∧ T.Δ W = ∏ i, T.pull (lift (fst .. ≫ x i) (snd .. ≫ x i)) (T.Δ X) := by
    clear p d x
    induction m with
    | zero =>
      refine ⟨𝟙_ C, Fin.elim0, fun V => ⟨injective_of_subsingleton _, surjective_to_subsingleton _⟩, by simp [N.dim_unit], ?_⟩
      have (φ : T.A (𝟙_ C ⊗ 𝟙_ C)) : T.pull (fst ..) (T.int φ) = φ := by
        have k : fst _ _ ≫ lift (𝟙 _) (𝟙 _) = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by ext
        have := congr(T.pull (fst _ (𝟙_ C)) $(T.int_mul' (lift (𝟙 _) (𝟙 _)) φ (T.pull (snd _ (𝟙_ C)) 1)))
        rw [T.int_snd] at this; simpa [k, N.chi_unit, -comp_lift] using this
      rw [← this (T.Δ _)]; simpa [graph] using congr(T.pull (fst _ (𝟙_ C)) $(T.int_graph (𝟙 (𝟙_ C)) 1))
    | succ m ih =>
      obtain ⟨W, x, p, d, h⟩ := ih
      have one : IsPower fun _ : Fin 1 => 𝟙 X := fun V => by simpa using! (Equiv.funUnique (Fin 1) (V ⟶ X)).symm.bijective
      exact ⟨_, _, (p.sum one).comp finSumFinEquiv.symm, by simp [N.dim_tensor, d, add_mul], by simp [← finSumFinEquiv.prod_comp, T.Δ_tensor, h]⟩
  obtain ⟨⟨f, a⟩, g, b⟩ := And.intro ((q W).2 x) ((p V).2 y)
  rw [funext_iff] at a b; beta_reduce at a b
  rw [← pull_Δ_iso N ⟨f, g, (p W).1 (by simp [a, b]), (q V).1 (by simp [a, b])⟩ (d.trans e.symm), h]; simp [a]

namespace Symmetry
variable (z : T.Symmetry)

def half : Module.End ℂ (T.H (X ⊗ Y)) := H.kernel.toLinearMap ∘ₗ LinearMap.llcomp ℂ _ _ _ z.onH.toLinearMap ∘ₗ app

@[simp] theorem app_half (φ : T.H (X ⊗ Y)) (b) : app (z.half φ) b = z.onH (app φ b) := by simp [half]

theorem half_box (a b) : z.half (H.pull (fst X Y) a * H.pull (snd ..) b) = H.pull (fst ..) (z.onH a) * H.pull (snd ..) b := app_bijective.1 (LinearMap.ext (by simp))

@[simp] theorem half_one : z.half (1 : T.H (X ⊗ Y)) = 1 := by simpa using z.half_box (X := X) (Y := Y) 1 1

theorem half_Δ : z.half (of (T.Δ X)) = of (H.kernel z.onH.toLinearMap).even :=
  .trans (app_bijective.1 (LinearMap.ext (by simp))) (of_kernel fun _ => (z.onH_par _).symm).symm

theorem half_mul (φ ψ : T.H (X ⊗ Y)) : z.half (φ * ψ) = z.half φ * z.half ψ := by
  have (a c : T.H X) (b d : T.H Y) : box (a ⊗ₜ b) * box (c ⊗ₜ d) =
      (2⁻¹ : ℂ) • (box ((a * c) ⊗ₜ (b * d)) + box ((a * c.par) ⊗ₜ (b * d)) + box ((a * c) ⊗ₜ (b.par * d)) - box ((a * c.par) ⊗ₜ (b.par * d))) := by
    rw [box_tmul, box_tmul, mul_assoc, ← mul_assoc (H.pull _ b), H.mul_eq (H.pull _ b)]
    simp [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
  induction φ using box_induction with
  | add _ _ a b => simp [add_mul, a, b]
  | box a b => induction ψ using box_induction with
    | add _ _ a b => simp [mul_add, a, b]
    | box c d => simp only [box_tmul] at this; simp only [half_box, this, map_smul, map_add, map_sub, map_mul z.onH, z.onH_par]

theorem half_pull {f : V ⟶ X} (k : ∀ a, z.onH (H.pull f a) = H.pull f (z.onH a)) (g : W ⟶ Y) (φ) :
    z.half (H.pull (lift (fst .. ≫ f) (snd .. ≫ g)) φ) = H.pull (lift (fst .. ≫ f) (snd .. ≫ g)) (z.half φ) := by
  induction φ using box_induction with
  | add _ _ a b => simp only [map_add, a, b]
  | box a b => simpa [z.half_box a, k] using z.half_box (H.pull f a) (H.pull g b)

theorem chi_half (N : T.Normal dim) {x : Fin m → (W ⟶ X)} (p : IsPower x) (d : dim W = m * dim X) (k : ∀ i a, z.onH (H.pull (x i) a) = H.pull (x i) (z.onH a))
    (g : W ⟶ W) (y) : (H.pull (lift (snd .. ≫ g) (fst ..)) (of (T.Δ W)) * z.half y).chi =
      (of (∏ i, T.pull (lift (snd .. ≫ g ≫ x i) (fst .. ≫ x i)) (H.kernel z.onH.toLinearMap).even) * y).chi := by
  have : z.half (of (T.Δ W)) = of (∏ i, T.pull (lift (fst .. ≫ x i) (snd .. ≫ x i)) (H.kernel z.onH.toLinearMap).even) := by
    rw [Δ_power N p d]
    exact Finset.prod_hom_rel (r := fun a b => z.half (of a) = of b) (by simp) fun i a b h => by rw [map_mul, half_mul, h, of_pull, z.half_pull (k i), half_Δ, map_mul, of_pull]
  trans (H.pull (lift (snd .. ≫ g) (fst ..)) (z.half (of (T.Δ W))) * y).chi
  · induction y using box_induction with
    | add _ _ a b => simp only [mul_add, map_add, a, b]
    | box a b => simp only [half_box, chi_kernel N, app_half, app_Δ]
  · rw [this, ← of_pull]; simp

end Symmetry
end GaussianVarieties.Weil.Super
