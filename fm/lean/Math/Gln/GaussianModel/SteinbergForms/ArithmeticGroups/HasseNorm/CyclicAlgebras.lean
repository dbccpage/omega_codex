import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HasseNorm.SplittingFields
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.ReducedNorm

noncomputable section
namespace SteinbergForms
open NumberField TensorProduct Function Module Hasse
open GaussianFoundations.Ideles hiding ord
open Cyclic (param param_ne_zero)
set_option linter.unusedSectionVars false

variable [Base] {B B' R K : Type} [DivisionRing B] [Algebra F B] [Cyclic B] [DivisionRing B'] [Algebra F B'] [Cyclic B'] [CommRing R] [Algebra F R] [Field K] [Algebra F K]

namespace Hasse

theorem generates : Generates frob n := ⟨finrank_M, orderOf_frob⟩

theorem isFrobenius : IsFrobenius ℓ frob := frob_spec

theorem ell_mem_lam (i) : (ℓ : 𝓞 F) ∈ (lam i).asIdeal :=
  norm_nat_lt.1 (by rw [← map_natCast (algebraMap F _), ← norm_embL, map_natCast]; exact Padic.norm_p_lt_one)

variable (B) in
def pres : Pres frob n (param B) B := ⟨ofM, Cyclic.gen, Cyclic.gen_mul, Cyclic.gen_pow⟩

variable (B) in
theorem bijective_lin : Bijective (pres B).lin := (pres B).bijective generates param_ne_zero Cyclic.finrank_eq

theorem splits_iff : Nonempty (B →ₐ[F] Mat K) ↔ IsNorm M K (param B) :=
  ⟨fun ⟨ρ⟩ => (pres B).isNorm generates param_ne_zero ρ, (pres B).nonempty_matrices generates param_ne_zero Cyclic.finrank_eq⟩

scoped instance (priority := low) algebraAlg : Algebra F (Alg B R) := inferInstanceAs (Algebra F (R ⊗[F] B))
scoped instance towerAlg : IsScalarTower F R (Alg B R) := inferInstanceAs (IsScalarTower F R (R ⊗[F] B))

variable (B R) in
def presOver : Pres frob n (param B) (Alg B R) := (pres B).map (Algebra.TensorProduct.includeRight : B →ₐ[F] R ⊗[F] B)

theorem presOver_ι (x) : (presOver B R).ι x = Alg.of R (ofM x) := rfl

theorem exists_torus {y : Alg B R} (h : ∀ x, Commute y (Alg.of R (ofM x))) : ∃ t, (presOver B R).torus R t = y := by
  obtain ⟨θ, c⟩ := (pres B).exists_centraliser generates (bijective_lin B)
  let d : B →ₗ[F] B := .mulRight F (ofM θ) - .mulLeft F (ofM θ)
  have e : Exact (ofM (B := B)).toLinearMap d := fun y => sub_eq_zero.trans ⟨c y, fun ⟨x, e⟩ => e ▸ ((Commute.all x θ).map ofM).eq⟩
  have k (y : R ⊗[F] B) : d.lTensor R y = y * 1 ⊗ₜ ofM θ - 1 ⊗ₜ ofM θ * y := by
    induction y using TensorProduct.inductionOn with
    | tmul => simp [d]
    | add _ _ a b => rw [map_add, a, b, add_mul, mul_add]; abel
  obtain ⟨t, rfl⟩ := (Flat.lTensor_exact R e y).1 ((k y).trans (sub_eq_zero.2 (h θ).eq))
  refine ⟨t, ?_⟩; clear h
  induction t using TensorProduct.inductionOn with
  | tmul => exact (Pres.torus_tmul ..).trans (Alg.smul_of ..)
  | add _ _ a b => rw [map_add, a, b]; exact (map_add (LinearMap.lTensor ..) ..).symm

theorem exists_twist_hom {t : R ⊗[F] M} (h : Algebra.norm R t * algebraMap F R (param B') = algebraMap F R (param B)) :
    ∃ f : Alg B R →ₐ[R] Alg B' R, (∀ s, f ((presOver B R).torus R s) = (presOver B' R).torus R s) ∧
      f (presOver B R).j = (presOver B' R).torus R t * (presOver B' R).j := by
  obtain ⟨f, a, b⟩ := (pres B).exists_lift ((presOver B' R).twist generates t h) generates.pos (bijective_lin B)
  have c a := (f.commutes a).trans (IsScalarTower.algebraMap_apply F R _ a)
  refine ⟨⟨Alg.lift (.id R) f.toRingHom c, Alg.lift_algebraMap _ _ _⟩, fun s => ?_, (Alg.lift_of (.id R) f.toRingHom c _).trans b⟩
  induction s using TensorProduct.inductionOn with
  | tmul r x => rw [Pres.torus_tmul, Pres.torus_tmul, map_smul]; exact congrArg _ ((Alg.lift_of (.id R) f.toRingHom c _).trans (a x))
  | add _ _ a b => simp only [map_add, a, b]

theorem exists_agree (h : IsNorm M R (param B / param B')) : ∃ e : Alg B R ≃ₐ[R] Alg B' R, ∀ x, e (Alg.of R (ofM x)) = Alg.of R (ofM x) := by
  have ext {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {f : Alg B R →ₐ[R] Alg B R}
      (a : ∀ s, f ((presOver B R).torus R s) = (presOver B R).torus R s) (b : f (presOver B R).j = (presOver B R).j) : f = .id _ _ := by
    have := (pres B).ext (bijective_lin B).2 (f := f.toRingHom.comp (Alg.of R)) (g := Alg.of R) (fun x => by simpa using! a (1 ⊗ₜ x)) b
    refine AlgHom.ext fun x => ?_
    induction x using Alg.induction with
    | smul r d => rw [map_smul]; exact congr(r • $this d)
    | add _ _ a b => simp only [map_add, a, b]
  obtain ⟨t, e⟩ := h
  obtain ⟨s, i⟩ := (isUnit_norm.1 (e ▸ (div_ne_zero param_ne_zero param_ne_zero).isUnit.map _)).exists_left_inv
  replace e : Algebra.norm R t * algebraMap F R (param B') = algebraMap F R (param B) := by rw [e, ← map_mul, div_mul_cancel₀ _ param_ne_zero]
  obtain ⟨f, a, b⟩ := exists_twist_hom e
  obtain ⟨g, c, d⟩ := exists_twist_hom (B := B') (B' := B) (t := s) (by rw [← e, ← mul_assoc, ← map_mul, i, map_one, one_mul])
  exact ⟨.ofAlgHom f g (ext (by simp [a, c]) (by rw [AlgHom.comp_apply, d, map_mul, a, b, ← mul_assoc, ← map_mul, i, map_one, one_mul]))
    (ext (by simp [a, c]) (by rw [AlgHom.comp_apply, b, map_mul, c, d, ← mul_assoc, ← map_mul, mul_comm t, i, map_one, one_mul])),
    fun x => by simpa [presOver_ι] using a (1 ⊗ₜ x)⟩

end Hasse

variable [NumberField K] (B)

theorem Cyclic.nonempty_algHom (d : finrank F K = n) (h : ∀ (v : Place F) (w : Place K), w.asIdeal.LiesOver v.asIdeal → (ℓ : 𝓞 F) ∈ v.asIdeal →
    IsEmpty (B →ₐ[F] Mat (v.adicCompletion F)) → n ∣ localDegree F w) : Nonempty (K →ₐ[F] B) :=
  (pres B).nonempty_algHom generates param_ne_zero finrank_eq (isNorm_of_degrees generates isFrobenius param_ne_zero fun v w o =>
    (isEmpty_or_nonempty _).symm.imp splits_iff.1 fun e => have m := ((split_or v).resolve_left (not_nonempty_iff.2 e)).1; ⟨m, h v w o m e⟩) d

theorem Cyclic.nonempty_algHom_of_subsingleton (d : finrank F K = n) (h : ∀ v : Place F, (ℓ : 𝓞 F) ∈ v.asIdeal →
    IsEmpty (B →ₐ[F] Mat (v.adicCompletion F)) → (v.asIdeal.primesOver (𝓞 K)).Subsingleton) : Nonempty (K →ₐ[F] B) :=
  nonempty_algHom B d fun v w o m e => by
    have := (h v m e).coe_sort
    have := Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 K)
    rw [Fintype.sum_subsingleton _ ⟨w.asIdeal, w.isPrime, o⟩] at this
    exact (this.trans ((IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K).symm.trans d)).symm.dvd

end SteinbergForms
