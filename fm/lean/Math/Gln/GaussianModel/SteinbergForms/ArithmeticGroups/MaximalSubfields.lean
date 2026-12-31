import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HasseNorm.CyclicAlgebras
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.AdmissibleAlgebras.AbelianFields

namespace SteinbergForms
open NumberField Hasse
open GaussianFoundations.Ideles (Place pnorm)

theorem Hasse.IsFrobenius.exists_extension {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {p : ℕ} [Fact p.Prime]
    (h : IsFrobenius p (1 : Gal(K/K))) [IsGalois ℚ K] (e : F →+* ℚ_[p]) : ∃ f : K →+* ℚ_[p], f.comp (algebraMap F K) = e := by
  obtain ⟨w, m⟩ := exists_over K p
  obtain ⟨ψ, -⟩ := h.exists_equiv m
  exact (IntermediateField.exists_algHom_of_splits' e.toRatAlgHom fun x : K =>
    ⟨.of_finite _ _, ((IsIntegral.of_finite ℚ x).minpoly_splits_tower_top' (by
      convert (IsGalois.splits ℚ x).of_algHom (ψ.symm.toRingHom.comp (algebraMap K _)).toRatAlgHom; exact Subsingleton.elim ..))⟩).elim
    fun f k => ⟨f.toRingHom, RingHom.ext fun x => congr($k x)⟩

variable [Base] (B : Type) [DivisionRing B] [Algebra F B] [Cyclic B]

theorem Hasse.InertField.nonempty_algHom (I : InertField F ℓ n) : Nonempty (I.M →ₐ[F] B) :=
  have := I.generates.isGalois
  Cyclic.nonempty_algHom B I.generates.1 fun _ w _ m _ => ((I.isFrobenius.deg_eq m I.generates).symm.trans (deg_eq w.asIdeal)).dvd.mul_left _

theorem exists_subfield : ∃ N, ∀ T : Finset (Place F), (∀ v ∈ T, (pnorm v).Prime ∧ N < pnorm v) →
    ∃ I : InertField F ℓ n, ∀ v ∈ T, IsFrobenius (pnorm v) (1 : Gal(I.M/I.M)) :=
  InertField.exists_split ⟨M, frob, generates, isFrobenius⟩

end SteinbergForms
