import Gln.Results.Clauses.AutomorphicForms.MaassForms.IntermediateStatements
import Gln.Results.Clauses.AutomorphicForms.Newforms.DeligneSerreComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Topology
open scoped ComplexConjugate

namespace MainClauses.ArithmeticGeometry.MaassFormsAdelic
open GeneralLinearForms.MainStatements₂ GeneralLinearForms.MainStatements₂.Classical2

namespace Inflation

theorem exists_res {K E : Type} [Field K] [Field E] [Algebra K E] [IsGalois K E] [FiniteDimensional K E] (ι : E →+* AlgebraicClosure K)
    (h : algebraMap K _ = ι.comp (algebraMap K E)) :
    ∃ π : GaloisGroup K →* Gal(E/K), Function.Surjective π ∧ (∀ g a, ι (π g a) = g (ι a)) ∧ ∀ᶠ g in 𝓝 1, π g = 1 := by
  let := ι.toAlgebra
  have : IsScalarTower K E (AlgebraicClosure K) := .of_algebraMap_eq' h
  have c (g : GaloisGroup K) (a : E) : ι (AlgEquiv.restrictNormalHom E g a) = g (ι a) := AlgEquiv.restrictNormal_commutes g E a
  refine ⟨AlgEquiv.restrictNormalHom E, AlgEquiv.restrictNormalHom_surjective _, c, ?_⟩
  let b := Module.finBasis K E
  have : ∀ᶠ g : GaloisGroup K in 𝓝 1, ∀ j, g (ι (b j)) = ι (b j) :=
    eventually_all.2 fun j => (stabilizer_isOpen_of_isIntegral (K := K) (ι (b j))).mem_nhds (one_mem _)
  refine this.mono fun g e => AlgEquiv.toLinearMap_injective (b.ext fun j => ι.injective ((c g _).trans (e j)))

theorem exists_over {K : Type} [Field K] [Algebra K ℂ] (c : ℂ ≃ₐ[K] ℂ) :
    ∃ (σ : GaloisGroup K) (ι : AlgebraicClosure K →+* ℂ), ∀ x, ι (σ x) = c (ι x) := by
  let ι : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  let := ι.toRingHom.toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) ℂ := .of_algebraMap_eq fun a => (ι.commutes a).symm
  exact ⟨c.restrictNormal _, ι, fun x => c.restrictNormal_commutes _ x⟩

theorem nonempty_hom (K E : Type) [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] : Nonempty (E →+* AlgebraicClosure K) :=
  ⟨(IsAlgClosed.lift : E →ₐ[K] AlgebraicClosure K)⟩

theorem eq_top {d : ℕ} {F : Matrix (Fin d) (Fin d) ℂ} {U : Submodule ℂ (Fin d → ℂ)} (h : ∀ w ∈ U, F.toLin' w ∈ U)
    (c : (F.toLin'.restrict h).charpoly.roots.card = d) : U = ⊤ ∧ F.charpoly = monic (F.toLin'.restrict h).charpoly.roots := by
  have e := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (F.toLin'.restrict h).charpoly_monic IsAlgClosed.card_roots_eq_natDegree
  rw [IsAlgClosed.card_roots_eq_natDegree, LinearMap.charpoly_natDegree] at c
  obtain rfl : U = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using c)
  refine ⟨rfl, Eq.trans ?_ e.symm⟩
  rw [← LinearEquiv.charpoly_conj Submodule.topEquiv, ← Matrix.charpoly_toLin']
  exact congrArg _ (LinearMap.ext fun x => rfl)

variable {d : ℕ} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

theorem exists_frobenius {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 E)) [hP : P.IsPrime] (mem : (p : 𝓞 E) ∈ P) : ∃ s : Gal(E/ℚ), ∀ x : 𝓞 E, s • x - x ^ p ∈ P := by
  have := Fact.mk hp
  have lo : Ideal.span {(p : ℤ)} = P.under ℤ := (inferInstance : (Ideal.span {(p : ℤ)}).IsMaximal).eq_of_le (Ideal.comap_isPrime _ P).ne_top
    ((Ideal.span_singleton_le_iff_mem _).2 (by simpa [Ideal.mem_comap] using mem))
  have : Finite (𝓞 E ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot _ fun z => hp.ne_zero (by simpa [z] using mem)
  obtain ⟨s, hs⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(E/ℚ) P
  refine ⟨s, fun x => ?_⟩
  have := hs x
  rwa [← lo, Int.card_ideal_quot] at this

theorem unramified {R : Gal(E/ℚ) →* GL (Fin d) ℂ} {β a} (h : IsArtin R β a) {p : ℕ} (hp : p.Prime) (c : (β p).card = d)
    (P : Ideal (𝓞 E)) [hP : P.IsPrime] (mem : (p : 𝓞 E) ∈ P) (s : Gal(E/ℚ)) :
    ((∀ x, s • x - x ∈ P) → R s = 1) ∧ ((∀ x, s • x - x ^ p ∈ P) → (R s).val.charpoly = monic (β p)) := by
  have all (t : Gal(E/ℚ)) (ht : ∀ x, t • x - x ^ p ∈ P) : fixed R P 0 = ⊤ ∧ (R t).val.charpoly = monic (β p) := by
    obtain ⟨keeps, e⟩ := (h p P hp hP mem).2 t ht
    rw [← e] at c ⊢
    exact eq_top keeps c
  refine ⟨fun hs => Units.ext (sub_eq_zero.1 (Matrix.toLin'.injective ?_)), fun hs => (all s hs).2⟩
  obtain ⟨t, ht⟩ := exists_frobenius hp P mem
  have m : s ∈ ramification P 0 := fun x => by
    rw [zero_add, pow_one]
    exact hs x
  rw [map_zero, ← LinearMap.ker_eq_top, eq_top_iff, ← (all t ht).1]
  exact iInf₂_le s m

end Inflation
open Inflation

theorem s_inflation : St_inflation := by
  refine ⟨exists_over (Complex.conjAe.restrictScalars ℚ), fun d E _ _ _ R => ⟨?_, ?_⟩⟩
  · obtain ⟨ι⟩ := nonempty_hom ℚ E
    obtain ⟨π, -, c, near⟩ := exists_res ι (Subsingleton.elim _ _)
    have near' : (R.comp π : GaloisGroup ℚ → GL (Fin d) ℂ) =ᶠ[𝓝 1] fun _ => 1 := near.mono fun g e => (congrArg R e).trans R.map_one
    exact ⟨⟨R.comp π, continuous_of_continuousAt_one (R.comp π) (continuousAt_const.congr near'.symm)⟩, ι,
      fun σ s e => congrArg R (AlgEquiv.ext fun x => ι.injective ((c σ x).trans (e x).symm))⟩
  rintro r ⟨ι, h⟩
  obtain ⟨π, on, c, -⟩ := exists_res ι (Subsingleton.elim _ _)
  have val (σ) : r σ = R (π σ) := h σ _ (c σ)
  refine ⟨?_, fun β a art v card 𝔓 pr lies σ => ?_, fun σ ⟨τ, hτ⟩ => ⟨τ.comp ι, π σ, fun y => (congrArg τ (c σ y)).trans (hτ _), val σ⟩⟩
  · rw [← on.range_comp]
    exact congrArg _ (funext val)
  obtain ⟨hp, mem⟩ := Newform.nm_prime_and_mem_asIdeal (RingEquiv.refl ℚ) v
  have i (x : 𝓞 E) : RingOfIntegers.mapRingHom ι (π σ • x) = σ • RingOfIntegers.mapRingHom ι x := Subtype.ext (c σ x.1)
  have := Ideal.comap_isPrime (RingOfIntegers.mapRingHom ι) 𝔓
  have u := unramified art hp card (𝔓.comap (RingOfIntegers.mapRingHom ι)) (by
    have := lies.over.le mem
    rw [Ideal.mem_comap, map_natCast] at this ⊢
    exact this) (π σ)
  rw [val]
  refine ⟨fun e => u.1 fun x => ?_, fun e => u.2 fun x => ?_⟩
  · rw [Ideal.mem_comap, map_sub, i]
    exact e _
  · rw [Ideal.mem_comap, map_sub, map_pow, i]
    exact e _

end MainClauses.ArithmeticGeometry.MaassFormsAdelic
