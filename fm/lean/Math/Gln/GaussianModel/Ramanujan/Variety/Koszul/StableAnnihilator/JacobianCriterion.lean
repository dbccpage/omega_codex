import Mathlib

noncomputable section

namespace RamanujanBound.Stable

open IsLocalRing Algebra Function

section Fields

open MvPolynomial

variable (F K : Type) [Field F] [Field K] [Algebra F K]

theorem subsingleton_h1_iff : Subsingleton (H1Cotangent F K) ↔ ∀ g : MvPolynomial K F, aeval (id : K → K) g = 0 →
    (∀ i, aeval (id : K → K) (pderiv i g) = 0) → g ∈ RingHom.ker (aeval (R := F) (id : K → K)) ^ 2 := by
  let G := Generators.self F K
  have key (g : G.toExtension.ker) : G.toExtension.cotangentComplex (.mk g) = 0 ↔ ∀ i, aeval G.val (pderiv i (g.1 : G.Ring)) = 0 := by
    rw [← G.cotangentSpaceBasis.repr.map_eq_zero_iff, Finsupp.ext_iff]
    exact forall_congr' fun i => (G.cotangentSpaceBasis_repr_one_tmul g.1 i).congr_left
  refine G.toExtension.subsingleton_h1Cotangent.trans ?_
  rw [injective_iff_map_eq_zero, Extension.Cotangent.mk_surjective.forall]
  simp only [key]
  exact Subtype.forall.trans (forall₃_congr fun g h _ => Ideal.toCotangent_eq_zero _ _)

theorem exists_finite_field (g : MvPolynomial K F) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (j : E →ₐ[F] K) (q : MvPolynomial E F), EssFiniteType F E ∧ rename j q = g := by
  obtain ⟨s, q, rfl⟩ := exists_finset_rename g
  refine ⟨IntermediateField.adjoin F (s : Set K), inferInstance, inferInstance, IntermediateField.val _,
    rename (fun x : s => ⟨x.1, IntermediateField.subset_adjoin F (s : Set K) x.2⟩) q, IntermediateField.essFiniteType_iff.2 ⟨s, rfl⟩, ?_⟩
  rw [rename_rename]; rfl

theorem formallySmooth_field [PerfectField F] : FormallySmooth F K := by
  refine ⟨inferInstance, (subsingleton_h1_iff F K).2 fun g h d => ?_⟩
  obtain ⟨E, _, _, j, q, _, rfl⟩ := exists_finite_field F K g
  have key (q : MvPolynomial E F) : aeval (id : K → K) (rename j q) = 0 ↔ aeval (id : E → E) q = 0 := by
    rw [← map_eq_zero j, comp_aeval_apply, aeval_rename]; rfl
  have := (subsingleton_h1_iff F E).1 inferInstance q ((key q).1 h) fun i => (key _).1 (by
    rw [← pderiv_rename (f := j) j.injective]; exact d _)
  exact Ideal.le_comap_pow (rename j) 2 (Ideal.pow_right_mono (fun q h => Ideal.mem_comap.2 ((key q).2 h)) 2 this)

theorem exists_perfect : ∃ (F : Type) (_ : Field F), PerfectField F ∧ Nonempty (F →+* K) := by
  obtain h | ⟨p, _, _⟩ := CharP.exists' K
  · exact ⟨ℚ, inferInstance, inferInstance, ⟨Rat.castHom K⟩⟩
  · exact ⟨ZMod p, inferInstance, inferInstance, ⟨ZMod.castHom dvd_rfl K⟩⟩

end Fields

variable {A B L L' : Type} [CommRing A] [CommRing B] [CommRing L] [CommRing L'] [IsLocalRing L] [IsLocalRing L']

def Sees (ψ : A →+* L) : Prop :=
  ∀ f, ψ f ∈ maximalIdeal L → (∀ D : Derivation ℤ A A, ψ (D f) ∈ maximalIdeal L) → ψ f ∈ maximalIdeal L ^ 2

theorem sees_of_smooth (F : Type) [Field F] [PerfectField F] [Algebra F A] [Algebra F L] [Algebra A L] [IsScalarTower F A L]
    [FormallySmooth F A] [FormallySmooth F L] : Sees (algebraMap A L) := fun f hf h => by
  have := formallySmooth_field F (ResidueField L)
  have hk : RingHom.ker (algebraMap L (ResidueField L)) = maximalIdeal L := ker_residue
  rw [← hk] at hf h ⊢
  refine (Ideal.toCotangent_eq_zero _ ⟨_, hf⟩).1
    ((FormallySmooth.kerCotangentToTensor_injective_iff (R := F) (P := L) (A := ResidueField L) residue_surjective).2 inferInstance ?_)
  obtain ⟨s, hs⟩ := Module.projective_def.1 (inferInstance : Module.Projective A Ω[A⁄F])
  rw [map_zero, KaehlerDifferential.kerCotangentToTensor_toCotangent, ← KaehlerDifferential.map_D F F A L, ← hs (KaehlerDifferential.D F A f),
    Finsupp.linearCombination_apply, Finsupp.sum, map_sum, TensorProduct.tmul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : algebraMap L (ResidueField L) (algebraMap A L (s (KaehlerDifferential.D F A f) i)) = 0 :=
    h (((Finsupp.lapply i ∘ₗ s).compDer (KaehlerDifferential.D F A)).restrictScalars ℤ)
  rw [map_smul, ← algebraMap_smul L, ← TensorProduct.smul_tmul, smul_def, this, zero_mul, TensorProduct.zero_tmul]

theorem sees_localization (k : Type) [Field k] [Algebra k A] [FormallySmooth k A] (P : Ideal A) [P.IsPrime] :
    Sees (algebraMap A (Localization.AtPrime P)) := by
  obtain ⟨F, _, _, ⟨i⟩⟩ := exists_perfect k
  let := i.toAlgebra
  let := ((algebraMap k A).comp i).toAlgebra
  have : IsScalarTower F k A := .of_algebraMap_eq' rfl
  have := formallySmooth_field F k
  have := FormallySmooth.comp F k A
  exact sees_of_smooth F

theorem Sees.cut {ψ : A →+* L} (h : Sees ψ) {ψ' : B →+* L'} {β : A →+* B} {γ : L →+* L'} (hβ : Surjective β) (hγ : Surjective γ)
    (w : ∀ a, ψ' (β a) = γ (ψ a)) {f : A} (hf : ∀ a, β a = 0 ↔ f ∣ a) (D : Derivation ℤ A A) (hD : IsUnit (ψ (D f))) : Sees ψ' := by
  have := IsLocalHom.of_surjective γ hγ
  have m (a) : ψ a ∈ maximalIdeal L ↔ ψ' (β a) ∈ maximalIdeal L' := by simp [w]
  have z := (hf f).2 dvd_rfl
  refine hβ.forall.2 fun g hg d => ?_
  have := h (D f * g - D g * f) (by simpa only [m, β.map_sub, β.map_mul, z, mul_zero, sub_zero, ψ'.map_mul] using Ideal.mul_mem_left _ _ hg) fun E => by
    have p (x) (hx : β.toIntAlgHom x = 0) : β.toIntAlgHom ((D f • E - E f • D) x) = 0 := by
      obtain ⟨x, rfl⟩ := (hf x).1 hx
      simp [z, mul_comm]
    have := d (Derivation.liftOfSurjective (f := β.toIntAlgHom) hβ p)
    erw [Derivation.liftOfSurjective_apply (f := β.toIntAlgHom) hβ p g] at this
    rw [m]
    convert add_mem this (Ideal.mul_mem_left _ (ψ' (β (E (D f)))) hg) using 1
    simp [z]; ring
  have := Ideal.mem_map_of_mem γ this
  rw [Ideal.map_pow, map_maximalIdeal_of_surjective γ hγ, ← w, β.map_sub, β.map_mul, β.map_mul, z, mul_zero, sub_zero, map_mul, w] at this
  exact (Ideal.unit_mul_mem_iff_mem _ (hD.map γ)).1 this

end RamanujanBound.Stable
