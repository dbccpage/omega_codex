import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.EmbeddingsAndPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
open scoped NumberField Pointwise Classical
open NumberField
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace SplitFieldEmbeddingCount
open CharactersWithLocalConditions AutomorphyLiftingStatement

variable {p : ℕ} [Fact p.Prime]

theorem range_mem (J : Qb →+* Ql p) (z : Ql p) (hz : IsIntegral ℚ z) : ∃ a : Qb, J a = z := by
  set f := minpoly ℚ z
  have f0 : f ≠ 0 := minpoly.ne_zero hz
  have hs : (f.map (algebraMap ℚ Qb)).Splits := IsAlgClosed.splits _
  have e : (f.map (algebraMap ℚ Qb)).map J = f.map (algebraMap ℚ (Ql p)) := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext_rat _ _
  have hr : z ∈ (f.map (algebraMap ℚ (Ql p))).roots := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero f0), Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval ℚ z
  rw [← e, hs.roots_map J] at hr
  obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 hr
  exact ⟨a, ha⟩

theorem lift {K : Fld} (ψ : K →+* Ql p) : ∃ J : Qb →+* Ql p, ∀ x : K, J x = ψ x := by
  let _ := ψ.toAlgebra
  have : Algebra.IsAlgebraic K Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let J : Qb →ₐ[K] Ql p := IsAlgClosed.lift
  exact ⟨J.toRingHom, fun x => J.commutes x⟩

theorem embed {K : Fld} [NumberField K] (J : Qb →+* Ql p) (ψ : K →+* Ql p) : ∃ g : G, ∀ x : K, ψ x = J (g x) := by
  have hi : ∀ x : K, ∃ a : Qb, J a = ψ x := fun x =>
    range_mem J (ψ x) ((Algebra.IsIntegral.isIntegral (R := ℚ) x).map ψ.toRatAlgHom)
  choose e he using hi
  have inj := J.injective
  let E : K →+* Qb :=
    { toFun := e
      map_one' := inj (by rw [he, map_one, map_one])
      map_mul' := fun x y => inj (by rw [map_mul, he, he, he, map_mul])
      map_zero' := inj (by rw [he, map_zero, map_zero])
      map_add' := fun x y => inj (by rw [map_add, he, he, he, map_add]) }
  let φ : Qb →ₐ[ℚ] Qb := E.toRatAlgHom.liftNormal Qb
  refine ⟨AlgEquiv.ofBijective φ (φ.normal_bijective ℚ Qb Qb), fun x => ?_⟩
  have h1 : E x = φ (x : Qb) := (E.toRatAlgHom.liftNormal_commutes Qb x).symm
  rw [← he x]
  exact congrArg J h1

def pJ (J : Qb →+* Ql p) : Ideal Zb where
  carrier := {x | ‖J x‖ < 1}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, norm_mul] at *
    exact mul_lt_one_of_nonneg_of_lt_one_right (LocalLiftingRing.B.norm_int J c) (norm_nonneg _) hx

theorem mem_pJ_iff_norm_lt_one (J : Qb →+* Ql p) (x : Zb) : x ∈ pJ J ↔ ‖J x‖ < 1 := Iff.rfl

theorem p_mem (J : Qb →+* Ql p) : (p : Zb) ∈ pJ J := by rw [mem_pJ_iff_norm_lt_one]; simpa using LocalLiftingRing.B.norm_p

theorem pJ_isMaximal (J : Qb →+* Ql p) : (pJ J).IsMaximal := by
  have pr : (pJ J).IsPrime := ⟨by rw [Ne, Ideal.eq_top_iff_one, mem_pJ_iff_norm_lt_one]; simp, fun {a b} hab => by
    by_contra! c
    simp only [mem_pJ_iff_norm_lt_one, map_mul, norm_mul, not_lt] at hab c
    exact absurd hab (not_lt.2 (one_le_mul_of_one_le_of_one_le c.1 c.2))⟩
  refine CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := ℤ) _ ?_
  refine (Ideal.IsPrime.comap _).isMaximal fun c => ?_
  have : (p : ℤ) ∈ (pJ J).comap (algebraMap ℤ Zb) := by simpa using p_mem J
  rw [c] at this
  exact (Fact.out : p.Prime).ne_zero (by simpa using this)

theorem card_embeddings_over_place_le_finrank {F K : Fld} [NumberField F] [NumberField K] (ι : Ql p ≃+* ℂ) (h : F ≤ K)
    (hs : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → AutomorphyLiftingStatement.loc F Q ≤ Gal K) (w : Pl K) :
    (Finset.univ.filter fun τ : K →+* ℂ => NonPolarizableAndCovers.OvT ι τ w).card ≤ Module.finrank ℚ F := by
  rw [← NumberField.Embeddings.card F ℂ, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun τ => τ.comp (IntermediateField.inclusion h).toRingHom)
    (fun _ _ => Finset.mem_univ _) ?_
  intro τ₁ h1 τ₂ h2 e
  have o1 : NonPolarizableAndCovers.OvT ι τ₁ w := (Finset.mem_filter.1 h1).2
  have o2 : NonPolarizableAndCovers.OvT ι τ₂ w := (Finset.mem_filter.1 h2).2
  obtain ⟨J, hJ⟩ := lift (ι.symm.toRingHom.comp τ₁)
  obtain ⟨g, hg⟩ := embed J (ι.symm.toRingHom.comp τ₂)
  simp only [RingHom.comp_apply] at hJ hg
  have hJ' : ∀ x : K, J x = ι.symm (τ₁ x) := fun x => hJ x
  have hg' : ∀ x : K, ι.symm (τ₂ x) = J (g x) := fun x => hg x
  have eF : ∀ y : F, τ₁ (IntermediateField.inclusion h y) = τ₂ (IntermediateField.inclusion h y) :=
    fun y => RingHom.congr_fun e y
  have gF : g ∈ Gal F := (IntermediateField.mem_fixingSubgroup_iff F g).2 fun y hy => by
    have := eF ⟨y, hy⟩
    have h3 := congrArg ι.symm this
    rw [← hJ', hg'] at h3
    exact (J.injective h3).symm
  have hun : (pJ J).under (𝓞 K) = (g⁻¹ • pJ J).under (𝓞 K) := by
    ext x
    rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_inv_pointwise_smul_iff,
      mem_pJ_iff_norm_lt_one, mem_pJ_iff_norm_lt_one]
    show ‖J ((x : K) : Qb)‖ < 1 ↔ ‖J (g ((x : K) : Qb))‖ < 1
    rw [hJ', ← hg']
    exact (o1 x).symm.trans (o2 x)
  have := (pJ_isMaximal J).isPrime
  have : (g⁻¹ • pJ J).IsPrime := by rw [Ideal.pointwise_smul_eq_comap]; exact Ideal.IsPrime.comap _
  obtain ⟨k, hk, hk'⟩ := CharactersWithLocalConditions.trans_primes K (pJ J) (g⁻¹ • pJ J) hun
  have hd : g * k ∈ CharactersWithLocalConditions.Dec (pJ J) := by
    show (g * k) • pJ J = pJ J
    rw [mul_smul, ← hk', smul_inv_smul]
  have hgk : g * k ∈ Gal K := hs (pJ J) (pJ_isMaximal J) (p_mem J) ⟨hd, (Gal F).mul_mem gF (Gal_anti h hk)⟩
  have gK : g ∈ Gal K := by
    have := (Gal K).mul_mem hgk ((Gal K).inv_mem hk)
    simpa using this
  ext x
  have h4 := hg x
  rw [show g (x : Qb) = (x : Qb) from (IntermediateField.mem_fixingSubgroup_iff K g).1 gK x x.2, hJ'] at h4
  exact (ι.symm.injective h4).symm

end SplitFieldEmbeddingCount
end NonPolarizableAndCovers
