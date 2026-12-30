import Gln.Reciprocity.AllWeights.RigidGeometry.DiscCover.IntegralClosure
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

open DeRhamLocal

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

namespace GroupAux

theorem exists_point_over {k S B : Type} [Field k] [IsAlgClosed k] [CommRing S] [CommRing B] [Algebra k S] [Algebra k B]
    [Algebra S B] [IsScalarTower k S B] [Algebra.IsIntegral S B] (inj : Function.Injective (algebraMap S B)) (y : S →ₐ[k] k) :
    ∃ x : B →ₐ[k] k, ∀ s, x (algebraMap S B s) = y s := by
  haveI : (RingHom.ker y).IsPrime := RingHom.ker_isPrime y
  obtain ⟨Q, -, _, hQ⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker y) (⊥ : Ideal B) (by
    rw [Ideal.comap_bot_of_injective _ inj]
    exact bot_le)
  have key : ∀ s, algebraMap k (B ⧸ Q) (y s) = Ideal.Quotient.mk Q (algebraMap S B s) := fun s => by
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq, IsScalarTower.algebraMap_apply k S B, ← map_sub,
      ← Ideal.mem_comap, hQ, RingHom.mem_ker, map_sub, AlgHom.commutes]
    simp
  haveI : Algebra.IsIntegral k (B ⧸ Q) := ⟨fun b => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact (Algebra.IsIntegral.isIntegral (R := S) b).map_of_comp_eq (y : S →+* k) (Ideal.Quotient.mk Q) (RingHom.ext key)⟩
  let e : k ≃ₐ[k] B ⧸ Q := AlgEquiv.ofBijective (Algebra.ofId k _) IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨(e.symm : (B ⧸ Q) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k Q), fun s => ?_⟩
  change e.symm (Ideal.Quotient.mk Q (algebraMap S B s)) = y s
  rw [← key, AlgEquiv.commutes]
  rfl

theorem exists_smul_mem {M Ω B : Type} [Field M] [Field Ω] [Algebra M Ω] [IsGalois M Ω] [CommRing B]
    [MulSemiringAction Gal(Ω/M) B] (ι : B →+* Ω) (inj : Function.Injective ι) (act : ∀ (σ : Gal(Ω/M)) b, ι (σ • b) = σ (ι b))
    (P Q : Ideal B) [P.IsPrime] [Q.IsPrime] (h : ∀ b, ι b ∈ Set.range (algebraMap M Ω) → (b ∈ P ↔ b ∈ Q)) :
    ∃ σ : Gal(Ω/M), ∀ b ∈ P, σ • b ∈ Q := by
  letI : TopologicalSpace B := ⊥
  haveI : DiscreteTopology B := ⟨rfl⟩
  haveI : ContinuousSMul Gal(Ω/M) B := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro b
    convert stabilizer_isOpen_of_isIntegral (K := M) (ι b) using 2
    ext g
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← inj.eq_iff, act]
    rfl
  haveI : SMulCommClass Gal(Ω/M) (FixedPoints.subring B Gal(Ω/M)) B := ⟨fun σ a b => by
    change σ • (a.1 * b) = a.1 * σ • b
    rw [smul_mul', a.2 σ]⟩
  haveI : Algebra.IsInvariant (FixedPoints.subring B Gal(Ω/M)) B Gal(Ω/M) := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := FixedPoints.subring B Gal(Ω/M))
    (G := Gal(Ω/M)) P Q (by
      ext a
      exact h a.1 ((InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) (ι a.1)).mpr fun g => by rw [← act, a.2 g]))
  exact ⟨σ, fun b hb => hσ ▸ Ideal.smul_mem_pointwise_smul_iff.mpr hb⟩

end GroupAux

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable (p) in
def Deck : Subgroup ((TateFractionAlgebraicClosure p ≃+* TateFractionAlgebraicClosure p) × PadicAbsoluteGaloisGroup₃ p) where
  carrier := {h | ∀ r : Tate p, h.1 (algebraMap _ _ r) = algebraMap _ _ (h.2 • r)}
  one_mem' r := by
    rw [Prod.snd_one, one_smul]
    rfl
  mul_mem' {a b} ha hb r := by
    rw [Prod.snd_mul, mul_smul, ← ha, ← hb]
    rfl
  inv_mem' {a} ha r := by
    apply a.1.injective
    rw [ha, Prod.snd_inv, smul_inv_smul]
    exact a.1.apply_symm_apply _

instance : MulSemiringAction (Deck p) (TateIntegralClosure₂ p) where
  smul h f := ⟨h.1.1 f.1, IsIntegral.map_of_comp_eq (MulSemiringAction.toRingHom (PadicAbsoluteGaloisGroup₃ p) (Tate p) h.1.2) (h.1.1 : TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p)
    (RingHom.ext fun r => (h.2 r).symm) f.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero h := Subtype.ext (map_zero h.1.1)
  smul_add h f g := Subtype.ext (map_add h.1.1 f.1 g.1)
  smul_one h := Subtype.ext (map_one h.1.1)
  smul_mul h f g := Subtype.ext (map_mul h.1.1 f.1 g.1)

namespace GroupAux

theorem injective : Function.Injective (algebraMap (TateIntegralClosure₂ p) (TateFractionAlgebraicClosure p)) := Subtype.val_injective

def ofGal (M : IntermediateField (Frac p) (TateFractionAlgebraicClosure p)) : Gal(TateFractionAlgebraicClosure p/M) →* Deck p where
  toFun σ := ⟨(σ.toRingEquiv, 1), fun r => by
    change σ _ = algebraMap _ _ ((1 : PadicAbsoluteGaloisGroup₃ p) • r)
    rw [one_smul, IsScalarTower.algebraMap_apply (Tate p) (Frac p) (TateFractionAlgebraicClosure p), IsScalarTower.algebraMap_apply (Frac p) M (TateFractionAlgebraicClosure p),
      AlgEquiv.commutes]⟩
  map_one' := rfl
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (mul_one _).symm)

end GroupAux

namespace Deck

theorem algebraMap_smul (h : Deck p) (f : TateIntegralClosure₂ p) : algebraMap _ (TateFractionAlgebraicClosure p) (h • f) = h.1.1 (algebraMap _ (TateFractionAlgebraicClosure p) f) := rfl
theorem smul_algebraMap (h : Deck p) (r : Tate p) : h • algebraMap _ (TateIntegralClosure₂ p) r = algebraMap _ (TateIntegralClosure₂ p) (h.1.2 • r) :=
  Subtype.ext (h.2 r)
theorem norm_smul (h : Deck p) (f : TateIntegralClosure₂ p) : ‖h • f‖ = ‖f‖ := by
  have le : ∀ (h : Deck p) (f : TateIntegralClosure₂ p), ‖h • f‖ ≤ ‖f‖ := fun h =>
    TateIntegralClosure₂.norm_map_le TateIntegralClosure₂.norm_pow (MulSemiringAction.toRingHom (Deck p) (TateIntegralClosure₂ p) h) fun r => by
      change ‖h • algebraMap _ (TateIntegralClosure₂ p) r‖ ≤ _
      rw [smul_algebraMap, TateIntegralClosure₂.norm_algebraMap, Tate.norm_act]
  refine (le h f).antisymm ?_
  have := le h⁻¹ (h • f)
  rwa [inv_smul_smul] at this
theorem exists_over (g : PadicAbsoluteGaloisGroup₃ p) : ∃ h : Deck p, h.1.2 = g := by
  let e : Frac p ≃+* Frac p := IsFractionRing.ringEquivOfRingEquiv (MulSemiringAction.toRingEquiv (PadicAbsoluteGaloisGroup₃ p) (Tate p) g)
  refine ⟨⟨(IsAlgClosure.equivOfEquiv (TateFractionAlgebraicClosure p) (TateFractionAlgebraicClosure p) e, g), fun r => ?_⟩, rfl⟩
  change IsAlgClosure.equivOfEquiv (TateFractionAlgebraicClosure p) (TateFractionAlgebraicClosure p) e _ = algebraMap _ _ (g • r)
  rw [IsScalarTower.algebraMap_apply (Tate p) (Frac p) (TateFractionAlgebraicClosure p), IsAlgClosure.equivOfEquiv_algebraMap,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap, IsScalarTower.algebraMap_apply (Tate p) (Frac p) (TateFractionAlgebraicClosure p)]
  rfl
theorem exists_of_gal (σ : Gal(TateFractionAlgebraicClosure p/Frac p)) : ∃ h : Deck p, h.1.2 = 1 ∧ ∀ z, h.1.1 z = σ z :=
  ⟨⟨(σ.toRingEquiv, 1), fun r => by
    change σ _ = algebraMap _ _ ((1 : PadicAbsoluteGaloisGroup₃ p) • r)
    rw [one_smul, IsScalarTower.algebraMap_apply (Tate p) (Frac p) (TateFractionAlgebraicClosure p), AlgEquiv.commutes]⟩, rfl, fun _ => rfl⟩
theorem exists_gal {h : Deck p} (one : h.1.2 = 1) : ∃ σ : Gal(TateFractionAlgebraicClosure p/Frac p), ∀ z, h.1.1 z = σ z := by
  refine ⟨AlgEquiv.ofRingEquiv (f := h.1.1) fun z => ?_, fun _ => rfl⟩
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Tate p) z
  rw [map_div₀, map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, h.2, h.2, one, one_smul, one_smul]
theorem finite_orbit (f : TateIntegralClosure₂ p) : {v | ∃ h : Deck p, h.1.2 = 1 ∧ h • f = v}.Finite := by
  refine (((minpoly (Frac p) (algebraMap _ (TateFractionAlgebraicClosure p) f)).rootSet_finite (TateFractionAlgebraicClosure p)).preimage GroupAux.injective.injOn).subset ?_
  rintro _ ⟨h, one, rfl⟩
  obtain ⟨σ, hσ⟩ := exists_gal one
  rw [Set.mem_preimage, algebraMap_smul, hσ, Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)),
    Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

theorem exists_extension (S : Subalgebra ℂ_[p] (TateIntegralClosure₂ p)) (le : ∀ r : Tate p, algebraMap _ (TateIntegralClosure₂ p) r ∈ S) (y : S →ₐ[ℂ_[p]] ℂ_[p]) :
    ∃ x : TateIntegralClosure₂ p →ₐ[ℂ_[p]] ℂ_[p], ∀ s : S, x s = y s := by
  haveI : Algebra.IsIntegral S (TateIntegralClosure₂ p) := ⟨fun f =>
    (IsIntegralClosure.isIntegral (Tate p) (TateFractionAlgebraicClosure p) f).map_of_comp_eq ((algebraMap (Tate p) (TateIntegralClosure₂ p)).codRestrict S le) (RingHom.id _)
      (RingHom.ext fun _ => rfl)⟩
  exact GroupAux.exists_point_over Subtype.val_injective y
theorem exists_conj_over (M : IntermediateField (Frac p) (TateFractionAlgebraicClosure p)) {x x' : TateIntegralClosure₂ p →ₐ[ℂ_[p]] ℂ_[p]}
    (same : ∀ f : TateIntegralClosure₂ p, algebraMap _ (TateFractionAlgebraicClosure p) f ∈ M → x f = x' f) :
    ∃ h : Deck p, h.1.2 = 1 ∧ (∀ z ∈ M, h.1.1 z = z) ∧ ∀ f, x' (h • f) = x f := by
  letI : MulSemiringAction Gal(TateFractionAlgebraicClosure p/M) (TateIntegralClosure₂ p) := MulSemiringAction.compHom _ (GroupAux.ofGal M)
  haveI : (RingHom.ker x).IsPrime := RingHom.ker_isPrime x
  haveI : (RingHom.ker x').IsPrime := RingHom.ker_isPrime x'
  obtain ⟨σ, hσ⟩ := GroupAux.exists_smul_mem (M := M) (algebraMap (TateIntegralClosure₂ p) (TateFractionAlgebraicClosure p)) GroupAux.injective (fun _ _ => rfl)
    (RingHom.ker x) (RingHom.ker x') (by
      rintro b ⟨z, hz⟩
      rw [RingHom.mem_ker, RingHom.mem_ker, same b (hz ▸ z.2)])
  refine ⟨GroupAux.ofGal M σ, rfl, fun z hz => σ.commutes ⟨z, hz⟩, fun f => ?_⟩
  have h : x' (GroupAux.ofGal M σ • (f - algebraMap ℂ_[p] _ (x f))) = 0 :=
    hσ _ (by rw [RingHom.mem_ker, map_sub, AlgHom.commutes]; simp)
  have c : GroupAux.ofGal M σ • algebraMap ℂ_[p] (TateIntegralClosure₂ p) (x f) = algebraMap ℂ_[p] (TateIntegralClosure₂ p) (x f) := by
    rw [IsScalarTower.algebraMap_apply ℂ_[p] (Tate p) (TateIntegralClosure₂ p), smul_algebraMap]
    exact congrArg _ (one_smul _ _)
  rw [smul_sub, c, map_sub, AlgHom.commutes, sub_eq_zero] at h
  exact h
theorem exists_conj (g : PadicAbsoluteGaloisGroup₃ p) {x x' : TateIntegralClosure₂ p →ₐ[ℂ_[p]] ℂ_[p]}
    (same : x' (algebraMap _ _ (Tate.T p)) = galoisPadicComplex g (x (algebraMap _ _ (Tate.T p)))) :
    ∃ h : Deck p, h.1.2 = g ∧ ∀ f, x' (h • f) = galoisPadicComplex g (x f) := by
  obtain ⟨h, rfl⟩ := exists_over g
  have tate : ∀ r : Tate p, galoisPadicComplex h.1.2⁻¹ (x' (h • algebraMap _ (TateIntegralClosure₂ p) r)) = x (algebraMap _ _ r) := fun r => by
    have : x' (algebraMap _ _ (h.1.2 • r)) = galoisPadicComplex h.1.2 (x (algebraMap _ _ r)) :=
      Tate.point_act (x := x.comp (IsScalarTower.toAlgHom ℂ_[p] (Tate p) (TateIntegralClosure₂ p)))
        (x' := x'.comp (IsScalarTower.toAlgHom ℂ_[p] (Tate p) (TateIntegralClosure₂ p))) same r
    rw [smul_algebraMap, this, ← padicComplexGalois_mul, inv_mul_cancel, padicComplexGalois_one]
  let y : TateIntegralClosure₂ p →ₐ[ℂ_[p]] ℂ_[p] :=
    { (galoisPadicComplex h.1.2⁻¹).comp ((x' : TateIntegralClosure₂ p →+* ℂ_[p]).comp (MulSemiringAction.toRingHom (Deck p) (TateIntegralClosure₂ p) h)) with
      commutes' := fun c => (tate (algebraMap ℂ_[p] _ c)).trans (x.commutes c) }
  obtain ⟨k, one, -, hk⟩ := exists_conj_over ⊥ (x := x) (x' := y) fun f hf => by
    obtain ⟨z, hz⟩ := IntermediateField.mem_bot.mp hf
    have hi : IsIntegral (Tate p) z := by
      rw [← isIntegral_algebraMap_iff (B := TateFractionAlgebraicClosure p), hz]
      exact f.2
    obtain ⟨r, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
    obtain rfl : algebraMap (Tate p) (TateIntegralClosure₂ p) r = f := GroupAux.injective (by
      rw [← hz, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply])
    exact (tate r).symm
  refine ⟨h * k, ?_, fun f => ?_⟩
  · change h.1.2 * k.1.2 = _
    rw [one, mul_one]
  · rw [← hk f, mul_smul]
    change _ = galoisPadicComplex h.1.2 (galoisPadicComplex h.1.2⁻¹ (x' (h • k • f)))
    rw [← padicComplexGalois_mul, mul_inv_cancel, padicComplexGalois_one]

end Deck

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
