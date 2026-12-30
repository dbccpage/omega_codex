import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.CongruenceUnits
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain

noncomputable section
namespace MainClauses.ArithmeticGeometry.Name
namespace SatoTateConjugacyConstructions
open AutomorphicRepresentationsGL

variable {K : Type} [Field K] [NumberField K]

theorem integral {x : K} (h : algebraMap K (FiniteAdeles₄ K) x ∈ IntegralFiniteAdeles₃ K) : IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x fun v => by
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x]
    exact Valued.toNormedField.norm_le_one_iff.1 (h v)
  exact y.2

theorem third' : 3 * algebraMap K (FiniteAdeles₄ K) 3⁻¹ = 1 := by
  rw [← map_ofNat (algebraMap K (FiniteAdeles₄ K)) 3, ← map_mul, third, map_one]

def power (a : (K →+* ℂ) → ℤ) : IdeleGroup₃ K →* ℂˣ := MonoidHom.mk' (fun x => ∏ τ, embeddingComponent x τ ^ a τ) fun x y => by
  simp only [embeddingComponent_mul, mul_zpow, Finset.prod_mul_distrib]

theorem exists_hecke (ext : ReciprocityAllWeights.GaloisConjugates.Extension) {a : (K →+* ℂ) → ℤ} {w : ℤ}
    (h : ∀ (γ : ℂ ≃+* ℂ) τ, a (γ.toRingHom.comp τ) + a (γ.toRingHom.comp (ComplexEmbedding.conjugate τ)) = w) :
    ∃ χ : Hecke K, ∀ x, x.2 = 1 → χ.χ x = power a x := by
  let U : Subgroup (IdeleGroup₃ K) := (level (IntegralFiniteAdeles₃ K) third').comap (MonoidHom.snd _ _)
  have o : IsOpen (U : Set (IdeleGroup₃ K)) :=
    (isOpen_integralFiniteAdeles₄.preimage (continuous_const.mul ((Units.continuous_val.comp continuous_snd).sub continuous_const))).inter
      (isOpen_integralFiniteAdeles₄.preimage (continuous_const.mul ((Units.continuous_coe_inv.comp continuous_snd).sub continuous_const)))
  have c : Continuous (power a) := continuous_finsetProd _ fun τ _ => (continuous_embeddingComponent τ).zpow _
  obtain ⟨χ, cont, triv, e⟩ := extend_char U (principalIdele₂ K).range o ((power a).comp U.subtype) (c.comp continuous_subtype_val) <| by
    rintro ⟨_, m⟩ ⟨u, rfl⟩
    have mem : u ∈ units K := ⟨integral (by rw [map_mul, map_sub, map_one]; exact m.1), integral (by rw [map_mul, map_sub, map_one]; exact m.2)⟩
    refine Units.ext (.trans ?_ (prod_eq_one ext h mem))
    show ((∏ τ, embeddingComponent (principalIdele₂ K u) τ ^ a τ : ℂˣ) : ℂ) = _
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, embeddingComponent_ratI]
  exact ⟨⟨χ, cont, fun u => triv _ ⟨u, rfl⟩⟩, fun x one => e ⟨x, show x.2 ∈ level (IntegralFiniteAdeles₃ K) third' from one ▸ one_mem _⟩⟩

theorem zpow_mul_zpow_eq_chC (p q : ℤ) (z : ℂˣ) : (z ^ p * uC z ^ q : ℂˣ) = chC (p - q) ((p + q) / 2) z := by
  have r : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by simp
  have e : (starRingEnd ℂ) z = ‖(z : ℂ)‖ * ‖(z : ℂ)‖ / z := by
    rw [eq_div_iff z.ne_zero, mul_comm, Complex.mul_conj', sq]
  rw [chC, show 2 * ((p + q : ℂ) / 2) = (p + q : ℤ) by push_cast; ring, Complex.cpow_intCast]
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, unitsConj_val, e, div_zpow, mul_zpow, zpow_sub₀ r, zpow_add₀ r, zpow_sub₀ z.ne_zero]
  have := zpow_ne_zero p r
  have := zpow_ne_zero q r
  have := zpow_ne_zero q z.ne_zero
  field_simp

theorem power_embedding_apply (a : (K →+* ℂ) → ℤ) (φ z) : power a (iE φ z) = z ^ a φ * uC z ^ a (conjugation₂ φ) := by
  classical
  show ∏ τ, embeddingComponent (iE φ z) τ ^ a τ = _
  simp only [embeddingComponent_iE, mul_zpow, Finset.prod_mul_distrib]
  simp

theorem unitary (χ : Hecke K) : ∃ η : Hecke K, ∀ x, (η.χ x : ℂ) = χ.χ x / ‖(χ.χ x : ℂ)‖ := by
  have ne (z : ℂˣ) : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by simp
  let p : ℂˣ →* ℂˣ := MonoidHom.mk' (fun z => Units.mk0 (z / ‖(z : ℂ)‖) (div_ne_zero z.ne_zero (ne z))) fun y z => Units.ext <| by
    simp [mul_div_mul_comm]
  have c : Continuous p := Units.isEmbedding_val₀.continuous_iff.2 (Units.continuous_val.div (Complex.continuous_ofReal.comp Units.continuous_val.norm) ne)
  exact ⟨⟨p.comp χ.χ, c.comp χ.cont, fun a => by rw [MonoidHom.comp_apply, χ.triv, map_one]⟩, fun _ => rfl⟩

def det : Matrix.unitaryGroup (Fin 1) ℂ →ₜ* Circle where
  toFun u := ⟨u.val.det, mem_sphere_zero_iff_norm.2 (CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary u.2))⟩
  map_one' := Subtype.ext Matrix.det_one
  map_mul' _ _ := Subtype.ext (Matrix.det_mul _ _)
  continuous_toFun := continuous_subtype_val.matrix_det.subtype_mk _

end SatoTateConjugacyConstructions
end MainClauses.ArithmeticGeometry.Name
