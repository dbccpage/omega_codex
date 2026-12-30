import Gln.GaussianModel.SteinbergRankThree.Shimura.FrobeniusFlow
import Gln.GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.PairAction
import Gln.GaussianModel.Foundations.Motives.NumberFields.Embedding.Matrices

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Motives Module Special
open GaussianFoundations.Ideles (Idele Adele)
open Maass.Legs.ReciprocityClassField.ClassField (both ext_both)

variable {Z : Flow} (W : Weil Z) {F : Type} [Field F] [NumberField F]

theorem adeleNorm_aut_both (σ : F ≃ₐ[ℚ] F) (a) : adeleNorm (σ : F →+* F) (both F a) = both F (σ⁻¹ a.1, σ⁻¹ a.2) := by
  have key {K : Type} [Field K] [NumberField K] (f : K →+* F) (s : Function.Surjective f) (x) : adeleNorm f (adeleMap₃ f x) = x := by
    algebraize [f]
    have := adeleNorm_adeleMap (K := K) (F := F) x
    rwa [finrank_of_bijective_algebraMap ⟨f.injective, s⟩, pow_one] at this
  simpa using key (σ : F →+* F) σ.surjective (both F (σ⁻¹ a.1, σ⁻¹ a.2))

theorem prod_adeleNorm_aut [IsGalois ℚ F] : ∀ x, ∏ σ : F ≃ₐ[ℚ] F, adeleNorm (σ : F →+* F) x = adeleMap₃ (algebraMap ℚ F) (adeleNorm (algebraMap ℚ F) x) :=
  ext_both fun a b => by
    simp only [adeleNorm_aut_both, adeleNorm_both, Maass.Legs.ReciprocityClassField.ClassField.adeleMap_both₂, Algebra.norm_eq_prod_automorphisms, prod_mk_prod,
      map_prod]
    exact Fintype.prod_equiv (.inv _) _ _ fun _ => rfl

namespace Weil

theorem classNorm_aut_of_real {i : F →+* Qbar} {s c} (r : (Z.real s, c) ∈ (W.artin i).rel) (σ : F ≃ₐ[ℚ] F) : classNorm (σ : F →+* F) c = c := by
  let := i.toAlgebra
  have : IsAlgClosure ℚ Qbar := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  obtain ⟨g, e⟩ := W.surjective (σ.liftNormal Qbar)
  have k := W.conj g r
  rw [← Z.real_comm, mul_inv_cancel_right, show (W.gal g : Qbar →+* Qbar).comp i = i.comp σ from e ▸ RingHom.ext (σ.liftNormal_commutes Qbar)] at k
  exact Artin.unique _ (W.norm _ r) k

theorem exists_rational_idele (i : F →+* Qbar) (s) :
    ∃ (t : Idele F) (q : Adele ℚ), (Z.real s, (t : Ideles.Class F)) ∈ (W.artin i).rel ∧ t = adeleMap₃ (algebraMap ℚ F) q := by
  obtain ⟨L, _, _, _, j, f, rfl⟩ : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (j : L →+* Qbar) (f : F →+* L), j.comp f = i :=
    have ⟨n, f, e⟩ := (Fields.NumberFieldEmbedding.eventually_factors i).exists; ⟨Fields.layer n, _, inferInstance, inferInstance, _, f, e⟩
  obtain ⟨t, r⟩ := exists_idele.1 (W.real_mem_group j (s / Fintype.card (L ≃ₐ[ℚ] L)))
  have pow (n : ℕ) (s) : Z.real s ^ n = Z.real (n * s) := by induction n <;> simp [Z.real_add, pow_succ, add_mul, *]
  have k : (Z.real s, ((∏ σ : L ≃ₐ[ℚ] L, ideleNorm (σ : L →+* L) t : Idele L) : Ideles.Class L)) ∈ (W.artin j).rel := by
    have := pow_mem r (Fintype.card (L ≃ₐ[ℚ] L))
    rw [Prod.pow_mk, pow, mul_div_cancel₀ _ (by simp)] at this
    simpa only [QuotientGroup.mk_prod, ← classNorm_mk, W.classNorm_aut_of_real r, Finset.prod_const, Finset.card_univ]
  algebraize [f]
  refine ⟨_, adeleNorm (algebraMap ℚ L) t ^ finrank F L, classNorm_mk f _ ▸ W.norm f k, ?_⟩
  simp only [val_ideleNorm, Units.coe_prod, prod_adeleNorm_aut]
  rw [map_pow, ← adeleNorm_adeleMap, ← adeleMap_comp₂, Subsingleton.elim ((algebraMap F L).comp _) (algebraMap ℚ L)]; rfl

end Weil

variable [Datum]

theorem Special.special_away_proj_eq_scalar (x : Special) (t) : x.away (Away.proj _ (adeleMap₃ (algebraMap E x.F) t)) = algebraMap Scal Addr (Away.proj lam t) := by
  have k (t) : Away.proj x.prime (adeleMap₃ (algebraMap E x.F) (Away.proj lam t).adele) = Away.proj _ (adeleMap₃ (algebraMap E x.F) t) :=
    proj_eq_iff.2 ⟨sub_eq_zero.1 (by rw [← map_sub, ← map_sub]; exact arch_adeleMap_eq_zero _ (by simp)),
      fun _ n => (ev_adeleMap_eq_iff _).2 (Away.ev_proj (mt x.primeUnder_eq_iff.1 n) _)⟩
  rw [← k]
  have d : DenseRange (algebraMap E Scal) := .of_comp (g := fun a => basisD.repr a 0) (by
    simpa [Function.comp_def, Alg.coords_apply] using
      ((Function.surjective_eval 0).comp (Alg.coords (R := Scal)).surjective).denseRange.comp denseRange_addr (by fun_prop))
  refine d.induction_on (Away.proj lam t) (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
  conv_lhs => rw [← Away.proj_algebraMap, k, adeleMap_algebraMap₆]
  simp

theorem Weil.exists_real_moves (x : Special) (s) :
    ∃ h : Addrˣ, (∀ g, Commute h g) ∧ ∀ g : Gt, W.Moves (Z.real s, h) (g • x.point) (g • x.point) := by
  obtain ⟨t, q, r, e⟩ := W.exists_rational_idele x.emb s
  rw [Subsingleton.elim (algebraMap ℚ x.F) ((algebraMap E x.F).comp (algebraMap ℚ E)), adeleMap_comp₂] at e
  have c (g) : Commute (x.idele t) g := .units_of_val (by rw [val_idele, e, special_away_proj_eq_scalar]; exact Algebra.commutes ..)
  exact ⟨_, c, fun g => ⟨x, g, g, t, rfl, rfl, r, c g⟩⟩

end SteinbergRankThree
